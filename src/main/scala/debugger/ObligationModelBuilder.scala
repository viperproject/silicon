// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

package viper.silicon.debugger

import viper.silicon.state.State.TemporaryRecord
import viper.silicon.resources.{FieldID, PredicateID}
import viper.silicon.state.terms.{Term, True}
import viper.silicon.state._
import viper.silicon.state.chunks._
import viper.silver.ast
import viper.silver.ast.utility.Simplifier

/**
  * Turns a [[ProofObligation]] into an [[ObligationModel]]. The labels produced here are exactly the strings
  * the debugger's CLI used to print, so that [[DebugRenderer]] can reassemble the original output.
  */
object ObligationModelBuilder {

  /** Synthetic ids for nodes that do not correspond to a `DebugExp`. They are negative so that they cannot
    * collide with `DebugExp` ids (which the user refers to when zooming in on or removing assumptions). */
  private def syntheticId(section: Int, index: Int): Int = -(section * 100000 + index + 1)

  private val StoreSection = 1
  private val HeapSection = 2
  private val BranchSection = 3
  private val AxiomSection = 4
  private val DeclSection = 5
  private val RemovedSection = 6

  def build(obl: ProofObligation, failureIndex: Int = 0, proverArgs: Option[String] = None): ObligationModel = {
    val filterIdentifier = obl.printConfig.filterIdentifier
    val filter = ExportNodeFilter.fromPrintConfig(obl.printConfig) match {
      // While filtering, search the whole tree rather than only what the depth/children settings would show,
      // since a match below the usual cutoff would otherwise be silently missed.
      case f if filterIdentifier.isDefined => f.copy(maxDepth = 100, maxChildren = Int.MaxValue)
      case f => f
    }
    def filterChunks(h: DebugHeapModel): DebugHeapModel =
      h.copy(chunks = IdentifierFilter.filter(h.chunks, filterIdentifier), intermediateHeaps = h.intermediateHeaps.map(filterChunks))
    ObligationModel(
      failureIndex = failureIndex,
      originalError = errorInfo(obl),
      branchConditions = branchConditionNodes(obl),
      store = IdentifierFilter.filter(storeNodes(obl), filterIdentifier),
      heaps = heapModels(obl).map(filterChunks).filter(h => filterIdentifier.isEmpty || h.chunks.nonEmpty),
      axioms = if (obl.printConfig.isPrintAxiomsEnabled) axiomNodes(obl) else Seq.empty,
      declarations = if (obl.printConfig.isPrintAxiomsEnabled) declarationNodes(obl) else Seq.empty,
      assumptions = IdentifierFilter.filter(assumptionNodes(obl, filter), filterIdentifier),
      assertion = assertionNode(obl),
      proverName = proverName(obl),
      proverArgs = proverArgs,
      timeoutMs = obl.timeout,
      printConfig = obl.printConfig.toModel,
      assertionOutdated = obl.assertionOutdated,
      removed = removedNodes(obl, filter))
  }

  private def proverName(obl: ProofObligation): String =
    try obl.v.decider.prover.name catch { case _: Throwable => "" }

  def errorInfo(obl: ProofObligation): ErrorInfoModel =
    ErrorInfoModel(
      message = obl.originalErrorReason.readableMessage,
      posString = obl.originalErrorReason.pos.toString,
      pos = DebugSourcePos.from(obl.originalErrorReason.pos),
      memberName = obl.s.currentMember.map(_.name))

  private def storeNodes(obl: ProofObligation): Seq[ExportNode] = {
    val printTerms = obl.printConfig.printInternalTermRepresentation
    obl.s.g.values.toSeq.zipWithIndex.map { case ((variable, (term, exp)), idx) =>
      val value = if (printTerms) term.toString else exp.map(_.toString).getOrElse(term.toString)
      ExportNode(syntheticId(StoreSection, idx), ExportNodeKind.StoreEntry, s"$variable -> $value",
        expString = exp.map(_.toString), termString = Some(term.toString),
        pos = DebugSourcePos.from(variable), origin = obl.userChanges.store.get(variable))
    }
  }

  private def heapModels(obl: ProofObligation): Seq[DebugHeapModel] = {
    var counter = 0
    // Only the current heap can have been changed by the user.
    def chunkNodes(h: Heap, origins: Map[Chunk, String] = Map.empty, removable: Boolean = false): Seq[ExportNode] =
      h.values.toSeq.zipWithIndex.map { case (c, idx) =>
      counter += 1
      // The predicate instance of a predicate chunk, e.g. `list(x)`, lets a client offer to fold or unfold it.
      val predicateInstance = c match {
        case bc: BasicChunk if bc.resourceID == PredicateID =>
          bc.argsExp.map(args => s"${bc.id}(${args.mkString(", ")})")
        case _ => None
      }
      ExportNode(syntheticId(HeapSection, counter), ExportNodeKind.Chunk, chunkString(c, obl),
        expString = predicateInstance, termString = Some(c.toString), origin = origins.get(c),
        dependencySource = obl.chunkOrigins.get(c),
        // The numbering of ProofObligation.removeChunks.
        handle = Option.when(removable)(s"h${idx + 1}"))
    }

    def branchCondDetails(bcs: Seq[(ast.Exp, Term)]): Seq[String] =
      if (bcs.isEmpty) Seq.empty else Seq("New branch conditions: " + bcs.map(_._1.toString).mkString(", "))

    def intermediateHeapModel(label: HeapLabel, r: IntermediateHeapRecord): DebugHeapModel =
      DebugHeapModel(s"Intermediate heap ${label.label}", label.label, chunkNodes(r.heap),
        details = r.intermediateCause.map(c => s"Cause: ${causeToString(c)}").toSeq ++ branchCondDetails(r.newBranchConds))

    def debugHeapModel(label: HeapLabel, r: HeapRecord): DebugHeapModel =
      DebugHeapModel(s"Heap ${label.label}", label.label, chunkNodes(r.heap),
        details = Seq(s"Parent: ${r.parentLabel.label}", s"Cause: ${causeToString(r.cause)}") ++ branchCondDetails(r.branchConds),
        intermediateHeaps = r.intermediateHeaps.toSeq.map { case (l, ir) => intermediateHeapModel(l, ir) })

    def temporaryHeapModel(tempRecord: Option[TemporaryRecord]): Option[DebugHeapModel] =
      tempRecord.map { case (label, cause, _, heaps) =>
        DebugHeapModel("Current intermediate heaps", "temporary", Seq.empty,
          details = Seq(s"Parent: ${label.label}", s"Cause: ${causeToString(cause)}"),
          intermediateHeaps = heaps.toSeq.map { case (l, ir) => intermediateHeapModel(l, ir) },
          showChunks = false)
      }

    val current = chunkNodes(obl.s.h, obl.userChanges.chunks, removable = true)
    if (obl.printConfig.printOldHeaps) {
      val currLabel = obl.v.getDebugHeapLabel(obl.s).map(" (" + _.label + ")").getOrElse("")
      (DebugHeapModel(s"Current Heap$currLabel", "current", current) +:
        obl.s.debugOldHeaps.toSeq.map { case (label, r) => debugHeapModel(label, r) }) ++
        temporaryHeapModel(obl.s.temporaryHeapRecord)
    } else
      Seq(DebugHeapModel("Heap", "current", current))
  }

  private def causeToString(cause: HeapCause): String = cause match {
    case InhalePre => "inhale precondition"
    case ExhalePost => "exhale postcondition"
    case InhaleInv => "inhale loop invariants"
    case ExhaleInv => "exhale loop invariants"
    case StateMerge => "merge framed heap or branches"
    case CreateLabel => "heap label"
    case StateConsolidation => "state consolidation"
    case ExecStmt(stmt) => s"\"$stmt\""
    case EvalExp(exp) => s"\"$exp\""
  }

  private def simplify[N <: ast.Node](n: N): N = Simplifier.simplify(n, assumeWelldefinedness = true)

  private def branchConditionNodes(obl: ProofObligation): Seq[ExportNode] = {
    // Paired with their indices before filtering, which is what UserChanges.branchConditions refers to.
    val labels =
      if (obl.printConfig.printInternalTermRepresentation)
        obl.branchConditions.zipWithIndex.filter(bc => bc._1 != True).map(bc => bc._1.toString -> bc._2)
      else
        obl.branchConditionExps.map(bc => simplify(bc._2)).zipWithIndex
          .filter(bc => bc._1 != ast.TrueLit()()).map(bc => bc._1.toString -> bc._2)
    labels.zipWithIndex.map { case ((l, bcIdx), idx) =>
      ExportNode(syntheticId(BranchSection, idx), ExportNodeKind.BranchCondition, l,
        origin = obl.userChanges.branchConditions.get(bcIdx))
    }
  }

  private def axiomNodes(obl: ProofObligation): Seq[ExportNode] =
    obl.preambleAssumptions.zipWithIndex.map { case (a, idx) =>
      val terms = a.terms.toSeq.zipWithIndex.map { case (t, tIdx) =>
        ExportNode(syntheticId(AxiomSection, idx * 1000 + tIdx + 1), ExportNodeKind.Term, t.toString)
      }
      ExportNode(syntheticId(AxiomSection, idx), ExportNodeKind.Axiom, a.description,
        childCount = terms.size, children = terms)
    }

  private def declarationNodes(obl: ProofObligation): Seq[ExportNode] =
    obl.proverEmits.zipWithIndex.map { case (d, idx) =>
      ExportNode(syntheticId(DeclSection, idx), ExportNodeKind.Declaration, d)
    }

  private def assumptionNodes(obl: ProofObligation, filter: ExportNodeFilter): Seq[ExportNode] =
    obl.assumptionsExp.toSeq
      .filter(d => !d.isInternal || filter.includeInternal)
      // Assumptions that would be displayed as just `true` (see `DebugExp.isTrivial`) carry no information,
      // unless the user added them.
      .filter(d => obl.userChanges.assumptions.contains(d.id) ||
        !d.isTrivial(filter.includeInternal, filter.useTermRepresentation))
      .flatMap(_.toNode(filter))
      .map(n => n.copy(origin = obl.userChanges.assumptions.get(n.id)))

  private def removedNodes(obl: ProofObligation, filter: ExportNodeFilter): Seq[ExportNode] = {
    val assumptions = obl.userChanges.removedAssumptions.flatMap { case (de, command) =>
      de.toNode(filter.copy(includeInternal = true)).map(_.copy(origin = Some(command)))
    }
    val chunks = obl.userChanges.removedChunks.zipWithIndex.map { case ((c, command), idx) =>
      ExportNode(syntheticId(RemovedSection, idx), ExportNodeKind.Chunk, chunkString(c, obl),
        termString = Some(c.toString), origin = Some(command), dependencySource = obl.chunkOrigins.get(c))
    }
    assumptions ++ chunks
  }

  private def assertionNode(obl: ProofObligation): ExportNode = {
    if (obl.eAssertion.finalExp.isDefined) {
      obl.eAssertion.toNode(ExportNodeFilter.assertion)
        .map(_.copy(kind = ExportNodeKind.Assertion))
        .getOrElse(ExportNode(obl.eAssertion.id, ExportNodeKind.Literal, ""))
    } else {
      // The old implementation printed only the description in this case, without any decoration.
      ExportNode(obl.eAssertion.id, ExportNodeKind.Literal, obl.eAssertion.description.getOrElse(""))
    }
  }

  /** Renders a single heap chunk the way the debugger has always rendered it. */
  private def chunkString(c: Chunk, obl: ProofObligation): String = {
    if (obl.printConfig.printInternalTermRepresentation)
      return c.toString
    val s = obl.s
    val res = c match {
      case bc: BasicChunk =>
        val snapExpString = bc.snapExp match {
          case Some(e) => s" -> ${simplify(e)}"
          case _ => ""
        }
        bc.resourceID match {
          case FieldID => s"acc(${bc.argsExp.get.head}.${bc.id}, ${simplify(bc.permExp.get)})$snapExpString"
          case PredicateID => s"acc(${bc.id}(${bc.argsExp.map(_.mkString(", ")).getOrElse("")}), ${simplify(bc.permExp.get)})"
        }
      case mwc: MagicWandChunk =>
        val shape = mwc.id.ghostFreeWand
        val expBindings = mwc.bindings.map(b => b._1 -> b._2._2.get)
        val instantiated = shape.replace(expBindings)
        s"acc(${instantiated.toString}, ${simplify(mwc.permExp.get)})"
      case qfc: QuantifiedFieldChunk =>
        if (qfc.singletonRcvrExp.isDefined) {
          val receiver = simplify(qfc.singletonRcvrExp.head)
          val perm = simplify(qfc.permExp.get.replace(qfc.quantifiedVarExps.get.head.localVar, receiver))
          s"acc(${receiver}.${qfc.id}, ${perm})"
        } else {
          val varsString = qfc.quantifiedVarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val qvarsString = "forall " + qfc.invs.head.qvarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val varsEqualString = qfc.quantifiedVarExps.get.zip(qfc.invs.head.invertibleExps.get).map(v => s"${v._1.name} == ${simplify(v._2)}").mkString(" && ")
          s"forall ${varsString} :: ${qvarsString} :: ${varsEqualString} ==> acc(${qfc.quantifiedVarExps.get.head.name}.${qfc.id}, ${simplify(qfc.permExp.get)})"
        }
      case qpc: QuantifiedPredicateChunk =>
        if (qpc.singletonArgExps.isDefined) {
          s"acc(${qpc.id}(${qpc.singletonArgExps.head.map(e => simplify(e)).mkString(", ")}), ${simplify(qpc.permExp.get)})"
        } else {
          val varsString = qpc.quantifiedVarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val qvarsString = "forall " + qpc.invs.head.qvarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val varsEqualString = qpc.quantifiedVarExps.get.zip(qpc.invs.head.invertibleExps.get).map(v => s"${v._1.name} == ${simplify(v._2)}").mkString(" && ")
          s"forall ${varsString} :: ${qvarsString} :: ${varsEqualString} ==> acc(${qpc.id}(${qpc.quantifiedVarExps.get.map(_.name).mkString(", ")}), ${simplify(qpc.permExp.get)})"
        }
      case qwc: QuantifiedMagicWandChunk =>
        val shape = qwc.id.ghostFreeWand
        if (qwc.singletonArgExps.isDefined) {
          val instantiated = shape.replace(shape.subexpressionsToEvaluate(s.program).zip(qwc.singletonArgExps.head).map(e => e._1 -> simplify(e._2)).toMap)
          val permReplaced = simplify(qwc.permExp.get.replace(qwc.quantifiedVarExps.get.zip(qwc.singletonArgExps.head).map(e => e._1.localVar -> e._2).toMap))

          s"acc(${instantiated.toString}, ${permReplaced})"
        } else{
          val varsString = qwc.quantifiedVarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val qvarsString = "forall " + qwc.invs.head.qvarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val varsEqualString = qwc.quantifiedVarExps.get.zip(qwc.invs.head.invertibleExps.get).map(v => s"${v._1.name} == ${simplify(v._2)}").mkString(" && ")
          val instantiated = shape.replace(shape.subexpressionsToEvaluate(s.program).zip(qwc.invs.head.invertibleExps.get).map(e => e._1 -> simplify(e._2)).toMap)
          s"forall ${varsString} :: ${qvarsString} :: ${varsEqualString} ==> acc(${instantiated}, ${simplify(qwc.permExp.get)})"
        }
      case other => other.toString
    }
    res
  }
}
