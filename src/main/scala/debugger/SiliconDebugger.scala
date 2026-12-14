// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.silicon.debugger

import java.nio.file.Paths
import scala.io.StdIn.readLine

import viper.silver.ast
import viper.silver.ast._
import viper.silver.ast.utility.Simplifier
import viper.silver.parser._
import viper.silver.reporter.{NoopReporter, Reporter}
import viper.silver.utility.Common.OptionOps
import viper.silver.verifier.errors.ContractNotWellformed
import viper.silver.verifier.{ErrorReason, PartialVerificationError}

import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.debugger.DebugGroupNode.termsOf
import viper.silicon.decider.{Cvc5ProverStdIO, RecordedPathConditions, Z3ProverStdIO}
import viper.silicon.dependencyAnalysis.NoopAnalysisInfos
import viper.silicon.interfaces.{Failure, SiliconDebuggingFailureContext, Success, VerificationResult}
import viper.silicon.resources.{FieldID, PredicateID}
import viper.silicon.rules.evaluator
import viper.silicon.state.State.TemporaryRecord
import viper.silicon.state._
import viper.silicon.state.chunks._
import viper.silicon.state.terms.{Term, True}
import viper.silicon.state.{Heap, IdentifierFactory, State}
import viper.silicon.utils.ast.simplifyVariableName
import viper.silicon.verifier.{MainVerifier, Verifier, WorkerVerifier}

case class ProofObligation(s: State,
                           v: Verifier,
                           proverEmits: Seq[String],
                           preambleAssumptions: Seq[DebugAxiom],
                           branchConditions: Seq[Term],
                           branchConditionExps: Seq[(ast.Exp, ast.Exp)],
                           assumptionsExp: InsertionOrderedSet[AnyDebugNode],
                           assertion: Term,
                           eAssertion: DebugExp,
                           timeout: Option[Int],
                           printConfig: DebugPrintConfiguration,
                           originalErrorReason: ErrorReason,
                           resolver: DebugResolver,
                           translator: DebugTranslator) {

  def removeAssumptions(ids: Seq[Int]): ProofObligation = {
    val newAssumptionsExp = assumptionsExp.filter(a => !ids.contains(a.id)).map[DebugNode[_]] {
      case assumption: DebugAssumptionNode[_] => assumption
      case group: DebugGroupNode[_] => group.removeChildrenById(ids)
    }
    this.copy(assumptionsExp = newAssumptionsExp)
  }

  def findAssumption(id: Int): Option[AnyDebugNode] =
    assumptionsExp.iterator.map[Option[AnyDebugNode]] {
      case ass: DebugAssumptionNode[_] => Option.when(ass.id == id)(ass)
      case group: DebugGroupNode[_] => group.getNodeWithId(id)
    }.collectFirst { case Some(node) => node }

  private lazy val originalErrorInfo: String =
    s"Original Error: " +
      s"\n\t\t${originalErrorReason.pos}" +
      (if (s.currentMember.isDefined){
        s" (inside ${s.currentMember.get.name})"
      } else {
        ""
      }) +
      s"\n\t\t${originalErrorReason.readableMessage}\n\n"

  private def storeString: String = {
    if (printConfig.printInternalTermRepresentation)
      s"Store:\n\t\t${s.g.values.map(v => s"${v._1} -> ${v._2._1}").mkString("\n\t\t")}\n\n"
    else
      s"Store:\n\t\t${s.g.values.map(v => s"${v._1} -> ${v._2._2.get}").mkString("\n\t\t")}\n\n"
  }

  private def causeToString(cause: HeapCause): String = {
    cause match {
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
  }

  private def heapChunksString(h: Heap, isIntermediateHeap: Boolean = false): String = {
    val tabs = if (isIntermediateHeap) "\t\t\t" else "\t\t"
    if (h.values.isEmpty) s"$tabs(Empty heap)\n"
    else h.values.map(c => s"$tabs${chunkString(c)}\n").mkString("")
  }

  private def debugHeapString(label: HeapLabel, heapRecord: HeapRecord): String = {
    val condString = if (heapRecord.branchConds.nonEmpty)
      "\tNew branch conditions: " + heapRecord.branchConds.map(bc => bc._1.toString).mkString(", ") + "\n"
    else ""
    s"Heap ${label.label}:\n" +
      s"\tParent: ${heapRecord.parentLabel.label}\n" +
      s"\tCause: ${causeToString(heapRecord.cause)}\n" +
      condString +
      heapChunksString(heapRecord.heap) + "\n" +
      heapRecord.intermediateHeaps.map { case (l, r) => intermediateHeapString(l, r) + "\n" }.mkString("")
  }

  private def intermediateHeapString(label: HeapLabel, heapRecord: IntermediateHeapRecord): String = {
    val condString = if (heapRecord.newBranchConds.nonEmpty)
      "\t\tNew branch conditions: " + heapRecord.newBranchConds.map(bc => bc._1.toString).mkString(", ") + "\n"
    else ""
    val causeString = heapRecord.intermediateCause.mapOrElse(cause => s"\t\tCause: ${causeToString(cause)}\n", "")
    s"\tIntermediate heap ${label.label}:\n" +
      causeString +
      condString +
      heapChunksString(heapRecord.heap, isIntermediateHeap = true)
  }

  private def tempHeapString(tempRecord: Option[TemporaryRecord]): String = {
    tempRecord match {
      case None => ""
      case Some((label, cause, _, heaps)) =>
        s"Current intermediate heaps:\n" +
          s"\tParent: ${label.label}\n" +
          s"\tCause: ${causeToString(cause)}\n\n" +
          heaps.map { case (l, r) => intermediateHeapString(l, r) + "\n" }.mkString("")
    }
  }

  private def heapString: String = {
    if (!printConfig.printOldHeaps)
      s"Heap:\n${heapChunksString(s.h)}\n"
    else {
      val currLabel = v.getDebugHeapLabel(s).mapOrElse(" (" + _.label + ")", "")
      s"Current Heap$currLabel:\n${heapChunksString(s.h)}\n" +
        s.debugOldHeaps.map { case (label, dh) => debugHeapString(label, dh) }.mkString("") +
        tempHeapString(s.temporaryHeapRecord)
    }
  }

  private def simplify[N <: Node](n: N): N = Simplifier.simplify(n, assumeWelldefinedness = true)

  private def branchConditionString: String = {
    if (printConfig.printInternalTermRepresentation) {
      val bcs = branchConditions.filter(bc => bc != True)
      val bcString = if (bcs.nonEmpty) bcs.mkString("\n\t\t") else "(none)"
      s"Branch Conditions:\n\t\t$bcString\n\n"
    } else {
      val bcs = branchConditionExps.map(bc => simplify(bc._2)).filter(bc => bc != ast.TrueLit()())
      val bcString = if (bcs.nonEmpty) bcs.mkString("\n\t\t") else "(none)"
      s"Branch Conditions:\n\t\t$bcString\n\n"
    }
  }

  private def chunkString(c: Chunk): String = {
    if (printConfig.printInternalTermRepresentation)
      return c.toString
    val res = c match {
      case bc: BasicChunk =>
        val snapExpString = bc.snapExp match {
          case Some(e) => s" -> ${simplify(e)}"
          case _ => ""
        }
        bc.resourceID match {
          case FieldID => s"acc(${bc.argsExp.get.head}.${bc.id}, ${simplify(bc.permExp.get)})$snapExpString"
          case PredicateID => s"acc(${bc.id}(${bc.argsExp.mkString(", ")}), ${simplify(bc.permExp.get)})"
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
          s"acc($receiver.${qfc.id}, $perm)"
        } else {
          val varsString = qfc.quantifiedVarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val qvarsString = "forall " + qfc.invs.head.qvarExps.head.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val varsEqualString = qfc.quantifiedVarExps.get.zip(qfc.invs.head.invertibleExps.get).map(v => s"${v._1.name} == ${simplify(v._2)}").mkString(" && ")
          s"forall $varsString :: $qvarsString :: $varsEqualString ==> acc(${qfc.quantifiedVarExps.get.head.name}.${qfc.id}, ${simplify(qfc.permExp.get)})"
        }
      case qpc: QuantifiedPredicateChunk =>
        if (qpc.singletonArgExps.isDefined) {
          s"acc(${qpc.id}(${qpc.singletonArgExps.head.map(e => simplify(e)).mkString(", ")}), ${simplify(qpc.permExp.get)})"
        } else {
          val varsString = qpc.quantifiedVarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val qvarsString = "forall " + qpc.invs.head.qvarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val varsEqualString = qpc.quantifiedVarExps.get.zip(qpc.invs.head.invertibleExps.get).map(v => s"${v._1.name} == ${simplify(v._2)}").mkString(" && ")
          s"forall $varsString :: $qvarsString :: $varsEqualString ==> acc(${qpc.id}(${qpc.quantifiedVarExps.get.map(_.name).mkString(", ")}), ${simplify(qpc.permExp.get)})"
        }
      case qwc: QuantifiedMagicWandChunk =>
        val shape = qwc.id.ghostFreeWand
        if (qwc.singletonArgExps.isDefined) {
          val instantiated = shape.replace(shape.subexpressionsToEvaluate(s.program).zip(qwc.singletonArgExps.head).map(e => e._1 -> simplify(e._2)).toMap)
          val permReplaced = simplify(qwc.permExp.get.replace(qwc.quantifiedVarExps.get.zip(qwc.singletonArgExps.head).map(e => e._1.localVar -> e._2).toMap))

          s"acc(${instantiated.toString}, $permReplaced)"
        } else{
          val varsString = qwc.quantifiedVarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val qvarsString = "forall " + qwc.invs.head.qvarExps.get.map(v => s"${v.name}: ${v.typ}").mkString(", ")
          val varsEqualString = qwc.quantifiedVarExps.get.zip(qwc.invs.head.invertibleExps.get).map(v => s"${v._1.name} == ${simplify(v._2)}").mkString(" && ")
          val instantiated = shape.replace(shape.subexpressionsToEvaluate(s.program).zip(qwc.invs.head.invertibleExps.get).map(e => e._1 -> simplify(e._2)).toMap)
          s"forall $varsString :: $qvarsString :: $varsEqualString ==> acc($instantiated, ${simplify(qwc.permExp.get)})"
        }
    }
    res
  }

  private def assumptionString: String = {
    val filteredAssumptions = if (printConfig.isPrintInternalEnabled) assumptionsExp
    else assumptionsExp.filter(d => !d.isInternal)

    if (filteredAssumptions.nonEmpty) {
      "Assumptions: \n" +
        filteredAssumptions.foldLeft[String]("")((s, de) => s + de.toString(printConfig) + "\n") + "\n"
    } else {
      ""
    }
  }

  private def declarationsString: String = {
    if (printConfig.isPrintAxiomsEnabled && proverEmits.nonEmpty) {
      s"Declarations: ${proverEmits.foldLeft[String]("")((s, d) => s + s"\n\t" + d)}\n\n"
    } else {
      ""
    }
  }

  private def axiomsString: String = {
    if (printConfig.isPrintAxiomsEnabled && preambleAssumptions.nonEmpty){
      s"Axioms: ${preambleAssumptions.zipWithIndex.foldLeft[String]("")((s, d) => s + s"\n\t[A${d._2}] " + d._1.toString)}\n\n"
    } else {
      ""
    }
  }

  private def assertionString: String =
    s"Assertion\n${eAssertion.toString(printConfig)}\n\n"

  override def toString: String = {
    "\n" + originalErrorInfo + branchConditionString + storeString + heapString +
      axiomsString + declarationsString + assumptionString + assertionString
  }
}

class SiliconDebugger(verificationResults: List[VerificationResult],
                      identifierFactory: IdentifierFactory,
                      reporter: Reporter,
                      resolver: Resolver,
                      pprogram: PProgram,
                      translator: Translator,
                      mainVerifier: MainVerifier) {
  val failures : List[Failure] = (verificationResults filter (_.isInstanceOf[Failure])) map (_.asInstanceOf[Failure])
  var counter: Int = 0
  var lastSolverOptions: Option[String] = None

  def startDebugger(): Unit = {
    if (!Verifier.config.enableDebugging()){
      println("Debugging mode is disabled")
      return
    }

    if (failures.isEmpty) {
      println("No failures found. Debugging mode terminated.")
      return
    }

    while (true) {
      failures.zipWithIndex.foreach{case (f, idx) => println(s"[$idx]: ${f.message.reason.readableMessage} (${f.message.reason.pos})\n")}
      if (failures.size == 1){
        val obl = getObligationByIndex(0)
        initializeAndDebugObligation(obl)
        return
      } else {
        println(s"Which verification result do you want to debug next [0 - ${failures.size - 1}] (or q to quit):")
        val userInput = readLine()
        if (userInput.equalsIgnoreCase("q") || userInput.equalsIgnoreCase("quit")) {
          return
        }
        val idx = userInput.toIntOption.getOrElse(-1)
        val obl = getObligationByIndex(idx)
        initializeAndDebugObligation(obl)
      }
    }
  }

  private def initializeAndDebugObligation(oblOption: Option[ProofObligation]): Unit = {
    oblOption match {
      case Some(obl) =>
        initTypechecker(obl, obl.eAssertion.finalExp)
        val obl1 = initVerifier(obl, "Z3", Verifier.config.proverArgs)
        debugProofObligation(obl1)
      case None =>
        println("Debug mode for this obligation are not available")
    }
  }

  private def getObligationByIndex(idx: Int): Option[ProofObligation] = {
    if (0 <= idx && idx < failures.size) {
      println(s"\nVerification result $idx:")
      val currResult: Failure = failures(idx)
      val failureContexts = (currResult.message.failureContexts filter (_.isInstanceOf[SiliconDebuggingFailureContext])) map (_.asInstanceOf[SiliconDebuggingFailureContext])

      if (failureContexts.isEmpty) {
        println(s"Debugging results are not available. No failure context found.")
        return None
      }

      val failureContext = failureContexts.head
      if (failureContext.state.isEmpty || failureContext.verifier.isEmpty) {
        println(s"State or verifier not found.")
        return None
      }

      val obl = Some(ProofObligation(failureContext.state.get, failureContext.verifier.get, failureContext.proverDecls, failureContext.preambleAssumptions,
        failureContext.branchConditions, failureContext.branchConditionExps, failureContext.assumptions,
        failureContext.failedAssertion, failureContext.failedAssertionExp, None,
        new DebugPrintConfiguration, currResult.message.reason,
        new DebugResolver(this.pprogram, this.resolver.names), new DebugTranslator(this.pprogram, translator.getMembers())))
      println(s"Current obligation:\n${obl.get}")
      obl
    } else {
      None
    }
  }

  private def initTypechecker(obl: ProofObligation, failedAssertion: Option[ast.Exp]): Unit = {
    var failedPExp: Option[PNode] =
      failedAssertion.flatMap(_.info.getUniqueInfo[SourcePNodeInfo] match {
        case Some(info) => Some(info.sourcePNode)
        case _ => None
      })
    while(failedPExp.isDefined && !failedPExp.get.isInstanceOf[PScope]){
      failedPExp = failedPExp.get.getParent
    }
    if (failedPExp.isDefined){
      obl.resolver.typechecker.curMember = failedPExp.get.asInstanceOf[PScope]
    } else {
      println("Could not determine the scope for typechecking.")
    }

    obl.resolver.typechecker.debugVariableTypes =
      obl.v.decider.debugVariableTypes map { case (str, pType) => (simplifyVariableName(str), pType) }
  }

  private def initVerifier(obl: ProofObligation, proverName: String, userArgsString: Option[String]): ProofObligation = {
    val v = new WorkerVerifier(this.mainVerifier, obl.v.uniqueId, NoopReporter, false)
    counter += 1
    v.start()
    v.decider.createProver(proverName, userArgsString)
    v.decider.prover.emit(obl.proverEmits)

    obl.preambleAssumptions foreach (a => v.decider.prover.assumeAxioms(a.terms, a.description))

    println("Initializing prover...")
    obl.assumptionsExp foreach (debugExp => v.decider.debuggerAssume(termsOf(debugExp), debugExp))
    obl.copy(v = v)
  }

  private def debugProofObligation(originalObl: ProofObligation): Unit = {
    var obl = originalObl

    while (true) {
      println(s"\nEnter 'q' to quit, 'z' to zoom in on (i.e., show all children of) an assumption, " +
        s"'r' to reset the proof obligation, 'ra' to remove assumptions, 'af' to add free assumptions, " +
        s"'ap' prove additional assumptions, 'p' to execute proof, 'c' to change print configuration, " +
        s"'s' to change the SMT solver, 't' to change the timeout")
      try {
        val userInput = readLine()
        userInput.toLowerCase match {
          case "q" | "quit" => return
          case "z" | "zoom" =>
            showAssumptions(obl)
          case "r" | "reset" =>
            lastSolverOptions = None
            obl = originalObl
            initVerifier(obl, obl.v.decider.prover.name, lastSolverOptions)
            println(s"Current obligation:\n$obl")
          case "ra" | "remove" | "remove assumption" =>
            obl = removeAssumptions(obl)
            println(s"Current obligation:\n$obl")
          case "af" | "assume" | "add free assumption" =>
            obl = addAssumptions(obl, free = true)
            println(s"Current obligation:\n$obl")
          case "ap" | "assert" | "add and prove assumption" =>
            obl = addAssumptions(obl, free = false)
            println(s"Current obligation:\n$obl")
          //case "ass" | "assertion" | "set assertion" =>
          //  obl = chooseAssertion(obl)
          //  println(s"Current obligation:\n$obl")
          //  assertProofObligation(obl)
          case "p" | "prove" =>
            assertProofObligation(obl)
          case "c" | "config" =>
            changePrintConfiguration(obl)
            println(s"Current obligation:\n$obl")
          case "s" | "solver" | "choose different SMT solver" =>
            obl = changeSolver(obl)
          case "t" | "timeout" =>
            obl = setTimeout(obl)
          //case "print" =>
          //  printSingleAssumption(obl)
          case _ => println("Invalid input!")
        }
      }catch {
        case e: Throwable => println(s"Unexpected error: ${e.getMessage}. \nTry again")
      }
    }
  }

  private def setTimeout(obl: ProofObligation): ProofObligation = {
    println(s"Enter new timeout in ms, 0 for no timeout:")
    val timeoutInput = readLine()
    try {
      val timeoutInt = Integer.parseUnsignedInt(timeoutInput)
      if (timeoutInt == 0) {
        obl.copy(timeout = None)
      } else {
        obl.copy(timeout = Some(timeoutInt))
      }
    } catch {
      case _: NumberFormatException =>
        println("Invalid timeout value.")
        obl
    }
  }

  private def changeSolver(obl: ProofObligation): ProofObligation = {
    println(s"Enter SMT solver to use. Options are ${Z3ProverStdIO.name}, ${Cvc5ProverStdIO.name}:")
    val solverNameInput = readLine()
    solverNameInput match {
      case Z3ProverStdIO.name | Cvc5ProverStdIO.name =>
        println("Enter any additional command line options for the prover, separated by spaces:")
        val solverArgsInput = readLine()
        val solverArgsString = if (solverArgsInput.isEmpty) None else Some(solverArgsInput)
        lastSolverOptions = solverArgsString
        initVerifier(obl, solverNameInput, solverArgsString)
      case _ =>
        println("Invalid prover name.")
        obl
    }
  }

  private def showAssumptions(obl: ProofObligation): Unit = {
    println(s"Enter the assumption you want to zoom in on:")
    val userInput = readLine()
    val indexOpt = userInput.trim.toIntOption
    indexOpt match {
      case Some(id) =>
        obl.findAssumption(id) match {
          case None => println("Assumption not found")
          case Some(_: DebugAssumptionNode[_]) => println("Assumption has no children")
          case Some(ass: DebugGroupNode[_]) =>
            val filteredChildren = if (obl.printConfig.isPrintInternalEnabled) ass.children else ass.children.filter(!_.isInternal)
            if (filteredChildren.nonEmpty) {
              println(filteredChildren.foldLeft[String]("")((s, de) => s + de.toString(obl.printConfig) + "\n"))
            }
        }
      case None =>
        println("Invalid input")
    }
  }

  private def removeAssumptions(obl: ProofObligation): ProofObligation = {
    println(s"Enter the assumptions you want to remove:")
    val userInput = readLine()
    val indices = userInput.split(",").map(s => s.trim.toIntOption).filter(o => o.isDefined).map(i => i.get).toSeq

    /* Groups record the terms that were actually assumed, so a node can only be removed if its terms were
     * assumed as they are, rather than as part of a larger term (e.g. under an implication or quantifier). */
    val termsBefore = DebugGroupNode.termsOf(obl.assumptionsExp)
    val removable = indices.flatMap(id => obl.findAssumption(id) match {
      case None =>
        println(s"No assumption with ID $id")
        None
      case Some(node) if !DebugGroupNode.termsOf(Seq(node)).subsetOf(termsBefore) =>
        println(s"Assumption $id was assumed as part of a larger assumption (e.g. under an implication or " +
          s"quantifier) and cannot be removed on its own; remove the enclosing assumption instead")
        None
      case Some(node) => Some(id -> node)
    })
    println(s"Removing assumptions with IDs ${removable.map(_._1).mkString(",")}")
    val oblTmp = obl.removeAssumptions(removable.map(_._1))

    val termsAfter = DebugGroupNode.termsOf(oblTmp.assumptionsExp)
    removable.foreach { case (id, node) =>
      if (DebugGroupNode.termsOf(Seq(node)).exists(termsAfter.contains))
        println(s"Assumption $id is also assumed by another assumption, which still assumes it")
    }
    initVerifier(oblTmp, obl.v.decider.prover.name, lastSolverOptions)
  }

  private def addAssumptions(obl: ProofObligation, free: Boolean): ProofObligation = {
    println(s"Enter the assumption you want to add or s(skip):")
    val userInput = readLine()
    if (userInput.isEmpty || userInput.equalsIgnoreCase("s") || userInput.equalsIgnoreCase("skip")) {
      obl
    } else {
      val assumptionE = translateStringToExp(userInput, obl)
      evalAssumption(assumptionE, obl, free, obl.v) match {
        case Some((resS, resT, resE, evalAssumptions)) =>
          val newDE = DebugExp(None, isInternal = false, resT, Some(assumptionE), Some(resE))
          val allAssumptions = obl.assumptionsExp ++ evalAssumptions + newDE
          obl.copy(s = resS, assumptionsExp = allAssumptions)
        case None =>
          obl
      }
    }
  }

  private def chooseAssertion(obl: ProofObligation): ProofObligation = {
    println(s"Enter the assertion or s(skip) to assert the previous assertion again:")
    val userInput = readLine()
    if (userInput.equalsIgnoreCase("s") || userInput.equalsIgnoreCase("skip")) {
      obl
    } else {
      val assertionE = translateStringToExp(userInput, obl)
      var resT: Term = null
      var resE: ast.Exp = null
      var resV: Verifier = null
      val pve: PartialVerificationError = PartialVerificationError(r => ContractNotWellformed(assertionE, r))
      val verificationResult = evaluator.eval3(obl.s, assertionE, pve, obl.v, NoopAnalysisInfos)((_, t, newE, newV) => {
        resT = t
        resE = newE.get
        resV = newV
        Success()
      })
      verificationResult match {
        case Success() =>
          val eAssertion = DebugExp(None, isInternal = false, resT, Some(resE), Some(resE))
          obl.copy(assumptionsExp = resV.decider.pcs.assumptionExps, assertion = resT, eAssertion = eAssertion, v = resV)
        case _ =>
          throw new UnknownError("Error while evaluating expression: " + verificationResult.toString)
      }
    }
  }

  private def translateStringToExp(str: String, obl: ProofObligation): ast.Exp ={
    def parseToPExp(): PExp = {
      try {
        val fp = new DebugParser()
        fp._line_offset = Seq(0, str.length + 1).toArray
        fp._file = Paths.get("userInput")
        val parsedExp = fastparse.parse(str, fp.exp(_))
        parsedExp.get.value
      } catch {
        case e: Throwable => println(s"Error while parsing $str: ${e.getMessage}")
          throw e
      }
    }

    def typecheckPExp(pexp: PExp): Unit = {
      try {
        obl.resolver.typechecker.names.check(pexp, None, obl.resolver.typechecker.curMember)
        obl.resolver.typechecker.check(pexp, PPrimitiv(PReserved(PKw.Bool)((NoPosition, NoPosition)))())
      } catch {
        case e: Throwable => println(s"Error while typechecking $str: ${e.getMessage}")
          throw e
      }
      if (obl.resolver.messages.nonEmpty) {
        val msg = obl.resolver.messages.mkString("\n\t")
        obl.resolver.names.messages = Seq()
        obl.resolver.typechecker.messages = Seq()
        throw new UnknownError(s"Error while typechecking:\n\t $msg")
      }
    }

    def translatePExp(pexp: PExp): ast.Exp = {
      try {
        obl.translator.exp(pexp)
      } catch {
        case e: Throwable => println(s"Error while translating $str: ${e.getMessage}")
          throw e
      }
    }

    val pexp = parseToPExp()
    typecheckPExp(pexp)
    translatePExp(pexp)
  }

  private def evalAssumption(e: ast.Exp, obl: ProofObligation, isFree: Boolean, v: Verifier): Option[(State, Term, ast.Exp, InsertionOrderedSet[AnyDebugNode])] = {
    var resT: Term = null
    var resS: State = null
    var resE: ast.Exp = null
    var resV: Verifier = null
    var evalPcs: RecordedPathConditions = null
    val pve: PartialVerificationError = PartialVerificationError(r => ContractNotWellformed(e, r))
    val beforeEval = v.decider.setPathConditionMark()
    val verificationResult = evaluator.eval3(obl.s, e, pve, v, v.decider.defaultAnalysisInfos)((newS, t, newE, newV) => {
      resS = newS
      resT = t
      resE = newE.get
      resV = newV
      evalPcs = newV.decider.pcs.after(beforeEval)
      Success()
    })

    verificationResult match {
      case Success() =>
        val proved = isFree || resV.decider.prover.assert(resT, None)
        if (proved) {
          println("Assumption was added successfully!")
          resV.asInstanceOf[WorkerVerifier].decider.debuggerAssume(Seq(resT), null)
          Some((resS, resT, resE, evalPcs.assumptionExps))
        } else {
          println("Fail! Could not prove assumption. Skipping")
          None
        }
      case _ =>
        println("Error while evaluating expression: " + verificationResult.toString)
        None
    }
  }

  private def assertProofObligation(obl: ProofObligation): Unit = {
    val verificationResult = obl.v.decider.prover.assert(obl.assertion, obl.timeout)
    if (verificationResult) {
      println("PASS: Proving obligation was successful.\n")
    } else {
      println("FAIL: Proving obligation failed.\n")
    }
  }

  private def changePrintConfiguration(obl: ProofObligation): Unit = {
    println(s"Current configuration:\n${obl.printConfig}")
    println(s"Enter the new value for isPrintInternalEnabled:")
    readLine().toLowerCase match {
      case "true" | "1" | "t" => obl.printConfig.isPrintInternalEnabled = true
      case "false" | "0" | "f" => obl.printConfig.isPrintInternalEnabled = false
      case _ =>
    }

    println(s"Enter the new value for printInternalTermRepresentation:")
    readLine().toLowerCase match {
      case "true" | "1" | "t" => obl.printConfig.printInternalTermRepresentation = true
      case "false" | "0" | "f" => obl.printConfig.printInternalTermRepresentation = false
      case _ =>
    }

    println(s"Enter the new value for nChildrenToShow:")
    readLine().toIntOption match {
      case Some(value) => obl.printConfig.nChildrenToShow = value
      case None =>
    }

    println(s"Enter the new value for printHierarchyLevel:")
    obl.printConfig.setPrintHierarchyLevel(readLine())

    println(s"Enter the new value for printOldHeaps:")
    readLine().toLowerCase match {
      case "true" | "1" | "t" => obl.printConfig.printOldHeaps = true
      case "false" | "0" | "f" => obl.printConfig.printOldHeaps = false
      case _ =>
    }

    println(s"Enter the new value for isPrintAxiomsEnabled:")
    readLine().toLowerCase match {
      case "true" | "1" | "t" => obl.printConfig.isPrintAxiomsEnabled = true
      case "false" | "0" | "f" => obl.printConfig.isPrintAxiomsEnabled = false
      case _ =>
    }
  }

  private def printSingleAssumption(obl: ProofObligation): Unit = {
    println(s"Enter the id of the assumption that should be printed:")
    val userInput = readLine()
    userInput.toIntOption match {
      case Some(value) => obl.assumptionsExp.filter(d => d.id == value).foreach(d => println(d.toString(obl.printConfig)))
      case None =>
    }
  }
}