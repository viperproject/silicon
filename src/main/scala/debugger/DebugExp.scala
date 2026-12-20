// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.silicon.debugger

import java.util.concurrent.atomic.AtomicInteger
import scala.collection.mutable
import viper.silver.ast
import viper.silver.ast.utility.Simplifier
import viper.silver.ast.{Exp, Position}

import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.decider.PathConditions
import viper.silicon.state.HeapLabel
import viper.silicon.state.terms.{Quantifier, Term, Trigger, Var}

object DebugCounter {
  private val idCounter: AtomicInteger = new AtomicInteger(0)

  def next(): Int = idCounter.getAndIncrement()

  private val unsatCoreLabelPrefix = "debugAssumption_"

  /** The prover label for the `index`-th term of the top-level assumption with the given id (an assumption's
    * `getAllTerms` can produce more than one term); see `Decider.debuggerAssume` and `Prover#assume(Term,
    * Option[String])`. Labels must be unique per prover, hence the index. */
  def unsatCoreLabel(id: Int, index: Int): String = s"$unsatCoreLabelPrefix${id}_$index"

  /** The id encoded in a label `unsatCoreLabel` produced, if it is one; see `SiliconDebugSession.prove`. */
  def idFromUnsatCoreLabel(label: String): Option[Int] =
    if (label.startsWith(unsatCoreLabelPrefix)) label.stripPrefix(unsatCoreLabelPrefix).split("_").headOption.flatMap(_.toIntOption)
    else None
}


/* -------------------------------------------------------------------------------------------- *
 * Traits                                                                                       *
 * -------------------------------------------------------------------------------------------- */

/** A node is either a single assumption of a particular type, or a DebugGroupNode with children.
  * Group nodes should not have terms or expressions themselves, but only with respect to their children.
  */
sealed trait DebugNode[Self <: DebugNode[Self]] {
  val id: Int
  def description: Option[String]
  def isInternal: Boolean
  def isGlobal: Boolean

  /** Where the dependency analysis says this node came from, e.g. the loop invariant or the precondition of a
    * call, rendered as text (see `DependencyAnalysisSourceInfo`); `None` unless the dependency analysis was
    * enabled for the member this came from; see `Decider.addDebugNode`. Mutable rather than threaded through
    * each subclass's constructor, since every node type would otherwise need a copy-with-source method. */
  var dependencySource: Option[String] = None

  /** This node, with its dependency analysis origin set; see `dependencySource`. */
  def withDependencySource(source: String): Self = {
    dependencySource = Some(source)
    this.asInstanceOf[Self]
  }

  def getNodeWithId(soughtId: Int, visited: mutable.HashSet[AnyDebugNode]): Option[AnyDebugNode]

  /** Whether this node would show nothing meaningful to the user, e.g. a generic assumption with no description
    * whose expression is just `true` (which arises when `Simplifier.simplify` reduces an instantiated property
    * such as `none <= (x == x ? p : none)`), or a group all of whose children are. Such nodes are not displayed,
    * see `visibleChildren`, `toString` and `toNode`. */
  def isTrivial(includeInternal: Boolean, useTermRepresentation: Boolean): Boolean

  // toString is used by the debugger, includes indents, newlines and ids
  def toString(currDepth: Int, maxDepth: Int, config: DebugPrintConfiguration): String
  def toString(config: DebugPrintConfiguration): String =
    toString(0, config.printHierarchyLevel, config)
  override def toString: String = {
    toString(0, 6, new DebugPrintConfiguration)
  }

  /** The structured counterpart of `toString(currDepth, maxDepth, config)`. */
  def toNode(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): Option[ExportNode]
  def toNode(filter: ExportNodeFilter): Option[ExportNode] = toNode(0, filter.maxDepth, filter)
}

/** A leaf node holding a single assumption. DebugAssumptions need to be passed into 'Decider.assume'
  * before the final term is known, so all extensions should implement 'awaitTerm' to delay construction.
  */
sealed trait DebugAssumptionNode[Self <: DebugAssumptionNode[Self]] extends DebugNode[Self] {
  def term: Term
  def finalExp: Option[Exp] = None
  def originalExp: Option[Exp] = None

  lazy val isGlobal: Boolean = PathConditions.isGlobal(term)

  override def getNodeWithId(soughtId: Int, visited: mutable.HashSet[AnyDebugNode]): Option[DebugAssumptionNode[Self]] =
    Option.when(this.id == soughtId)(this)

  /** Trivial iff it has no description and displays as just `true`, see `DebugNode.isTrivial`. */
  override def isTrivial(includeInternal: Boolean, useTermRepresentation: Boolean): Boolean = {
    val displaysTrue =
      if (useTermRepresentation) term == viper.silicon.state.terms.True
      else finalExp.exists(_.isInstanceOf[ast.TrueLit])
    description.isEmpty && displaysTrue
  }

  def toString(currDepth: Int, maxDepth: Int, config: DebugPrintConfiguration): String =
    ("\t" * currDepth) + s"\t[$id] ${display(config)}"

  override def toString(config: DebugPrintConfiguration): String =
    s"\t[$id] ${display(config)}"

  // display is only the content of the node
  def display(config: DebugPrintConfiguration): String

  /** The label of this node, i.e. `display` without indentation, internal markers and the `[id]` prefix. */
  protected def topLevelLabel(filter: ExportNodeFilter): String = {
    val toDisplay = if (filter.useTermRepresentation) Some(term.toString) else finalExp.map(_.toString)
    val delimiter = if (toDisplay.isDefined && description.isDefined) ": " else ""
    description.getOrElse("") + delimiter + toDisplay.getOrElse("")
  }

  protected def sourcePos: Option[DebugSourcePos] =
    finalExp.orElse(originalExp).flatMap(DebugSourcePos.from)

  override def toNode(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): Option[ExportNode] = {
    if (isInternal && !filter.includeInternal) None
    else Some(ExportNode(id, ExportNodeKind.Assumption, topLevelLabel(filter), description,
      finalExp.map(_.toString), Some(term.toString), isInternal, 0, childrenElided = false, "", sourcePos,
      Seq.empty, quantifier = QuantifiedAssumption.quantifierOf(this).map(ExportNodeKind.quantifierName),
      dependencySource = dependencySource))
  }
}

/** A group of assumptions categorised together. */
sealed trait DebugGroupNode[Self <: DebugGroupNode[Self]] extends DebugNode[Self] {
  def children: InsertionOrderedSet[AnyDebugNode]

  /** The terms that were actually assumed for this group, which might not directly match children because
    * 'Decider.assume' filters known terms. Use actualTerms for verification, but children for display.
    */
  def actualTerms: InsertionOrderedSet[Term]

  // Based on the terms actually assumed (which the debugger replays), not on the children
  lazy val isGlobal: Boolean = actualTerms.forall(PathConditions.isGlobal)

  /** Trivial iff it has no children left to show, see `DebugNode.isTrivial` and `visibleChildren`. Only
    * `DebugImplication` overrides this: an implication with nothing to show in its conclusion is displayed as
    * just `true` regardless of its condition, but a `DebugGroup`/`DebugQuantifier`/`DebugInvariant` keeps its
    * own header even with no children left, since (unlike an implication's) that header is not conditional. */
  override def isTrivial(includeInternal: Boolean, useTermRepresentation: Boolean): Boolean = false

  /** The children that are displayed: neither internal (unless `includeInternal`) nor trivial (see `isTrivial`). */
  def visibleChildren(includeInternal: Boolean, useTermRepresentation: Boolean): InsertionOrderedSet[AnyDebugNode] =
    children.filter(de => (includeInternal || !de.isInternal) && !de.isTrivial(includeInternal, useTermRepresentation))

  // Return a copy of the group with any children matching 'ids' removed.
  // The terms of removed children are removed from this group's terms. A removed child whose terms
  // only occur as part of a larger term of this group (e.g. inside an implication) cannot be removed
  // from that term; see ProofObligation.removeAssumptions, which reports such children.
  def removeChildrenById(ids: Seq[Int]): DebugGroupNode[Self] = {
    val newChildren = children.flatMap[AnyDebugNode] {
      case ass: DebugAssumptionNode[_] => if (ids.contains(ass.id)) None else Some(ass)
      case group: DebugGroupNode[_] => if (ids.contains(group.id)) None else Some(group.removeChildrenById(ids))
    }
    withRemainingChildren(newChildren)
  }

  // A copy with the given children, which replace the current ones, and without the terms that
  // only the replaced children contributed.
  protected def withRemainingChildren(newChildren: InsertionOrderedSet[AnyDebugNode]): DebugGroupNode[Self] = {
    val removedTerms = DebugGroupNode.termsOf(children) -- DebugGroupNode.termsOf(newChildren)
    this.withChildren(newChildren).withTerms(actualTerms -- removedTerms)
  }

  def withChildren(newChildren: InsertionOrderedSet[AnyDebugNode]): Self
  def withTerms(newTerms: InsertionOrderedSet[Term]): DebugGroupNode[Self]

  def getNodeWithId(soughtId: Int, visited: mutable.HashSet[AnyDebugNode] = mutable.HashSet.empty): Option[AnyDebugNode] = {
    if (visited.contains(this))
      return None

    visited.add(this)
    if (id == soughtId)
      return Some(this)

    val toSearch = children.toSeq
    var found: Option[AnyDebugNode] = None
    var i = 0
    while (found.isEmpty && i < toSearch.size) {
      found = toSearch(i).getNodeWithId(soughtId, visited)
      i += 1
    }
    found
  }

  private def childrenToString(currDepth: Int, maxDepth: Int, config: DebugPrintConfiguration): String = {
    val printableChildren = visibleChildren(config.isPrintInternalEnabled, config.printInternalTermRepresentation)
    if (printableChildren.isEmpty) ""
    else if (maxDepth <= currDepth) "\n" + ("\t" * (currDepth + 2)) + "[...]"
    else {
      val resBuilder = new mutable.StringBuilder()
      val childrenToPrint = if (config.nChildrenToShow > 0) printableChildren.take(config.nChildrenToShow) else printableChildren
      childrenToPrint.foreach(de => resBuilder.addAll("\n" + de.toString(currDepth + 1, maxDepth, config)))
      if (childrenToPrint.size < printableChildren.size) resBuilder.addAll("\n\t" + ("\t" * (currDepth + 1)) + "[...]")
      resBuilder.toString()
    }
  }

  // Description or implication, etc
  def headerString(config: DebugPrintConfiguration): String

  def toString(currDepth: Int, maxDepth: Int, config: DebugPrintConfiguration): String = {
    if (isInternal && !config.isPrintInternalEnabled) ""
    else "\t" + ("\t" * currDepth) + s"[$id] ${headerString(config)}" +
      childrenToString(currDepth, math.max(maxDepth, config.nodeToHierarchyLevelMap.getOrElse(id, 0)), config)
  }

  /** The counterpart of `childrenToString`: returns the child nodes, the total number of (non-internal, non-
    * trivial) children, and whether the children were dropped because the maximal depth was reached. */
  protected def childNodes(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): (Seq[ExportNode], Int, Boolean) = {
    val visible = visibleChildren(filter.includeInternal, filter.useTermRepresentation)
    if (visible.isEmpty) (Seq.empty, 0, false)
    else if (maxDepth <= currDepth) (Seq.empty, visible.size, true)
    else {
      val childrenToShow = if (filter.maxChildren > 0) visible.take(filter.maxChildren) else visible
      (childrenToShow.toSeq.flatMap(_.toNode(currDepth + 1, maxDepth, filter)), visible.size, false)
    }
  }

  /** The label of this node, without indentation and without the `[id]` prefix. */
  protected def topLevelLabel(config: DebugPrintConfiguration): String = headerString(config)

  override def toNode(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): Option[ExportNode] = {
    if (isInternal && !filter.includeInternal) None
    else {
      val (cs, count, elided) = childNodes(currDepth, filter.depthFor(id), filter)
      Some(ExportNode(id, ExportNodeKind.Implication, headerString(new DebugPrintConfiguration), description,
        None, None, isInternal, count, elided, "", None, cs, dependencySource = dependencySource))
    }
  }
}

object DebugGroupNode {
  // The terms recorded by the given nodes (for groups, their recorded terms, not those of their children).
  def termsOf(nodes: Iterable[AnyDebugNode]): InsertionOrderedSet[Term] =
    InsertionOrderedSet(nodes.flatMap {
      case group: DebugGroupNode[_] => group.actualTerms
      case assum: DebugAssumptionNode[_] => Iterable(assum.term)
    })

  def termsOf(node: AnyDebugNode): InsertionOrderedSet[Term] =
    termsOf(Iterable(node))
}


/* -------------------------------------------------------------------------------------------- *
 * Assumptions                                                                                  *
 * -------------------------------------------------------------------------------------------- */

// Generic assumption type
class DebugExp(val id: Int,
               val description: Option[String],
               override val isInternal: Boolean,
               val term: Term,
               override val originalExp: Option[Exp],
               override val finalExp: Option[Exp]) extends DebugAssumptionNode[DebugExp] {

  override def display(config: DebugPrintConfiguration): String = {
    (description, config.printInternalTermRepresentation, finalExp) match {
      case (Some(d), true,  _      ) => s"$d: $term"
      case (Some(d), false, Some(e)) => s"$d: $e"
      case (Some(d), false, None   ) => if (isInternal) s"$d (internal)" else d
      case (None,    true , _      ) => term.toString
      case (None,    false, Some(e)) => e.toString
      case (None,    false, None   ) => if (isInternal) "Internal assumption" else "Assumption (no expression)"
    }
  }
}

object DebugExp {
  def apply(description: Option[String],
            isInternal: Boolean,
            term: Term,
            originalExp: Option[Exp],
            finalExp: Option[Exp])
            : DebugExp = {
    val originalExpSimplified = originalExp.map(Simplifier.simplify(_, assumeWelldefinedness = true))
    val finalExpSimplified = finalExp.map(Simplifier.simplify(_, assumeWelldefinedness = true))
    new DebugExp(DebugCounter.next(), description, isInternal, term, originalExpSimplified, finalExpSimplified)
  }

  def apply(term: Term, originalExp: Option[Exp], finalExp: Option[Exp], isInternal: Boolean): DebugExp =
    DebugExp(None, isInternal, term, originalExp, finalExp)

  def awaitTerm(description: String, isInternal: Boolean): Term => DebugExp =
    term => DebugExp(Some(description), isInternal, term, None, None)

  def awaitTerm(originalExp: Exp, finalExp: Exp): Term => DebugExp =
    term => DebugExp(None, isInternal = false, term, Some(originalExp), Some(finalExp))

  def awaitTerm(originalExp: Option[Exp], finalExp: Option[Exp]): Term => DebugExp =
    term => DebugExp(None, isInternal = false, term, originalExp, finalExp)

  def awaitTerm(description: String, originalExp: ast.Exp, finalExp: ast.Exp, isInternal: Boolean): Term => DebugExp =
    term => DebugExp(Some(description), isInternal, term, Some(originalExp), Some(finalExp))
}

class DebugPrecondition(val id: Int,
                        val term: Term,
                        val funExp: ast.FuncApp,
                        val finalArgs: Option[Seq[Exp]],
                        val heapLabel: HeapLabel) extends DebugAssumptionNode[DebugPrecondition] {

  override def description: Option[String] = Some(s"Precondition of ${funExp.funcname}(${funExp.args.mkString(", ")}) holds")

  override def isInternal: Boolean = true

  override def originalExp: Option[Exp] = Some(funExp)

  override def display(config: DebugPrintConfiguration): String = {
    if (config.printInternalTermRepresentation) s"${description.get}: ${term.toString}"
    else description.get
  }
}

object DebugPrecondition {
  def apply(term: Term, funExp: ast.FuncApp, finalArgs: Option[Seq[Exp]], heapLabel: HeapLabel): DebugPrecondition =
    new DebugPrecondition(DebugCounter.next(), term, funExp, finalArgs, heapLabel)

  def awaitTerm(fun: ast.FuncApp, finalArgs: Option[Seq[Exp]], heapLabel: HeapLabel): Term => DebugPrecondition =
    term => DebugPrecondition(term, fun, finalArgs, heapLabel)
}

class FreshVarDefinition(val id: Int,
                         val term: Term,
                         val targetName: String, // The name of the assigned local variable or field.
                         val targetType: ast.Type, // The type of the assigned local variable or field.
                         val freshVarTerm: Var, // The fresh variable, as a term.
                         val freshVar: ast.LocalVarWithVersion,
                         val rhs: Exp,
                         val rhsNew: Exp,
                         /** True for a fresh variable introduced only because the dependency analysis needs every
                           * field value named, even one that is already a literal or local variable (ssaifyRhs's
                           * fast path would otherwise skip it); such an assumption carries no information beyond
                           * what the rhs already shows, so it is hidden unless internal assumptions are shown. */
                         isOnlyForDependencyAnalysis: Boolean = false) extends DebugAssumptionNode[FreshVarDefinition] {

  override def description: Option[String] = Some(s"Definition of fresh var")

  override def isInternal: Boolean = isOnlyForDependencyAnalysis

  override def originalExp: Option[Exp] =
    Some(ast.EqCmp(ast.LocalVar(targetName, targetType)(), rhs)(rhs.pos, rhs.info, rhs.errT))

  override def finalExp: Option[Exp] = Some(ast.EqCmp(freshVar, rhsNew)())

  override def display(config: DebugPrintConfiguration): String = {
    if (config.printInternalTermRepresentation) s"${description.get}: ${term.toString}"
    else s"${description.get}: $freshVar == $rhsNew"
  }
}

object FreshVarDefinition {
  def apply(term: Term, targetName: String, targetType: ast.Type,
            freshVarTerm: Var, freshVar: ast.LocalVarWithVersion, rhs: Exp, rhsNew: Exp,
            isOnlyForDependencyAnalysis: Boolean = false): FreshVarDefinition = {
    val rhsSimplified = Simplifier.simplify(rhs, assumeWelldefinedness = true)
    val rhsNewSimplified = Simplifier.simplify(rhsNew, assumeWelldefinedness = true)
    new FreshVarDefinition(DebugCounter.next(), term, targetName, targetType, freshVarTerm, freshVar, rhsSimplified,
      rhsNewSimplified, isOnlyForDependencyAnalysis)
  }

  def awaitTerm(targetName: String, targetType: ast.Type,
                freshVarTerm: Var, freshVar: ast.LocalVarWithVersion, rhs: Exp, rhsNew: Exp,
                isOnlyForDependencyAnalysis: Boolean = false): Term => FreshVarDefinition =
    term => FreshVarDefinition(term, targetName, targetType, freshVarTerm, freshVar, rhs, rhsNew, isOnlyForDependencyAnalysis)
}

/**
  * An instance of the quantified assumption with id `sourceId`, which the user added: of a forall (see
  * [[SiliconDebugSession.instantiate]]) or the witness of an exists (see [[SiliconDebugSession.obtainWitness]]). It
  * only holds because the quantifier does, so it is removed with it.
  */
class InstantiationDebugExp(val id: Int,
                            val sourceId: Int,
                            val description: Option[String],
                            override val finalExp: Option[Exp],
                            override val term: Term) extends DebugAssumptionNode[InstantiationDebugExp] {

  override def isInternal: Boolean = false

  override def originalExp: Option[Exp] = finalExp

  override def display(config: DebugPrintConfiguration): String = {
    if (config.printInternalTermRepresentation) s"${description.get}: ${term.toString}"
    else description.get
  }
}

object InstantiationDebugExp {
  def apply(sourceId: Int, description: String, finalExp: Option[ast.Exp], term: Term): InstantiationDebugExp =
    new InstantiationDebugExp(DebugCounter.next(), sourceId, Some(description),
      finalExp.map(Simplifier.simplify(_, assumeWelldefinedness = true)), term)
}


/* -------------------------------------------------------------------------------------------- *
 * Groups                                                                                       *
 * -------------------------------------------------------------------------------------------- */

// Generic group of assumptions
class DebugGroup(val id: Int,
                 val groupDescription: String,
                 val children: InsertionOrderedSet[AnyDebugNode],
                 val actualTerms: InsertionOrderedSet[Term]) extends DebugGroupNode[DebugGroup] {

  override def description: Option[String] = Some(groupDescription)

  override val isInternal: Boolean = children.forall(_.isInternal)

  override def withChildren(newChildren: InsertionOrderedSet[AnyDebugNode]): DebugGroup =
    new DebugGroup(id, groupDescription, newChildren, actualTerms)

  override def withTerms(newTerms: InsertionOrderedSet[Term]): DebugGroup =
    new DebugGroup(id, groupDescription, children, newTerms)

  override def headerString(config: DebugPrintConfiguration): String = description.getOrElse("Group") + ":"

  override def toNode(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): Option[ExportNode] = {
    if (isInternal && !filter.includeInternal) None
    else {
      val (cs, count, elided) = childNodes(currDepth, filter.depthFor(id), filter)
      Some(ExportNode(id, ExportNodeKind.Assumption, topLevelLabel(new DebugPrintConfiguration), description,
        None, None, isInternal, count, elided, "", None, cs, dependencySource = dependencySource))
    }
  }
}

object DebugGroup {
  /* The group's terms default to the terms recorded by its children, which is correct for a group that
   * only collects separately assumed nodes. A group passed to Decider.assume is given the assumed terms. */
  def apply(description: String, children: InsertionOrderedSet[AnyDebugNode]): DebugGroup =
    new DebugGroup(DebugCounter.next(), description, children, DebugGroupNode.termsOf(children))

  def apply(description: String, children: Iterable[AnyDebugNode]): DebugGroup =
    DebugGroup(description, InsertionOrderedSet(children))

  def awaitChildren(description: String): InsertionOrderedSet[AnyDebugNode] => DebugGroup =
    children => DebugGroup(description, children)
}

class DebugImplication(val id: Int,
                       val description: Option[String],
                       val isInternal: Boolean,
                       val condTerm : Term, // Antecedent of the implication
                       val originalExp: Option[Exp],
                       val finalExp: Option[Exp],
                       val children: InsertionOrderedSet[AnyDebugNode],
                       val actualTerms: InsertionOrderedSet[Term]) // The assumed implication(s)
                       extends DebugGroupNode[DebugImplication] {

  override def withChildren(newChildren: InsertionOrderedSet[AnyDebugNode]): DebugImplication =
    new DebugImplication(id, description, isInternal, condTerm, originalExp, finalExp, newChildren, actualTerms)

  override def withTerms(newTerms: InsertionOrderedSet[Term]): DebugImplication =
    new DebugImplication(id, description, isInternal, condTerm, originalExp, finalExp, children, newTerms)

  override def headerString(config: DebugPrintConfiguration): String = {
    if (config.printInternalTermRepresentation) s"$condTerm ==>"
    else (finalExp, originalExp) match {
      case (Some(exp), _) => exp.toString + " ==>"
      case (None, Some(exp)) => exp.toString + " ==>"
      case _ => "No antecedent exp"
    }
  }

  /** An implication whose conclusion displays nothing (no children, or only internal or trivial ones) is
    * displayed as just `true` and thus trivial, whatever its condition. */
  override def isTrivial(includeInternal: Boolean, useTermRepresentation: Boolean): Boolean =
    visibleChildren(includeInternal, useTermRepresentation).isEmpty

  override def toNode(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): Option[ExportNode] = {
    if (isInternal && !filter.includeInternal) None
    else if (visibleChildren(filter.includeInternal, filter.useTermRepresentation).isEmpty) {
      Some(ExportNode(id, ExportNodeKind.Literal, "true", isInternal = isInternal))
    } else {
      val (cs, count, elided) = childNodes(currDepth, filter.depthFor(id), filter)
      val toDisplay = if (filter.useTermRepresentation) Some(condTerm.toString) else finalExp.orElse(originalExp).map(_.toString)
      val delimiter = if (toDisplay.isDefined && description.isDefined) ": " else ""
      val label = description.getOrElse("") + delimiter + toDisplay.getOrElse("")
      Some(ExportNode(id, ExportNodeKind.Implication, label, description,
        finalExp.orElse(originalExp).map(_.toString), Some(condTerm.toString), isInternal, count, elided, " ==> ",
        finalExp.orElse(originalExp).flatMap(DebugSourcePos.from), cs, dependencySource = dependencySource))
    }
  }
}

object DebugImplication {
  def apply(description: Option[String], isInternal: Boolean, condTerm: Term,
            originalExp: Option[Exp], finalExp: Option[Exp],
            children: InsertionOrderedSet[AnyDebugNode],
            assumptionTerms: InsertionOrderedSet[Term]
           ): DebugImplication = {
    val originalExpSimp = originalExp.map(Simplifier.simplify(_, assumeWelldefinedness = true))
    val finalExpSimp = finalExp.map(Simplifier.simplify(_, assumeWelldefinedness = true))
    new DebugImplication(DebugCounter.next(), description, isInternal, condTerm, originalExpSimp, finalExpSimp, children, assumptionTerms)
  }
}

class DebugQuantifier(val id: Int,
                      val description: Option[String],
                      val isInternal: Boolean,
                      val quantifier: Quantifier,
                      val qvars : Seq[Exp],
                      val tQvars: Seq[Var],
                      val triggers: Seq[ast.Trigger],
                      val tTriggers: Seq[Trigger],
                      val children : InsertionOrderedSet[AnyDebugNode],
                      val actualTerms: InsertionOrderedSet[Term]) // The assumed quantification(s)
                      extends DebugGroupNode[DebugQuantifier] {

  override def withChildren(newChildren: InsertionOrderedSet[AnyDebugNode]): DebugQuantifier =
    new DebugQuantifier(id, description, isInternal, quantifier, qvars, tQvars, triggers, tTriggers, newChildren, actualTerms)

  override def withTerms(newTerms: InsertionOrderedSet[Term]): DebugQuantifier =
    new DebugQuantifier(id, description, isInternal, quantifier, qvars, tQvars, triggers, tTriggers, children, newTerms)

  override def headerString(config: DebugPrintConfiguration): String =
    if (config.printInternalTermRepresentation) s"$quantifier ${tQvars.mkString(", ")} ::"
    else s"${quantifier.fullName} ${qvars.mkString(", ")} ::"

  override def toNode(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): Option[ExportNode] = {
    if (isInternal && !filter.includeInternal) None
    else if (qvars.nonEmpty) {
      val (cs, count, elided) = childNodes(currDepth, filter.depthFor(id), filter)
      val label = quantifier.fullName + " " + qvars.mkString(", ")
      Some(ExportNode(id, ExportNodeKind.Quantified, label, description, None, None, isInternal,
        count, elided, " :: ", qvars.headOption.flatMap(DebugSourcePos.from), cs,
        Some(ExportNodeKind.quantifierName(quantifier)), dependencySource = dependencySource))
    } else {
      // No bound variables to display; matches `toString`, which does not print the children in this case.
      Some(ExportNode(id, ExportNodeKind.Quantified, topLevelLabel(new DebugPrintConfiguration), description,
        None, None, isInternal, 0, childrenElided = false, "", None, Seq.empty, dependencySource = dependencySource))
    }
  }
}

object DebugQuantifier {
  def apply(description: Option[String],
            isInternal: Boolean,
            quantifier: Quantifier,
            qvars : Seq[Exp],
            tQvars: Seq[Var],
            triggers: Seq[ast.Trigger],
            tTriggers: Seq[Trigger],
            children : InsertionOrderedSet[AnyDebugNode],
            terms: InsertionOrderedSet[Term]): DebugQuantifier =
    new DebugQuantifier(DebugCounter.next(), description, isInternal, quantifier, qvars, tQvars, triggers, tTriggers, children, terms)
}

class DebugInvariant(val id: Int,
                     val loopPos: Position,
                     val children: InsertionOrderedSet[AnyDebugNode],
                     val actualTerms: InsertionOrderedSet[Term])
                     extends DebugGroupNode[DebugInvariant] {

  override def description: Option[String] = Some("Loop invariants")

  override def isInternal: Boolean = false

  override def withChildren(newChildren: InsertionOrderedSet[AnyDebugNode]): DebugInvariant =
    new DebugInvariant(id, loopPos, newChildren, actualTerms)

  override def withTerms(newTerms: InsertionOrderedSet[Term]): DebugInvariant =
    new DebugInvariant(id, loopPos, children, newTerms)

  override def headerString(config: DebugPrintConfiguration): String = s"Loop invariants (at $loopPos):"

  override def toNode(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): Option[ExportNode] = {
    if (isInternal && !filter.includeInternal) None
    else {
      val (cs, count, elided) = childNodes(currDepth, filter.depthFor(id), filter)
      Some(ExportNode(id, ExportNodeKind.Assumption, topLevelLabel(new DebugPrintConfiguration), description,
        None, None, isInternal, count, elided, "", DebugSourcePos.from(loopPos), cs, dependencySource = dependencySource))
    }
  }
}

object DebugInvariant {
  // As for DebugGroup, the terms default to those of the children until the invariant group is assumed.
  def apply(loopPos: Position, children: InsertionOrderedSet[AnyDebugNode]): DebugInvariant =
    new DebugInvariant(DebugCounter.next(), loopPos, children, DebugGroupNode.termsOf(children))
}


/* -------------------------------------------------------------------------------------------- *
 * Configuration                                                                                *
 * -------------------------------------------------------------------------------------------- */

class DebugPrintConfiguration {
  var isPrintInternalEnabled: Boolean = false
  var nChildrenToShow: Int = 5
  var printHierarchyLevel: Int = 2
  var nodeToHierarchyLevelMap: Map[Int, Int] = Map.empty
  var isPrintAxiomsEnabled: Boolean = false
  var printInternalTermRepresentation: Boolean = false
  var printOldHeaps: Boolean = false
  var filterIdentifier: Option[String] = None

  def setPrintHierarchyLevel(level: String): Unit ={
    printHierarchyLevel = level match {
      case "full" => 100
      case "top" => 0
      case _ => level.toIntOption match {
        case Some(v) => v
        case None    => printHierarchyLevel
      }
    }
  }

  def toModel: PrintConfigModel =
    PrintConfigModel(isPrintInternalEnabled, nChildrenToShow, printHierarchyLevel, isPrintAxiomsEnabled,
      printInternalTermRepresentation, printOldHeaps, filterIdentifier.orNull)

  def applyModel(m: PrintConfigModel): Unit = {
    isPrintInternalEnabled = m.printInternal
    nChildrenToShow = m.nChildrenToShow
    printHierarchyLevel = m.hierarchyLevel
    isPrintAxiomsEnabled = m.printAxioms
    printInternalTermRepresentation = m.printInternalTermRepresentation
    printOldHeaps = m.printOldHeaps
    filterIdentifier = Option(m.filterIdentifier).filter(_.nonEmpty)
  }

  def addHierarchyLevelForId(str: String): Unit ={
    val strSplit = str.split("->")
    if (strSplit.size < 2){
      println("invalid input")
      return
    }
    val level = strSplit(1).trim.toIntOption
    if (level.isEmpty){
      println("invalid input")
      return
    }
    strSplit(0).split(",").foreach(s_id => s_id.trim.toIntOption match {
      case Some(value) => nodeToHierarchyLevelMap += value -> level.get
      case None =>
    })
  }

  override def toString: String = {
    s"  isPrintInternalEnabled = $isPrintInternalEnabled\n" +
      s"  printInternalTermReps  = $printInternalTermRepresentation\n" +
      s"  nChildrenToShow        = $nChildrenToShow\n" +
      s"  printHierarchyLevel    = $printHierarchyLevel\n" +
      s"  hierarchy per id       = $nodeToHierarchyLevelMap\n" +
      s"  printOldHeaps          = $printOldHeaps\n" +
      s"  isPrintAxiomsEnabled   = $isPrintAxiomsEnabled\n"
  }
}

class DebugAxiom(val description: String, val terms: InsertionOrderedSet[Term]){
  override def toString: String = {
    s"$description:\n\t\t${terms.mkString("\n\t\t")}\n"
  }
}
