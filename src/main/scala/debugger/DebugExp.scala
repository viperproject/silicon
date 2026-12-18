// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

package viper.silicon.debugger

import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.decider.PathConditions
import viper.silicon.state.terms.{And, Exists, Forall, Implies, Quantification, Term, Trigger, True, Var}
import viper.silver.ast
import viper.silver.ast.utility.Simplifier

import java.util.concurrent.atomic.AtomicInteger
import scala.collection.mutable

object DebugExp {
  private val idCounter: AtomicInteger = new AtomicInteger(0)

  private val unsatCoreLabelPrefix = "debugAssumption_"

  /** The prover label for the `index`-th term of the top-level assumption with the given id (an assumption's
    * `getAllTerms` can produce more than one term); see `Decider.debuggerAssume` and `Prover#assume(Term,
    * Option[String])`. Labels must be unique per prover, hence the index. */
  def unsatCoreLabel(id: Int, index: Int): String = s"$unsatCoreLabelPrefix${id}_$index"

  /** The id encoded in a label `unsatCoreLabel` produced, if it is one; see `SiliconDebugSession.prove`. */
  def idFromUnsatCoreLabel(label: String): Option[Int] =
    if (label.startsWith(unsatCoreLabelPrefix)) label.stripPrefix(unsatCoreLabelPrefix).split("_").headOption.flatMap(_.toIntOption)
    else None

  def createInstance(description: Option[String],
                     originalExp: Option[ast.Exp],
                     finalExp: Option[ast.Exp],
                     term: Option[Term],
                     isInternal_ : Boolean,
                     children: InsertionOrderedSet[DebugExp]
                    ): DebugExp = {

    val originalExpSimplified = originalExp.map(Simplifier.simplify(_, true))
    val finalExpSimplified = finalExp.map(Simplifier.simplify(_, true))
    val debugExp = new DebugExp(idCounter.getAndIncrement(), description, originalExpSimplified, finalExpSimplified, term, isInternal_, children)
    debugExp
  }

  def createInstance(description: Option[String], originalExp: Option[ast.Exp], finalExp: Option[ast.Exp],
                     children: InsertionOrderedSet[DebugExp]): DebugExp = {
    createInstance(description, originalExp, finalExp, None, isInternal_ = false, children)
  }

  def createInstance(description: String, children: InsertionOrderedSet[DebugExp]): DebugExp = {
    createInstance(Some(description), None, None, children)
  }

  def createInstance(description: String): DebugExp = {
    createInstance(Some(description), None, None, InsertionOrderedSet.empty)
  }

  def createInstance(description: String, isInternal_ : Boolean): DebugExp = {
    createInstance(Some(description), None, None, None, isInternal_, InsertionOrderedSet.empty)
  }

  def createInstance(description: String, term: Term, isInternal_ : Boolean): DebugExp = {
    createInstance(Some(description), None, None, Some(term), isInternal_, InsertionOrderedSet.empty)
  }

  def createInstance(originalExp: ast.Exp, finalExp: ast.Exp): DebugExp = {
    createInstance(None, Some(originalExp), Some(finalExp), InsertionOrderedSet.empty)
  }

  def createInstance(originalExp: Option[ast.Exp], finalExp: Option[ast.Exp]): DebugExp = {
    createInstance(None, Some(originalExp.get), Some(finalExp.get), InsertionOrderedSet.empty)
  }

  def createImplicationInstance(description: Option[String],
                                originalExp: Option[ast.Exp],
                                finalExp: Option[ast.Exp],
                                term: Option[Term],
                                isInternal_ : Boolean,
                                children: InsertionOrderedSet[DebugExp]
                               ): ImplicationDebugExp = {
    val debugExp = new ImplicationDebugExp(idCounter.getAndIncrement(), description, originalExp.map(Simplifier.simplify(_, true)), finalExp.map(Simplifier.simplify(_, true)), term, isInternal_, children)
    debugExp
  }

  def createQuantifiedInstance(description: Option[String],
                               isInternal_ : Boolean,
                               children: InsertionOrderedSet[DebugExp],
                               quantifier: String,
                               qvars: Seq[ast.Exp],
                               tQvars: Seq[Var],
                               triggers: Seq[ast.Trigger],
                               tTriggers: Seq[Trigger]
                              ): QuantifiedDebugExp ={
    val debugExp = new QuantifiedDebugExp(idCounter.getAndIncrement(), description, isInternal_, children, quantifier, qvars, tQvars, triggers, tTriggers)
    debugExp
  }

  def createInstantiationInstance(sourceId: Int, description: String, finalExp: Option[ast.Exp], term: Term)
                                 : InstantiationDebugExp =
    new InstantiationDebugExp(idCounter.getAndIncrement(), sourceId, description,
      finalExp.map(Simplifier.simplify(_, true)), term)
}

class DebugExp(val id: Int,
               val description : Option[String],
               val originalExp : Option[ast.Exp],
               val finalExp : Option[ast.Exp],
               val term : Option[Term],
               val isInternal_ : Boolean,
               val children : InsertionOrderedSet[DebugExp],
               /** Where the dependency analysis says this assumption came from, e.g. the loop invariant or the
                 * precondition of a call, rendered as text (see `DependencyAnalysisSourceInfo`); `None` unless the
                 * dependency analysis was enabled for the member this came from, see `Decider.addDebugExp`. */
               val dependencySource: Option[String] = None) {

  lazy val isGlobal: Boolean = {
    val thisGlobal = term match {
      case Some(t) => PathConditions.isGlobal(t)
      case _ => true
    }
    thisGlobal && children.forall(_.isGlobal)
  }

  def withTerm(newTerm: Term): DebugExp = {
    new DebugExp(id, description, originalExp, finalExp, Some(newTerm), isInternal_, children, dependencySource)
  }

  /** This expression, with its dependency analysis origin set; see `dependencySource`. */
  def withDependencySource(source: String): DebugExp = withChildrenAndSource(children, Some(source))

  def getAllTerms(visited: mutable.HashSet[DebugExp]): Seq[Term] = {
    if (visited.contains(this))
      return Seq.empty
    visited.add(this)
    term.toSeq ++ children.toSeq.flatMap(_.getAllTerms(visited))
  }

  def isInternal: Boolean = isInternal_

  def removeChildrenById(ids: Seq[Int]): DebugExp ={
    val newChildren = children.filter(i => !ids.contains(i.id)).map(c => c.removeChildrenById(ids))
    withChildren(newChildren)
  }

  /**
    * This expression with other children. Subclasses must keep their class, which determines what the children mean
    * (see `getAllTerms`): the children of an implication, say, only hold under its condition.
    */
  protected def withChildren(newChildren: InsertionOrderedSet[DebugExp]): DebugExp =
    withChildrenAndSource(newChildren, dependencySource)

  /**
    * This expression with other children and, see `dependencySource`, a dependency analysis origin. Subclasses
    * override this instead of `withChildren`, which only exists for callers that do not need to set the source.
    */
  protected def withChildrenAndSource(newChildren: InsertionOrderedSet[DebugExp], newSource: Option[String]): DebugExp =
    new DebugExp(id, description, originalExp, finalExp, term, isInternal_, newChildren, newSource)

  override def toString: String = {
    toString(0, 6, new DebugExpPrintConfiguration)
  }

  /** Whether this assumption would be displayed as just `true`: it has no description, what is displayed of it
    * (its expression or, with `useTermRepresentation`, its term) is `true`, and all its displayed children are
    * trivial themselves. Such assumptions arise e.g. when `Simplifier.simplify` (see `DebugExp.createInstance`)
    * reduces an instantiated property such as `none <= (x == x ? p : none)` to `true`. They carry no information
    * for the user, so they are not displayed (see `visibleChildren` and `ObligationModelBuilder`). */
  def isTrivial(includeInternal: Boolean, useTermRepresentation: Boolean): Boolean = {
    val displaysTrue =
      if (useTermRepresentation) term.contains(True)
      else finalExp.exists(_.isInstanceOf[ast.TrueLit])
    description.isEmpty && displaysTrue && visibleChildren(includeInternal, useTermRepresentation).isEmpty
  }

  /** The children that are displayed: neither internal (unless `includeInternal`) nor trivial (see `isTrivial`). */
  def visibleChildren(includeInternal: Boolean, useTermRepresentation: Boolean): InsertionOrderedSet[DebugExp] =
    children.filter(de => (includeInternal || !de.isInternal) && !de.isTrivial(includeInternal, useTermRepresentation))

  def childrenToString(currDepth: Int, maxDepth: Int, config: DebugExpPrintConfiguration): String = {
    val nonInternalChildren = visibleChildren(config.isPrintInternalEnabled, config.printInternalTermRepresentation)
    if (nonInternalChildren.isEmpty) ""
    else if (maxDepth <= currDepth) "[...]"
    else {
      val resBuilder = new mutable.StringBuilder()
      val childrenToShow = if (config.nChildrenToShow > 0) nonInternalChildren.take(config.nChildrenToShow) else nonInternalChildren
      childrenToShow.foreach(de => resBuilder.addAll(de.toString(currDepth+1, maxDepth, config)))
      if (childrenToShow.size < nonInternalChildren.size) resBuilder.addAll("\n\t" + ("\t"*(currDepth + 1)) + "[...]")
      resBuilder.toString()
    }
  }

  def getTopLevelString(currDepth: Int, config: DebugExpPrintConfiguration): String = {
    val toDisplay = if (config.printInternalTermRepresentation) term else finalExp
    val delimiter = if (toDisplay.isDefined && description.isDefined) ": " else ""
    "\n\t" + ("\t"*currDepth) + "[" + id + "] " + description.getOrElse("") + delimiter + toDisplay.getOrElse("")
  }

  /** The label of this node, i.e. `getTopLevelString` without indentation and without the `[id]` prefix. */
  protected def topLevelLabel(filter: ExportNodeFilter): String = {
    val toDisplay = if (filter.useTermRepresentation) term else finalExp
    val delimiter = if (toDisplay.isDefined && description.isDefined) ": " else ""
    description.getOrElse("") + delimiter + toDisplay.getOrElse("")
  }

  protected def sourcePos: Option[DebugSourcePos] =
    finalExp.orElse(originalExp).flatMap(DebugSourcePos.from)

  /** The counterpart of `childrenToString`: returns the child nodes, the total number of (non-internal)
    * children, and whether the children were dropped because the maximal depth was reached. */
  protected def childNodes(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): (Seq[ExportNode], Int, Boolean) = {
    val nonInternalChildren = visibleChildren(filter.includeInternal, filter.useTermRepresentation)
    if (nonInternalChildren.isEmpty) (Seq.empty, 0, false)
    else if (maxDepth <= currDepth) (Seq.empty, nonInternalChildren.size, true)
    else {
      val childrenToShow =
        if (filter.maxChildren > 0) nonInternalChildren.take(filter.maxChildren) else nonInternalChildren
      (childrenToShow.toSeq.flatMap(_.toNode(currDepth + 1, maxDepth, filter)), nonInternalChildren.size, false)
    }
  }

  /** The structured counterpart of `toString(currDepth, maxDepth, config)`. */
  def toNode(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): Option[ExportNode] = {
    if (isInternal_ && !filter.includeInternal) {
      return None
    }
    val (cs, count, elided) = childNodes(currDepth, filter.depthFor(id), filter)
    Some(ExportNode(id, ExportNodeKind.Assumption, topLevelLabel(filter), description,
      finalExp.map(_.toString), term.map(_.toString), isInternal_, count, elided, "", sourcePos, cs,
      QuantifiedAssumption.quantifierOf(this).map(ExportNodeKind.quantifierName), dependencySource = dependencySource))
  }

  def toNode(filter: ExportNodeFilter): Option[ExportNode] = toNode(0, filter.maxDepth, filter)


  def toString(currDepth: Int, maxDepth: Int, config: DebugExpPrintConfiguration): String = {
    if (isInternal_ && !config.isPrintInternalEnabled){
      return ""
    }
    getTopLevelString(currDepth, config) + childrenToString(currDepth, math.max(maxDepth, config.nodeToHierarchyLevelMap.getOrElse(id, 0)), config)
  }

  def getExpWithId(id: Int, visited: mutable.HashSet[DebugExp]): Option[DebugExp] = {
    if (visited.contains(this))
      return None
    visited.add(this)
    if (this.id == id) {
      return Some(this)
    }
    val toSearch = children.toSeq
    var found: Option[DebugExp] = None
    var i = 0
    while (found.isEmpty && i < toSearch.size) {
      found = toSearch(i).getExpWithId(id, visited)
      i += 1
    }
    found
  }

  def toString(config: DebugExpPrintConfiguration): String = {
    toString(0, config.printHierarchyLevel, config)
  }

}

class ImplicationDebugExp(id: Int,
                          description : Option[String],
                          originalExp : Option[ast.Exp],
                          finalExp : Option[ast.Exp],
                          term : Option[Term],
                          isInternal_ : Boolean,
                          children : InsertionOrderedSet[DebugExp],
                          dependencySource : Option[String] = None)
    extends DebugExp(id, description, originalExp, finalExp, term, isInternal_, children, dependencySource) {

  override def getAllTerms(visited: mutable.HashSet[DebugExp]): Seq[Term] = {
    if (visited.contains(this))
      return Seq.empty
    visited.add(this)
    assert(term.isDefined)
    Seq(Implies(term.get, And(children.toSeq.flatMap(_.getAllTerms(visited)))))
  }

  /** An implication whose conclusion displays nothing (no children, or only internal or trivial ones) is
    * displayed as just `true` and thus trivial, whatever its condition. */
  override def isTrivial(includeInternal: Boolean, useTermRepresentation: Boolean): Boolean =
    visibleChildren(includeInternal, useTermRepresentation).isEmpty

  override protected def withChildren(newChildren: InsertionOrderedSet[DebugExp]): DebugExp =
    withChildrenAndSource(newChildren, dependencySource)

  override protected def withChildrenAndSource(newChildren: InsertionOrderedSet[DebugExp], newSource: Option[String]): DebugExp =
    new ImplicationDebugExp(id, description, originalExp, finalExp, term, isInternal_, newChildren, newSource)

  override def toString(currDepth: Int, maxDepth: Int, config: DebugExpPrintConfiguration): String = {
    if (isInternal_ && !config.isPrintInternalEnabled) {
      return ""
    }

    if (children.nonEmpty) {
      getTopLevelString(currDepth, config) + " ==> " + childrenToString(currDepth, math.max(maxDepth, config.nodeToHierarchyLevelMap.getOrElse(id, 0)), config)
    } else {
      "true"
    }
  }

  override def toNode(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): Option[ExportNode] = {
    if (isInternal_ && !filter.includeInternal) {
      return None
    }
    if (children.nonEmpty) {
      val (cs, count, elided) = childNodes(currDepth, filter.depthFor(id), filter)
      Some(ExportNode(id, ExportNodeKind.Implication, topLevelLabel(filter), description,
        finalExp.map(_.toString), term.map(_.toString), isInternal_, count, elided, " ==> ", sourcePos, cs,
        dependencySource = dependencySource))
    } else {
      Some(ExportNode(id, ExportNodeKind.Literal, "true", isInternal = isInternal_))
    }
  }
}

class QuantifiedDebugExp(id: Int,
                         description : Option[String],
                         isInternal_ : Boolean,
                         children : InsertionOrderedSet[DebugExp],
                         val quantifier: String,
                         val qvars : Seq[ast.Exp],
                         val tQvars: Seq[Var],
                         val triggers: Seq[ast.Trigger],
                         val tTriggers: Seq[Trigger],
                         dependencySource : Option[String] = None)
    extends DebugExp(id, description, None, None, None, isInternal_, children, dependencySource) {
  override def getAllTerms(visited: mutable.HashSet[DebugExp]): Seq[Term] = {
    if (visited.contains(this))
      return Seq.empty
    visited.add(this)
    val q = if (quantifier == "QA") Forall else Exists
    Seq(Quantification(q, tQvars, And(children.toSeq.flatMap(_.getAllTerms(visited))), tTriggers))
  }

  override protected def withChildren(newChildren: InsertionOrderedSet[DebugExp]): DebugExp =
    withChildrenAndSource(newChildren, dependencySource)

  override protected def withChildrenAndSource(newChildren: InsertionOrderedSet[DebugExp], newSource: Option[String]): DebugExp =
    new QuantifiedDebugExp(id, description, isInternal_, newChildren, quantifier, qvars, tQvars, triggers, tTriggers, newSource)

  override def toString(currDepth: Int, maxDepth: Int, config: DebugExpPrintConfiguration): String = {
    if (isInternal_ && !config.isPrintInternalEnabled) {
      return ""
    }

    if (qvars.nonEmpty) {
      "\n\t" + ("\t"*currDepth) + "[" + id + "] " + (if (quantifier == "QA") "forall" else "exists") + " " + qvars.mkString(", ") + " :: " + childrenToString(currDepth, math.max(maxDepth, config.nodeToHierarchyLevelMap.getOrElse(id, 0)), config)
    } else {
      getTopLevelString(currDepth, config)
    }
  }

  override def toNode(currDepth: Int, maxDepth: Int, filter: ExportNodeFilter): Option[ExportNode] = {
    if (isInternal_ && !filter.includeInternal) {
      return None
    }
    if (qvars.nonEmpty) {
      val (cs, count, elided) = childNodes(currDepth, filter.depthFor(id), filter)
      val label = (if (quantifier == "QA") "forall" else "exists") + " " + qvars.mkString(", ")
      Some(ExportNode(id, ExportNodeKind.Quantified, label, description, None, None, isInternal_,
        count, elided, " :: ", qvars.headOption.flatMap(DebugSourcePos.from), cs,
        QuantifiedAssumption.quantifierOf(this).map(ExportNodeKind.quantifierName), dependencySource = dependencySource))
    } else {
      // Matches `toString`, which does not print the children in this case.
      Some(ExportNode(id, ExportNodeKind.Quantified, topLevelLabel(filter), description,
        None, None, isInternal_, 0, childrenElided = false, "", None, Seq.empty, dependencySource = dependencySource))
    }
  }
}


/**
  * An instance of the quantified assumption with id `sourceId`, which the user added: of a forall (see
  * [[SiliconDebugSession.instantiate]]) or the witness of an exists (see [[SiliconDebugSession.obtainWitness]]). It
  * only holds because the quantifier does, so it is removed with it.
  */
class InstantiationDebugExp(id: Int,
                            val sourceId: Int,
                            description: String,
                            finalExp: Option[ast.Exp],
                            term: Term) extends DebugExp(id, Some(description), finalExp, finalExp, Some(term), false,
                                                         InsertionOrderedSet.empty) {

  override protected def withChildren(newChildren: InsertionOrderedSet[DebugExp]): DebugExp = this
  override protected def withChildrenAndSource(newChildren: InsertionOrderedSet[DebugExp], newSource: Option[String]): DebugExp = this
}


class DebugExpPrintConfiguration {
  var isPrintInternalEnabled: Boolean = false
  var nChildrenToShow: Int = 5
  var printHierarchyLevel: Int = 2
  var nodeToHierarchyLevelMap: Map[Int, Int] = Map.empty
  var isPrintAxiomsEnabled: Boolean = false
  var printInternalTermRepresentation: Boolean = false
  var printOldHeaps: Boolean = false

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
      printInternalTermRepresentation, printOldHeaps)

  def applyModel(m: PrintConfigModel): Unit = {
    isPrintInternalEnabled = m.printInternal
    nChildrenToShow = m.nChildrenToShow
    printHierarchyLevel = m.hierarchyLevel
    isPrintAxiomsEnabled = m.printAxioms
    printInternalTermRepresentation = m.printInternalTermRepresentation
    printOldHeaps = m.printOldHeaps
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
      s"  nChildrenToShow        = $nChildrenToShow\n" +
      s"  printHierarchyLevel    = $printHierarchyLevel\n" +
      s"  hierarchy per id       = $nodeToHierarchyLevelMap\n" +
      s"  isPrintAxiomsEnabled   = $isPrintAxiomsEnabled\n" +
      s"  printInternalTermReps  = $printInternalTermRepresentation\n" +
      s"  printOldHeaps          = $printOldHeaps\n"
  }
}

class DebugAxiom(val description: String, val terms: InsertionOrderedSet[Term]){
  override def toString: String = {
    s"$description:\n\t\t${terms.mkString("\n\t\t")}\n"
  }
}
