// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

package viper.silicon.decider

import viper.silicon.debugger.{DebugAssumptionNode, DebugExp, DebugGroup, DebugImplication, DebugQuantifier}
import viper.silicon.Stack
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.debugger.AnyDebugNode
import viper.silicon.state.terms._
import viper.silicon.utils.Counter
import viper.silicon.verifier.Verifier
import viper.silver.ast
import viper.silver.ast.TrueLit
/*
 * Interfaces
 */

/* TODO: 'contains' functionality currently not needed. If removed, 'allAssumptions' could
 *       probably removed as well.
 *       Benchmark runtime difference!
 */

trait RecordedPathConditions {
  def branchConditions: Stack[Term]
  def branchConditionExps: Stack[(ast.Exp, Option[ast.Exp])]
  def assumptions: InsertionOrderedSet[Term]
  def assumptionExps: InsertionOrderedSet[AnyDebugNode]
  def definingAssumptions: InsertionOrderedSet[Term]
  def definingAssumptionExps: InsertionOrderedSet[AnyDebugNode]
  def declarations: InsertionOrderedSet[Decl]
  def analysisLabels: InsertionOrderedSet[Term]
  def infeasibilityNodeId: Option[Int]
  def isPathMarkedInfeasible: Boolean

  /** The assumptions and branch conditions, each with the id of the dependency analysis node that assumed it, if any. */
  def assumptionsWithNodeIds: Seq[(Term, Option[Int])]
  def branchConditionsWithNodeIds: Stack[(Term, Option[Int])]

  def definitionsOnly: RecordedPathConditions

  def contains(assumption: Term): Boolean

  def conditionalized: Seq[Term]

  def conditionalizedExp: Seq[AnyDebugNode]

  def quantified(quantifier: Quantifier,
                 qvars: Seq[Var],
                 triggers: Seq[Trigger],
                 name: String,
                 isGlobal: Boolean,
                 ignore: Term /* TODO: Hack, implement properly */)
                : (Seq[Term], Seq[Quantification])

  def quantifiedExp(quantifier: Quantifier,
                    qvars: Seq[ast.Exp],
                    tQvars: Seq[Var],
                    triggers: Seq[ast.Trigger],
                    tTriggers: Seq[Trigger],
                    name: String,
                    isGlobal: Boolean,
                    ignore: Term /* TODO: Hack, implement properly, see quantified above */)
  : (InsertionOrderedSet[AnyDebugNode], InsertionOrderedSet[AnyDebugNode])
}

trait PathConditionStack extends RecordedPathConditions {
  def setCurrentBranchCondition(condition: Term, conditionExp: (ast.Exp, Option[ast.Exp])): Unit
  def add(assumption: Term, nodeId: Option[Int]): Unit
  def addDefinition(assumption: Term, nodeId: Option[Int]): Unit
  def add(declaration: Decl): Unit
  def pushScope(): Unit
  def popScope(): Unit
  def mark(): Mark
  def popUntilMark(mark: Mark): Unit
  def isPathMarkedInfeasible: Boolean
  def markPathInfeasible(infeasible: Boolean): Unit
  def setCurrentInfeasibilityNode(node: Option[Int]): Unit
  def addAnalysisLabel(assumption: Term, nodeId: Option[Int]): Unit

  def startDebugSubExp(): Unit
  def finishDebugSubExp(description : String): Unit

  def addDebugNode(e: AnyDebugNode): Unit

  def addNonGlobalDebugExp(assumptionDebugExp: DebugExp) : Unit
  def addGlobalDebugExp(assumptionDebugExp: DebugExp) : Unit
  def after(mark: Mark): RecordedPathConditions
  def isEmpty: Boolean
  def duplicate(): PathConditionStack
    /* Public method 'clone' impossible, see https://issues.scala-lang.org/browse/SI-6760 */
}

/*
 * Implementations (mostly mutable!)
 */

private class PathConditionStackLayer
    extends Cloneable {

  private var _branchCondition: Option[Term] = None
  private var _branchConditionExp: Option[(ast.Exp, Option[ast.Exp])] = None
  private var _isPathMarkedInfeasible: Boolean = false
  private var _infeasibilityNodeId: Option[Int] = None
  private var _globalAssumptions: InsertionOrderedSet[Term] = InsertionOrderedSet.empty
  private var _nonGlobalAssumptions: InsertionOrderedSet[Term] = InsertionOrderedSet.empty
  private var _globalAssumptionDebugExps: InsertionOrderedSet[AnyDebugNode] = InsertionOrderedSet.empty
  private var _nonGlobalAssumptionDebugExps: InsertionOrderedSet[AnyDebugNode] = InsertionOrderedSet.empty
  private var _globalDefiningAssumptions: InsertionOrderedSet[Term] = InsertionOrderedSet.empty
  private var _nonGlobalDefiningAssumptions: InsertionOrderedSet[Term] = InsertionOrderedSet.empty
  private var _globalDefiningAssumptionDebugExps: InsertionOrderedSet[AnyDebugNode] = InsertionOrderedSet.empty
  private var _nonGlobalDefiningAssumptionDebugExps: InsertionOrderedSet[AnyDebugNode] = InsertionOrderedSet.empty
  private var _declarations: InsertionOrderedSet[Decl] = InsertionOrderedSet.empty
  private var _analysisLabels: InsertionOrderedSet[Term] = InsertionOrderedSet.empty
  private var _branchConditionNodeId: Option[Int] = None
  /* Each assumption with the id of the dependency analysis node that assumed it, in the order they were assumed.
   * Only recorded if the analysis is enabled, such that other runs do not pay for it. */
  private var _globalAssumptionsWithNodeIds: Vector[(Term, Option[Int])] = Vector.empty
  private var _nonGlobalAssumptionsWithNodeIds: Vector[(Term, Option[Int])] = Vector.empty

  def branchCondition: Option[Term] = _branchCondition
  def branchConditionExp: Option[(ast.Exp, Option[ast.Exp])] = _branchConditionExp
  def globalAssumptions: InsertionOrderedSet[Term] = _globalAssumptions
  def globalDefiningAssumptions: InsertionOrderedSet[Term] = _globalDefiningAssumptions
  def nonGlobalDefiningAssumptions: InsertionOrderedSet[Term] = _nonGlobalDefiningAssumptions
  def nonGlobalAssumptions: InsertionOrderedSet[Term] = _nonGlobalAssumptions
  def globalAssumptionDebugExps: InsertionOrderedSet[AnyDebugNode] = _globalAssumptionDebugExps
  def globalDefiningAssumptionDebugExps: InsertionOrderedSet[AnyDebugNode] = _globalDefiningAssumptionDebugExps
  def nonGlobalDefiningAssumptionDebugExps: InsertionOrderedSet[AnyDebugNode] = _nonGlobalDefiningAssumptionDebugExps
  /* Only the debug expressions that have been finalised in this layer; see openDebugExps for the
   * (not yet finished) contents of debugExpStack. */
  def nonGlobalAssumptionDebugExps: InsertionOrderedSet[AnyDebugNode] = _nonGlobalAssumptionDebugExps
  def declarations: InsertionOrderedSet[Decl] = _declarations
  def analysisLabels: InsertionOrderedSet[Term] = _analysisLabels
  def assumptionsWithNodeIds: Seq[(Term, Option[Int])] =
    if (recordsNodeIds) _globalAssumptionsWithNodeIds ++ _nonGlobalAssumptionsWithNodeIds
    else (_globalAssumptions.iterator ++ _nonGlobalAssumptions.iterator).map((_, None)).toVector
  def branchConditionWithNodeId: Option[(Term, Option[Int])] = _branchCondition.map((_, _branchConditionNodeId))

  def isPathMarkedInfeasible: Boolean = _isPathMarkedInfeasible
  def markPathInfeasible(infeasible: Boolean): Unit = {
    _isPathMarkedInfeasible = infeasible
  }

  def infeasibilityNodeId: Option[Int] = _infeasibilityNodeId
  def setInfeasibilityNodeId(id: Option[Int]): Unit = {
    _infeasibilityNodeId = id
  }

  def assumptions: InsertionOrderedSet[Term] = globalAssumptions ++ nonGlobalAssumptions
  def assumptionDebugExps:  InsertionOrderedSet[AnyDebugNode] = globalAssumptionDebugExps ++ nonGlobalAssumptionDebugExps

  def pathConditions: InsertionOrderedSet[Term] = assumptions ++ branchCondition

  /* Sub-expressions that are currently being collected (see startDebugSubExp/finishDebugSubExp).
   * Since the finishDebugSubExp call can happen in a continuation that runs in a deeper layer than
   * the corresponding startDebugSubExp call (e.g. if the unfolded predicate body branches), a newly pushed
   * layer starts with a copy of its parent's stack. The copied entries are recorded in
   * inheritedDebugExps, such that each open debug expression is reported only by the layer that added it.
   */
  var debugExpStack : Stack[InsertionOrderedSet[AnyDebugNode]] = Stack.empty
  var inheritedDebugExps: InsertionOrderedSet[AnyDebugNode] = InsertionOrderedSet.empty

  /* The open (unfinished) debug expressions added in this layer that are still open in the layer stillOpenIn
   * (usually the top-most layer). Expressions that have since been finished in a higher layer are
   * reported there, as children of the finished expression. */
  def openDebugExps(stillOpenIn: InsertionOrderedSet[AnyDebugNode]): InsertionOrderedSet[AnyDebugNode] = {
    if (debugExpStack.isEmpty) InsertionOrderedSet.empty
    else InsertionOrderedSet(debugExpStack.flatten.filter(e => !inheritedDebugExps.contains(e) && stillOpenIn.contains(e)))
  }
  def definitionsOnly(): PathConditionStackLayer = {
    val result = new PathConditionStackLayer
    result._globalAssumptions = _globalDefiningAssumptions
    result._globalDefiningAssumptions = _globalDefiningAssumptions
    result._nonGlobalAssumptions = _nonGlobalDefiningAssumptions
    result._nonGlobalDefiningAssumptions = _nonGlobalDefiningAssumptions
    result._declarations = _declarations
    result._globalAssumptionDebugExps = _globalDefiningAssumptionDebugExps
    result._globalDefiningAssumptionDebugExps = _globalDefiningAssumptionDebugExps
    result._nonGlobalAssumptionDebugExps = _nonGlobalDefiningAssumptionDebugExps
    result._nonGlobalDefiningAssumptionDebugExps = _nonGlobalDefiningAssumptionDebugExps
    result._analysisLabels = _analysisLabels
    result._globalAssumptionsWithNodeIds = _globalAssumptionsWithNodeIds.filter(a => _globalDefiningAssumptions.contains(a._1))
    result._nonGlobalAssumptionsWithNodeIds = _nonGlobalAssumptionsWithNodeIds.filter(a => _nonGlobalDefiningAssumptions.contains(a._1))
    result
  }

  def branchCondition_=(condition: Term): Unit = {
    assert(_branchCondition.isEmpty,
             s"Branch condition is already set (to ${_branchCondition.get}), "
           + s"won't override (with $condition).")

    _branchCondition = Some(condition)
  }

  def branchConditionExp_=(condition: (ast.Exp, Option[ast.Exp])): Unit = {
    assert(_branchConditionExp.isEmpty,
      s"Branch condition is already set (to ${_branchConditionExp.get}), "
        + s"won't override (with $condition).")

    _branchConditionExp = Some(condition)
  }

  def add(assumption: Term, nodeId: Option[Int]): Unit = {
    assert(
      !assumption.isInstanceOf[And],
      s"Unexpectedly found a conjunction (should have been split): $assumption")

    /* TODO: Don't record branch conditions as assumptions */

    if (PathConditions.isGlobal(assumption)) {
      _globalAssumptions += assumption
      if (recordsNodeIds) _globalAssumptionsWithNodeIds :+= (assumption, nodeId)
    } else {
      _nonGlobalAssumptions += assumption
      if (recordsNodeIds) _nonGlobalAssumptionsWithNodeIds :+= (assumption, nodeId)
    }
  }

  private def recordsNodeIds: Boolean = Verifier.config.isDependencyAnalysisEnabled

  /* Branch conditions are assumed unsplit, right after being set, so the first matching assumption is theirs. */
  def recordBranchConditionNodeId(assumption: Term, nodeId: Option[Int]): Unit = {
    if (nodeId.isDefined && _branchConditionNodeId.isEmpty && _branchCondition.contains(assumption)) _branchConditionNodeId = nodeId
  }

  def addAnalysisLabel(assumption: Term, nodeId: Option[Int]): Unit = {
    assert(
      !assumption.isInstanceOf[And],
      s"Unexpectedly found a conjunction (should have been split): $assumption")
    _globalAssumptions += assumption // labels are always global
    _globalDefiningAssumptions += assumption
    _analysisLabels += assumption
    if (recordsNodeIds) _globalAssumptionsWithNodeIds :+= (assumption, nodeId)
  }

  def addNonGlobalDebugExp(debugExp: AnyDebugNode): Unit = {
    _nonGlobalAssumptionDebugExps += debugExp
  }

  def addGlobalDebugExp(debugExp: AnyDebugNode): Unit = {
    _globalAssumptionDebugExps += debugExp
  }

  def startDebugSubExp(): Unit = {
    debugExpStack = InsertionOrderedSet[AnyDebugNode]().empty +: debugExpStack
  }

  private def popDebugSubExp(): InsertionOrderedSet[AnyDebugNode] = {
    val res = debugExpStack.head
    debugExpStack = debugExpStack.tail
    res
  }

  def finishDebugSubExp(description: String): Unit = {
    val children = popDebugSubExp()
    if (children.nonEmpty) addDebugExp(DebugGroup(description, children))
  }

  def addDebugExp(e: AnyDebugNode): Unit = {
    if (e.isGlobal) {
      addGlobalDebugExp(e)
    } else {
      if (debugExpStack.isEmpty) {
        addNonGlobalDebugExp(e)
      } else {
        // DebugSubExp -> will be attached to another DebugExp later on
        val d = debugExpStack.head + e
        debugExpStack = d +: debugExpStack.tail
      }
    }
  }

  def addDefinition(assumption: Term, nodeId: Option[Int]): Unit = {
    assert(
      !assumption.isInstanceOf[And],
      s"Unexpectedly found a conjunction (should have been split): $assumption")

    if (PathConditions.isGlobal(assumption)) {
      _globalAssumptions += assumption
      _globalDefiningAssumptions += assumption
      if (recordsNodeIds) _globalAssumptionsWithNodeIds :+= (assumption, nodeId)
    } else {
      _nonGlobalAssumptions += assumption
      _nonGlobalDefiningAssumptions += assumption
      if (recordsNodeIds) _nonGlobalAssumptionsWithNodeIds :+= (assumption, nodeId)
    }
  }

  def add(declaration: Decl): Unit = _declarations += declaration

  def contains(pathCondition: Term): Boolean = {
    assert(
      !pathCondition.isInstanceOf[And],
      s"Unexpectedly found a conjunction (should have been split): $pathCondition")

    if (PathConditions.isGlobal(pathCondition))
      /* Assumption: globals are never used as branch conditions */
      _globalAssumptions.contains(pathCondition)
    else
      _nonGlobalAssumptions.contains(pathCondition) || _branchCondition.contains(pathCondition)
  }

  override def clone(): AnyRef = {
    /* Attention: the original and its clone must not share any mutable data! */
    super.clone()
  }
}

private trait LayeredPathConditionStackLike {
  protected def branchConditions(layers: Stack[PathConditionStackLayer]): Stack[Term] =
    layers.flatMap(_.branchCondition)

  protected def branchConditionExps(layers: Stack[PathConditionStackLayer]): Stack[(ast.Exp, Option[ast.Exp])] =
    layers.flatMap(_.branchConditionExp)

  protected def assumptions(layers: Stack[PathConditionStackLayer]): InsertionOrderedSet[Term] =
    InsertionOrderedSet(layers.flatMap(_.assumptions)) // Note: Performance?

  /* The non-global debug expressions of each layer, including the still-open sub-expressions that were
   * added in that layer. */
  protected def nonGlobalDebugExps(layers: Stack[PathConditionStackLayer]): Stack[InsertionOrderedSet[AnyDebugNode]] = {
    val stillOpen = layers.headOption match {
      case Some(top) if top.debugExpStack.nonEmpty => InsertionOrderedSet(top.debugExpStack.flatten)
      case _ => InsertionOrderedSet.empty[AnyDebugNode]
    }
    layers.map(layer => layer.nonGlobalAssumptionDebugExps ++ layer.openDebugExps(stillOpen))
  }

  protected def assumptionExps(layers: Stack[PathConditionStackLayer]): InsertionOrderedSet[AnyDebugNode] =
    InsertionOrderedSet(layers.flatMap(_.globalAssumptionDebugExps) ++ nonGlobalDebugExps(layers).flatten) // Note: Performance?
  protected def definingAssumptions(layers: Stack[PathConditionStackLayer]): InsertionOrderedSet[Term] =
    InsertionOrderedSet(layers.flatMap(_.globalDefiningAssumptions) ++ layers.flatMap(_.nonGlobalDefiningAssumptions)) // Note: Performance?

  protected def definingAssumptionExps(layers: Stack[PathConditionStackLayer]): InsertionOrderedSet[AnyDebugNode] =
    InsertionOrderedSet(layers.flatMap(_.globalDefiningAssumptionDebugExps) ++ layers.flatMap(_.nonGlobalDefiningAssumptionDebugExps))

  protected def declarations(layers: Stack[PathConditionStackLayer]): InsertionOrderedSet[Decl] =
    InsertionOrderedSet(layers.flatMap(_.declarations)) // Note: Performance?

  protected def analysisLabels(layers: Stack[PathConditionStackLayer]): InsertionOrderedSet[Term] =
    InsertionOrderedSet(layers.flatMap(_.analysisLabels))

  protected def assumptionsWithNodeIds(layers: Stack[PathConditionStackLayer]): Seq[(Term, Option[Int])] =
    layers.flatMap(_.assumptionsWithNodeIds)

  protected def branchConditionsWithNodeIds(layers: Stack[PathConditionStackLayer]): Stack[(Term, Option[Int])] =
    layers.flatMap(_.branchConditionWithNodeId)

  protected def isPathMarkedInfeasible(layers: Stack[PathConditionStackLayer]): Boolean = layers.exists(_.isPathMarkedInfeasible)

  protected def infeasibilityNodeId(layers: Stack[PathConditionStackLayer]): Option[Int] =
    layers.flatMap(_.infeasibilityNodeId).headOption

  protected def contains(layers: Stack[PathConditionStackLayer], assumption: Term): Boolean =
    layers exists (_.contains(assumption))


  protected def conditionalized(layers: Stack[PathConditionStackLayer]): Seq[Term] = {
    var unconditionalTerms = Vector.empty[Term]
    var conditionalTerms = Vector.empty[Term]
    var implicationLHS: Term = True

    for (layer <- layers.reverseIterator) {
      unconditionalTerms ++= layer.globalAssumptions

      layer.branchCondition match {
        case Some(condition) =>
          implicationLHS = And(implicationLHS, condition)
        case None =>
      }

      conditionalTerms :+= Implies(implicationLHS, And(layer.nonGlobalAssumptions))
    }

    unconditionalTerms ++ conditionalTerms
  }

  protected def conditionalizedExp(layers: Stack[PathConditionStackLayer]): Seq[AnyDebugNode] = {
    var unconditionalTerms = Vector.empty[AnyDebugNode]
    var conditionalTerms = Vector.empty[AnyDebugNode]
    var implicationLHS: Term = True
    var implicationLHSExp: ast.Exp = ast.TrueLit()()
    var implicationLHSExpNew: ast.Exp = ast.TrueLit()()

    for ((layer, layerNonGlobals) <- layers.zip(nonGlobalDebugExps(layers)).reverseIterator) {
      unconditionalTerms ++= layer.globalAssumptionDebugExps

      layer.branchConditionExp match {
        case Some(condition) =>
          implicationLHS = And(implicationLHS, layer.branchCondition.get)
          implicationLHSExp = if (implicationLHSExp.equals(TrueLit()())) condition._1
                              else ast.And(implicationLHSExp, condition._1)()
          implicationLHSExpNew = if (implicationLHSExpNew.equals(TrueLit()())) condition._2.get
          else ast.And(implicationLHSExpNew, condition._2.get)()
        case None =>
      }

      // Remove the branch condition itself, which would be c => c.
      val layerConditionals = layer.branchCondition match {
        case Some(bc) => layerNonGlobals.filterNot {
          case a: DebugAssumptionNode[_] => a.term == bc
          case _ => false
        }
        case None => layerNonGlobals
      }

      // The implication records the term that conditionalized assumes for this layer
      if (layerConditionals.nonEmpty && !implicationLHSExp.equals(TrueLit()()))
        conditionalTerms :+= DebugImplication(None, false, implicationLHS,
          Some(implicationLHSExp), Some(implicationLHSExpNew), layerConditionals,
          InsertionOrderedSet(Implies(implicationLHS, And(layer.nonGlobalAssumptions))))
      else
        conditionalTerms ++= layerConditionals
    }

    unconditionalTerms ++ conditionalTerms
  }

  /** For each layer (in the order of `layers`), the conjunction of its own branch condition and those of
    * all layers below it, outermost first.
    */
  private def cumulativeBranchConditions(layers: Stack[PathConditionStackLayer]): Seq[Term] =
    layers.scanRight(Vector.empty[Term])((layer, outer) => outer ++ layer.branchCondition).init.map(And(_))

  protected def quantified(layers: Stack[PathConditionStackLayer],
                           quantifier: Quantifier,
                           qvars: Seq[Var],
                           triggers: Seq[Trigger],
                           name: String,
                           isGlobal: Boolean,
                           ignore: Term)
                          : (Seq[Term], Seq[Quantification]) = {

    var globals = Vector.empty[Term]
    var nonGlobals = Vector.empty[Quantification]

    val ignores = ignore.topLevelConjuncts

    /* The assumptions of a layer hold only under the branch conditions of that layer *and* all layers
     * below it (cf. conditionalized). Using only the layer's own branch condition would drop the guard
     * for layers that don't have one, e.g. layers pushed by marks inside a quantifier body (#1020).
     */
    for ((layer, actualBranchCondition) <- layers.zip(cumulativeBranchConditions(layers))) {
      val relevantNonGlobals = layer.nonGlobalAssumptions -- ignores
      val (trueNonGlobals, additionalGlobals) = if (!actualBranchCondition.existsDefined{ case t if qvars.contains(t) => }) {
        // The branch condition is independent of all quantified variables
        // Any assumptions that are also independent of all quantified variables can be treated as global assumptions.
        val (trueNonGlobals, unconditionalGlobals) = relevantNonGlobals.partition(a => a.existsDefined{ case t if qvars.contains(t) => })
        (trueNonGlobals, unconditionalGlobals.map(Implies(actualBranchCondition, _)))
      } else {
        (relevantNonGlobals, Seq())
      }

      globals ++= layer.globalAssumptions ++ additionalGlobals

      nonGlobals :+=
        Quantification(
          quantifier,
          qvars,
          Implies(actualBranchCondition, And(trueNonGlobals)),
          triggers,
          name,
          isGlobal)
    }

    (globals, nonGlobals)
  }

  def quantifiedExp(layers: Stack[PathConditionStackLayer],
                    quantifier: Quantifier,
                    qvars: Seq[ast.Exp],
                    tQvars: Seq[Var],
                    triggers: Seq[ast.Trigger],
                    tTriggers: Seq[Trigger],
                    name: String,
                    isGlobal: Boolean,
                    ignore: Term )
                    : (InsertionOrderedSet[AnyDebugNode], InsertionOrderedSet[AnyDebugNode]) = {
    var globals = InsertionOrderedSet.empty[AnyDebugNode]
    var nonGlobals = InsertionOrderedSet.empty[AnyDebugNode]

    /* As in quantified: a layer's assumptions are guarded by the branch conditions of all layers below it, too. */
    val cumulativeConditions: Seq[Vector[PathConditionStackLayer]] =
      layers.scanRight(Vector.empty[PathConditionStackLayer])((layer, outer) =>
        if (layer.branchConditionExp.isDefined) outer :+ layer else outer).init

    // The quantifications that quantified creates, one per layer, which the debug nodes record as their terms
    val (_, layerQuantifications) = quantified(layers, quantifier, tQvars, tTriggers, name, isGlobal, ignore)

    for ((((layer, layerNonGlobals), conditionLayers), quantification) <-
           layers.zip(nonGlobalDebugExps(layers)).zip(cumulativeConditions).zip(layerQuantifications)) {
      globals ++= layer.globalAssumptionDebugExps

        if (conditionLayers.nonEmpty){
          val nonTrivial = conditionLayers.filterNot(_.branchConditionExp.get._1.equals(ast.TrueLit()()))
          var quantBody: InsertionOrderedSet[AnyDebugNode] = InsertionOrderedSet.empty
          if (nonTrivial.isEmpty) {
            quantBody = layerNonGlobals
          } else {
            quantBody = InsertionOrderedSet(DebugImplication(description = None, isInternal = false,
              condTerm = And(nonTrivial.map(_.branchCondition.get)),
              originalExp = Some(viper.silicon.utils.ast.BigAnd(nonTrivial.map(_.branchConditionExp.get._1))),
              finalExp = Some(viper.silicon.utils.ast.BigAnd(nonTrivial.map(_.branchConditionExp.get._2.get))),
              children = layerNonGlobals,
              assumptionTerms = InsertionOrderedSet(quantification.body)))
          }

          val quantDebugExp = DebugQuantifier(description = None, isInternal = false, quantifier, qvars, tQvars,
            triggers, tTriggers, InsertionOrderedSet(quantBody), InsertionOrderedSet(quantification))
          nonGlobals += quantDebugExp
        } else {
          // TODO: Check why we end up here, is this just a backup?
          nonGlobals += DebugQuantifier(Some("quantifiedExp"), isInternal = false, quantifier, qvars, tQvars,
            triggers, tTriggers, layerNonGlobals, InsertionOrderedSet(quantification))
        }
    }

    (globals, nonGlobals)
  }
}

private class DefaultRecordedPathConditions(from: Stack[PathConditionStackLayer])
    extends LayeredPathConditionStackLike
       with RecordedPathConditions {

  val branchConditions: Stack[Term] = branchConditions(from)
  val branchConditionExps: Stack[(ast.Exp, Option[ast.Exp])] = branchConditionExps(from)
  val assumptions: InsertionOrderedSet[Term] = assumptions(from)
  val assumptionExps: InsertionOrderedSet[AnyDebugNode] = assumptionExps(from)
  val definingAssumptions: InsertionOrderedSet[Term] = definingAssumptions(from)
  val definingAssumptionExps: InsertionOrderedSet[AnyDebugNode] = definingAssumptionExps(from)
  val declarations: InsertionOrderedSet[Decl] = declarations(from)
  val analysisLabels: InsertionOrderedSet[Term] = analysisLabels(from)
  val infeasibilityNodeId: Option[Int] = infeasibilityNodeId(from)
  val isPathMarkedInfeasible: Boolean = isPathMarkedInfeasible(from)

  lazy val assumptionsWithNodeIds: Seq[(Term, Option[Int])] = assumptionsWithNodeIds(from)
  lazy val branchConditionsWithNodeIds: Stack[(Term, Option[Int])] = branchConditionsWithNodeIds(from)

  def contains(assumption: Term): Boolean = contains(from, assumption)

  val conditionalized: Seq[Term] = conditionalized(from)
  lazy val conditionalizedExp: Seq[AnyDebugNode] = conditionalizedExp(from)

  def definitionsOnly(): RecordedPathConditions = {
    new DefaultRecordedPathConditions(from.map(_.definitionsOnly))
  }

  def quantified(quantifier: Quantifier,
                 qvars: Seq[Var],
                 triggers: Seq[Trigger],
                 name: String,
                 isGlobal: Boolean,
                 ignore: Term)
                : (Seq[Term], Seq[Quantification]) = {

    quantified(from, quantifier, qvars, triggers, name, isGlobal, ignore)
  }

  def quantifiedExp(quantifier: Quantifier,
                    qvars: Seq[ast.Exp],
                    tQvars: Seq[Var],
                    triggers: Seq[ast.Trigger],
                    tTriggers: Seq[Trigger],
                    name: String,
                    isGlobal: Boolean,
                    ignore: Term)
                    : (InsertionOrderedSet[AnyDebugNode], InsertionOrderedSet[AnyDebugNode]) = {
    quantifiedExp(from, quantifier, qvars, tQvars, triggers, tTriggers, name, isGlobal, ignore)
  }
}

private[decider] class LayeredPathConditionStack
    extends LayeredPathConditionStackLike
       with PathConditionStack
       with Cloneable {

  /* private */ var layers: Stack[PathConditionStackLayer] = Stack.empty
  private var markToLength: Map[Mark, Int] = Map.empty
  private var scopeMarks: List[Mark] = List.empty
  private var markCounter = new Counter(0)

  /* Set of assumptions across all layers. Maintained separately to improve performance. */
  private var allAssumptions = InsertionOrderedSet.empty[Term]

  pushScope() /* Create an initial layer on the stack */

  def setCurrentBranchCondition(condition: Term, conditionExp: (ast.Exp, Option[ast.Exp])): Unit = {
    /* TODO: Split condition into top-level conjuncts as well? */

    layers.head.branchCondition = condition
    layers.head.branchConditionExp = conditionExp
  }

  def markPathInfeasible(isInfeasible: Boolean): Unit = {
    layers.head.markPathInfeasible(isInfeasible)
  }

  def isPathMarkedInfeasible: Boolean = {
    layers.exists(_.isPathMarkedInfeasible)
  }

  def setCurrentInfeasibilityNode(node: Option[Int]): Unit = {
    layers.head.setInfeasibilityNodeId(node)
  }

  def startDebugSubExp(): Unit = {
    layers.head.startDebugSubExp()
  }

  def finishDebugSubExp(description: String): Unit = {
    layers.head.finishDebugSubExp(description)
  }

  def addDebugNode(e: AnyDebugNode): Unit = {
    layers.head.addDebugExp(e)
  }

  def addNonGlobalDebugExp(assumptionDebugExp: DebugExp) : Unit = {
    layers.head.addNonGlobalDebugExp(assumptionDebugExp)
  }

  def addGlobalDebugExp(assumptionDebugExp: DebugExp): Unit = {
    layers.head.addGlobalDebugExp(assumptionDebugExp)
  }

  def add(assumption: Term, nodeId: Option[Int]): Unit = {
    /* TODO: Would be cleaner to not add assumptions that are already set as branch conditions */

    val tlcs = assumption.topLevelConjuncts

    tlcs foreach (layers.head.add(_, nodeId))
    layers.head.recordBranchConditionNodeId(assumption, nodeId)
    allAssumptions ++= tlcs
  }

  def addDefinition(assumption: Term, nodeId: Option[Int]): Unit = {
    /* TODO: Would be cleaner to not add assumptions that are already set as branch conditions */

    val tlcs = assumption.topLevelConjuncts

    tlcs foreach (layers.head.addDefinition(_, nodeId))
    allAssumptions ++= tlcs
  }

  def add(declaration: Decl): Unit = {
    layers.head.add(declaration)
  }

  def addAnalysisLabel(assumption: Term, nodeId: Option[Int]): Unit = {
    layers.head.addAnalysisLabel(assumption, nodeId)
  }

  def pushScope(): Unit = {
    val scopeMark = pushLayer()
    scopeMarks = scopeMark :: scopeMarks
  }

  def popScope(): Unit = {
    val scopeMark = scopeMarks.head
    scopeMarks = scopeMarks.tail

    popLayersAndRemoveMark(scopeMark)
  }

  private def pushLayer(): Mark = {
    val mark = markCounter.next()

    markToLength += (mark -> layers.length)

    val debugExpStackTmp = if (layers.nonEmpty && Verifier.config.enableDebugging()) layers.head.debugExpStack else Stack.empty

    layers = new PathConditionStackLayer() +: layers

    layers.head.debugExpStack = debugExpStackTmp
    if (debugExpStackTmp.nonEmpty) layers.head.inheritedDebugExps = InsertionOrderedSet(debugExpStackTmp.flatten)
    mark
  }

  def popUntilMark(mark: Mark): Unit = {
    assert(markToLength.contains(mark), "Cannot pop unknown mark")
    popLayersAndRemoveMark(mark)
  }

  private def popLayersAndRemoveMark(mark: Mark): Unit = {
    val targetLength = markToLength(mark)
    val dropLength = layers.length - targetLength

    markToLength = markToLength - mark

//    /* Remove marks pointing to popped layers (including mark itself) */
//    markToLength = markToLength filter (_._2 < targetLength)
//      /* TODO: Performance? Do lazily, e.g. when isEmpty is called? */

    var i = 0
    layers =
      layers.dropWhile(layer => {
        i += 1
        allAssumptions --= layer.assumptions
        i < dropLength
        /* If i < dropLength is false, the current - and last-to-drop - layer won't be
         * dropped, but its assumptions have already been removed from allAssumptions.
         * Subsequently taking the tail of the remaining layers results in also
         * dropping the last layer that needs to be dropped.
         */
      }).tail
  }

  def branchConditions: Stack[Term] = layers.flatMap(_.branchCondition)

  override def branchConditionExps: Stack[(ast.Exp, Option[ast.Exp])] = layers.flatMap(_.branchConditionExp)

  def assumptions: InsertionOrderedSet[Term] = allAssumptions

  def assumptionExps: InsertionOrderedSet[AnyDebugNode] = assumptionExps(layers)

  override def definingAssumptionExps: InsertionOrderedSet[AnyDebugNode] = InsertionOrderedSet(layers.flatMap(_.globalDefiningAssumptionDebugExps) ++ layers.flatMap(_.nonGlobalDefiningAssumptionDebugExps))

  def declarations: InsertionOrderedSet[Decl] =
    InsertionOrderedSet(layers.flatMap(_.declarations)) // Note: Performance?

  def analysisLabels: InsertionOrderedSet[Term] = InsertionOrderedSet(layers.flatMap(_.analysisLabels))

  override def infeasibilityNodeId: Option[Mark] = layers.flatMap(_.infeasibilityNodeId).headOption

  def assumptionsWithNodeIds: Seq[(Term, Option[Int])] = assumptionsWithNodeIds(layers)

  def branchConditionsWithNodeIds: Stack[(Term, Option[Int])] = branchConditionsWithNodeIds(layers)

  def definingAssumptions: InsertionOrderedSet[Term] =
    InsertionOrderedSet(layers.flatMap(_.globalDefiningAssumptions) ++ layers.flatMap(_.nonGlobalDefiningAssumptions)) // Note: Performance?

  def contains(assumption: Term): Boolean = allAssumptions.contains(assumption)

  def conditionalized: Seq[Term] = conditionalized(layers)

  def conditionalizedExp: Seq[AnyDebugNode] = conditionalizedExp(layers)

  def quantified(quantifier: Quantifier,
                 qvars: Seq[Var],
                 triggers: Seq[Trigger],
                 name: String,
                 isGlobal: Boolean,
                 ignore: Term)
                : (Seq[Term], Seq[Quantification]) = {
    quantified(layers, quantifier, qvars, triggers, name, isGlobal, ignore)
  }

  def quantifiedExp(quantifier: Quantifier,
                    qvars: Seq[ast.Exp],
                    tQvars: Seq[Var],
                    triggers: Seq[ast.Trigger],
                    tTriggers: Seq[Trigger],
                    name: String,
                    isGlobal: Boolean,
                    ignore: Term)
                    : (InsertionOrderedSet[AnyDebugNode], InsertionOrderedSet[AnyDebugNode]) = {
    quantifiedExp(layers, quantifier, qvars, tQvars, triggers, tTriggers, name, isGlobal, ignore)
  }

  def mark(): Mark = pushLayer()

  def after(mark: Mark): RecordedPathConditions = {
    val afterLength = layers.length - markToLength(mark)
    val afterLayers = layers.take(afterLength)

    new DefaultRecordedPathConditions(afterLayers)
  }

  def isEmpty: Boolean = (
       layers.forall(_.branchCondition.isEmpty)
    && allAssumptions.isEmpty
    && (markToLength.keySet -- scopeMarks).isEmpty)

  override def duplicate(): LayeredPathConditionStack = {
    /* Attention: The original and its clone must not share any mutable data! */

    val clonedStack = new LayeredPathConditionStack

    /* Sharing immutable data is safe */
    clonedStack.allAssumptions = allAssumptions
    clonedStack.markToLength = markToLength
    clonedStack.scopeMarks = scopeMarks

    /* Mutable data is cloned */
    clonedStack.markCounter = markCounter.clone()
    clonedStack.layers = layers map (_.clone().asInstanceOf[PathConditionStackLayer])

    clonedStack
  }

  override def definitionsOnly: RecordedPathConditions = {
    val result = duplicate()
    result.layers = layers map (_.definitionsOnly())
    result.allAssumptions = InsertionOrderedSet(layers.flatMap(_.globalDefiningAssumptions) ++
      layers.flatMap(_.nonGlobalDefiningAssumptions))
    result
  }

  override def toString: String =  {
    val sb = new StringBuilder(s"${this.getClass.getSimpleName}:\n")
    val sep = s" ${"-" * 10}\n"

    sb.append(sep)

    sb.append(s"  height: ${layers.length}\n")
    sb.append(s"  allAssumptions:\n")
    for (assumption <- allAssumptions) {
      sb.append(s"    $assumption\n")
    }

    sb.append(sep)

    for (layer <- layers) {
      sb.append(s"  branch condition: ${layer.branchCondition}\n")
      sb.append( "  assumptions:\n")
      for (assumption <- layer.assumptions) {
        sb.append(s"    $assumption\n")
      }
    }

    sb.append(sep)

    val marks = markToLength.keySet -- scopeMarks
    sb.append("  marks:\n")
    marks foreach (m => {
      sb.append(s"    $m -> ${markToLength(m)} (${scopeMarks.contains(m)})\n")
    })

    sb.result()
  }
}

object PathConditions {
  def isGlobal(assumption: Term): Boolean = {
    assumption match {
      case quantification: Quantification => quantification.isGlobal
      case _: IsReadPermVar => true
      case hd: HasDomain => hd.isGlobal
      case hd: HasPredicateDomain => hd.isGlobal
      case _ => false
    }
  }
}
