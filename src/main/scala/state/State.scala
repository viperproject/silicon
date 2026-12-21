// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

package viper.silicon.state

import viper.silicon.Config.JoinMode
import viper.silicon.Config.JoinMode.JoinMode
import viper.silver.ast
import viper.silver.cfg.silver.SilverCfg
import viper.silicon.common.Mergeable
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.decider.{PathConditionStack, RecordedPathConditions}
import viper.silicon.dependencyAnalysis.AnalysisInfos
import viper.silicon.state.State.{DebugOldHeaps, OldHeaps, TemporaryRecord}
import viper.silicon.state.chunks.{BasicMaskHeapChunk, Chunk, GeneralChunk, MagicWandIdentifier}
import viper.silicon.state.terms.predef.`?r`
import viper.silicon.state.terms.{And, Ite, Term, Var}
import viper.silicon.supporters.PredicateData
import viper.silicon.supporters.functions.{FunctionData, FunctionRecorder, NoopFunctionRecorder}
import viper.silicon.utils.ast.BigAnd
import viper.silicon.verifier.Verifier
import viper.silicon.{Map, SiliconRunner, Stack}
import viper.silver.utility.Sanitizer

final case class State(g: Store = Store(),
                       h: Heap = Heap(),
                       program: ast.Program,
                       currentMember: Option[ast.Member],
                       currentBlock: Option[(String, Integer)], // (block label, path id)
                       predicateData: Map[String, PredicateData],
                       functionData: Map[String, FunctionData],
                       oldHeaps: OldHeaps = Map.empty,
                       debugOldHeaps: DebugOldHeaps = Map.empty,
                       temporaryHeapRecord: Option[TemporaryRecord] = None,

                       parallelizeBranches: Boolean = false,

                       recordVisited: Boolean = false,
                       visited: List[ast.Predicate] = Nil, /* TODO: Use a multiset instead of a list */

                       methodCfg: SilverCfg = null,
                       invariantContexts: Stack[Heap] = Stack.empty,

                       constrainableARPs: InsertionOrderedSet[Var] = InsertionOrderedSet.empty,
                       quantifiedVariables: Stack[(Var, Option[ast.AbstractLocalVar])] = Nil,
                       packagingWandSnapshots: Stack[(Var, Option[ast.AbstractLocalVar])] = Nil,
                       retrying: Boolean = false,
                       underJoin: Boolean = false,
                       functionRecorder: FunctionRecorder = NoopFunctionRecorder,
                       conservingSnapshotGeneration: Boolean = false,
                       recordPossibleTriggers: Boolean = false,
                       possibleTriggers: Map[ast.Exp, Term] = Map(),

                       triggerExp: Boolean = false,

                       partiallyConsumedHeap: Option[Heap] = None,
                       permissionScalingFactor: Term = terms.FullPerm,
                       permissionScalingFactorExp: Option[ast.Exp] = if (Verifier.config.enableDebugging()) Some(ast.FullPerm()()) else None,
                       isEvalInOld: Boolean = false,

                       reserveHeaps: Stack[Heap] = Nil,
                       reserveCfgs: Stack[SilverCfg] = Stack(),
                       exhaleExt: Boolean = false,
                       isInPackage: Boolean = false,

                       ssCache: SsCache = Map.empty,
                       assertReadAccessOnly: Boolean = false,

                       qpFields: InsertionOrderedSet[ast.Field] = InsertionOrderedSet.empty,
                       qpPredicates: InsertionOrderedSet[ast.Predicate] = InsertionOrderedSet.empty,
                       qpMagicWands: InsertionOrderedSet[MagicWandIdentifier] = InsertionOrderedSet.empty,
                       permLocations: InsertionOrderedSet[ast.Location] = InsertionOrderedSet.empty,
                       smCache: SnapshotMapCache = SnapshotMapCache.empty,
                       pmCache: PmCache = Map.empty,
                       smDomainNeeded: Boolean = false,
                       qpTag: Option[Int] = None,
                       /* TODO: Isn't this data stable, i.e. fully known after a preprocessing step? If so, move it to the appropriate supporter. */
                       predicateSnapMap: Map[String, terms.Sort] = Map.empty,
                       predicateFormalVarMap: Map[String, Seq[terms.Var]] = Map.empty,
                       retryLevel: Int = 0,
                       /* ast.Field, ast.Predicate, or MagicWandIdentifier */
                       heapDependentTriggers: InsertionOrderedSet[Any] = InsertionOrderedSet.empty,
                       moreCompleteExhale: Boolean = false,
                       moreCompleteExhaleQP: Boolean = false,
                       moreJoins: JoinMode = JoinMode.Off)
    extends Mergeable[State] {

  val isMethodVerification: Boolean = {
    // currentMember being None means we're verifying a CFG; this should behave like verifying a method.
    currentMember.isEmpty || currentMember.get.isInstanceOf[ast.Method]
  }

  def isUsedAsTrigger(res: ast.Resource): Boolean = {
    val identifier = res match {
      case mw: ast.MagicWand => MagicWandIdentifier(mw, program)
      case _ => res
    }
    heapDependentTriggers.contains(identifier)
  }

  def isQuantifiedResource(res: ast.Resource): Boolean = {
    res match {
      case f: ast.Field => qpFields.contains(f)
      case p: ast.Predicate => qpPredicates.contains(p)
      case mw: ast.MagicWand => qpMagicWands.contains(MagicWandIdentifier(mw, program))
    }
  }

  def getFormalArgVars(res: ast.Resource, v: Verifier): Seq[Var] = {
    res match {
      case _: ast.Field => Seq(`?r`)
      case p: ast.Predicate => predicateFormalVarMap(p.name)
      case w: ast.MagicWand =>
        val bodyVars = w.subexpressionsToEvaluate(program)
        bodyVars.indices.toList.map(i => Var(Identifier(s"x$i"), v.symbolConverter.toSort(bodyVars(i).typ), false))
    }
  }

  def getFormalArgDecls(res: ast.Resource): Seq[ast.LocalVarDecl] = {
    res match {
      case _: ast.Field => Seq(ast.LocalVarDecl("r", ast.Ref)())
      case p: ast.Predicate => p.formalArgs
      case w: ast.MagicWand =>
        val bodyVars = w.subexpressionsToEvaluate(program)
        bodyVars.indices.toList.map(i => ast.LocalVarDecl(s"x$i", bodyVars(i).typ)())
    }
  }

  val mayAssumeUpperBounds: Boolean = {
    currentMember.isEmpty || !currentMember.get.isInstanceOf[ast.Function] || Verifier.config.respectFunctionPrePermAmounts()
  }

  def setCurrentBlock(b: (String, Integer)) = copy(currentBlock = Some(b))

  val isLastRetry: Boolean = retryLevel == 0

  val isRecordingHeaps: Boolean = temporaryHeapRecord.isDefined

  def incCycleCounter(m: ast.Predicate) =
    if (recordVisited) copy(visited = m :: visited)
    else this

  def decCycleCounter(m: ast.Member) =
    if (recordVisited) {
      require(visited.contains(m))

      val (ms, others) = visited.partition(_ == m)
      copy(visited = ms.tail ::: others)
    }
  else
    this

  def cycles(m: ast.Member) = visited.count(_ == m)

  def setConstrainable(arps: Iterable[Var], constrainable: Boolean) = {
    val newConstrainableARPs =
      if (constrainable) constrainableARPs ++ arps
      else constrainableARPs -- arps

    copy(constrainableARPs = newConstrainableARPs)
  }

  def scalePermissionFactor(p: Term, exp: Option[ast.Exp]) =
    copy(permissionScalingFactor = terms.PermTimes(p, permissionScalingFactor),
      permissionScalingFactorExp = permissionScalingFactorExp.map(psf => ast.PermMul(exp.get, psf)(exp.get.pos, exp.get.info, exp.get.errT)))

  def merge(other: State): State =
    State.merge(this, other)

  def preserveAfterLocalEvaluation(post: State): State =
    State.preserveAfterLocalEvaluation(this, post)

  /* When recording for a function axiom, snapshot maps created inside a quantifier are parameterised by
   * all quantified variables in scope, even those that do not occur in the summarised chunks. Their
   * definitions can then be emitted, in the axiom, under a quantifier over these variables, guarded by
   * the branch conditions under which they were recorded, and triggered by the snapshot map
   * applications that occur in the translated quantifier body (see Silicon issue #1039). */
  def recordsForFunction: Boolean = functionRecorder != NoopFunctionRecorder

  def functionRecorderQuantifiedVariables(): Seq[(Var, Option[ast.AbstractLocalVar])] =
    functionRecorder.arguments.fold(Seq.empty[(Var, Option[ast.AbstractLocalVar])])(d => d)

  def relevantQuantifiedVariables(filterPredicate: Var => Boolean): Seq[(Var, Option[ast.AbstractLocalVar])] = (
       functionRecorderQuantifiedVariables() ++ packagingWandSnapshots.filter(x => filterPredicate(x._1))
    ++ quantifiedVariables.filter(x => filterPredicate(x._1))
  )

  def relevantQuantifiedVariables(occurringIn: Seq[Term]): Seq[(Var, Option[ast.AbstractLocalVar])] =
    relevantQuantifiedVariables(x => occurringIn.exists(_.contains(x)))


  def substituteVarsInExp(e : ast.Exp): ast.Exp = {
    val varMapping = g.expValues.map { case (localVar, finalExp) => localVar.name -> finalExp}
    Sanitizer.replaceFreeVariablesInExpression(e, varMapping.map(vm => vm._1 -> vm._2.get), Set())
  }

  // Unlike the filtered overload (used for inverse functions), this also includes packagingWandSnapshots.
  lazy val relevantQuantifiedVariables: Seq[(Var, Option[ast.AbstractLocalVar])] =
    functionRecorderQuantifiedVariables() ++ packagingWandSnapshots ++ quantifiedVariables

  override val toString = s"${this.getClass.getSimpleName}(...)"
}

sealed trait HeapCause
case object InhalePre extends HeapCause
case object ExhalePost extends HeapCause
case object InhaleInv extends HeapCause
case object ExhaleInv extends HeapCause
case object StateMerge extends HeapCause
case object CreateLabel extends HeapCause
case object StateConsolidation extends HeapCause
case class ExecStmt(stmt: ast.Stmt) extends HeapCause
case class EvalExp(exp: ast.Exp) extends HeapCause

case class HeapRecord(heap: Heap,
                      parentLabel: String,
                      cause: HeapCause,
                      branchConds: Seq[(ast.Exp, Term)],
                      intermediateHeaps: Map[String, IntermediateHeapRecord])

case class IntermediateHeapRecord(heap: Heap,
                                  intermediateCause: Option[HeapCause],
                                  newBranchConds: Seq[(ast.Exp, Term)])

object State {
  type OldHeaps = Map[String, Heap]
  type DebugOldHeaps = Map[String, HeapRecord]
  type TemporaryRecord = (String, HeapCause, PathConditionStack, Map[String, IntermediateHeapRecord])

  val OldHeaps = Map

  def merge(s1: State, s2: State): State = {
    s1 match {
      /* Decompose state s1 */
      case State(g1, h1, program, member,
                 block,
                 predicateData,
                 functionData,
                 oldHeaps1,
                 debugOldHeaps1,
                 temporaryHeapRecord1,
                 parallelizeBranches1,
                 recordVisited1, visited1,
                 methodCfg1, invariantContexts1,
                 constrainableARPs1,
                 quantifiedVariables1,
                 packagingWandSnapshots1,
                 retrying1,
                 underJoin1,
                 functionRecorder1,
                 conservingSnapshotGeneration1,
                 recordPossibleTriggers1, possibleTriggers1,
                 triggerExp1,
                 partiallyConsumedHeap1,
                 permissionScalingFactor1, permissionScalingFactorExp1, isEvalInOld,
                 reserveHeaps1, reserveCfgs1, exhaleExt1, isInPackage1,
                 ssCache1, assertReadAccessOnly1,
                 qpFields1, qpPredicates1, qpMagicWands1, permResources1, smCache1, pmCache1, smDomainNeeded1, qpTag1,
                 predicateSnapMap1, predicateFormalVarMap1, retryLevel, useHeapTriggers,
                 moreCompleteExhale, moreCompleteExhaleQP, moreJoins) =>

        /* Decompose state s2: most values must match those of s1 */
        s2 match {
          case State(`g1`, `h1`,
                     `program`, `member`,
                     `block`,
                     `predicateData`, `functionData`,
                     oldHeaps2,
                     debugOldHeaps2,
                     temporaryHeapRecord2,
                     `parallelizeBranches1`,
                     `recordVisited1`, `visited1`,
                     `methodCfg1`, `invariantContexts1`,
                     constrainableARPs2,
                     quantifiedVariables2,
                     packagingWandSnapshots2,
                     `retrying1`,
                     `underJoin1`,
                     functionRecorder2,
                     `conservingSnapshotGeneration1`,
                     `recordPossibleTriggers1`, possibleTriggers2,
                     triggerExp2,
                     `partiallyConsumedHeap1`,
                     `permissionScalingFactor1`, `permissionScalingFactorExp1`, `isEvalInOld`,
                     `reserveHeaps1`, `reserveCfgs1`, `exhaleExt1`,`isInPackage1`,
                     ssCache2, `assertReadAccessOnly1`,
                     `qpFields1`, `qpPredicates1`, `qpMagicWands1`, `permResources1`, smCache2, pmCache2, `smDomainNeeded1`, qpTag1,
                     `predicateSnapMap1`, `predicateFormalVarMap1`, `retryLevel`, `useHeapTriggers`,
                     moreCompleteExhale2, moreCompleteExhaleQP2, `moreJoins`) =>

            val oldHeaps3 = oldHeaps1 ++ oldHeaps2
            val debugOldHeaps3 = mergeMaps(debugOldHeaps1, (), debugOldHeaps2, ())(
              (record, _) => Some(record))(
              (record1, _, record2, _) =>
                Some(record1.copy(intermediateHeaps = record1.intermediateHeaps ++ record2.intermediateHeaps))
            )
            val temporaryHeapRecord3 = (temporaryHeapRecord1, temporaryHeapRecord2) match {
              case (Some((label1, cause1, pcs1, heaps1)), Some((label2, cause2, _, heaps2))) =>
                if (label1 == label2 && cause1 == cause2) Some(label1, cause1, pcs1, heaps1 ++ heaps2) else {
                  // This case should not occur if heaps have been recorded correctly
                  SiliconRunner.logger.warn(s"Attempted to merge states with different temporary heap records: $label1 and $label2")
                  None
                }
              case (Some(tmp1), None) => Some(tmp1)
              case (None, Some(tmp2)) => Some(tmp2)
              case (None, None) => None
            }
            val functionRecorder3 = functionRecorder1.merge(functionRecorder2)
            val triggerExp3 = triggerExp1 && triggerExp2
            val possibleTriggers3 = possibleTriggers1 ++ possibleTriggers2
            val constrainableARPs3 = constrainableARPs1 ++ constrainableARPs2
            val quantifiedVariables3 = (quantifiedVariables1 ++ quantifiedVariables2).distinct
            val packagingWandSnapshots3 = (packagingWandSnapshots1 ++ packagingWandSnapshots2).distinct

            val smCache3 = smCache1.union(smCache2)
            val pmCache3 = pmCache1 ++ pmCache2

            val ssCache3 = ssCache1 ++ ssCache2
            val moreCompleteExhale3 = moreCompleteExhale || moreCompleteExhale2
            val moreCompleteExhaleQP3 = moreCompleteExhaleQP || moreCompleteExhaleQP2

            s1.copy(oldHeaps = oldHeaps3,
                    debugOldHeaps = debugOldHeaps3,
                    temporaryHeapRecord = temporaryHeapRecord3,
                    functionRecorder = functionRecorder3,
                    possibleTriggers = possibleTriggers3,
                    triggerExp = triggerExp3,
                    constrainableARPs = constrainableARPs3,
                    quantifiedVariables = quantifiedVariables3,
                    packagingWandSnapshots = packagingWandSnapshots3,
                    ssCache = ssCache3,
                    smCache = smCache3,
                    pmCache = pmCache3,
                    moreCompleteExhale = moreCompleteExhale3,
                    moreCompleteExhaleQP = moreCompleteExhaleQP3)

          case _ =>
            println(s1.possibleTriggers.toString() + s2.possibleTriggers.toString())
            val err = new StringBuilder()
            for (ix <- 0 until s1.productArity) {
              val e1 = s1.productElement(ix)
              val e2 = s2.productElement(ix)
              if (e1 != e2) {
                err ++= s"\n- Field index ${s1.productElementName(ix)} not equal."
              }
            }
            sys.error(s"State merging failed: unexpected mismatch between symbolic states: $err")
      }
    }
  }

  // Lists all fields which do not match in two states.
  private def generateStateMismatchErrorMessage(s1: State, s2: State): Nothing = {
    val err = new StringBuilder()
    for (ix <- 0 until s1.productArity) yield {
      val e1 = s1.productElement(ix)
      val e2 = s2.productElement(ix)
      if (e1 != e2) {
        err ++= s"\n\tField index ${s1.productElementName(ix)} not equal"
        err ++= s"\n\t\t state1: $e1"
        err ++= s"\n\t\t state2: $e2"

      }
    }
    sys.error(s"State merging failed: unexpected mismatch between symbolic states: $err")
  }

  // Merges two maps based on fOnce, if entry only exists in one map,
  // and fTwice if entry exists in both maps.
  // Used to merge the Store.
  private def mergeMaps[K, V, D](map1: Map[K, V], data1: D, map2: Map[K, V], data2: D)
                                (fOnce: (V, D) => Option[V])
                                (fTwice: (V, D, V, D) => Option[V])
                                : Map[K, V] = {

    map1.flatMap({ case (k, v1) =>
      (map2.get(k) match {
        case Some(v2) => fTwice(v1, data1, v2, data2)
        case None => fOnce(v1, data1)
      }).map(v => (k, v))
    }) ++ map2.flatMap({ case (k, v2) =>
      (map1.get(k) match {
        case Some(_) => None // Already considered in first case: Some(fTwice(v1, c1, v2, c2))
        case None => fOnce(v2, data2)
      }).map(v => (k, v))
    })
  }

  // Puts a collection of chunks under a condition.
  private def conditionalizeChunks(h: Iterable[Chunk], cond: Term, condExp: Option[ast.Exp], v: Verifier,
      analysisInfos: AnalysisInfos): Iterable[Chunk] = {
    h map (c => {
      c match {
        case c: GeneralChunk => v.chunkFactory.applyCondition(c, cond, condExp, analysisInfos.forChunk)
        case _ => sys.error("Chunk type not conditionalizable.")
      }
    })
  }

  // Puts a heap under a condition.
  private def conditionalizeHeap(h: Heap, cond: Term, condExp: Option[ast.Exp], v: Verifier, analysisInfos: AnalysisInfos): Heap = {
    Heap(conditionalizeChunks(h.values, cond, condExp, v, analysisInfos))
  }

  // Merges two heaps together, by putting h1 under condition cond1,
  // and h2 under cond2.
  // Assumes that cond1 is the negation of cond2.
  def mergeHeap(h1: Heap, cond1: Term, cond1Exp: Option[ast.Exp], h2: Heap, cond2: Term, cond2Exp: Option[ast.Exp], v: Verifier,
      analysisInfos: AnalysisInfos): Heap = {
    val (maskChunks1, generalChunks1) = h1.values.partition(_.isInstanceOf[BasicMaskHeapChunk])
    val (maskChunks2, generalChunks2) = h2.values.partition(_.isInstanceOf[BasicMaskHeapChunk])

    val (unconditionalHeapChunks, h1HeapChunksToConditionalize) = generalChunks1.partition(c1 => generalChunks2.exists(_ == c1))
    val h2HeapChunksToConditionalize = generalChunks2.filter(c2 => !unconditionalHeapChunks.exists(_ == c2))
    val h1ConditionalizedHeapChunks = conditionalizeChunks(h1HeapChunksToConditionalize, cond1, cond1Exp, v, analysisInfos)
    val h2ConditionalizedHeapChunks = conditionalizeChunks(h2HeapChunksToConditionalize, cond2, cond2Exp, v, analysisInfos)
    val generalResult = Heap(unconditionalHeapChunks) + Heap(h1ConditionalizedHeapChunks) + Heap(h2ConditionalizedHeapChunks)

    val map1 = maskChunks1.collect { case c: BasicMaskHeapChunk => (c.resourceID, c.resource) -> c }.toMap
    val map2 = maskChunks2.collect { case c: BasicMaskHeapChunk => (c.resourceID, c.resource) -> c }.toMap
    val mergedMaskChunks = (map1.keySet ++ map2.keySet).map { key =>
      (map1.get(key), map2.get(key)) match {
        case (Some(c1), Some(c2)) if c1 == c2 => c1
        case (Some(c1), Some(c2)) => c1.copy(Ite(cond1, c1.mask, c2.mask), Ite(cond1, c1.heap, c2.heap))
        case (Some(c1), None) => c1
        case (None, Some(c2)) => c2
        case _ => sys.error("unreachable")
      }
    }

    generalResult + Heap(mergedMaskChunks)
  }

  def merge(s1: State, pc1: RecordedPathConditions, s2: State, pc2: RecordedPathConditions, v: Verifier, analysisInfos: AnalysisInfos): State = {
    val withExp = Verifier.config.enableDebugging()
    val conditions1 = And(pc1.branchConditions)
    val conditions1Exp = if (withExp) Some(BigAnd(pc1.branchConditionExps.map(_._2.get))) else None
    val conditions2 = And(pc2.branchConditions)
    val conditions2Exp = if (withExp) Some(BigAnd(pc2.branchConditionExps.map(_._2.get))) else None

    merge(s1, conditions1, conditions1Exp, s2, conditions2, conditions2Exp, v, analysisInfos)
  }

  // Merges two states, by putting s1 under condition conditions1 and s2 under conditions2.
  // Assumes that conditions1 and conditions2 are mutually exclusive.
  def merge(s1: State, conditions1: Term, conditions1Exp: Option[ast.Exp],
            s2: State, conditions2: Term, conditions2Exp: Option[ast.Exp], v: Verifier, analysisInfos: AnalysisInfos): State = {
    s1 match {
      /* Decompose state s1 */
      case State(g1, h1, program, member,
      block,
      predicateData, functionData,
      oldHeaps1,
      debugOldHeaps1,
      temporaryHeapRecord1,
      parallelizeBranches1,
      recordVisited1, visited1,
      methodCfg1, invariantContexts1,
      constrainableARPs1,
      quantifiedVariables1,
      packagingWandSnapshots1,
      retrying1,
      underJoin1,
      functionRecorder1,
      conservingSnapshotGeneration1,
      recordPossibleTriggers1, possibleTriggers1,
      triggerExp1,
      partiallyConsumedHeap1,
      permissionScalingFactor1, permissionScalingFactorExp1, isEvalInOld,
      reserveHeaps1, reserveCfgs1, exhaleExt1, isInPackage1,
      ssCache1, assertReadAccessOnly1,
      qpFields1, qpPredicates1, qpMagicWands1, permResources1, smCache1, pmCache1, smDomainNeeded1, qpTag1,
      predicateSnapMap1, predicateFormalVarMap1, retryLevel, useHeapTriggers,
      moreCompleteExhale, moreCompleteExhaleQP, moreJoins) =>

        /* Decompose state s2: most values must match those of s1 */
        s2 match {
          case State(g2, h2, `program`, `member`,
          `block`,
          `predicateData`, `functionData`,
          oldHeaps2,
          debugOldHeaps2,
          temporaryHeapRecord2,
          `parallelizeBranches1`,
          `recordVisited1`, `visited1`,
          `methodCfg1`, invariantContexts2,
          constrainableARPs2,
          `quantifiedVariables1`,
          `packagingWandSnapshots1`,
          `retrying1`,
          `underJoin1`,
          functionRecorder2,
          `conservingSnapshotGeneration1`,
          `recordPossibleTriggers1`, possibleTriggers2,
          triggerExp2,
          partiallyConsumedHeap2,
          `permissionScalingFactor1`, `permissionScalingFactorExp1`, `isEvalInOld`,
          reserveHeaps2, `reserveCfgs1`, `exhaleExt1`,`isInPackage1`,
          ssCache2, `assertReadAccessOnly1`,
          `qpFields1`, `qpPredicates1`, `qpMagicWands1`, `permResources1`, smCache2, pmCache2, smDomainNeeded2, qpTag1,
          `predicateSnapMap1`, `predicateFormalVarMap1`, `retryLevel`, `useHeapTriggers`,
          moreCompleteExhale2, moreCompleteExhaleQP2, `moreJoins`) =>

            val debugOldHeaps3 = mergeMaps(debugOldHeaps1, (), debugOldHeaps2, ())(
              (record, _) => Some(record))(
              (record1, _, record2, _) =>
                Some(record1.copy(intermediateHeaps = record1.intermediateHeaps ++ record2.intermediateHeaps))
              )
            val temporaryHeapRecord3 = (temporaryHeapRecord1, temporaryHeapRecord2) match {
              case (Some((label1, cause1, pcs1, heaps1)), Some((label2, cause2, _, heaps2))) =>
                if (label1 == label2 && cause1 == cause2) Some(label1, cause1, pcs1, heaps1 ++ heaps2) else {
                  // This case should not occur if heaps have been recorded correctly
                  SiliconRunner.logger.warn(s"Attempted to merge states with different temporary heap records: $label1 and $label2")
                  None
                }
              case (Some(tmp1), None) => Some(tmp1)
              case (None, Some(tmp2)) => Some(tmp2)
              case (None, None) => None
            }
            val functionRecorder3 = functionRecorder1.merge(functionRecorder2)
            val triggerExp3 = triggerExp1 && triggerExp2
            val possibleTriggers3 = possibleTriggers1 ++ possibleTriggers2
            val constrainableARPs3 = constrainableARPs1 ++ constrainableARPs2

            val smDomainNeeded3 = smDomainNeeded1 || smDomainNeeded2

            val mergeStore = (g1: Store, g2: Store) => {
              Store(mergeMaps(g1.values, (conditions1, conditions1Exp), g2.values, (conditions2, conditions2Exp))
              ((_, _) => {
                // If store entry is only on one branch, we can safely discard it.
                None
              })
              ((v1, cond1, v2, cond2) => {
                if (v1._1 == v2._1) {
                  // Trivial: Both entries are the same.
                  Some(v1)
                } else {
                  assert(v1._1.sort == v2._1.sort)
                  Some((Ite(cond1._1, v1._1, v2._1), cond1._2.map(c1 => ast.CondExp(c1, v1._2.get, v2._2.get)())))
                }
              }))
            }

            val g3 = mergeStore(g1, g2)

            val h3 = mergeHeap(h1, conditions1, conditions1Exp, h2, conditions2, conditions2Exp, v, analysisInfos)

            val partiallyConsumedHeap3 = (partiallyConsumedHeap1, partiallyConsumedHeap2) match {
              case (None, None) => None
              case (Some(pch1), None) => Some(conditionalizeHeap(pch1, conditions1, conditions1Exp, v, analysisInfos))
              case (None, Some(pch2)) => Some(conditionalizeHeap(pch2, conditions2, conditions2Exp, v, analysisInfos))
              case (Some(pch1), Some(pch2)) => Some(mergeHeap(
                pch1, conditions1, conditions1Exp,
                pch2, conditions2, conditions2Exp,
                v,
                analysisInfos
              ))
            }

            val oldHeaps3 = Map.from(mergeMaps(oldHeaps1, (conditions1, conditions1Exp), oldHeaps2, (conditions2, conditions2Exp))
            ((_, _) => {
              None
            })
            ((heap1, cond1, heap2, cond2) => {
              Some(mergeHeap(heap1, cond1._1, cond1._2, heap2, cond2._1, cond2._2, v, analysisInfos))
            }))

            assert(invariantContexts1.length == invariantContexts2.length)
            val invariantContexts3 = invariantContexts1
              .zip(invariantContexts2)
              .map({case (h1, h2) => mergeHeap(h1, conditions1, conditions1Exp, h2, conditions2, conditions2Exp, v, analysisInfos)})

            assert(reserveHeaps1.length == reserveHeaps2.length)
            val reserveHeaps3 = reserveHeaps1
              .zip(reserveHeaps2)
              .map({case (h1, h2) => mergeHeap(h1, conditions1, conditions1Exp, h2, conditions2, conditions2Exp, v, analysisInfos)})

            val ssCache3 = ssCache1 ++ ssCache2
            val smCache3 = smCache1.union(smCache2)
            val pmCache3 = pmCache1 ++ pmCache2

            val s3 = s1.copy(functionRecorder = functionRecorder3,
                             possibleTriggers = possibleTriggers3,
                             triggerExp = triggerExp3,
                             constrainableARPs = constrainableARPs3,
                             ssCache = ssCache3,
                             smCache = smCache3,
                             pmCache = pmCache3,
                             g = g3,
                             h = h3,
                             oldHeaps = oldHeaps3,
                             debugOldHeaps = debugOldHeaps3,
                             temporaryHeapRecord = temporaryHeapRecord3,
                             partiallyConsumedHeap = partiallyConsumedHeap3,
                             smDomainNeeded = smDomainNeeded3,
                             invariantContexts = invariantContexts3,
                             reserveHeaps = reserveHeaps3)

            s3

            // Optionally, we could also do a state consolidation after each
            // state merging, but this has shown to decrease performance a bit.
            //val s4 = verifier.stateConsolidator.consolidate(s3, verifier)
            //s4

          case _ => {
            println("Error at new merge function:")
            generateStateMismatchErrorMessage(s1, s2)
          }
        }
    }
  }

  def preserveAfterLocalEvaluation(pre: State, post: State): State = {
    pre.copy(debugOldHeaps = post.debugOldHeaps,
             temporaryHeapRecord = post.temporaryHeapRecord,
             functionRecorder = post.functionRecorder,
             possibleTriggers = post.possibleTriggers,
             smCache = post.smCache.withoutLocalSnapshotMaps(pre.quantifiedVariables, post.quantifiedVariables),
             constrainableARPs = post.constrainableARPs)
  }

  def conflictFreeUnionOrAbort[K, V](m1: Map[K, V], m2: Map[K, V]): Map[K,V] =
    viper.silicon.utils.conflictFreeUnion(m1, m2) match {
      case (m3, conflicts) if conflicts.isEmpty => m3
      case _ => sys.error("Unexpected mismatch between contexts")
    }

  def merge[M <: Mergeable[M]](candidate1: Option[M], candidate2: Option[M]): Option[M] =
    (candidate1, candidate2) match {
      case (Some(m1), Some(m2)) => Some(m1.merge(m2))
      case (None, None) => None
      case _ => sys.error("Unexpected mismatch between contexts")
    }
}
