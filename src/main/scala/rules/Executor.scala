// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

package viper.silicon.rules

import viper.silicon.debugger.DebugExp
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.Config.JoinMode
import viper.silver.cfg.silver.SilverCfg
import viper.silver.cfg.silver.SilverCfg.{SilverBlock, SilverEdge}
import viper.silver.verifier.{CounterexampleTransformer, NullPartialVerificationError, PartialVerificationError}
import viper.silver.verifier.errors._
import viper.silver.reporter.{BlockReachedMessage, PathProcessedMessage}
import viper.silver.verifier.reasons._
import viper.silver.{ast, cfg}
import viper.silicon.decider.RecordedPathConditions
import viper.silicon.dependencyAnalysis.AnalysisInfos
import viper.silicon.interfaces._
import viper.silicon.logger.records.data.{CommentRecord, ConditionalEdgeRecord, ExecuteRecord, MethodCallRecord}
import viper.silicon.state._
import viper.silicon.state.chunks._
import viper.silicon.state.terms._
import viper.silicon.utils.ast.{BigAnd, extractPTypeFromExp, simplifyVariableName}
import viper.silicon.utils.{freshSnap, toSf}
import viper.silicon.verifier.Verifier
import viper.silver.cfg.{ConditionalEdge, StatementBlock}
import viper.silver.ast.{FalseLit, NoPosition}
import viper.silver.dependencyAnalysis._
import scala.annotation.unused
import java.util.concurrent.atomic.AtomicInteger

trait ExecutionRules extends SymbolicExecutionRules {
  def exec(s: State,
           cfg: SilverCfg,
           v: Verifier)
          (Q: (State, Verifier) => VerificationResult)
          : VerificationResult

  def exec(s: State, stmt: ast.Stmt, v: Verifier)
          (Q: (State, Verifier) => VerificationResult)
          : VerificationResult

  def execs(s: State, stmts: Seq[ast.Stmt], v: Verifier)
           (Q: (State, Verifier) => VerificationResult)
           : VerificationResult
}

object executor extends ExecutionRules {
  import consumer._
  import evaluator._
  import producer._
  private val pathIdGenerator = new AtomicInteger(0)
  private val pathComplete = collection.mutable.HashSet[Int]();

  def nextPathId(): Int = {
    pathIdGenerator.incrementAndGet()
  }

  private def follow(s: State, edge: SilverEdge, v: Verifier, joinPoint: Option[SilverBlock], pathId: Int)
                    (Q: (State, Verifier) => VerificationResult)
                    : VerificationResult = {


    joinPoint match {
      case Some(jp) if jp == edge.target =>
        // Join point reached, stop following edges.
        val s1 = handleOutEdge(s, edge, v)
        Q(s1, v)

      case _ => edge match {
        case ce: cfg.ConditionalEdge[ast.Stmt, ast.Exp] =>
          val condEdgeRecord = new ConditionalEdgeRecord(ce.condition, s, v.decider.pcs)
          val sepIdentifier = v.symbExLog.openScope(condEdgeRecord)
          val s1 = handleOutEdge(s, edge, v)
          val analysisInfos = v.decider.analysisHooks.enterNode(v.decider.defaultAnalysisInfos, ce.condition.info, ce.condition)
          eval(s1, ce.condition, IfFailed(ce.condition), v, analysisInfos)((s2, tCond, condNew, v1) =>
            /* Using branch(...) here ensures that the edge condition is recorded
             * as a branch condition on the pathcondition stack.
             */
            brancher.branch(s2.copy(parallelizeBranches = false), tCond, (ce.condition, condNew), v1, analysisInfos)(
              (s3, v3) =>
                exec(s3.copy(parallelizeBranches = s2.parallelizeBranches), ce.target, ce.kind, v3, joinPoint, pathId)((s4, v4) => {
                  v4.symbExLog.closeScope(sepIdentifier)
                  Q(s4, v4)
                }),
              (_, v3) => {
                v3.symbExLog.closeScope(sepIdentifier)
                Success()
              }))

        case ue: cfg.UnconditionalEdge[ast.Stmt, ast.Exp] =>
          val s1 = handleOutEdge(s, edge, v)
          exec(s1, ue.target, ue.kind, v, joinPoint, pathId)(Q)
      }
    }
  }

  def handleOutEdge(s: State, edge: SilverEdge, v: Verifier): State = {
    edge.kind match {
      case cfg.Kind.Out if !v.decider.isPathMarkedInfeasible =>
        val analysisInfos = v.decider.defaultAnalysisInfos
        val s1 = if (debugOn) v.startKeyHeap(s, "nil", StateMerge) else s
        val (fr1, h1) = v.stateConsolidator(s1).merge(s1.functionRecorder, s1, s1.h, s1.invariantContexts.head, v, analysisInfos)
        val s2 = s1.copy(functionRecorder = fr1, h = h1, invariantContexts = s1.invariantContexts.tail)
        if (debugOn) v.finishKeyHeap(s2) else s2
      case _ =>
        /* No need to do anything special. See also the handling of loop heads in exec below. */
        s
    }
  }

  private def follows(s: State,
                      edges: Seq[SilverEdge],
                      @unused pvef: ast.Exp => PartialVerificationError,
                      v: Verifier,
                      joinPoint: Option[SilverBlock],
                      pathId: Int)
                     (Q: (State, Verifier) => VerificationResult)
                     : VerificationResult = {

    // If joining branches is enabled, find join point if it exists.
    val jp: Option[SilverBlock] = if (s.moreJoins.id >= JoinMode.All.id) {
      edges.headOption.flatMap(edge => s.methodCfg.joinPoints.get(edge.source))
    } else {
      None
    }

    (edges, jp) match {
      case (Seq(), _) => Q(s, v)
      case (Seq(edge), _) => follow(s, edge, v, joinPoint, pathId)(Q)
      case (Seq(edge1, edge2), Some(newJoinPoint)) if
        (s.moreJoins.id >= JoinMode.All.id &&
          // Can't directly match type because of type erasure ...
          edge1.isInstanceOf[ConditionalEdge[ast.Stmt, ast.Exp]] &&
          edge2.isInstanceOf[ConditionalEdge[ast.Stmt, ast.Exp]] &&
          // We only join branches that originate from if statements
          // this is the case if the source is a statement block,
          // as opposed to a loop head block.
          edge1.source.isInstanceOf[StatementBlock[ast.Stmt, ast.Exp]] &&
          edge2.source.isInstanceOf[StatementBlock[ast.Stmt, ast.Exp]]) ||
          v.decider.isPathMarkedInfeasible =>

        val isPathMarkedInfeasibleBefore = v.decider.isPathMarkedInfeasible
        assert(edge1.source == edge2.source)

        val cedge1 = edge1.asInstanceOf[ConditionalEdge[ast.Stmt, ast.Exp]]
        val cedge2 = edge2.asInstanceOf[ConditionalEdge[ast.Stmt, ast.Exp]]

        // Here we assume that edge1.condition is the negation of edge2.condition.
        assert((cedge1.condition, cedge2.condition) match {
          case (exp1, ast.Not(exp2)) => exp1 == exp2
          case (ast.Not(exp1), exp2) => exp1 == exp2
          case _ => false
        })

        val analysisInfos = v.decider.analysisHooks.enterNode(v.decider.defaultAnalysisInfos, cedge1.condition.info, cedge1.condition)

        eval(s, cedge1.condition, pvef(cedge1.condition), v, analysisInfos)((s1, t0, condNew, v1) =>
          // The type arguments here are Null because there is no need to pass any join data.
          joiner.join[scala.Null, scala.Null](s1, v1, analysisInfos, resetState = false)((s2, v2, QB) => {
            brancher.branch(s2, t0, (cedge1.condition, condNew), v2, analysisInfos)(
              // Follow only until join point.
              (s3, v3) => follow(s3, edge1, v3, Some(newJoinPoint), pathId)((s, v) => QB(s, null, v)),
              (s3, v3) => follow(s3, edge2, v3, Some(newJoinPoint), nextPathId())((s, v) => QB(s, null, v))
            )
          })(entries => {
            val s2 = entries match {
              case Seq(entry) => // One branch is dead
                entry.s
              case Seq(entry1, _) if isPathMarkedInfeasibleBefore => // no need to merge since path is infeasible anyway
                entry1.s
              case Seq(entry1, entry2) => // Both branches are alive
                entry1.pathConditionAwareMerge(entry2, v1)
              case _ =>
                sys.error(s"Unexpected join data entries: $entries")
            }
            (s2, null)
          })((s4, _, v4) => {
            if (joinPoint.contains(newJoinPoint)) {
              Q(s4, v4)
            } else {
              // Continue after merging at join point.
              exec(s4, newJoinPoint, s4.methodCfg.inEdges(newJoinPoint).head.kind, v4, joinPoint, pathId)(Q)
            }
          })
        )

      case (Seq(thenEdge@ConditionalEdge(cond1, _, _, _), elseEdge@ConditionalEdge(cond2, _, _, _)), _)
        if Verifier.config.parallelizeBranches() && cond2 == ast.Not(cond1)() =>
        val condEdgeRecord = new ConditionalEdgeRecord(thenEdge.condition, s, v.decider.pcs)
        val sepIdentifier = v.symbExLog.openScope(condEdgeRecord)
        val analysisInfos = v.decider.analysisHooks.enterNode(v.decider.defaultAnalysisInfos, thenEdge.condition.info, thenEdge.condition)
        val res = eval(s, thenEdge.condition, IfFailed(thenEdge.condition), v, analysisInfos)((s2, tCond, eCondNew, v1) =>
          brancher.branch(s2, tCond, (thenEdge.condition, eCondNew), v1, analysisInfos)(
            (s3, v3) => {
              follow(s3, thenEdge, v3, joinPoint, pathId)(Q)
            },
            (s3, v3) => {
              follow(s3, elseEdge, v3, joinPoint, nextPathId())(Q)
            }))
        res

      case _ =>
        val uidBranchPoint = v.symbExLog.insertBranchPoint(edges.length)
        val res = edges.zipWithIndex.foldLeft(Success(): VerificationResult) {
          case (result: VerificationResult, (edge, edgeIndex)) => {
            var branchPathId = pathId
            if (edgeIndex != 0) {
              v.symbExLog.switchToNextBranch(uidBranchPoint)
              branchPathId = nextPathId()
            }
            v.symbExLog.markReachable(uidBranchPoint)
            result combine follow(s, edge, v, joinPoint, branchPathId)(Q)
          }
        }
        v.symbExLog.endBranchPoint(uidBranchPoint)
        res
    }
  }

  def exec(s: State, graph: SilverCfg, v: Verifier)
          (Q: (State, Verifier) => VerificationResult)
          : VerificationResult = {

    exec(s, graph.entry, cfg.Kind.Normal, v, None, nextPathId())(Q)
  }

  def exec(s: State, block: SilverBlock, incomingEdgeKind: cfg.Kind.Value, v: Verifier, joinPoint: Option[SilverBlock], pathId: Int)
          (Q: (State, Verifier) => VerificationResult)
          : VerificationResult = {

    var blockLabel: Option[String] = None
    var methodName: Option[String] = None
    var sLocal = s
    if (Verifier.config.generateBlockMessages() && s.isMethodVerification && block.elements.length > 0) {
      block.elements.head match {
        case Left(ast.Label(name, _)) => {
          blockLabel = Some(name)
          methodName = Some(s.currentMember.get.asInstanceOf[ast.Method].name)
          sLocal = s.setCurrentBlock(blockLabel.get, pathId)
          v.reporter.report(BlockReachedMessage(methodName.get, blockLabel.get, pathId))
          pathComplete.synchronized {
            if (!pathComplete.contains(pathId)) {
              pathComplete.addOne(pathId)
            }
          }
        }
        case _ =>
      }
    }

    val executed = block match {
      case cfg.StatementBlock(stmt) =>
        execs(sLocal, stmt, v)((s1, v1) =>
          follows(s1, magicWandSupporter.getOutEdges(s1, block), IfFailed, v1, joinPoint, pathId)(Q))

      case   _: cfg.PreconditionBlock[ast.Stmt, ast.Exp]
           | _: cfg.PostconditionBlock[ast.Stmt, ast.Exp] =>

        /* It is expected that the CFG of a method *body* is executed, not that of
         * the whole method (which includes pre-/postcondition blocks).
         * See also the MethodSupporter.
         */
        sys.error(s"Unexpected block: $block")

      case block @ cfg.LoopHeadBlock(invs, stmts, _) =>
        incomingEdgeKind match {
          case cfg.Kind.In =>
            /* We've reached a loop head block via an in-edge. Steps to perform:
             *   - Check loop invariant for self-framingness
             *   - Check that the loop guard is framed by the invariant
             *   - Exhale invariant of the target block
             *   - Push leftover state onto invariant context stack
             *   - Create state in which to execute the loop body by producing the
             *     invariant into an empty heap
             *   - Execute the statements in the loop head block
             *   - Follow the outgoing edges
             */

            /* Havoc local variables that are assigned to in the loop body */
            val wvs = sLocal.methodCfg.writtenVars(block)
              /* TODO: BUG: Variables declared by LetWand show up in this list, but shouldn't! */

            val gBody = Store(wvs.foldLeft(sLocal.g.values)((map, x) => {
              val xNew = v.decider.fresh(x)
              map.updated(x, xNew)}))
            val sBody = sLocal.copy(g = gBody, h = v.heapSupporter.getEmptyHeap(s.program, v))

            val analysisInfosInv = v.decider.defaultAnalysisInfos
            val analysisInfosLoopInternal = v.decider.defaultAnalysisInfos.withInfo(StringDependencyAnalysisSourceInfo(s"Loop ${block.id}\"", NoPosition), OriginType.Internal)

            val edges = sLocal.methodCfg.outEdges(block)
            val (outEdges, otherEdges) = edges partition(_.kind == cfg.Kind.Out)
            val sortedEdges = otherEdges ++ outEdges
            val edgeConditions = sortedEdges.collect{case ce: cfg.ConditionalEdge[ast.Stmt, ast.Exp] => ce.condition}
                                            .distinct

            type PhaseData = (State, RecordedPathConditions, Set[FunctionDecl], Seq[MacroDecl])
            var phase1data: Vector[PhaseData] = Vector.empty

            (executionFlowController.locally(sBody, v)((s0, v0) => {
              v0.decider.prover.comment("Loop head block: Check well-definedness of invariant")
              val mark = v0.decider.setPathConditionMark()
              val s0a = if (debugOn) v.startKeyHeap(s0, "nil", InhaleInv) else s0
              produces(s0a, freshSnap, invs, ContractNotWellformed, v0, analysisInfosInv)((s1, v1) => {
                val s1a = if (debugOn) v1.finishKeyHeap(s1) else s1
                phase1data = phase1data :+ (s1a,
                                            v1.decider.pcs.after(mark),
                                            v1.decider.freshFunctions /* [BRANCH-PARALLELISATION] */ ,
                                            v1.decider.freshMacros /* [BRANCH-PARALLELISATION] */ )
                Success()
              })})
            combine executionFlowController.locally(sLocal, v)((s0, v0) => {
              v0.decider.prover.comment("Loop head block: Establish invariant")
              val s0a = if (debugOn)
                v0.startKeyHeap(s0, v0.getDebugHeapLabel(s0).getOrElse("missingHeap"), ExhaleInv) else s0
              consumes(s0a, invs, false, LoopInvariantNotEstablished, v0, analysisInfosInv)((sLeftover, _, v1) => {
                val sLeftover2 = if (debugOn) v1.finishKeyHeap(sLeftover) else sLeftover
                val exhaleHeapRecord = Option.when(debugOn)({
                  val label = v1.getDebugHeapLabel(sLeftover2).get
                  (label, sLeftover2.debugOldHeaps(label))
                })

                v1.decider.prover.comment("Loop head block: Execute statements of loop head block (in invariant state)")
                phase1data.foldLeft(Success(): VerificationResult) {
                  case (result, _) if !result.continueVerification => result
                  case (intermediateResult, (s1, pcs, ff1, fm1)) => /* [BRANCH-PARALLELISATION] ff1, m1 */
                    val s1a = s1.copy(invariantContexts = sLeftover2.h +: s1.invariantContexts)
                    val s1b = if (debugOn) v1.mergeHeapRecord(s1a, exhaleHeapRecord.get) else s1a
                    intermediateResult combine executionFlowController.locally(s1b, v1)((s2, v2) => {
                      v2.decider.declareAndRecordAsFreshFunctions(ff1 -- v2.decider.freshFunctions) /* [BRANCH-PARALLELISATION] */
                      v2.decider.declareAndRecordAsFreshMacros(fm1.filter(!v2.decider.freshMacros.contains(_))) /* [BRANCH-PARALLELISATION] */
                      v2.decider.pcs.markPathInfeasible(v2.decider.pcs.isPathMarkedInfeasible || pcs.isPathMarkedInfeasible)
                      if (v2.decider.pcs.infeasibilityNodeId.isEmpty) v2.decider.pcs.setCurrentInfeasibilityNode(pcs.infeasibilityNodeId)
                      v2.decider.assume(pcs.assumptionsWithNodeIds map { case (t, nodeId) => v.decider.analysisHooks.withLabel(t, nodeId) },
                        Option.when(debugOn)(DebugExp.createInstance("Loop invariant", pcs.assumptionExps)), enforceAssumption=false, analysisInfosLoopInternal)
                      v2.decider.prover.saturate(Verifier.config.proverSaturationTimeouts.afterInhale)
                      if (InfeasiblePath.skipInfeasiblePaths && v2.decider.checkSmoke(analysisInfosLoopInternal))
                        Success()
                      else {
                        execs(s2, stmts, v2)((s3, v3) => {
                          val edgeCondWelldefinedness = {
                            v1.decider.prover.comment("Loop head block: Check well-definedness of edge conditions")
                            edgeConditions.foldLeft(Success(): VerificationResult) {
                              case (result, _) if !result.continueVerification => result
                              case (intermediateResult, eCond) =>
                                intermediateResult combine executionFlowController.locally(s3, v3)((s4, v4) => {
                                  eval(s4, eCond, WhileFailed(eCond), v4, v4.decider.defaultAnalysisInfos)((_, _, _, _) =>
                                    Success())
                                })
                            }
                          }
                          v3.decider.prover.comment("Loop head block: Follow loop-internal edges")
                          edgeCondWelldefinedness combine follows(s3, sortedEdges, WhileFailed, v3, joinPoint, pathId)(Q)
                        })
                      }})}})}))

          case _ =>
            /* We've reached a loop head block via an edge other than an in-edge: a normal edge or
             * and out-edge. We consider this edge to be a back-edge and we break the cycle by
             * attempting to re-establish the invariant.
             */
            v.decider.prover.comment("Loop head block: Re-establish invariant")
            val analysisInfosInv = v.decider.defaultAnalysisInfos
            consumes(sLocal, invs, false, e => LoopInvariantNotPreserved(e), v, analysisInfosInv)((_, _, _) =>
              Success())
        }
    }

    // Only send a path processed message from the last explored node of a path
    if (Verifier.config.generateBlockMessages() && blockLabel.isDefined) {
      pathComplete.synchronized {
        if (pathComplete.contains(pathId)) {
          pathComplete.remove(pathId)
          v.reporter.report(PathProcessedMessage(methodName.get, pathId, executed.getClass().getSimpleName()))
        }
      }
    }

    executed
  }

  def execs(s: State, stmts: Seq[ast.Stmt], v: Verifier)
           (Q: (State, Verifier) => VerificationResult)
           : VerificationResult =

    if (stmts.nonEmpty)
      exec(s, stmts.head, v)((s1, v1) =>
        execs(s1, stmts.tail, v1)(Q))
    else
      Q(s, v)

  def exec(s: State, stmt: ast.Stmt, v: Verifier)
          (Q: (State, Verifier) => VerificationResult)
          : VerificationResult = {
    // May pause the verification at a breakpoint, or abort it if the debug session ended.
    v.debugHook.foreach(_.beforeExec(s, stmt, v))
    val sepIdentifier = v.symbExLog.openScope(new ExecuteRecord(stmt, s, v.decider.pcs))
    val analysisInfos = v.decider.analysisHooks.enterNode(v.decider.defaultAnalysisInfos, stmt.info, stmt)
    exec2(s, stmt, v, analysisInfos)((s1, v1) => {
      v1.symbExLog.closeScope(sepIdentifier)
      Q(s1, v1)
    })
  }

  /**
   * @return the values to bind a called method's formal arguments to. With the dependency analysis, the call is encoded
   *         as a sequence of assignments to fresh variables (one for each argument) and a call using these variables
   *         as arguments, such that the dependencies of the arguments can be tracked.
   */
  private def callArgumentBindings(tArgs: Seq[Term], eArgsWithDAInfo: Seq[ast.Exp], eArgsNew: Option[Seq[ast.Exp]],
                                   analysisInfos: AnalysisInfos, v: Verifier): Seq[(Term, Option[ast.Exp])] = {
    if (Verifier.config.isDependencyAnalysisEnabled) {
      tArgs.zip(eArgsWithDAInfo).map { case (tArg, eArg) =>
        // fresh(_, None) always crashes in debug mode: Decider#fresh looks up the PType of every fresh symbol it
        // creates then, as DebugSourcePos.from needs it, and assumes callers always have one (e.g. the debugOn
        // branch below passes the expression, never a fresh variable, so this case did not exist before).
        val argNew = v.decider.fresh(tArg.sort, Option.when(debugOn)(extractPTypeFromExp(eArg)))
        val eqTerm = Equals(argNew, tArg)
        // Likewise, assume(_, None, _) always crashes in debug mode: Decider#assume looks up the DebugExp of every
        // assumption it records then, which no caller of this particular overload had failed to pass before.
        v.decider.assume(eqTerm, Option.when(debugOn)(DebugExp.createInstance(s"argument binding for $eArg", eqTerm, isInternal_ = true)),
          analysisInfos.withMergeInfo(SimpleDependencyAnalysisMerge(DependencyAnalysisSourceInfo.createAnalysisSourceInfo(eArg))))
        // In debug mode, every store entry needs an expression (e.g. Evaluator's FieldAccess case does .get on it);
        // the called member's parameter is equal to this one by construction, so showing the actual argument for it
        // is also more informative than the synthetic fresh variable would be.
        (argNew, Option.when(debugOn)(eArg))
      }
    } else if (debugOn) {
      tArgs zip eArgsNew.get.map(Some(_))
    } else {
      tArgs zip Seq.fill(tArgs.size)(None)
    }
  }

  def exec2(state: State, stmt: ast.Stmt, v: Verifier, analysisInfos: AnalysisInfos)
           (continuation: (State, Verifier) => VerificationResult)
           : VerificationResult = {

    val s = state.copy(h = magicWandSupporter.getExecutionHeap(state))
    val Q: (State, Verifier) => VerificationResult = (s, v) => {
      continuation(magicWandSupporter.moveToReserveHeap(s, v), v)}
    val oldLabel = v.getDebugHeapLabel(s).getOrElse("missingHeap")
    val oldPCS = v.decider.pcs.duplicate()

    /* For debugging-purposes only */
    stmt match {
      case _: ast.Seqn =>
      case _ =>
        v.logger.debug(s"\nEXECUTE ${viper.silicon.utils.ast.sourceLineColumn(stmt)}: $stmt")
        v.logger.debug(v.stateFormatter.format(s, v.decider.pcs))
        if (s.reserveHeaps.nonEmpty)
          v.logger.debug("hR = " + s.reserveHeaps.map(v.stateFormatter.format).mkString("", ",\n     ", ""))
        v.decider.prover.comment("[exec]")
        v.decider.prover.comment(stmt.toString())
    }

    val executed = stmt match {
      case ast.Seqn(stmts, _) =>
        execs(s, stmts, v)(Q)

      case ast.Label(name, _) =>
        val s1 = s.copy(oldHeaps = s.oldHeaps + (name -> magicWandSupporter.getEvalHeap(s, v)))
        val s2 = if (debugOn) v.recordHeap(s1, name, oldLabel, CreateLabel, oldPCS) else s1
        Q(s2, v)

      case ast.LocalVarDeclStmt(decl) =>
        val x = decl.localVar
        val (t, newExp) = v.decider.fresh(x)
        Q(s.copy(g = s.g + (x -> (t, newExp))), v)

      case ass @ ast.LocalVarAssign(x, rhs) =>
        val s0 = if (debugOn) v.startKeyHeap(s, oldLabel, ExecStmt(ass)) else s
        eval(s0, rhs, AssignmentFailed(ass), v, analysisInfos)((s1, tRhs, rhsNew, v1) => {
          val (t, e) = ssaifyRhs(tRhs, rhs, rhsNew, x.name, x.typ, v, s1, analysisInfos)
          val s1a = if (debugOn) v.finishKeyHeap(s1) else s1
          Q(s1a.copy(g = s1a.g + (x, (t, e))), v1)})

      /* TODO: Encode assignments e1.f := e2 as
       *         exhale acc(e1.f)
       *         inhale acc(e1.f) && e1.f == e2
       *       and benchmark possible performance effects.
       */

      case ass @ ast.FieldAssign(ast.FieldAccess(eRcvr, field), rhs) =>
        assert(!s.exhaleExt)
        val pve = AssignmentFailed(ass)
        eval(s, eRcvr, pve, v, analysisInfos)((s1, tRcvr, eRcvrNew, v1) => {
          val s1a = if (debugOn) v1.startKeyHeap(s1, oldLabel, ExecStmt(ass)) else s1
          eval(s1a, rhs, pve, v1, analysisInfos)((s2, tRhs, eRhsNew, v2) => {
            val (tSnap, _) = ssaifyRhs(tRhs, rhs, eRhsNew, field.name, field.typ, v2, s2, analysisInfos)
            v2.heapSupporter.execFieldAssign(s2, ass, tRcvr, eRcvrNew, tSnap, eRhsNew, pve, v2, analysisInfos)((s3, v3) => {
              val s3a = if (debugOn) v3.finishKeyHeap(s3) else s3
              Q(s3a, v3)})
          })
        })

      case stmt@ast.NewStmt(x, fields) =>
        val (tRcvr, eRcvrNew) = v.decider.fresh(x)
        val debugExp = Option.when(debugOn)(ast.NeCmp(x, ast.NullLit()())())
        val debugExpSubst = Option.when(debugOn)(ast.NeCmp(eRcvrNew.get, ast.NullLit()())())

        v.decider.assume(tRcvr !== Null, debugExp, debugExpSubst, analysisInfos)

        val eRcvr = Option.when(debugOn)(Seq(x))
        val p = terms.FullPerm
        val pExp = Option.when(debugOn)(ast.FullPerm()(stmt.pos, stmt.info, stmt.errT))

        def addFieldPerms(s: State, flds: Seq[ast.Field], v: Verifier)
                         (QB: (State, Verifier) => VerificationResult): VerificationResult = {
          if (flds.isEmpty) {
            QB(s, v)
          } else {
            val fld = flds.head
            val snap = v.decider.fresh(fld.name, v.symbolConverter.toSort(fld.typ), Option.when(debugOn)(extractPTypeFromExp(x)))
            v.heapSupporter.produceSingle(s, fld, Seq(tRcvr), eRcvr, snap, None, p, pExp, NullPartialVerificationError, false,
              v, analysisInfos)((s1, v1) => {
              addFieldPerms(s1, flds.tail, v1)(QB)
            })
          }
        }
        val ts = viper.silicon.state.utils.computeReferenceDisjointnesses(s, tRcvr)
        val esNew = eRcvrNew.map(rcvr => BigAnd(viper.silicon.state.utils.computeReferenceDisjointnessesExp(s, rcvr)))
        addFieldPerms(s, fields, v)((s1, v1) => {
          val s1a = s1.copy(g = s1.g + (x, (tRcvr, eRcvrNew)))
          val s1b = if (debugOn) v1.recordHeap(s1a, oldLabel, ExecStmt(stmt), oldPCS) else s1a
          v1.decider.assume(ts, Option.when(debugOn)(DebugExp.createInstance(
            Some("Reference Disjointness"), esNew, esNew, InsertionOrderedSet.empty)), enforceAssumption = false, analysisInfos)
          Q(s1b, v1)
        })

      case inhale @ ast.Inhale(a) => a match {
        case _: ast.FalseLit if InfeasiblePath.skipInfeasiblePaths =>
          /* We're done */
          Success()
        case _: ast.TrueLit =>
          Q(s, v)
        case _ =>
          val s0 = if (debugOn) v.startKeyHeap(s, oldLabel, ExecStmt(inhale)) else s
          produce(s0, freshSnap, a, InhaleFailed(inhale), v, analysisInfos)((s1, v1) => {
            v1.decider.prover.saturate(Verifier.config.proverSaturationTimeouts.afterInhale)
            if (a.isInstanceOf[ast.FalseLit]) v1.decider.checkSmoke(analysisInfos)
            val s1a = if (debugOn) v.finishKeyHeap(s1) else s1
            Q(s1a, v1)})
      }

      case exhale @ ast.Exhale(a) =>
        val pve = ExhaleFailed(exhale)
        val s0 = if (debugOn) v.startKeyHeap(s, oldLabel, ExecStmt(exhale)) else s
        // needed to ensure that each top-level conjunct gets a dedicated assertion node
        val analysisInfos1 = if (a.topLevelConjuncts.size > 1) analysisInfos.withoutSourceInfos() else analysisInfos
        consume(s0, a, false, pve, v, analysisInfos1)((s1, _, v1) => {
          val s1a = if (debugOn) v1.finishKeyHeap(s1) else s1
          Q(s1a, v1)})

      case assert @ ast.Assert(a: ast.FalseLit) if !s.isInPackage =>
        /* "assert false" triggers a smoke check. If successful, we backtrack. */
        executionFlowController.tryOrFail0(s.copy(h = magicWandSupporter.getEvalHeap(s, v)), v)((s1, v1, QS) => {
          if (v1.decider.checkSmoke(analysisInfos, isAssert = true))
            QS(s1.copy(h = s.h), v1)
          else {
            val failure = createFailure(AssertFailed(assert) dueTo AssertionFalse(a), v1, s1, False, true, Option.when(debugOn)(a))
            recordFailedFalseAssertion(s1, v1, analysisInfos)
            if (s1.retryLevel == 0 && v1.reportFurtherErrors()) failure combine QS(s1, v1) else failure
          }
        })((s2, v2) =>
          InfeasiblePath.continueIfExplorationEnabled(Success())(Q(s2, v2))
        )

      case assert @ ast.Assert(a) if Verifier.config.disableSubsumption() =>
        // needed to ensure that each top-level conjunct gets a dedicated assertion node
        val analysisInfos1 = if (a.topLevelConjuncts.size > 1) analysisInfos.withoutSourceInfos() else analysisInfos
        val r =
          consume(s, a, false, AssertFailed(assert), v, analysisInfos1)((_, _, _) =>
            Success())

        r combine Q(s, v)

      case assert @ ast.Assert(a) =>
        val pve = AssertFailed(assert)
        val s0 = if (debugOn) v.startKeyHeap(s, oldLabel, ExecStmt(assert)) else s

        // needed to ensure that each top-level conjunct gets a dedicated assertion node
        val analysisInfos1 = if (a.topLevelConjuncts.size > 1) analysisInfos.withoutSourceInfos() else analysisInfos

        if (s.exhaleExt) {
          v.heapSupporter.checkEmptyExhaleExtState(s)

          /* When exhaleExt is set magicWandSupporter.transfer is used to transfer permissions to
           * hUsed (reserveHeaps.head) instead of consuming them. hUsed is later discarded and replaced
           * by s.h. By copying hUsed to s.h the contained permissions remain available inside the wand.
           */
          consume(s0, a, false, pve, v, analysisInfos1)((s1, _, v1) => {
            val s1a = s1.copy(h = s1.reserveHeaps.head)
            val s1b = if (debugOn) v1.finishKeyHeap(s1a) else s1a
            Q(s1b, v1)
          })
        } else
          consume(s0, a, false, pve, v, analysisInfos1)((s1, _, v1) => {
            val s1a = s1.copy(h = s.h, reserveHeaps = s.reserveHeaps)
            val s1b = if (debugOn) v1.finishKeyHeap(s1a) else s1a
            Q(s1b, v1)})

      // Calling hack407_R() results in Silicon efficiently havocking all instances of resource R.
      // See also Silicon issue #407.
      case ast.MethodCall(methodName, _, _)
          if !Verifier.config.disableHavocHack407() && methodName.startsWith(hack407_method_name_prefix) =>

        val resourceName = methodName.stripPrefix(hack407_method_name_prefix)
        val member = s.program.collectFirst {
          case m: ast.Field if m.name == resourceName => m
          case m: ast.Predicate if m.name == resourceName => m
        }.getOrElse(sys.error(s"Found $methodName, but no matching field or predicate $resourceName"))
        val h1 = Heap(s.h.values.map {
          case bc: BasicChunk if bc.id.name == member.name =>
            v.chunkFactory.withSnap(bc, freshSnap(bc.snap.sort, v), None, analysisInfos.forChunk)
          case qfc: QuantifiedFieldChunk if qfc.id.name == member.name =>
            v.chunkFactory.withSnapshotMap(qfc,freshSnap(qfc.fvf.sort, v), analysisInfos.forChunk)
          case qpc: QuantifiedPredicateChunk if qpc.id.name == member.name =>
            v.chunkFactory.withSnapshotMap(qpc, freshSnap(qpc.psf.sort, v), analysisInfos.forChunk)
          case other =>
            other})
        Q(s.copy(h = h1), v)

      // Calling hack510() triggers a state consolidation.
      // See also Silicon issue #510.
      case ast.MethodCall(`hack510_method_name`, _, _) =>
        val s1 = v.stateConsolidator(s).consolidate(s, v)
        Q(s1, v)

      case call @ ast.MethodCall(methodName, eArgs, lhs) =>
        val meth = s.program.findMethod(methodName)
        val fargs = meth.formalArgs.map(_.localVar)
        val formalsToActuals: Map[ast.LocalVar, ast.Exp] = fargs.zip(eArgs).to(Map)
        val reasonTransformer = (n: viper.silver.verifier.errors.ErrorNode) => n.replace(formalsToActuals)
        val pveCall = CallFailed(call)
        val pveCallTransformed = pveCall.withReasonNodeTransformed(reasonTransformer)

        // make sure method calls are represented as a node, even if there are no postconditions
        v.decider.analysisHooks.recordAssumption(True, analysisInfos, None)

        val mcLog = new MethodCallRecord(call, s, v.decider.pcs)
        val sepIdentifier = v.symbExLog.openScope(mcLog)
        val paramLog = new CommentRecord("Parameters", s, v.decider.pcs)
        val paramId = v.symbExLog.openScope(paramLog)
        val s0 = if (debugOn) v.startKeyHeap(s, oldLabel, ExecStmt(call)) else s

        val eArgsWithDAInfo = DependencyAnalysisMergeInfo.attachExpMergeInfo(eArgs, None)
        evals(s0, eArgsWithDAInfo, _ => pveCall, v, analysisInfos)((s1, tArgs, eArgsNew, v1) => {
          v1.symbExLog.closeScope(paramId)
          val exampleTrafo = CounterexampleTransformer({
            case ce: SiliconCounterexample => ce.withStore(s1.g)
            case ce => ce
          })
          val pvePre = ErrorWrapperWithExampleTransformer(PreconditionInCallFalse(call).withReasonNodeTransformed(reasonTransformer), exampleTrafo)
          val preCondLog = new CommentRecord("Precondition", s1, v1.decider.pcs)
          val preCondId = v1.symbExLog.openScope(preCondLog)
          val s1a = s1.copy(g = Store(fargs.zip(callArgumentBindings(tArgs, eArgsWithDAInfo, eArgsNew, analysisInfos, v1))),
                           recordVisited = true)
          // Check if we need to reconstruct an old heap for producing the postcondition, which is
          // the case if we're inside a package statement and the postcondition contains and old expression.
          val needsOldHeapReconstruct = s.exhaleExt && meth.posts.exists(post => post.exists {
            case _: ast.Old => true
            case _ => false
          })
          val presWithDAInfo =
            if (!Verifier.config.isDependencyAnalysisEnabled) meth.pres
            else DependencyAnalysisMergeInfo.attachExpMergeInfo(meth.pres.flatMap(_.topLevelConjuncts), Some(analysisInfos.getSourceInfo))
          val presDAInfo = analysisInfos.withJoinInfo(EvalStackDependencyAnalysisJoin(JoinType.Source, EdgeType.Up))
          consumes(s1a, presWithDAInfo, needsOldHeapReconstruct, _ => pvePre, v1, presDAInfo)((s2, preSnap, v2) => {
            v2.symbExLog.closeScope(preCondId)
            val postCondLog = new CommentRecord("Postcondition", s2, v2.decider.pcs)
            val postCondId = v2.symbExLog.openScope(postCondLog)
            val outs = meth.formalReturns.map(_.localVar)
            val gOuts = Store(outs.map(x => (x, v2.decider.fresh(x))).toMap)

            // Produces the postcondition using the given old heap and continues with Q.
            def producePost(sPre: State, oldHeap: Heap, vPre: Verifier): VerificationResult = {
              val s2a = sPre.copy(g = sPre.g + gOuts, oldHeaps = sPre.oldHeaps + (Verifier.PRE_STATE_LABEL -> oldHeap))
              val postsWithDAInfo =
                if (!Verifier.config.isDependencyAnalysisEnabled) meth.posts
                else DependencyAnalysisMergeInfo.attachExpMergeInfo(meth.posts.flatMap(_.topLevelConjuncts), Some(analysisInfos.getSourceInfo))
              // The postcondition should not introduce any proof obligations as they are guaranteed by the fact / assumption that the callee verifies. Hence, we mark them as internal assertions.
              val analysisInfosForPost = analysisInfos.withAssertionType(OriginType.Internal)
              .withJoinInfo(EvalStackDependencyAnalysisJoin(JoinType.Sink, EdgeType.Down))
              produces(s2a, freshSnap, postsWithDAInfo, _ => pveCallTransformed, vPre, analysisInfosForPost)((s3, v3) => {
                v3.symbExLog.closeScope(postCondId)
                v3.decider.prover.saturate(Verifier.config.proverSaturationTimeouts.afterInhale)
                val gLhs = Store(lhs.zip(outs)
                                .map(p => (p._1, s3.g.values(p._2))).toMap)
                val s3a = s3.copy(g = s1.g + gLhs,
                                 oldHeaps = s1.oldHeaps,
                                 recordVisited = s1.recordVisited)
                v3.decider.analysisHooks.addCustomDependencies(presWithDAInfo, postsWithDAInfo)
                v3.symbExLog.closeScope(sepIdentifier)
                val s3b = if (debugOn) v3.finishKeyHeap(s3a) else s3a
                Q(s3b, v3)})
            }

            if (needsOldHeapReconstruct) {
              // We're in the process of packaging a wand, which means that we cannot simply use the
              // heap before the call as the old heap for producing the postcondition.
              // Instead, we produce the preconditions again to get an evalHeap that contains all permissions
              // that were consumed by the call, but does *not* contain arbitrary permissions from outer
              // heaps. This is not pretty, but it seems necessary:
              // If we simply take the evalHeap of s1, we might be missing permissions that were moved
              // into the wand heaps from outer reserveHeaps while consuming the precondition (see issue #996).
              // If we simply make an evalHeap out of *all* reserveHeaps, we may get a heap that contains
              // e.g. duplicate permissions for the same field (from the wand lhs and the surrounding
              // context), which would be inconsistent, so that if state consolidation happens during
              // the postcondition consume, we'll assume false.
              // The rest of the call is executed inside the continuation of the re-production, such that
              // every branch of the precondition gets its own old heap, together with its branch
              // conditions (see issue #1021).
              produces(s2, toSf(preSnap.get), presWithDAInfo, _ => pveCallTransformed, v2, presDAInfo)((so, vo) => {
                val oldHeap = magicWandSupporter.getEvalHeap(so, vo)
                producePost(s2.copy(functionRecorder = so.functionRecorder), oldHeap, vo)
              })
            } else {
              producePost(s2, magicWandSupporter.getEvalHeap(s1, v2), v2)
            }
          })})

      case fold @ ast.Fold(pap @ ast.PredicateAccessPredicate(predAcc @ ast.PredicateAccess(eArgs, _), _)) =>
        assert(s.constrainableARPs.isEmpty)
        v.decider.startDebugSubExp()
        val ePerm = pap.perm
        val pve = FoldFailed(fold)
        val s0 = if (debugOn) v.startKeyHeap(s, oldLabel, ExecStmt(fold)) else s
        evals(s0, eArgs, _ => pve, v, analysisInfos)((s1, tArgs, eArgsNew, v1) =>
          eval(s1, ePerm, pve, v1, analysisInfos)((s2, tPerm, ePermNew, v2) =>
            permissionSupporter.assertPositive(s2, tPerm, if (debugOn) ePermNew.get else ePerm, pve, v2, analysisInfos)((s3, v3) => {
              val wildcards = s3.constrainableARPs -- s1.constrainableARPs
              predicateSupporter.fold(s3, predAcc, tArgs, eArgsNew, tPerm, ePermNew, wildcards, pve, v3, analysisInfos)((s4, v4) => {
                v4.decider.finishDebugSubExp(s"folded ${predAcc.toString}")
                val s4a = if (debugOn) v4.finishKeyHeap(s4) else s4
                Q(s4a, v4)
              })
            })))

      case unfold @ ast.Unfold(pap @ ast.PredicateAccessPredicate(pa @ ast.PredicateAccess(eArgs, predicateName), _)) =>
        assert(s.constrainableARPs.isEmpty)
        v.decider.startDebugSubExp()
        val ePerm = pap.perm
        val predicate = s.program.findPredicate(predicateName)
        val pve = UnfoldFailed(unfold)
        val s0 = if (debugOn) v.startKeyHeap(s, oldLabel, ExecStmt(unfold)) else s
        evals(s0, eArgs, _ => pve, v, analysisInfos)((s1, tArgs, eArgsNew, v1) =>
          eval(s1, ePerm, pve, v1, analysisInfos)((s2, tPerm, ePermNew, v2) => {
            val s2a = v2.heapSupporter.triggerResourceIfNeeded(s2, pa, tArgs, eArgsNew, v2, analysisInfos)

            permissionSupporter.assertPositive(s2a, tPerm, if (debugOn) ePermNew.get else ePerm, pve, v2, analysisInfos)((s3, v3) => {
              val wildcards = s3.constrainableARPs -- s1.constrainableARPs
              predicateSupporter.unfold(s3, predicate, tArgs, eArgsNew, tPerm, ePermNew, wildcards, pve, v3, pa, analysisInfos)(
                (s4, v4) => {
                  v2.decider.finishDebugSubExp(s"unfolded ${pa.toString}")
                  val s4a = if (debugOn) v4.finishKeyHeap(s4) else s4
                  Q(s4a, v4)
                })
            })
          }))

      case pckg @ ast.Package(wand, proofScript) =>
        val pve = PackageFailed(pckg)
        val s0 = if (debugOn) v.startKeyHeap(s, oldLabel, ExecStmt(pckg)) else s
        magicWandSupporter.packageWand(s0.copy(isInPackage = true), wand, proofScript, pve, v, analysisInfos)((s1, chWand, v1) => {
          val hOps = v1.heapSupporter.addWandChunk(s1.reserveHeaps.head, chWand, s1, v1)
            assert(s.exhaleExt || s1.reserveHeaps.length == 1)
            val s2 =
              if (s.exhaleExt) {
                s1.copy(h = v1.heapSupporter.getEmptyHeap(s1.program, v1),
                        exhaleExt = true,
                        /* It is assumed, that s.reserveHeaps.head (hUsed) is not used or changed
                         * by the packageWand method. hUsed is normally used during transferring
                         * consume to store permissions that have already been consumed. The
                         * permissions on this heap should be discarded after a statement finishes
                         * execution. hUsed should therefore be empty unless the package statement
                         * was triggered by heuristics during a consume operation.
                         */
                        reserveHeaps = s.reserveHeaps.head +: hOps +: s1.reserveHeaps.tail)
              } else {
                /* c1.reserveHeap is expected to be [σ.h'], i.e. the remainder of σ.h */
                s1.copy(h = hOps,
                        exhaleExt = false,
                        reserveHeaps = Nil)
              }
          assert(s2.reserveHeaps.length == s.reserveHeaps.length)

          val s3 = v1.heapSupporter.triggerWandIfNeeded(s2, wand, chWand, v1, analysisInfos)

          // The statements of the proof script record heaps of their own, and finishing those discards the record
          // started for the package statement; restore it so that the package's heap is recorded, too.
          val s3a = if (debugOn && !s3.isRecordingHeaps) s3.copy(temporaryHeapRecord = s0.temporaryHeapRecord) else s3
          val s4 = if (debugOn) v1.finishKeyHeap(s3a) else s3a
          continuation(s4.copy(isInPackage = s.isInPackage), v1)
        })

      case apply @ ast.Apply(e) =>
        val pve = ApplyFailed(apply)
        val s0 = if (debugOn) v.startKeyHeap(s, oldLabel, ExecStmt(apply)) else s
        magicWandSupporter.applyWand(s0, e, pve, v, analysisInfos)((s1, v1) => {
          val s1a = if (debugOn) v1.finishKeyHeap(s1) else s1
          Q(s1a, v1)})

      case havoc: ast.Quasihavoc =>
        havocSupporter.execHavoc(havoc, v, s, analysisInfos)(Q)

      case havocall: ast.Quasihavocall =>
        havocSupporter.execHavocall(havocall, v, s, analysisInfos)(Q)

      case viper.silicon.extensions.TryBlock(body) =>
        var bodySucceeded = false
        val bodyResult = exec(s, body, v)((s1, v2) => {
          bodySucceeded = true
          Q(s1, v2)
        })
        if (bodySucceeded) bodyResult
        else Q(s, v)

      /* These cases should not occur when working with the CFG-representation of the program. */
      case   _: ast.Goto
           | _: ast.If
           | _: ast.Label
           | _: ast.Seqn
           | _: ast.Assume
           | _: ast.ExtensionStmt
           | _: ast.While => sys.error(s"Unexpected statement (${stmt.getClass.getName}): $stmt")
    }

    executed
  }

   private def ssaifyRhs(rhs: Term, rhsExp: ast.Exp, rhsExpNew: Option[ast.Exp], name: String, typ: ast.Type, v: Verifier, s : State,
       analysisInfos: AnalysisInfos): (Term, Option[ast.Exp]) = {
     rhs match {
       case _: Var | _: Literal if !Verifier.config.isDependencyAnalysisEnabled =>
         (rhs, rhsExpNew)

       case _  =>
         /* 2018-06-05 Malte:
          *   This case was previously guarded by the condition
          *     rhs.existsDefined {
          *       case t if v.triggerGenerator.isForbiddenInTrigger(t) => true
          *     }
          *   and followed by a catch-all case in which rhs was returned.
          *   However, reducing the number of fresh symbols does not appear to improve
          *   performance; instead, it can cause an exponential blow-up in term size, as
          *   reported by Silicon issue #328.
          */
         val t = v.decider.fresh(name, v.symbolConverter.toSort(typ), Option.when(debugOn)(extractPTypeFromExp(rhsExp)))
         val (eNew, debugExp) = if (debugOn) {
           val eRhs = rhsExp
           val eNew = ast.LocalVarWithVersion(simplifyVariableName(t.id.name), typ)(eRhs.pos, eRhs.info, eRhs.errT)
           val exp = ast.EqCmp(ast.LocalVar(name, typ)(), eRhs)(eRhs.pos, eRhs.info, eRhs.errT)
           val expNew = ast.EqCmp(eNew, rhsExpNew.get)()
           // A literal/Var rhs only reaches this case because the dependency analysis needs every field value
           // named, even one that is already a value; hide the resulting trivial assumption, as if ssaifyRhs
           // had taken the fast path above (which it would, with the analysis off).
           val isOnlyForDependencyAnalysis = rhs.isInstanceOf[Var] || rhs.isInstanceOf[Literal]
           val debugExp = DebugExp.createInstance(None, Some(exp), Some(expNew), None, isOnlyForDependencyAnalysis, InsertionOrderedSet.empty)
           (Some(eNew), Some(debugExp))
         } else {
            (None, None)
         }
         v.decider.assumeDefinition(BuiltinEquals(t, rhs), debugExp, analysisInfos)
         (t, eNew)
     }
   }

  private val hack407_method_name_prefix = "___silicon_hack407_havoc_all_"

  def hack407_havoc_all_resources_method_name(id: String): String = s"$hack407_method_name_prefix$id"

  def hack407_havoc_all_resources_method_call(id: String): ast.MethodCall = {
    ast.MethodCall(
      methodName = hack407_havoc_all_resources_method_name(id),
      args = Vector.empty,
      targets = Vector.empty
    )(ast.NoPosition, ast.NoInfo, ast.NoTrafos)
  }

  private val hack510_method_name = "___silicon_hack510_consolidate_state"
}
