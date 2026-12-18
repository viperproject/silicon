// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.silicon.decider

import viper.silver.ast
import viper.silver.ast.{Exp, LocalVarWithVersion, NoPosition}
import viper.silver.components.StatefulComponent
import viper.silver.parser.{PKw, PPrimitiv, PReserved, PType}
import viper.silver.reporter.{ConfigurationConfirmation, InternalWarningMessage}
import viper.silver.utility.Common.OptionOps
import viper.silver.verifier.{DependencyNotFoundError, Model}

import viper.silicon._
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.debugger._
import viper.silicon.dependencyAnalysis._
import viper.silicon.interfaces._
import viper.silicon.interfaces.decider._
import viper.silicon.logger.records.data.{DeciderAssertRecord, DeciderAssumeRecord, ProverAssertRecord}
import viper.silicon.state._
import viper.silicon.state.chunks.Chunk
import viper.silicon.state.terms._
import viper.silicon.utils.ast.{extractPTypeFromExp, simplifyVariableName}
import viper.silicon.verifier.{Verifier, VerifierComponent}

import com.typesafe.scalalogging.Logger
import scala.collection.immutable.HashSet
import scala.collection.mutable
import scala.reflect.{ClassTag, classTag}

/*
 * Interfaces
 */

trait Decider {
  def functionDecls: Set[FunctionDecl]

  def macroDecls: Vector[MacroDecl]
  def prover: Prover
  def setProverOptions(options: Map[String, String]): Unit
  def getProverOptions(): Map[String, String]
  def resetProverOptions(): Unit
  def createProver(proverName: String, userArgsString: Option[String]): Option[DependencyNotFoundError]

  def pcs: PathConditionStack

  /** The statement/expression a heap chunk's permission came from, if the dependency analysis recorded one for it
    * (see `DependencyAnalysisAwareDeciderProvider.registerChunk`); empty if the analysis is not enabled. Looked up
    * by the chunk itself, since (unlike assumptions) chunks have no id of their own. */
  def chunkOrigins: Map[Chunk, String]

  def debugVariableTypes: Map[String, PType]

  def pushScope(): Unit
  def popScope(): Unit

  def checkSmoke(analysisInfos: AnalysisInfos, isAssert: Boolean = false): Boolean

  def setCurrentBranchCondition(t: Term, te: (ast.Exp, Option[ast.Exp]), analysisInfos: AnalysisInfos): Unit
  def setPathConditionMark(): Mark

  def startDebugSubExp(): Unit
  def finishDebugSubExp(description : String): Unit

  /** The interface for reporting to the analysis of this run, which does nothing if there is none. */
  def analysisHooks: AnalysisHooks

  // Assume a single term with its debugAssumption
  def assume(t: Term, debugAssumption: Option[PreDebugAssumption],
             analysisInfos: AnalysisInfos,
             enforceAssumption: Boolean = false): Unit
  // Assumes terms, and puts them into the debug group as generic assumptions
  def assume(terms: Iterable[Term],
             group: Option[PreDebugGroup],
             isInternal: Boolean,
             enforceAssumption: Boolean,
             analysisInfos: AnalysisInfos): Unit
  // Assumes each term; in debug mode, create a generic assumption from the Exp and add it to the group
  def assume(termsAndExps: Iterable[(Term, Option[ast.Exp])],
             debugGroup: Option[PreDebugGroup],
             analysisInfos: AnalysisInfos): Unit
  // Separately assumes terms and adds the debugGroup, when we can't easily
  // align each term to a leaf in the debugGroup
  def assume(terms: Iterable[Term],
             debugGroup: Option[DebugGroupNode[_]],
             enforceAssumption: Boolean,
             analysisInfos: AnalysisInfos): Unit

  def assumeDefinition(t: Term, debugExp: Option[PreDebugAssumption], analysisInfos: AnalysisInfos): Unit
  def assumeDefinition(terms: Iterable[Term], debugExp: Option[PreDebugGroup], analysisInfos: AnalysisInfos): Unit

  def check(t: Term, timeout: Int, analysisInfos: AnalysisInfos): Boolean

  /** Like `check`, but also returns the id of the dependency analysis node of a successful check, if there is one. */
  def checkWithNodeId(t: Term, timeout: Int, analysisInfos: AnalysisInfos): (Boolean, Option[Int])

  /**
   * Whether dependencies are recorded for the member currently being verified. Always false if the analysis is not
   * enabled overall (Config#isDependencyAnalysisEnabled).
   */
  def isDependencyAnalysisEnabledForMember: Boolean

  def isPathMarkedInfeasible: Boolean
  def handleInfeasiblePath(hasAssertions: Boolean, hasAssumptions: Boolean, analysisInfos: AnalysisInfos): Unit

  /* TODO: Consider changing assert such that
   *         1. It passes State and Operations to the continuation
   *         2. The implementation reacts to a failing assertion by e.g. a state consolidation
   */
  def assert(t: Term, analysisInfos: AnalysisInfos)(Q: Boolean => VerificationResult): VerificationResult
  def assert(t: Term, analysisInfos: AnalysisInfos, timeout: Option[Int])(Q: Boolean => VerificationResult): VerificationResult

  def fresh(id: String, sort: Sort, ptype: Option[PType]): Var
  def fresh(id: String, argSorts: Seq[Sort], resultSort: Sort): Function
  def freshMacro(id: String, formalArgs: Seq[Var], body: Term): MacroDecl

  def fresh(sort: Sort, pType: Option[PType]): Var
  def fresh(v: ast.AbstractLocalVar): (Var, Option[ast.LocalVarWithVersion])
  def freshARP(id: String = "$k"): (Var, Term, Option[ast.LocalVarWithVersion])
  def appliedFresh(id: String, sort: Sort, appliedArgs: Seq[Term]): App

  def createAlias(t: Term, s: State): Term

  def generateModel(): Unit
  def getModel(): Model
  def clearModel(): Unit
  def hasModel(): Boolean
  def isModelValid(): Boolean

/* [BRANCH-PARALLELISATION] */
  // HashSets lead to non-deterministic order, but branch parallelization leads to highly non-deterministic prover
  // states anyway (and Scala does not seem to have efficient order-preserving sets). ListSets are significantly
  // slower, so this tradeoff seems worth it.
  def freshFunctions: Set[FunctionDecl]
  def freshMacros: Vector[MacroDecl]
  def declareAndRecordAsFreshFunctions(functions: Set[FunctionDecl]): Unit
  def declareAndRecordAsFreshMacros(functions: Seq[MacroDecl]): Unit
  def setPcs(other: PathConditionStack): Unit

  def statistics(): Map[String, String]

  def handleFailedAssertion(failedAssertion: Term, debugAssumption: Option[PreDebugAssumption],
                            analysisInfos: AnalysisInfos, assumeFailedAssertion: Boolean): Unit

  def defaultAnalysisInfos: AnalysisInfos
}

/*
 * Implementations
 */

trait DefaultDeciderProvider extends VerifierComponent { this: Verifier =>

  val debugMode: Boolean
  def logger: Logger
  def symbolConverter: SymbolConverter
  def termConverter: TermToSMTLib2Converter
    /* TODO: Bad design: this decider chooses which prover to instantiate,
     *       but relies on another component to provide a suitable TermConverter
     */
  def identifierFactory: IdentifierFactory

  def decider: AbstractDecider = DefaultDecider

  object DefaultDecider extends AbstractDecider {
    type P = Prover

    override protected def getProver(prover: String): Prover = prover match {
      case Z3ProverStdIO.name => new Z3ProverStdIO(uniqueId, termConverter, identifierFactory, reporter)
      case Cvc5ProverStdIO.name => new Cvc5ProverStdIO(uniqueId, termConverter, identifierFactory, reporter)
      case Z3ProverAPI.name => new Z3ProverAPI(uniqueId, new TermToZ3APIConverter(), identifierFactory, reporter, triggerGenerator)
      case prover =>
        val msg1 = s"Unknown prover '$prover' provided. Defaulting to ${Z3ProverStdIO.name}."
        logger warn msg1
        getProver(Z3ProverStdIO.name)
    }
  }

  trait AbstractDecider extends Decider with StatefulComponent {
    type P <: Prover

    protected var _prover: P = _
    protected var pathConditions: PathConditionStack = _

    private var _declaredFreshFunctions: Set[FunctionDecl] = _ /* [BRANCH-PARALLELISATION] */
    private var _declaredFreshMacros: Vector[MacroDecl] = _
    private var _declaredFreshMacroNames: Set[String] = _ /* contains names of _declaredFreshMacros for faster lookup */

    private var _proverOptions: Map[String, String] = Map.empty
    private var _proverResetOptions: Map[String, String] = Map.empty
    private val _debuggerAssumedTerms: mutable.Set[Term] = mutable.Set.empty

    def functionDecls: Set[FunctionDecl] = _declaredFreshFunctions
    def macroDecls: Vector[MacroDecl] = _declaredFreshMacros

    def prover: P = _prover

    def pcs: PathConditionStack = pathConditions

    def chunkOrigins: Map[Chunk, String] = Map.empty

    var debugVariableTypes : Map[String, PType] = Map.empty

    override def defaultAnalysisInfos: AnalysisInfos = NoopAnalysisInfos

    def analysisHooks: AnalysisHooks = NoAnalysisHooks
    def isDependencyAnalysisEnabledForMember: Boolean = false

    def setPcs(other: PathConditionStack) = {
      /* [BRANCH-PARALLELISATION] */
      pathConditions = other
      while (prover.pushPopScopeDepth > 1){
        prover.pop()
      }
      // TODO: Change interface to make the cast unnecessary?
      val layeredStack = other.asInstanceOf[LayeredPathConditionStack]
      layeredStack.layers.reverse.foreach(l => {
        l.assumptions foreach prover.assume
        prover.push(timeout = Verifier.config.pushTimeout.toOption)
      })
    }

    protected def getProver(prover: String): P

    def createProver(proverName: String, userArgsString: Option[String]): Option[DependencyNotFoundError] = {
      _prover = getProver(proverName)

      _prover.start(userArgsString) /* Cannot query prover version otherwise */

      val proverVersion = _prover.version()
      // One can pass some options. This allows to check whether they have been received.

      val path = prover match {
        case pio: ProverStdIO => pio.proverPath
        case _ => "No Path"
      }
      val msg = s"Using ${_prover.name} $proverVersion located at ${path}"
      reporter report ConfigurationConfirmation(msg)
      logger debug msg

      if (proverVersion < _prover.minVersion) {
        val msg1 = s"Expected at least ${_prover.name} version ${_prover.minVersion.version}, but found $proverVersion"
        reporter report InternalWarningMessage(msg1)
        logger warn msg1
      }

      if (_prover.maxVersion.fold(false)(_ < proverVersion)) {
        val msg1 = s"Silicon might not work with ${_prover.name} version $proverVersion, consider using ${_prover.maxVersion.get}"
        reporter report InternalWarningMessage(msg1)
        logger warn msg1
      }

      None
    }

    override def setProverOptions(options: Map[String, String]): Unit = {
      _proverOptions = _proverOptions ++ options
      val resetOptions = _proverOptions.map { case (k, v) => (k, _prover.setOption(k, v)) }
      _proverResetOptions = resetOptions ++ _proverResetOptions
    }

    override def getProverOptions(): Map[String, String] = _proverOptions

    override def resetProverOptions(): Unit = {
      _proverResetOptions.foreach { case (k, v) => _prover.setOption(k, v) }
      _proverResetOptions = Map.empty
      _proverOptions = Map.empty
    }

    /* Life cycle */

    def start(): Unit = {
      pathConditions = new LayeredPathConditionStack()
      _declaredFreshFunctions = if (Verifier.config.parallelizeBranches()) HashSet.empty else InsertionOrderedSet.empty /* [BRANCH-PARALLELISATION] */
      _declaredFreshMacros = Vector.empty
      _declaredFreshMacroNames = HashSet.empty
      createProver(Verifier.config.prover(), Verifier.config.proverArgs)
    }

    def reset(): Unit = {
      _prover.reset()
      pathConditions = new LayeredPathConditionStack()
      _declaredFreshFunctions = if (Verifier.config.parallelizeBranches()) HashSet.empty else InsertionOrderedSet.empty /* [BRANCH-PARALLELISATION] */
      _declaredFreshMacros = Vector.empty
      _declaredFreshMacroNames = HashSet.empty
      _proverOptions = Map.empty
    }

    def stop(): Unit = {
      if (_prover != null) _prover.stop()
    }

    /* Assumption scope handling */

    def pushScope(): Unit = {
      //val commentRecord = new CommentRecord("push", null, null)
      //val sepIdentifier = symbExLog.openScope(commentRecord)
      pathConditions.pushScope()
      _prover.push(timeout = Verifier.config.pushTimeout.toOption)
      //symbExLog.closeScope(sepIdentifier)
    }

    def popScope(): Unit = {
      //val commentRecord = new CommentRecord("pop", null, null)
      //val sepIdentifier = symbExLog.openScope(commentRecord)
      _prover.pop()
      pathConditions.popScope()
      //symbExLog.closeScope(sepIdentifier)
    }

    def isPathMarkedInfeasible: Boolean = Verifier.config.analyzeInfeasiblePaths && pcs.isPathMarkedInfeasible

    /**
     * Called by [[viper.silicon.rules.InfeasiblePath.canPathBeSkipped]] when a rule skips its usual work because the
     * current path is known to be infeasible, in order to record what the rule would have contributed to the analysis.
     * Does nothing here since infeasible paths are only handled if the dependency analysis is enabled; see
     * DependencyAnalysisAwareDecider.
     */
    def handleInfeasiblePath(hasAssertions: Boolean, hasAssumptions: Boolean, analysisInfos: AnalysisInfos): Unit = {}

    def setCurrentBranchCondition(t: Term, te: (ast.Exp, Option[ast.Exp]), analysisInfos: AnalysisInfos): Unit =
      if (!isPathMarkedInfeasible) {
        pathConditions.setCurrentBranchCondition(t, te)
        val debugBC = Option.when(te._2.isDefined)(
          DebugExp.awaitTerm("Branch condition", te._1, te._2.get, isInternal = false))
        assume(t, debugBC, analysisInfos)
      }

    def setPathConditionMark(): Mark = pathConditions.mark()

    /* Assuming facts */

    def startDebugSubExp(): Unit =
      if (debugMode) pathConditions.startDebugSubExp()

    def finishDebugSubExp(description: String): Unit =
      if (debugMode) pathConditions.finishDebugSubExp(description)

    def addDebugNode(debugNode: AnyDebugNode, analysisInfos: AnalysisInfos): Unit = {
      // Only set when the dependency analysis is enabled for the member this node is from, see
      // AnalysisInfos.default; a plain string, so a client needs no further knowledge of the analysis to show it.
      if (analysisInfos.analysisEnabled) debugNode.withDependencySource(analysisInfos.getSourceInfo.toString)
      pathConditions.addDebugNode(debugNode)
    }

    // Assume a single term with its debugAssumption
    def assume(term: Term, debugAssumption: Option[PreDebugAssumption],
               analysisInfos: AnalysisInfos,
               enforceAssumption: Boolean = false): Unit = {
      assumeSingle(term, debugAssumption, isDefinition = false, enforceAssumption = enforceAssumption, analysisInfos)
    }

    // Assumes terms, and puts them into the debug group as generic assumptions
    def assume(terms: Iterable[Term],
               debugGroup: Option[PreDebugGroup],
               isInternal: Boolean,
               enforceAssumption: Boolean,
               analysisInfos: AnalysisInfos): Unit = {
      assumeGroup(terms, debugGroup, isInternal, isDefinition = false, enforceAssumption, analysisInfos)
    }

    // Assumes each term; in debug mode, create a generic assumption from the Exp and add it to the group
    def assume(termsAndExps: Iterable[(Term, Option[Exp])],
               debugGroup: Option[PreDebugGroup],
               analysisInfos: AnalysisInfos): Unit = {
      val filteredTermExps = termsAndExps.filterNot(te => isKnownToBeTrue(te._1))
      if (filteredTermExps.nonEmpty) {
        val filteredTerms = InsertionOrderedSet(filteredTermExps.map(_._1))
        assumeWithoutSmokeChecks(filteredTerms, isDefinition = false, analysisInfos)
        if (debugMode) {
          val children = filteredTermExps.map[AnyDebugNode] { case (t, e) => DebugExp(t, e, e, isInternal = e.isEmpty) }
          val group = debugGroup.mapOrElse(g => g(InsertionOrderedSet(children)), DebugGroup("Unknown Group", children))
          addDebugNode(group.withTerms(filteredTerms), analysisInfos)
        }
      }
    }

    // Separately assumes terms and adds the debugGroup, when we can't easily
    // align each term to a leaf in the debugGroup
    def assume(terms: Iterable[Term],
               debugGroup: Option[DebugGroupNode[_]],
               enforceAssumption: Boolean,
               analysisInfos: AnalysisInfos): Unit = {
      val filteredTerms = InsertionOrderedSet(if (enforceAssumption) terms else terms.filterNot(isKnownToBeTrue))
      if (filteredTerms.nonEmpty) {
        assumeWithoutSmokeChecks(filteredTerms, isDefinition = false, analysisInfos)
        // Record the terms actually assumed, which can differ from those of the group's children, even if
        // no child describes them: the debugger replays assumptions from the recorded nodes.
        if (debugMode) {
          val group = debugGroup.getOrElse(
            DebugGroup("Unknown Group", filteredTerms.map[AnyDebugNode](DebugExp(_, None, None, isInternal = true))))
          addDebugNode(group.withTerms(filteredTerms), analysisInfos)
        }
      }
    }

    def assumeDefinition(term: Term,
                         debugExp: Option[PreDebugAssumption],
                         analysisInfos: AnalysisInfos): Unit = {
      assumeSingle(term, debugExp, isDefinition = true, enforceAssumption = false, analysisInfos)
    }

    // Note, definitions are always assumed to be internal
    def assumeDefinition(terms: Iterable[Term],
                         debugGroup: Option[PreDebugGroup],
                         analysisInfos: AnalysisInfos): Unit = {
      assumeGroup(terms, debugGroup, isInternal = true, isDefinition = true, enforceAssumption = false, analysisInfos)
    }

    private def assumeSingle(term: Term,
                             debugExp: Option[PreDebugAssumption],
                             isDefinition: Boolean,
                             enforceAssumption: Boolean,
                             analysisInfos: AnalysisInfos): Unit = {
      if (enforceAssumption || !isKnownToBeTrue(term)) {
        assumeWithoutSmokeChecks(InsertionOrderedSet(term), isDefinition, analysisInfos)
        if (debugMode) {
          val assumption = debugExp.getOrElse(DebugExp.awaitTerm("Unknown internal assumption", isInternal = true))
          addDebugNode(assumption(term), analysisInfos)
        }
      }
    }

    private def assumeGroup(terms: Iterable[Term],
                            debugGroup: Option[PreDebugGroup],
                            isInternal: Boolean,
                            isDefinition: Boolean,
                            enforceAssumption: Boolean,
                            analysisInfos: AnalysisInfos): Unit = {
      val filteredTerms = InsertionOrderedSet(if (enforceAssumption) terms else terms.filterNot(isKnownToBeTrue))
      if (filteredTerms.nonEmpty) {
        assumeWithoutSmokeChecks(filteredTerms, isDefinition, analysisInfos)
        if (debugMode) {
          val children = filteredTerms.map[AnyDebugNode](DebugExp(_, None, None, isInternal))
          val group = debugGroup.mapOrElse(g => g(children), DebugGroup("Unknown Group", children))
          addDebugNode(group.withTerms(filteredTerms), analysisInfos)
        }
      }
    }

    // Used in the interactive debugger session
    def debuggerAssume(terms: Iterable[Term], de: AnyDebugNode): Unit = {
      val id = Option(de).map(_.id)
      terms.zipWithIndex.foreach { case (t, i) =>
        if (!_debuggerAssumedTerms.contains(t)) {
          _debuggerAssumedTerms += t
          // Named so that a later successful :prove can show whether this assumption was in the UNSAT core
          // (see Prover#enableUnsatCoreTracking, SiliconDebugSession.prove).
          prover.assume(t, id.map(DebugCounter.unsatCoreLabel(_, i)))
        }
      }
    }

    protected def assumeWithoutSmokeChecks(terms: InsertionOrderedSet[Term],
                                           isDefinition: Boolean = false,
                                           analysisInfos: AnalysisInfos): Unit =
      assumeWithoutSmokeChecksInternal(terms, isDefinition, _ => None)(t => prover.assume(t))

    protected def assumeWithoutSmokeChecksInternal(terms: InsertionOrderedSet[Term], isDefinition: Boolean, nodeIds: Term => Option[Int])(proverAssume: Term => Unit): Unit =
      if (!isPathMarkedInfeasible) {
        val assumeRecord = new DeciderAssumeRecord(terms)
        val sepIdentifier = symbExLog.openScope(assumeRecord)

        /* Add terms to Silicon-managed path conditions */
        if (isDefinition) {
          terms foreach (t => pathConditions.addDefinition(t, nodeIds(t)))
        } else {
          terms foreach (t => pathConditions.add(t, nodeIds(t)))
        }

        /* Add terms to the prover's assumptions */
        terms foreach proverAssume

        symbExLog.closeScope(sepIdentifier)
      }

    /* Asserting facts */

    def checkSmoke(analysisInfos: AnalysisInfos, isAssert: Boolean=false): Boolean = {
      checkSmokeInternal(isAssert)
    }

    protected def checkSmokeInternal(isAssert: Boolean): Boolean = {
      val timeout = if (isAssert) Verifier.config.assertTimeout.toOption else Verifier.config.checkTimeout.toOption
      val result = prover.check(timeout) == Unsat
      if(result) pcs.markPathInfeasible(true)
      result
    }

    override def handleFailedAssertion(failedAssertion: Term,
                                       debugAssumption: Option[PreDebugAssumption],
                                       analysisInfos: AnalysisInfos,
                                       assumeFailedAssertion: Boolean): Unit = {
      if (assumeFailedAssertion) {
        assume(failedAssertion, debugAssumption, failedAssertionInfos(analysisInfos))
        failedAssertion match {
          case False => checkSmoke(analysisInfos)
          case _ =>
        }
      }
    }

    /* The infos to use when a failed assertion is subsequently assumed. */
    protected def failedAssertionInfos(analysisInfos: AnalysisInfos): AnalysisInfos = analysisInfos

    def check(t: Term, timeout: Int, analysisInfos: AnalysisInfos): Boolean =
      checkWithNodeId(t, timeout, analysisInfos)._1

    def checkWithNodeId(t: Term, timeout: Int, analysisInfos: AnalysisInfos): (Boolean, Option[Int]) =
      deciderAssert(t, analysisInfos, Some(timeout), isCheck=true)

    def assert(t: Term, analysisInfos: AnalysisInfos)(Q:  Boolean => VerificationResult): VerificationResult =
        assert(t, analysisInfos,  timeout=Verifier.config.assertTimeout.toOption)(Q)

    def assert(t: Term, analysisInfos: AnalysisInfos, timeout: Option[Int])(Q:  Boolean => VerificationResult): VerificationResult = {
      val (success, _) = deciderAssert(t, analysisInfos, timeout)

      // If the SMT query was not successful, store it (possibly "overwriting"
      // any previously saved query), otherwise discard any query we had saved
      // previously (it did not cause a verification failure) and ignore the
      // current one, because it cannot cause a verification error.
      if (success)
        symbExLog.discardSMTQuery()
      else
        symbExLog.setSMTQuery(t)

      Q(success)
    }

    private def deciderAssert(t: Term, analysisInfos: AnalysisInfos, timeout: Option[Int], isCheck: Boolean=false): (Boolean, Option[Int]) = {
      val assertRecord = new DeciderAssertRecord(t, timeout)
      val sepIdentifier = symbExLog.openScope(assertRecord)

      val result = if (isKnownToBeTrue(t)) (true, None) else deciderAssertInternal(t, timeout, analysisInfos, isCheck)

      symbExLog.closeScope(sepIdentifier)
      result
    }

    protected def deciderAssertInternal(t: Term, timeout: Option[Int], analysisInfos: AnalysisInfos, isCheck: Boolean): (Boolean, Option[Int]) =
      (proverAssert(t, timeout)(prover.assert(t, timeout)), None)

    protected def isKnownToBeTrue(t: Term): Boolean = t match {
      case True => true
      // case eq: BuiltinEquals => eq.p0 == eq.p1 /* WARNING: Blocking trivial equalities might hinder axiom triggering. */
      case _ if pcs.assumptions contains t => true
      case q: Quantification if q.body == True => true
      case and: And => and.ts.forall(isKnownToBeTrue)
      case _ => false
    }

    protected def proverAssert(t: Term, timeout: Option[Int])(invokeProver: => Boolean): Boolean = {
      val assertRecord = new ProverAssertRecord(t, timeout)
      val sepIdentifier = symbExLog.openScope(assertRecord)

      val result = isPathMarkedInfeasible || invokeProver

      symbExLog.whenEnabled {
        assertRecord.statistics = Some(symbExLog.deltaStatistics(prover.statistics()))
      }

      symbExLog.closeScope(sepIdentifier)

      result
    }

    /* Fresh symbols */

    def fresh(id: String, argSorts: Seq[Sort], resultSort: Sort): Function =
      prover_fresh[Fun](id, argSorts, resultSort, false)

    def fresh(id: String, sort: Sort, pType: Option[PType]): Var = {
      val term = prover_fresh[Var](id, Nil, sort, false)
      if (debugMode) debugVariableTypes += (term.id.name -> pType.get)
      term
    }

    def fresh(s: Sort, pType: Option[PType]): Var = {
      val term = prover_fresh[Var]("$t", Nil, s, false)
      if (debugMode) debugVariableTypes += (term.id.name -> pType.get)
      term
    }

    def fresh(v: ast.AbstractLocalVar): (Var, Option[ast.LocalVarWithVersion]) = {
      val withExp = debugMode
      val term = fresh(v.name, symbolConverter.toSort(v.typ), Option.when(withExp)(extractPTypeFromExp(v)))
      (term, Option.when(withExp)(LocalVarWithVersion(simplifyVariableName(term.id.name), v.typ)(v.pos, v.info, v.errT)))
    }

    def freshARP(id: String = "$k"): (Var, Term, Option[ast.LocalVarWithVersion]) = {
      val permVar = prover_fresh[Var](id, Nil, sorts.Perm, true)
      val permVarConstraints = IsReadPermVar(permVar)
      if (debugMode) debugVariableTypes += (permVar.id.name -> PPrimitiv(PReserved(PKw.Perm)((NoPosition, NoPosition)))())
      (permVar, permVarConstraints, Option.when(debugMode)(LocalVarWithVersion(simplifyVariableName(permVar.id.name), ast.Perm)()))
    }

    def freshMacro(id: String, formalArgs: Seq[Var], body: Term): MacroDecl = {
      val name = identifierFactory.fresh(id)
      val macroDecl = MacroDecl(name, formalArgs, body)

      prover.declare(macroDecl)

      _declaredFreshMacros = _declaredFreshMacros :+ macroDecl /* [BRANCH-PARALLELISATION] */
      _declaredFreshMacroNames = _declaredFreshMacroNames + name.name

      macroDecl
    }

    def appliedFresh(id: String, sort: Sort, appliedArgs: Seq[Term]): App = {
      val appliedSorts = appliedArgs.map(_.sort)
      val func = fresh(id, appliedSorts, sort)

      App(func, appliedArgs)
    }

    private def prover_fresh[F <: Function : ClassTag]
                            (id: String, argSorts: Seq[Sort], resultSort: Sort, isARP: Boolean)
                            : F = {
//      context.bookkeeper.freshSymbols += 1

      val proverFun = prover.fresh(id, argSorts, resultSort)

      val destClass = classTag[F].runtimeClass

      val fun: F =
        if (proverFun.getClass == destClass)
          proverFun.asInstanceOf[F]
        else
          destClass match {
            case c if c == classOf[Var] =>
              Predef.assert(proverFun.argSorts.isEmpty)
              Var(proverFun.id, proverFun.resultSort, isARP).asInstanceOf[F]
            case c if c == classOf[Fun] => proverFun.asInstanceOf[F]
            case c if c == classOf[DomainFun] =>
              DomainFun(proverFun.id, proverFun.argSorts, proverFun.resultSort).asInstanceOf[F]
            case c if c == classOf[HeapDepFun] =>
              HeapDepFun(proverFun.id, proverFun.argSorts, proverFun.resultSort).asInstanceOf[F]
          }

      val decl = FunctionDecl(fun)
      _declaredFreshFunctions = _declaredFreshFunctions + decl /* [BRANCH-PARALLELISATION] */

      fun
    }

    def createAlias(t: Term, s: State): Term = {
      t match {
        /* No aliases are introduced while a wand is being packaged (packagingWandSnapshots
         * is non-empty): terms may then contain the wand's snapshot root, which ends up as a
         * quantified variable in the MWSF definition. A macro whose body mentions the root
         * would refer to the global constant rather than the bound variable. */
        case hvr: HasVarRepr if hvr.varRepr.isEmpty && s.quantifiedVariables.isEmpty && s.packagingWandSnapshots.isEmpty && s.isMethodVerification =>
          val md = freshMacro("tmpTerm", Seq(), t)
          val mcr = Macro(md.id, Seq(), md.body.sort)
          hvr.varRepr = Some(App(mcr, Seq()))
          t
        case _ => t
      }
    }


/* [BRANCH-PARALLELISATION] */
    def freshFunctions: Set[FunctionDecl] = _declaredFreshFunctions
    def freshMacros: Vector[MacroDecl] = _declaredFreshMacros

    def declareAndRecordAsFreshFunctions(functions: Set[FunctionDecl]): Unit = {
      for (f <- functions) {
        if (!_declaredFreshFunctions.contains(f)) {
          prover.declare(f)
          _declaredFreshFunctions = _declaredFreshFunctions + f
        }
      }
    }

    def declareAndRecordAsFreshMacros(macros: Seq[MacroDecl]): Unit = {
      for (m <- macros) {
        if (!_declaredFreshMacroNames.contains(m.id.name)) {
          prover.declare(m)
          _declaredFreshMacros = _declaredFreshMacros.appended(m)
          _declaredFreshMacroNames = _declaredFreshMacroNames + m.id.name
        }
      }
    }

    /* Misc */

    def statistics(): Map[String, String] = prover.statistics()

    override def generateModel(): Unit = {
      val timeout = Verifier.config.assertTimeout.toOption
      proverAssert(False, timeout)(prover.assert(False, timeout))
    }

    override def getModel(): Model = prover.getModel()

    override def hasModel(): Boolean = prover.hasModel()

    override def isModelValid(): Boolean = prover.isModelValid()

    override def clearModel(): Unit = prover.clearLastAssert()
  }
}
