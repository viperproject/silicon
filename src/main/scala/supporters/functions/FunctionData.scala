// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

package viper.silicon.supporters.functions

import scala.annotation.unused
import com.typesafe.scalalogging.LazyLogging
import viper.silver.ast
import viper.silver.ast.utility.Functions
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.dependencyAnalysis.{DependencyAnalysisAxiomInfo, AnalysisInfos, DependencyAnalyzer}
import viper.silicon.interfaces.FatalResult
import viper.silicon.rules.{InverseFunctions, PermMapDefinition, SnapshotMapDefinition, functionSupporter}
import viper.silicon.state.terms._
import viper.silicon.state.terms.predef._
import viper.silicon.state.{FunctionPreconditionTransformer, Identifier, IdentifierFactory, SymbolConverter}
import viper.silicon.supporters.PredicateData
import viper.silicon.utils.ast.simplifyVariableName
import viper.silicon.verifier.Verifier
import viper.silicon.{Config, Map, Stack, toMap}
import viper.silver.ast.LocalVarWithVersion
import viper.silver.dependencyAnalysis._
import viper.silver.parser.PUnknown
import viper.silver.reporter.{InternalWarningMessage, Reporter}

trait FunctionRecorderHandler {

  protected[functions] var locToSnap: Map[(ast.LocationAccess, Seq[ExpContext]), Term] = Map.empty
  protected[functions] var fappToSnap: Map[(ast.FuncApp, Seq[ExpContext]), Term] = Map.empty
  protected[this] var freshFvfsAndDomains: InsertionOrderedSet[(SnapshotMapDefinition, Stack[Term])] = InsertionOrderedSet.empty
  protected[this] var freshPermMaps: InsertionOrderedSet[PermMapDefinition] = InsertionOrderedSet.empty
  protected[this] var freshFieldInvs: InsertionOrderedSet[InverseFunctions] = InsertionOrderedSet.empty
  protected[this] var freshConstrainedVars: InsertionOrderedSet[(Var, Term)] = InsertionOrderedSet.empty
  protected[this] var freshConstraints: InsertionOrderedSet[Term] = InsertionOrderedSet.empty
  protected[this] var freshSnapshots: InsertionOrderedSet[Function] = InsertionOrderedSet.empty
  protected[this] var freshPathSymbols: InsertionOrderedSet[Function] = InsertionOrderedSet.empty
  protected[this] var freshMacros: InsertionOrderedSet[MacroDecl] = InsertionOrderedSet.empty
  protected[this] var freshSymbolsAcrossAllPhases: InsertionOrderedSet[Decl] = InsertionOrderedSet.empty

  private[functions] def getFreshFieldInvs: InsertionOrderedSet[InverseFunctions] = freshFieldInvs

  private[functions] def getFreshConstrainedVars: InsertionOrderedSet[Var] = freshConstrainedVars.map(_._1)

  def getFreshSymbolsAcrossAllPhases: InsertionOrderedSet[Decl] = freshSymbolsAcrossAllPhases

  def addRecorders(recorders: Seq[FunctionRecorder], additionalFunctionDecls: Seq[Decl] = Seq()): Unit = {
    val mergedFunctionRecorder: FunctionRecorder =
      if (recorders.isEmpty)
        NoopFunctionRecorder
      else
        recorders.tail.foldLeft(recorders.head)((summaryRec, nextRec) => summaryRec.merge(nextRec))

    locToSnap = mergedFunctionRecorder.locToSnap
    fappToSnap = mergedFunctionRecorder.fappToSnap
    freshFvfsAndDomains = mergedFunctionRecorder.freshFvfsAndDomains
    freshPermMaps = mergedFunctionRecorder.freshPermMaps
    freshFieldInvs = mergedFunctionRecorder.freshFieldInvs
    freshConstrainedVars = mergedFunctionRecorder.freshConstrainedVars
    freshConstraints = mergedFunctionRecorder.freshConstraints
    freshSnapshots = mergedFunctionRecorder.freshSnapshots
    freshPathSymbols = mergedFunctionRecorder.freshPathSymbols
    freshMacros = mergedFunctionRecorder.freshMacros

    freshSymbolsAcrossAllPhases ++= freshPathSymbols map FunctionDecl
    freshSymbolsAcrossAllPhases ++= freshConstrainedVars.map(pair => FunctionDecl(pair._1))
    freshSymbolsAcrossAllPhases ++= freshSnapshots map FunctionDecl
    freshSymbolsAcrossAllPhases ++= freshFieldInvs.flatMap(i => (i.inverses ++ i.images) map FunctionDecl)
    freshSymbolsAcrossAllPhases ++= freshMacros

    freshSymbolsAcrossAllPhases ++= freshFvfsAndDomains map (_._1) map (fvfDef =>
      fvfDef.sm match {
        case x: Var => ConstDecl(x)
        case App(f: Function, _) => FunctionDecl(f)
        case other => sys.error(s"Unexpected SM $other of type ${other.getClass.getSimpleName}")
      })
    freshSymbolsAcrossAllPhases ++= freshPermMaps map (pmDef =>
      pmDef.pm match {
        case x: Var => ConstDecl(x)
        case App(f: Function, _) => FunctionDecl(f)
        case other => sys.error(s"Unexpected permission map $other of type ${other.getClass.getSimpleName}")
      })
    freshSymbolsAcrossAllPhases ++= additionalFunctionDecls
  }
}

class FunctionData(val programFunction: ast.Function,
                   val height: Int,
                   val quantifiedFields: InsertionOrderedSet[ast.Field],
                   val program: ast.Program)
                  /* Note: Holding references to fixed symbol converter, identifier factory, ...
                   *       (instead of going through a verifier) is only safe if these are
                   *       either effectively independent of verifiers or if they are not used
                   *       with/in the context of different verifiers.
                   */
                  (symbolConverter: SymbolConverter,
                   private[functions] val expressionTranslator: HeapAccessReplacingExpressionTranslator,
                   identifierFactory: IdentifierFactory,
                   predicateData: ast.Predicate => PredicateData,
                   val functionEncoding: FunctionEncoding,
                   @unused config: Config,
                   @unused reporter: Reporter)
    extends LazyLogging with FunctionRecorderHandler {

  /*
   * Properties computed from the constructor arguments
   */

  val function: HeapDepFun = symbolConverter.toFunction(programFunction, program)
  val stateArgs: Seq[Var] = functionEncoding.stateArgs(programFunction, program, identifierFactory)
  val limitedFunction = functionSupporter.limitedVersion(function)
  val statelessFunction = functionSupporter.statelessVersion(function, stateArgs.length)
  val preconditionFunction = functionSupporter.preconditionVersion(function)

  val formalArgs: Map[ast.AbstractLocalVar, Var] = toMap(
    for (arg <- programFunction.formalArgs;
         x = arg.localVar)
    yield
      x -> Var(identifierFactory.fresh(x.name),
               symbolConverter.toSort(x.typ), false))

  val formalResult = Var(identifierFactory.fresh(programFunction.result.name),
                         symbolConverter.toSort(programFunction.result.typ), false)

  val valFormalResultExp = Option.when(Verifier.config.enableDebugging())(LocalVarWithVersion(simplifyVariableName(formalResult.id.name), programFunction.result.typ)())

  val arguments = stateArgs ++ formalArgs.values
  val argumentsDuringFunctionVerification = Seq(`?s`) ++ formalArgs.values
  val argumentExpsDuringFunctionVerification =
    if (Verifier.config.enableDebugging()) {
      Seq(Some(ast.LocalVar(`?s`.id.name, ast.InternalType)())) ++ formalArgs.keys.map(Some(_))
    } else {
      Seq.fill(1 + formalArgs.size)(None)
    }
  val argumentExps =
    if (Verifier.config.enableDebugging())
      Seq(Some(ast.LocalVar(`?s`.id.name, ast.InternalType)())) ++ formalArgs.keys.map(Some(_))
    else
      Seq.fill(stateArgs.size + formalArgs.size)(None)

  val isAnalysisEnabled: Boolean = Verifier.config.isDependencyAnalysisEnabled &&
    DependencyAnalyzer.extractEnableAnalysisFromInfo(programFunction.info).getOrElse(true)
  val defaultAnalysisInfo: AnalysisInfos = AnalysisInfos.default(isAnalysisEnabled)

  val functionApplication = App(function, stateArgs ++ formalArgs.values.toSeq)
  val limitedFunctionApplication = App(limitedFunction, stateArgs ++ formalArgs.values.toSeq)
  val triggerFunctionApplication = App(statelessFunction, formalArgs.values.toSeq)
  val preconditionFunctionApplication = App(preconditionFunction, stateArgs ++ formalArgs.values.toSeq)


  private val bodyAnalysisInfo: DependencyAnalysisAxiomInfo = {
    val analysisInfos = if (programFunction.body.isDefined) {
      defaultAnalysisInfo.addInfo(programFunction.body.get.info, programFunction.body.get)
        .withJoinInfo(SimpleDependencyAnalysisJoin(DependencyAnalysisSourceInfo.createAnalysisSourceInfo(programFunction.body.get), JoinType.Sink, EdgeType.Down))
    } else
      defaultAnalysisInfo.withInfo(StringDependencyAnalysisSourceInfo("unverified function body"), OriginType.Internal)

    DependencyAnalysisAxiomInfo(analysisInfos, programFunction.name)
  }


  val auxiliaryAxiomInfo: DependencyAnalysisAxiomInfo =
    DependencyAnalysisAxiomInfo(defaultAnalysisInfo.withInfo(StringDependencyAnalysisSourceInfo("Auxiliary Axiom"), OriginType.Internal), programFunction.name)

  val limitedAxiomWithInfo: (Quantification, DependencyAnalysisAxiomInfo) =    
    (Forall(arguments,
           BuiltinEquals(limitedFunctionApplication, functionApplication),
           Trigger(functionApplication)),
      DependencyAnalysisAxiomInfo(defaultAnalysisInfo.withInfo(StringDependencyAnalysisSourceInfo("Limited Axiom"), OriginType.Internal), programFunction.name))

  val limitedAxiom: Quantification = limitedAxiomWithInfo._1

  val triggerAxiomWithInfo: (Quantification, DependencyAnalysisAxiomInfo) =
    (Forall(arguments, triggerFunctionApplication, Trigger(limitedFunctionApplication)),
      DependencyAnalysisAxiomInfo(defaultAnalysisInfo.withInfo(StringDependencyAnalysisSourceInfo("Trigger Axiom"), OriginType.Trigger), programFunction.name))

  val triggerAxiom: Quantification = triggerAxiomWithInfo._1

  /*
   * Data collected during phases 1 (well-definedness checking) and 2 (verification)
   */

  /* TODO: Analogous to fresh FVFs, Nadja records PSFs in the FunctionRecorder,
   *       but they are never used. My guess is, that QP assertions over predicates
   *       are currently not really supported (incomplete? unsound?)
   */

  private[functions] var verificationFailures: Seq[FatalResult] = Vector.empty

  private[this] var phase = 0

  private[functions] def advancePhase(recorders: Seq[FunctionRecorder]): Unit = {
    assert(0 <= phase && phase <= 1, s"Cannot advance from phase $phase")

    val additionalDecls = if (phase == 0) functionEncoding.declsAfterWellDefinedness(this) else Seq()
    addRecorders(recorders, additionalDecls)
    phase += 1
  }


  private def generateNestedDefinitionalAxioms: InsertionOrderedSet[Term] = {
    val freshSymbols: Set[Identifier] = freshSymbolsAcrossAllPhases.map(_.id)

    def isBound(v: Var): Boolean = !arguments.contains(v) && !freshSymbols.contains(v.id)

    /* Snapshot map definitions are only assumed under the branch conditions under which they were
     * recorded (see Silicon issue #1039). Branch conditions recorded while verifying postconditions
     * may mention the function's result, which is replaced by the corresponding function
     * application, since not all axioms that include these definitions bind the result.
     * Definitions recorded inside a quantifier may mention its bound variables xs (snapshot maps
     * created there are parameterised by xs, see State.recordsForFunction), as may the guard. We
     * then emit (forall xs :: guard ==> defs), triggered by the applications of fresh symbols to xs,
     * which also occur in the translated quantifier body. */
    def guarded(guards: Stack[Term], defs: Seq[Term]): Term = {
      val guard = And(guards).replace(formalResult, limitedFunctionApplication)
      val body = Implies(guard, And(defs))
      val boundVars = body.freeVariables.filter(isBound).toSeq
      if (boundVars.isEmpty) {
        body
      } else {
        val triggers = And(defs).deepCollect {
          case app @ App(f, args) if freshSymbols.contains(f.id) && boundVars.forall(args.contains) => app
        }.distinct.map(Trigger(_))
        Forall(boundVars, body, triggers)
      }
    }

    val nestedTmp = (
         freshFieldInvs.flatMap(_.definitionalAxioms)
      ++ freshFvfsAndDomains.map { case (fvfDef, guards) =>
           guarded(guards, fvfDef.domainDefinitions ++ fvfDef.valueDefinitions) }
      ++ freshPermMaps.flatMap (pmDef => pmDef.valueDefinitions)
      ++ freshConstrainedVars.map(_._2)
      ++ freshConstraints)

    val nested = if (!Verifier.config.isDependencyAnalysisEnabled) nestedTmp
      else nestedTmp.map(_.transform{
        case v: Var if DependencyAnalyzer.isAnalysisLabel(v) => True // replace dependency analysis labels by True to avoid errors
      }())

    // Filter out nested definitions that contain free variables.
    // This should not happen, but currently can, due to bugs in the function axiomatisation code.
    // Fixing these bugs with the current way functions are axiomatised will be very difficult,
    // but they should be resolved with Mauro's current work on heap snapshots.
    // Once his changes are merged in, the warnings below should be turned into errors.
    nested.filter(term => {
      val freeVars = term.freeVariables -- arguments
      val unknownVars = freeVars.filterNot(v => freshSymbols.contains(v.id))

      if (unknownVars.nonEmpty) {
        val messageText = (
            s"Found unexpected free variables $unknownVars "
          + s"in term $term during axiomatisation of function "
          + s"${programFunction.name}")

        reporter report InternalWarningMessage(messageText)
        logger warn messageText
      }

      unknownVars.isEmpty
    })
  }

  /*
   * Properties resulting from phase 1 (well-definedness checking)
   */

  lazy val translatedPres: Seq[Term] = {
    assert(1 <= phase && phase <= 2, s"Cannot translate precondition in phase $phase")

    expressionTranslator.translatePrecondition(program, programFunction.pres, this)
  }

  def postConditionInfo(post: ast.Exp): DependencyAnalysisAxiomInfo =
    DependencyAnalysisAxiomInfo(defaultAnalysisInfo.addInfo(post.info, post)
      .withJoinInfo(SimpleDependencyAnalysisJoin(DependencyAnalysisSourceInfo.createAnalysisSourceInfo(post), JoinType.Sink, EdgeType.Down)), programFunction.name)

  lazy val translatedPosts = {
    translatedPostsWithInfo.map(_._1)
  }

  lazy val translatedPostsWithInfo: Seq[(Term, DependencyAnalysisAxiomInfo)] = {
    assert(phase == 1, s"Postcondition axiom must be generated in phase 1, current phase is $phase")
    if (programFunction.posts.nonEmpty) {
      programFunction.posts.flatMap(_.topLevelConjuncts) map (p => (expressionTranslator.translatePostcondition(program, Seq(p), this).head, postConditionInfo(p)))
    } else {
      Seq()
    }
  }

  lazy val postAxiomWithInfo: Seq[(Term, DependencyAnalysisAxiomInfo)] = {
    assert(phase == 1, s"Postcondition axiom must be generated in phase 1, current phase is $phase")

    if (programFunction.posts.nonEmpty) {
      val pre = preconditionFunctionApplication
      val bodyBindings: Map[Var, Term] = Map(formalResult -> limitedFunctionApplication)

      def wrapBody(body: Term): Term = Let(toMap(bodyBindings), body)

      if (isAnalysisEnabled) {
       (functionEncoding.adaptAxiom(Forall(arguments, wrapBody(And(generateNestedDefinitionalAxioms)), Trigger(limitedFunctionApplication)), this), bodyAnalysisInfo) +:
          translatedPostsWithInfo.map({p =>
            (functionEncoding.adaptAxiom(And(Forall(arguments, wrapBody(Implies(pre, p._1)), Trigger(limitedFunctionApplication)), True), this), p._2)
          })
      } else {
        val innermostBody = And(generateNestedDefinitionalAxioms ++ List(Implies(pre, And(translatedPosts))))
        Seq((functionEncoding.adaptAxiom(Forall(arguments, wrapBody(innermostBody), Trigger(limitedFunctionApplication)), this),
          DependencyAnalysisAxiomInfo(defaultAnalysisInfo, programFunction.name)))
      }
    } else
      Seq.empty
  }

  lazy val postAxiom: Seq[Term] = postAxiomWithInfo.map(_._1)

  /*
   * Properties resulting from phase 2 (verification)
   */

  lazy val predicateTriggers: Map[String, App] = {
    val recursiveCallsAndUnfoldings: Seq[(ast.FuncApp, Seq[ast.Unfolding])] =
      Functions.recursiveCallsAndSurroundingUnfoldings(programFunction)

    val outerUnfoldings: Seq[ast.Unfolding] =
      recursiveCallsAndUnfoldings.flatMap(_._2.headOption)

    // predicateAccesses initially contains all predicate instances unfolded by the function
    var predicateAccesses: Seq[ast.PredicateAccess] =
      if (recursiveCallsAndUnfoldings.isEmpty)
        Vector.empty
      else
        outerUnfoldings map (_.acc.loc)

    // // Could add predicate instances from precondition as well, but currently not done (also not in Carbon)
    // predicateAccesses ++=
    //   programFunction.pres.flatMap(_.shallowCollect { case predAcc: ast.PredicateAccess => predAcc })

    // Only keep predicate instances whose arguments do not contain free variables
    predicateAccesses = {
      val functionArguments: Seq[ast.AbstractLocalVar] = programFunction.formalArgs.map(_.localVar)

      predicateAccesses.filter(predAcc =>
        predAcc.args.forall(arg => ast.utility.Expressions.freeVariablesExcluding(arg, functionArguments).isEmpty))
    }

    toMap(predicateAccesses.map(predAcc => {
      val predicate = program.findPredicate(predAcc.predicateName)
      val triggerFunction = predicateData(predicate).triggerFunction

      /* TODO: Don't use translatePrecondition - refactor expressionTranslator */
      val args = (
           functionEncoding.predicateTriggerStateArg(this, predAcc, expressionTranslator)
        +: expressionTranslator.translatePrecondition(program, predAcc.args, this))

      val fapp = App(triggerFunction, args)

      predicate.name -> fapp
    }))
  }

  lazy val optBody: Option[Term] = {
    assert(phase == 2, s"Definitional axiom must be generated in phase 2, current phase is $phase")

    expressionTranslator.translate(program, programFunction, this)
  }

  lazy val definitionalAxiomWithInfo: Option[(Term, DependencyAnalysisAxiomInfo)] = {
    assert(phase == 2, s"Definitional axiom must be generated in phase 2, current phase is $phase")

    optBody.map(translatedBody => {
      val pre = preconditionFunctionApplication
      val nestedDefinitionalAxioms = generateNestedDefinitionalAxioms
      val body = And(nestedDefinitionalAxioms ++ List(Implies(pre, And(BuiltinEquals(functionApplication, translatedBody)))))
      val funcAnn = programFunction.info.getUniqueInfo[ast.AnnotationInfo]
      val actualPredicateTriggers = funcAnn match {
        case Some(a) if a.values.contains("opaque") => Seq()
        case _ => predicateTriggers.values.toSeq
      }

      (functionEncoding.adaptAxiom(functionEncoding.definitionalAxiom(this, body, actualPredicateTriggers), this), bodyAnalysisInfo)
    })
  }

  lazy val definitionalAxiom: Option[Term] = definitionalAxiomWithInfo.map(_._1)

  lazy val bodyPreconditionPropagationAxiomWithInfo: Seq[(Term, DependencyAnalysisAxiomInfo)] = {
    val pre = preconditionFunctionApplication
    val bodyPreconditions = if (programFunction.body.isDefined) optBody.map(translatedBody => {
      val body = Implies(pre, FunctionPreconditionTransformer.transform(translatedBody, program))
      (functionEncoding.adaptAxiom(Forall(arguments, body, Seq(Trigger(functionApplication))), this), bodyAnalysisInfo)
    }) else None
    bodyPreconditions.toSeq
  }

  lazy val bodyPreconditionPropagationAxiom: Seq[Term] = bodyPreconditionPropagationAxiomWithInfo.map(_._1)

  lazy val postPreconditionPropagationAxiomWithInfo: Seq[(Term, DependencyAnalysisAxiomInfo)] = {
    val pre = preconditionFunctionApplication
    val postPreconditions = if (programFunction.posts.nonEmpty) {
      val bodyBindings: Map[Var, Term] = Map(formalResult -> limitedFunctionApplication)
      val bodies = translatedPostsWithInfo.map(tPost => (Let(bodyBindings,
        Implies(pre, FunctionPreconditionTransformer.transform(tPost._1, program))), tPost._2))
      bodies.map(b => (functionEncoding.adaptAxiom(Forall(arguments, b._1, Seq(Trigger(limitedFunctionApplication))), this), b._2))
    } else Seq()
    postPreconditions
  }

  lazy val postPreconditionPropagationAxiom: Seq[Term] = postPreconditionPropagationAxiomWithInfo.map(_._1)
}
