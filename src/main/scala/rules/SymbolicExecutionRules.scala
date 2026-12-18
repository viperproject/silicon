// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.silicon.rules

import viper.silicon.debugger.{DebugExp, PreDebugAssumption}
import viper.silicon.dependencyAnalysis.AnalysisInfos
import viper.silicon.interfaces.{Failure, SiliconDebuggingFailureContext, SiliconFailureContext, SiliconMappedCounterexample, SiliconNativeCounterexample, SiliconVariableCounterexample}
import viper.silicon.reporting.{SiliconRawCounterexample, SiliconResolvedCounterexample}
import viper.silicon.state.State
import viper.silicon.state.terms.{False, Term}
import viper.silicon.verifier.Verifier
import viper.silver.frontend.{ResolvedModel, RawModel, MappedModel, NativeModel, VariablesModel}
import viper.silver.ast
import viper.silver.verifier.errors.ErrorWrapperWithExampleTransformer
import viper.silver.verifier.{Counterexample, CounterexampleTransformer, VerificationError}
import viper.silver.reporter.BlockFailureMessage

trait SymbolicExecutionRules {
  /** Whether expressions are tracked alongside terms, i.e. whether debugging is enabled.
    *
    * This must not be cached: the rules are singleton objects, so a cached value would be the one of the
    * first verification in this JVM. A server that runs a verification without debugging and then one with
    * debugging enabled would otherwise produce states whose expressions are missing.
    */
  def debugOn: Boolean = Verifier.config.enableDebugging()

  /**
   * Records that `failedAssert` could not be proven. Only the final attempt (see [[State.isLastRetry]]) records the
   * failure: a failure in an earlier attempt may still be resolved by a subsequent retry and is thus not final.
   */
  protected def recordFailedAssertion(s: State, v: Verifier, failedAssert: Term,
                                      e: Option[ast.Exp], finalExp: Option[ast.Exp],
                                      analysisInfos: AnalysisInfos): Unit = {
    recordFailedAssertion(s, v, failedAssert, Option.when(debugOn)(DebugExp.awaitTerm(e, finalExp)), analysisInfos)
  }

  /** Like the above, for failed assertions that have no corresponding expressions, such as injectivity checks. */
  protected def recordFailedAssertion(s: State, v: Verifier, failedAssert: Term,
                                      debugAssumption: Option[PreDebugAssumption],
                                      analysisInfos: AnalysisInfos): Unit = {
    if (s.retryLevel == 0) v.decider.handleFailedAssertion(failedAssert, debugAssumption, analysisInfos, v.reportFurtherErrors())
  }

  /** Records a failure for which no specific assertion is available, such as missing permissions, by using `false`. */
  protected def recordFailedFalseAssertion(s: State, v: Verifier, analysisInfos: AnalysisInfos): Unit = {
    val falseExp = Option.when(debugOn)(ast.FalseLit()())
    recordFailedAssertion(s, v, False, falseExp, falseExp, analysisInfos)
  }

  protected def createFailure(ve: VerificationError, v: Verifier, s: State,
                              failedAssert: Term, failedAssertDescription: String): Failure = {
    createFailure(ve, v, s, failedAssert, failedAssertDescription, generateNewModel = false)
  }

  protected def createFailure(ve: VerificationError, v: Verifier, s: State,
                              failedAssert: Term, failedAssertDescription: String, generateNewModel: Boolean): Failure = {
    val debugFail = Option.when(debugOn)(DebugExp(Some(failedAssertDescription), isInternal = false, failedAssert, None, None))
    createFailure(ve, v, s, failedAssert, debugFail, generateNewModel)
  }

  protected def createFailure(ve: VerificationError, v: Verifier, s: State,
                              missingTermDescription: String): Failure = {
    createFailure(ve, v, s, missingTermDescription, generateNewModel = false)
  }

  protected def createFailure(ve: VerificationError, v: Verifier, s: State,
                              missingTermDescription: String, generateNewModel: Boolean): Failure = {
    val debugFail = Option.when(debugOn)(DebugExp(
      Some(s"Asserted term for '$missingTermDescription' not available, substituting false."),
      isInternal = false, False, None, None))
    createFailure(ve, v, s, False, debugFail, generateNewModel)
  }

  protected def createFailure(ve: VerificationError, v: Verifier, s: State,
                              failedAssert: Term, failedAssertExp: Option[ast.Exp]): Failure = {
    createFailure(ve, v, s, failedAssert, generateNewModel = false, failedAssertExp)
  }

  /**
    * Records the proof goal in both of its forms, the way [[viper.silicon.decider.Decider.assume]] records an
    * assumption: `failedAssertExp` as it is written in the program, and `failedAssertExpNew` with the values of
    * the state substituted in.
    *
    * Callers that have both should use this. Passing the evaluated form alone loses the connection to what the
    * program says -- the two are not interchangeable, since only the original still matches the node the
    * frontend built, and a frontend can therefore no longer tell which of its own expressions failed.
    */
  protected def createFailure(ve: VerificationError, v: Verifier, s: State, failedAssert: Term,
                              failedAssertExp: Option[ast.Exp], failedAssertExpNew: Option[ast.Exp]): Failure = {
    val debugFail = Option.when(debugOn)(DebugExp(None, isInternal = false, failedAssert,
      failedAssertExp.orElse(failedAssertExpNew), failedAssertExpNew.orElse(failedAssertExp)))
    createFailure(ve, v, s, failedAssert, debugFail, false)
  }

  protected def createFailure(ve: VerificationError, v: Verifier, s: State,
                              failedAssert: Term, generateNewModel: Boolean, failedAssertExp: Option[ast.Exp]): Failure = {
    val debugFail = Option.when(debugOn)(DebugExp(Some("Failed assertion"),
      isInternal = false, failedAssert, failedAssertExp, failedAssertExp))
    createFailure(ve, v, s, failedAssert, debugFail, generateNewModel)
  }

  protected def createFailure(ve: VerificationError, v: Verifier, s: State,
                              failedAssert: Term, failedAssertDebug: Option[DebugExp], generateNewModel: Boolean): Failure = {
    if (s.retryLevel == 0 && !ve.isExpected) {
      if (Verifier.config.generateBlockMessages()) {
        s.currentMember.foreach((member) => {
          val memberName = member.name
          s.currentBlock.foreach((block) =>
            v.reporter.report(BlockFailureMessage(memberName, block._1, block._2))
          )
        })
      }

      v.errorsReportedSoFar.incrementAndGet()
    }

    var ceTrafo: Option[CounterexampleTransformer] = None
    val res = ve match {
      case ErrorWrapperWithExampleTransformer(wrapped, trafo) =>
        ceTrafo = Some(trafo)
        wrapped
      case _ => ve
    }
    if (v != null && (Verifier.config.reportReasonUnknown() || Verifier.config.counterexample.toOption.isDefined)) {
      if (generateNewModel || !v.decider.hasModel()) {
        v.decider.generateModel()
      }
    }
    val counterexample: Option[Counterexample] = if (v != null && Verifier.config.counterexample.toOption.isDefined) {
      if (v.decider.isModelValid()) {
        val nativeModel = v.decider.getModel()
        val ce_type = Verifier.config.counterexample()
        val ce: Counterexample = ce_type match {
          case NativeModel =>
            val oldHeaps = s.oldHeaps.map { case (label, heap) => label -> heap.values }
            SiliconNativeCounterexample(s.g, s.h.values, oldHeaps, nativeModel)
          case VariablesModel =>
            SiliconVariableCounterexample(s.g, nativeModel)
          case MappedModel =>
            SiliconMappedCounterexample(s.g, s.h.values, s.oldHeaps, nativeModel, s.program)
          case RawModel => SiliconRawCounterexample(nativeModel, s.g, s.h.values, s.oldHeaps, s.program)
          case ResolvedModel => SiliconResolvedCounterexample(nativeModel, s.g, s.h.values, s.oldHeaps, s.program)
        }
        val finalCE = ceTrafo match {
          case Some(trafo) => trafo.f(ce)
          case _ => ce
        }
        Some(finalCE)
      } else None
    } else None

    val reasonUnknown = if (v != null && Verifier.config.reportReasonUnknown()) {
      Some(v.decider.prover.getReasonUnknown())
    } else {
      None
    }

    val branchconditions = if (Verifier.config.enableBranchconditionReporting()) {
      v.decider.pcs.branchConditionExps.map(_._1)
        .filterNot(e => e.isInstanceOf[viper.silver.ast.TrueLit]) /* remove "true" bcs introduced by viper.silicon.utils.ast.BigAnd */
    } else Seq()

    if (Verifier.config.enableDebugging()){
      val assumptions = v.decider.pcs.assumptionExps
      res.failureContexts = Seq(SiliconDebuggingFailureContext(v.decider.pcs.branchConditions,
        v.decider.pcs.branchConditionExps.map(bce => bce._1 -> bce._2.get),
        counterexample, reasonUnknown, Some(s), Some(v), v.decider.prover.getAllEmits(), v.decider.prover.preambleAssumptions,
        v.decider.macroDecls, v.decider.functionDecls, assumptions, failedAssert, failedAssertDebug.get,
        v.decider.pcs.analysisLabels.toSeq, v.decider.chunkOrigins))
    } else {
      res.failureContexts = Seq(SiliconFailureContext(branchconditions, counterexample, reasonUnknown))
    }

    val failure = Failure(res, v.reportFurtherErrors())
    // A debugger may pause at the failure. A first attempt that fails is retried, so its failure is not final.
    if (s.isLastRetry) v.debugHook.foreach(_.failed(s, v, failure))
    failure

  }
}
