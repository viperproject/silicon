// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

package viper.silicon.tests

import org.scalatest.funsuite.AnyFunSuite
import viper.silicon.Silicon
import viper.silicon.debugger.SiliconDebuggerCli

class DebuggerCliTests extends AnyFunSuite {

  /**
    * Runs the debugger's REPL on the only failure of a program. Each input is computed from what the REPL has printed
    * so far, because the ids of assumptions are not known in advance.
    *
    * @return everything the REPL printed.
    */
  private def runCli(fileName: String, extraArgs: List[String] = Nil)(inputs: (String => String)*): String = {
    val backend = new Silicon(List("startedBy" -> s"Unit test ${this.getClass.getSimpleName}"))
    backend.parseCommandLine(List("--enableDebugging", "--ignoreFile", "dummy.sil") ++ extraArgs)
    backend.start()
    try {
      val frontend = new tests.DummyFrontend
      frontend.init(backend)
      val program = tests.loadProgram("debuggerCli/", fileName, frontend)
      backend.verify(program)

      val output = new StringBuilder
      val remaining = inputs.iterator
      val session = backend.debugSession.getOrElse(fail("no debug session was started"))
      new SiliconDebuggerCli(session,
        () => if (remaining.hasNext) remaining.next()(output.toString) else "q",
        line => output.append(line).append("\n")).run()
      assert(!remaining.hasNext, s"the REPL stopped before reading all inputs:\n$output")
      output.toString
    } finally {
      backend.stop()
    }
  }

  private def line(text: String): String => String = _ => text

  /** The id of the last assumption printed whose text starts with `start`. */
  private def idOf(output: String, start: String): String =
    raw"\[(\d+)\] ".r.findAllMatchIn(output).filter(m => output.startsWith(start, m.end)).toSeq.lastOption
      .map(_.group(1)).getOrElse(fail(s"no assumption starting with $start in:\n$output"))

  test("shows where an assumption came from, if the dependency analysis is enabled") {
    val output = runCli("forall", extraArgs = List("--dependencyAnalysis", "computeGraphOnly",
      "--proverArgs", "proof=true unsat-core=true", "--assertionMode", "pp"))(line("p"))
    // The forall is from the precondition of `one`, on line 5.
    assert(output.contains("(from: ") && output.contains("forall.vpr @ line 5"), output)
  }

  test("shows where a heap chunk's permission came from, if the dependency analysis is enabled") {
    val output = runCli("fold", extraArgs = List("--dependencyAnalysis", "computeGraphOnly",
      "--proverArgs", "proof=true unsat-core=true", "--assertionMode", "pp"))()
    // cell(x) is inhaled from the precondition of readCell, on line 8.
    assert(output.contains("cell(x@1") && output.contains("(from: ") && output.contains("fold.vpr @ line 8"), output)
  }

  test("does not crash on a method call, with the dependency analysis enabled") {
    // callArgumentBindings binds a called method's parameters to fresh variables when the dependency analysis is
    // enabled, which crashed in debug mode: neither the fresh variable nor the assumption equating it with the
    // argument had the expression/DebugExp debug mode assumes every one of them has.
    val output = runCli("call", extraArgs = List("--dependencyAnalysis", "computeGraphOnly",
      "--proverArgs", "proof=true unsat-core=true", "--assertionMode", "pp"))(line("p"))
    assert(output.contains("FAIL: `x.f == 1` might not hold"), output)
    assert(!output.contains("Unexpected error"), output)
  }

  test("does not crash on a quantified field chunk, with the dependency analysis enabled") {
    // Two DA-only branches passed None for a chunk's/fresh variable's expression in debug mode, which crashed:
    // quantifiedChunkSupporter.removePermissions registering a fully depleted chunk (QuantifiedFieldChunk.permExp's
    // conditionExp.map(... permValueExp.get) then failed), and evalFieldAccess's infeasible-path shortcut, which
    // only runs with the dependency analysis on (Decider.fresh's pType.get then failed).
    val output = runCli("quantifiedFieldDA", extraArgs = List("--dependencyAnalysis", "computeGraphOnly",
      "--proverArgs", "proof=true unsat-core=true", "--assertionMode", "pp"))(line("p"))
    assert(!output.contains("Unexpected error"), output)
  }

  test("still gives the right reason for a failing check that needs a heap chunk's permission") {
    // The dependency analysis gives a chunk's permission a term that depends on a label it tells the prover about
    // separately (Prover#assume(Term, Option[String])); replaying the obligation into a fresh prover must replay
    // that too (ProofObligation.analysisLabels), or a chunk looks like it has no permission, and :prove reports
    // "insufficient permission" instead of the real reason, y.f == old(y.f) not holding.
    val output = runCli("loopFrame", extraArgs = List("--dependencyAnalysis", "computeGraphOnly",
      "--proverArgs", "proof=true unsat-core=true", "--assertionMode", "pp"))(line("p"))
    assert(output.contains("FAIL: `y.f == old(y.f)` might not hold: Assertion y.f == old(y.f) might not hold"),
      output)
  }

  test("shows nothing about where an assumption came from when the dependency analysis is disabled") {
    val output = runCli("forall")(line("p"))
    assert(!output.contains("(from: "), output)
  }

  test("does not show the fresh symbol a plain field assignment gets under the dependency analysis") {
    // Before the dependency analysis forced every field assignment's rhs through ssaifyRhs (even one that is
    // already a literal/Var), `x.f := 0` added no assumption at all; now it must (so the fresh field value has
    // a name the analysis can track), but showing that to the user would be a regression - it's hidden, like
    // other internal assumptions, instead (see Executor.ssaifyRhs).
    val output = runCli("fieldAssignDA", extraArgs = List("--dependencyAnalysis", "computeGraphOnly",
      "--proverArgs", "proof=true unsat-core=true", "--assertionMode", "pp"))()
    val assumptions = output.substring(output.indexOf("Assumptions:"))
    assert(!raw"\[\d+\] f@\d+ == 0".r.findFirstIn(assumptions).isDefined, output)
  }

  test("unfolds and folds a predicate, with the argument on the same line or when asked for it") {
    val output = runCli("fold")(line("u cell(x)"), line("f"), line("cell(x)"), line(":unfold cell(x)"))
    assert(output.contains("Unfolded cell(x"), output)
    assert(output.contains("Enter the predicate instance you want to fold"), output)
    assert(output.contains("Folded cell(x"), output)
    assert(output.contains("(added by: unfold cell(x"), output)
    assert(output.contains("(removed by: unfold cell(x"), output)
    assert(!output.contains("Invalid input"), output)
  }

  test("removes heap chunks and assumptions, and reports what it cannot remove") {
    val output = runCli("fold")(line("ra"), line("h1"), line("ra"), line("h9"), line("ra"), line("x"), line("u cell(x)"))
    assert(output.contains("[h1] acc(cell(x@1), write)"), output)
    assert(output.contains("Removing heap chunks h1"), output)
    assert(output.contains("(removed by: remove)"), output)
    assert(output.contains("There is no heap chunk h9; the heap is empty."), output)
    assert(output.contains("x is neither an assumption id"), output)
    // The predicate is gone, so it cannot be unfolded any more.
    assert(output.contains("Unfolding cell(x"), output)
    assert(!output.contains("Unfolded cell(x"), output)
  }

  test("adds impure assumptions to the heap, and proves impure assertions") {
    val output = runCli("fold")(
      line("af"), line("acc(x.f) && x.f > 0"),
      line("p"),
      line("ap"), line("acc(x.f, 1/2)"),
      line("ap"), line("acc(x.f) && x.f > 1"),
      line("af"), line("acc(x.f)"))
    assert(output.contains("Added acc(x.f, write) && x.f > 0 to the state."), output)
    assert(output.contains("(added by: assume acc(x.f, write) && x.f > 0)"), output)
    assert(output.contains("PASS"), "x.f > 0 follows from the assumption")
    assert(output.contains("Proved acc(x.f, 1 / 2) and added it"), output)
    assert(output.contains("Fail! Could not prove acc(x.f, write) && x.f > 1"), output)
    // A second full permission to x.f is impossible.
    assert(output.contains("The state is infeasible after adding acc(x.f, write)"), output)
  }

  test("reports a predicate instance that cannot be unfolded") {
    val output = runCli("fold")(line("u cell(null)"))
    assert(output.contains("Unfolding cell(null) failed"), output)
    assert(!output.contains("Unfolded"), output)
  }

  test("undoes the last change, and reports when there is nothing left to undo") {
    val output = runCli("fold")(line("u cell(x)"), line(":undo"), line(":undo"))
    assert(output.contains("Unfolded cell(x"), output)
    assert(output.contains("Undid 'unfold cell(x"), output)
    // Undoing the unfold restores the original, folded state.
    assert(output.contains("[h1] acc(cell(x@1), write)"), output)
    assert(output.contains("There is nothing to undo."), output)
  }

  test("undoes several changes, one at a time, including a case selection") {
    val output = runCli("cases")(line("u cond(x, b)"), line(":case 2"), line(":undo"), line(":undo"), line(":undo"))
    assert(output.contains("Showing case 2:"), output)
    assert(output.contains("Undid 'case 2'."), output)
    assert(output.contains("Undid 'unfold cond(x, b)'."), output)
    assert(output.contains("There is nothing to undo."), output)
  }

  test(":reset leaves nothing for :undo to undo to") {
    val output = runCli("fold")(line("u cell(x)"), line("r"), line(":undo"))
    assert(output.contains("Unfolded cell(x"), output)
    assert(output.contains("There is nothing to undo."), output)
  }

  test("exports unfolds and proved assertions as Viper code") {
    val output = runCli("fold")(line("u cell(x)"), line("ap"), line("1 < 2"), line(":export"))
    val code = output.substring(output.indexOf("Insert at the stop location:"))
    assert(code.contains("unfold acc(cell(x), write)"), code)
    assert(code.contains("assert 1 < 2"), code)
  }

  test("refuses to export a session that relied on a free assumption") {
    val output = runCli("fold")(line("af"), line("true"), line(":export"))
    assert(output.contains("Cannot export this session as code"), output)
    assert(output.contains("assume true"), output)
  }

  test("refuses to export a session that removed something") {
    val output = runCli("fold")(line("ra"), line("h1"), line(":export"))
    assert(output.contains("Cannot export this session as code"), output)
    assert(output.contains("remove h1"), output)
  }

  test("reports that there is nothing to export yet") {
    val output = runCli("fold")(line(":export"))
    assert(output.contains("Nothing has changed yet"), output)
  }

  test("exports a :case selection as an if around what follows in that branch") {
    val output = runCli("cases")(line("u cond(x, b)"), line(":case 2"), line(":export"))
    val code = output.substring(output.lastIndexOf("Insert at the stop location:"))
    assert(code.contains("unfold acc(cond(x, b), write)"), code)
    assert(code.contains("if ("), code)
    assert(code.contains("}"), code)
  }

  test("switches between the cases of an unfold, as the debugger's message suggests") {
    val output = runCli("cases")(line("u cond(x, b)"), line(":case 2"), line("cs"), line("1"), line("cs 3"), line("cs two"))
    assert(output.contains("This produced 2 cases"), output)
    assert(output.contains("Showing case 2:") && output.contains("Showing case 1:"), output)
    assert(output.contains("There are only 2 cases."), output)
    assert(!output.contains("Unexpected error"), output)
    assert(output.contains("Invalid input"), output)
  }

  test("marks the assumptions a successful :prove actually used") {
    val output = runCli("forall")(
      o => s"i ${idOf(o, "(forall i@1")} 3",
      line("p"))
    assert(output.contains("PASS: `g(3) > 0` holds"), output)
    assert(output.contains("(used in proof)"), output)
  }

  test("instantiates a forall assumption, with the values on the same line or when asked for them") {
    val output = runCli("forall")(
      line("p"),
      o => s"i ${idOf(o, "(forall i@1")} 3",
      line("p"),
      line("r"),
      line("i"),
      o => idOf(o, "(forall i@1"),
      line("3"))
    assert(output.contains("Assumptions added by instantiate ["), output)
    assert(output.contains("FAIL: `g(3) > 0` might not hold"), "g(3) > 0 needs the instance")
    assert(output.contains("PASS: `g(3) > 0` holds"), "g(3) > 0 follows from the instance")
    assert(output.contains("Enter the values to instantiate it with"), output)
    assert(!output.contains("Invalid input"), output)
  }

  test("obtains a witness of an exists assumption and instantiates a forall with it") {
    val output = runCli("exists")(
      o => s"w ${idOf(o, "(exists i@1")}",
      o => s":instantiate ${idOf(o, "(forall i@2")} i_witness@1",
      line("p"))
    assert(output.contains("Assumptions added by witness of ["), output)
    assert(output.contains("i_witness@1"), output)
    assert(output.contains("PASS: "), output)
    assert(!output.contains("Invalid input"), output)
  }

  test("refuses to instantiate an exists or to obtain a witness of a forall") {
    val output = runCli("exists")(
      o => s"i ${idOf(o, "(exists i@1")} 3",
      o => s"w ${idOf(o, "(forall i@2")}",
      line("w nothing"))
    assert(output.contains("use :witness"), output)
    assert(output.contains("is not an exists"), output)
    assert(output.contains("Invalid input"), output)
  }

  test("does not show assumptions that are displayed as just true") {
    // Permission bounds such as `none <= (address(1) == address(1) ? 1/2 : none)` are simplified to `true`.
    val output = runCli("trivialAssumptions")(line("af"), line("true"))
    def showsTrue(section: String): Boolean = section.linesIterator.map(_.trim).exists(_.matches(raw"\[\d+\] true"))
    val first = output.substring(output.indexOf("Assumptions:"), output.indexOf("QP receiver injective"))
    assert(first.contains("precondition of address(1) holds"), output)
    assert(!showsTrue(first), output)
    // An assumption the user added is shown even if it is `true`.
    assert(showsTrue(output.substring(output.lastIndexOf("Assumptions:"))), output)
  }

  test("marks a freshly added free assumption as used in proof on the very next :prove") {
    // evalAssumption used to tell the prover about a new free assumption before its own DebugExp (with a proper
    // id) existed, so it had no label a successful :prove's UNSAT core could report; only a *later* :prove, after
    // initVerifier replayed it with its real DebugExp, marked it (see SiliconDebugSession.evalAssumption).
    val output = runCli("forall")(line("af"), line("g(3) > 0"), line("p"))
    assert(output.contains("PASS: `g(3) > 0` holds"), output)
    assert(output.contains("(used in proof)"), output)
  }

  test("shows the terms of assumptions whose expression is just true") {
    // With the internal term representation, the bounds are not trivial: their terms are shown.
    val output = runCli("trivialAssumptions")(line("c"), line(""), line(""), line(""), line(""), line("true"), line(""))
    assert(output.contains("Z <= (address(_, 1) == address(_, 1) ? 1/2 : Z)"), output)
  }
}
