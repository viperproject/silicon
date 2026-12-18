// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.silicon.tests

import org.scalatest.funsuite.AnyFunSuite
import viper.silicon.Silicon
import viper.silicon.debugger._

import java.nio.file.Paths
import java.util.concurrent.{LinkedBlockingQueue, TimeUnit}

class DebugRunControllerTests extends AnyFunSuite {

  private class RecordingListener extends DebugRunListener {
    val pauses = new LinkedBlockingQueue[DebugPause]()
    def breakpointsChanged(breakpoints: Seq[BreakpointStatus]): Unit = ()
    def paused(pause: DebugPause): Unit = pauses.put(pause)
  }

  /** The text of an obligation's assumptions (and their children), as `session.reset()` currently shows them. */
  private def assumptionTexts(session: SiliconDebugSession): Seq[String] = {
    def flatten(n: ExportNode): Seq[String] = (n.label +: n.expString.toSeq) ++ n.children.flatMap(flatten)
    session.reset().obligation.toSeq.flatMap(_.assumptions).flatMap(flatten(_))
  }

  test("stepBack shows an earlier pause of the same verifier again, without its later assumptions") {
    val listener = new RecordingListener
    val controller = new DebugRunController(listener)

    val backend = new Silicon(List("startedBy" -> s"Unit test ${this.getClass.getSimpleName}"))
    backend.parseCommandLine(List("--enableDebugging", "--ignoreFile", "dummy.sil"))
    backend.start()
    backend.debugHook = Some(controller)

    val frontend = new tests.DummyFrontend
    frontend.init(backend)
    val program = tests.loadProgram("debuggerCli/", "stepBack", frontend)
    val file = Paths.get(getClass.getClassLoader.getResource("debuggerCli/stepBack.vpr").toURI).toString

    // Before `inhale x.f == 1` (line 7) and before `inhale x.g == 2` (line 8).
    controller.setBreakpoints(file, Seq(BreakpointRequest(7), BreakpointRequest(8)))

    val verifyThread = new Thread(() => tests.verifyProgram(program, frontend))
    verifyThread.setDaemon(true)
    verifyThread.start()

    try {
      val atLine7 = listener.pauses.poll(60, TimeUnit.SECONDS)
      assert(atLine7 != null, "never paused at line 7")
      assert(atLine7.position.exists(_.startLine == 7), s"paused at the wrong line: ${atLine7.position}")
      val line7Assumptions = assumptionTexts(atLine7.session)
      assert(!line7Assumptions.exists(_.contains("== 1")), line7Assumptions)
      assert(!line7Assumptions.exists(_.contains("== 2")), line7Assumptions)
      assert(!controller.canStepBack, "there is no earlier pause of this verifier yet")

      controller.resume()
      val atLine8 = listener.pauses.poll(60, TimeUnit.SECONDS)
      assert(atLine8 != null, "never paused at line 8")
      assert(atLine8.position.exists(_.startLine == 8), s"paused at the wrong line: ${atLine8.position}")
      // `inhale x.f == 1` ran since the previous pause, so its assumption is now there; the next statement's isn't yet.
      val line8Assumptions = assumptionTexts(atLine8.session)
      assert(line8Assumptions.exists(_.contains("== 1")), line8Assumptions)
      assert(!line8Assumptions.exists(_.contains("== 2")), line8Assumptions)

      // Stepping back shows the pause at line 7 again - the exact same session, not a freshly re-executed one -
      // and it still does not have the assumption `inhale x.f == 1` added after it.
      assert(controller.canStepBack)
      assert(controller.stepBack())
      val backAtLine7 = controller.pause
      assert(backAtLine7.exists(_.session eq atLine7.session), "stepBack should reuse the original session")
      assert(!assumptionTexts(backAtLine7.get.session).exists(_.contains("== 1")))
      assert(!controller.canStepBack, "line 7 was the first pause of this verifier")
      assert(controller.canStepForward)

      // Stepping forward again shows line 8's pause, with `x.f == 1` present once more.
      assert(controller.stepForward())
      val forwardAtLine8 = controller.pause
      assert(forwardAtLine8.exists(_.session eq atLine8.session))
      assert(!controller.canStepForward)

      controller.resume()
    } finally {
      verifyThread.join(60000)
      controller.abort("test finished")
    }
  }

  test("a breakpoint stops at a function's precondition (at its call site) and at its postcondition") {
    val listener = new RecordingListener
    val controller = new DebugRunController(listener)

    val backend = new Silicon(List("startedBy" -> s"Unit test ${this.getClass.getSimpleName}"))
    backend.parseCommandLine(List("--enableDebugging", "--ignoreFile", "dummy.sil"))
    backend.start()
    backend.debugHook = Some(controller)

    val frontend = new tests.DummyFrontend
    frontend.init(backend)
    val program = tests.loadProgram("debuggerCli/", "functionBreakpoint", frontend)
    val file = Paths.get(getClass.getClassLoader.getResource("debuggerCli/functionBreakpoint.vpr").toURI).toString

    // Before `requires x > 0` (line 2) and before `ensures result > x` (line 3).
    controller.setBreakpoints(file, Seq(BreakpointRequest(2), BreakpointRequest(3)))

    val verifyThread = new Thread(() => tests.verifyProgram(program, frontend))
    verifyThread.setDaemon(true)
    verifyThread.start()

    try {
      // The order in which Silicon verifies functions and methods is not guaranteed, so either breakpoint may
      // be hit first; both must be hit exactly once as the verification of the whole file proceeds.
      val first = listener.pauses.poll(60, TimeUnit.SECONDS)
      assert(first != null, "never paused at the function's precondition or postcondition")
      controller.resume()
      val second = listener.pauses.poll(60, TimeUnit.SECONDS)
      assert(second != null, "paused only once; expected both the precondition and the postcondition to stop")
      val lines = Set(first, second).map(_.position.map(_.startLine))
      assert(lines == Set(Some(2), Some(3)), s"expected pauses at lines 2 and 3, got: $lines")

      controller.resume()
    } finally {
      verifyThread.join(60000)
      controller.abort("test finished")
    }
  }
}
