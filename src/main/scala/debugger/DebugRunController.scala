// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

package viper.silicon.debugger

import viper.silicon.Config
import viper.silicon.interfaces.Failure
import viper.silicon.state.State
import viper.silicon.verifier.{BaseVerifier, MainVerifier, Verifier}
import viper.silver.ast
import viper.silver.frontend.FrontendStateCache
import viper.silver.verifier.{DummyReason, PartialVerificationError}

import scala.collection.mutable
import scala.util.Try

/**
  * A breakpoint as set by the user.
  *
  * @param location the statement (or specification conjunct) the breakpoint stops at, or None if it could not be
  *                 resolved (yet): breakpoints are resolved once the verification has started, since only then is
  *                 the program known.
  */
case class BreakpointStatus(id: Int, file: String, requestedLine: Int, location: Option[StatementLocation]) {
  def verified: Boolean = location.isDefined
}

/**
  * A breakpoint the user asks for.
  *
  * @param line      the (1-based) line.
  * @param condition a Viper expression; the breakpoint only stops on paths on which it may hold, see
  *                  [[DebugRunController.setBreakpoints]].
  */
case class BreakpointRequest(line: Int, condition: Option[String] = None)

/** Why the verification is paused. */
sealed trait PauseReason

object PauseReason {
  /** Before a statement or specification check that the given breakpoints resolved to. */
  case class Breakpoint(ids: Seq[Int]) extends PauseReason
  /** Before a statement or specification check, at the end of a step (see [[DebugRunController.step]]). */
  case object Step extends PauseReason
  /** Before a statement, because the user asked to pause (see [[DebugRunController.requestPause]]). */
  case object Pause extends PauseReason
  /** At a verification failure, with its message (see [[DebugRunController.pauseOnFailures]]). */
  case class Failure(message: String) extends PauseReason
}

/** How far a step goes; see [[DebugRunController.step]]. */
sealed trait StepKind

object StepKind {
  case object Over extends StepKind
  case object In extends StepKind
  case object Out extends StepKind
}

/**
  * The verification is paused.
  *
  * @param stmt     the statement the verification is paused before, if it is paused before a statement.
  * @param position where the verification is paused: at `stmt`, at the specification conjunct about to be
  *                 checked, or at the assertion that failed.
  * @param session  a debug session whose current proof obligation is the state the verification is paused in:
  *                 its assumptions, store and heap, and for a failure the assertion that failed. Changes made in
  *                 it never affect the paused verification; they are made on a copy with a prover of its own. The
  *                 session is closed when the verification continues.
  * @param messages what opening the paused state in `session` reported, e.g. why it failed.
  * @param check    if the verification is paused before checking a specification, which one, e.g. "the
  *                 postcondition of `m`"; the session's obligation then is to prove the conjunct at `position`.
  */
class DebugPause(val reason: PauseReason,
                 val stmt: Option[ast.Stmt],
                 val position: Option[DebugSourcePos],
                 val memberName: Option[String],
                 val session: SiliconDebugSession,
                 val messages: Seq[DebugMessage],
                 val check: Option[String] = None) {

  def hitBreakpointIds: Seq[Int] = reason match {
    case PauseReason.Breakpoint(ids) => ids
    case _ => Seq.empty
  }
}

/** Receives the events of a [[DebugRunController]]. The callbacks must return promptly. */
trait DebugRunListener {
  /** Called when breakpoints have been resolved against the program, i.e. once the verification has started. */
  def breakpointsChanged(breakpoints: Seq[BreakpointStatus]): Unit

  /** Called on the verifier's thread when the verification pauses; it continues after [[DebugRunController.resume]]. */
  def paused(pause: DebugPause): Unit
}

/**
  * Pauses the symbolic execution at breakpoints, after steps, on request, and at verification failures.
  *
  * When a verifier is about to execute a statement a breakpoint resolved to, or to check a conjunct of a
  * specification one resolved to (see [[BreakpointResolver]]), it builds a [[DebugPause]] with a debug session for
  * the current state, tells the listener, and blocks until [[resume]], [[step]] or [[abort]] is called. Since Silicon explores the paths of a method one after another, a breakpoint is hit once for every
  * feasible path that reaches it (and a loop body is executed once per path, not once per iteration).
  *
  * Debugging should run with a single verifier (`--numberOfParallelVerifiers 1`): with several, several paths
  * would pause at the same time, but only one pause can be shown.
  *
  * [[stepBack]]/[[stepForward]] let the user look at an earlier pause of the same verifier again. This never
  * touches the actual, still-blocked verification: the pauses a verifier already went through are kept (see
  * [[history]]), each with its own already-opened [[DebugPause.session]], so showing an earlier one again needs no
  * new prover run, let alone re-executing anything. [[resume]]/[[step]] always continue the real, live pause,
  * whichever one [[pause]] currently shows.
  */
class DebugRunController(listener: DebugRunListener) extends DebugHook {

  private var nextId = 1
  /** The breakpoints of each (normalized) file, by id, in the order in which the user set them. */
  private val requested = mutable.LinkedHashMap.empty[String, Seq[(Int, BreakpointRequest)]]
  /** The condition of each conditional breakpoint, by id. Read without a lock in [[beforeExec]]. */
  @volatile private var conditions: Map[Int, String] = Map.empty
  private var resolver: Option[BreakpointResolver] = None
  private var mainVerifier: Option[MainVerifier] = None
  private var config: Option[Config] = None
  /** The statement locations to stop at, and the breakpoints stopping there. Read without a lock in [[beforeExec]]. */
  @volatile private var stops: Map[StatementLocation, Seq[Int]] = Map.empty

  /**
    * A step that is in progress: it ends at the next statement that `verifierId` executes and that `ends` accepts,
    * or at the next specification it checks (a precondition only if `intoCalls`).
    */
  private case class StepRequest(verifierId: String, ends: Int => Boolean, intoCalls: Boolean)
  @volatile private var stepRequest: Option[StepRequest] = None
  @volatile private var pauseRequested = false
  @volatile private var _pauseOnFailures = false

  private var currentPause: Option[DebugPause] = None
  /** The verifier that is paused, and the depth of the statement it is paused at; see [[step]]. */
  private var pausedIn: Option[(String, Int)] = None
  @volatile private var aborted: Option[String] = None
  /** The statement each verifier executed last, and its location; see [[beforeExec]]. */
  private val lastExecuted = mutable.Map.empty[String, (ast.Stmt, StatementLocation)]

  /**
    * The past pauses of each verifier, oldest first, kept so [[stepBack]] can show one again; see [[pushHistory]].
    * Capped at [[maxHistoryPerVerifier]], since every entry keeps its own prover process alive via its session.
    */
  private val history = mutable.Map.empty[String, mutable.ArrayDeque[DebugPause]]
  private val maxHistoryPerVerifier = 20
  /** How many pauses [[stepBack]] moved before the live one `currentPause`; 0 means [[pause]] shows it directly. */
  private var stepsBack = 0

  /**
    * Replaces the breakpoints of `file`.
    *
    * A breakpoint with a condition stops unless the condition is provably false in the state the verification is
    * in: a symbolic state stands for many concrete ones, and the condition may hold in some of them but not in
    * others. A condition that cannot be checked (because it does not typecheck, say) stops, and the pause's
    * messages say why.
    */
  def setBreakpoints(file: String, requests: Seq[BreakpointRequest]): Seq[BreakpointStatus] = synchronized {
    val normalized = StatementLocation.normalize(file)
    val bps = requests.map { r => val id = nextId; nextId += 1; (id, r) }
    requested(normalized) = bps
    updateStops()
    bps.map { case (id, r) => status(normalized, id, r.line) }
  }

  def breakpoints: Seq[BreakpointStatus] = synchronized {
    requested.toSeq.flatMap { case (file, bps) => bps.map { case (id, r) => status(file, id, r.line) } }
  }

  /** Whether the verification pauses at (final) verification failures. */
  def pauseOnFailures: Boolean = _pauseOnFailures

  def pauseOnFailures_=(enabled: Boolean): Unit = _pauseOnFailures = enabled

  /** The pause currently shown: the live one, or an earlier one of the same verifier if [[stepBack]] moved to it. */
  def pause: Option[DebugPause] = synchronized {
    if (stepsBack == 0) currentPause
    else pausedIn.flatMap { case (verifierId, _) => historyEntry(verifierId, stepsBack) }
  }

  def abortReason: Option[String] = aborted

  /** Lets the paused verification continue, from the live pause regardless of what [[stepBack]] last showed. */
  def resume(): Unit = synchronized {
    (currentPause, pausedIn) match {
      case (Some(p), Some((verifierId, _))) => pushHistory(verifierId, p)
      case (Some(p), None) => p.session.close()
      case _ =>
    }
    currentPause = None
    stepsBack = 0
    notifyAll()
  }

  /**
    * Shows the pause before this one in the same verifier's history again, without affecting the real, still-
    * blocked verification (see the class doc). Returns whether there was an earlier one to show; already at the
    * oldest one still kept (see [[maxHistoryPerVerifier]]), or not paused at all, this does nothing.
    */
  def stepBack(): Boolean = {
    val moved = synchronized {
      (currentPause, pausedIn) match {
        case (Some(_), Some((verifierId, _))) if stepsBack < history.getOrElse(verifierId, mutable.ArrayDeque.empty).size =>
          stepsBack += 1
          true
        case _ => false
      }
    }
    if (moved) notifyPauseChanged()
    moved
  }

  /** Undoes one [[stepBack]], towards the live pause. Returns whether it moved. */
  def stepForward(): Boolean = {
    val moved = synchronized {
      if (stepsBack > 0) { stepsBack -= 1; true } else false
    }
    if (moved) notifyPauseChanged()
    moved
  }

  /** Whether [[stepBack]] would show an earlier pause. */
  def canStepBack: Boolean = synchronized {
    pausedIn.exists { case (verifierId, _) => stepsBack < history.getOrElse(verifierId, mutable.ArrayDeque.empty).size }
  }

  /** Whether [[stepForward]] would move towards the live pause. */
  def canStepForward: Boolean = synchronized(stepsBack > 0)

  /**
    * Lets the paused verification continue up to the next statement that the same verifier executes, i.e. on the
    * same path or, once that path has been explored, on the next one, or up to the next specification it checks:
    *
    *  - [[StepKind.In]] stops at the next statement, and at the precondition of a call;
    *  - [[StepKind.Over]] skips the statements of `package` proof scripts that start after the current statement, and
    *    the preconditions of calls;
    *  - [[StepKind.Out]] also skips the remainder of the proof script the verification is paused in; outside of a
    *    proof script, it continues like [[resume]].
    *
    * Proof scripts are the only statements that contain statements Silicon executes one by one: conditionals
    * and loops become control flow, and method calls are verified modularly. Breakpoints and failures (if
    * [[pauseOnFailures]]) still stop the verification before the step ends.
    */
  def step(kind: StepKind): Unit = synchronized {
    stepRequest = pausedIn.flatMap { case (verifierId, depth) =>
      val ends: Option[Int => Boolean] = kind match {
        case StepKind.In => Some(_ => true)
        case StepKind.Over => Some(_ <= depth)
        case StepKind.Out => Option.when(depth > 0)(_ < depth)
      }
      ends.map(StepRequest(verifierId, _, intoCalls = kind == StepKind.In))
    }
    resume()
  }

  /** Pauses the running verification before the next statement any verifier executes. */
  def requestPause(): Unit = pauseRequested = true

  /** Ends the verification: the paused verifier, and every verifier that executes a statement after this, fails. */
  def abort(reason: String): Unit = synchronized {
    if (aborted.isEmpty) aborted = Some(reason)
    // The run is ending; closing the live pause's session directly, instead of going through resume (which would
    // keep it in history), avoids keeping its prover alive only to immediately discard it again below.
    currentPause.foreach(_.session.close())
    currentPause = None
    stepsBack = 0
    closeHistory()
    notifyAll()
  }

  // --- DebugHook ---------------------------------------------------------------------------------------------

  override def verificationStarted(program: ast.Program, mv: MainVerifier): Unit = {
    val statuses = synchronized {
      // A fresh run; a previous one's history (if its sessions were never otherwise closed) is now moot.
      closeHistory()
      resolver = Some(new BreakpointResolver(program))
      mainVerifier = Some(mv)
      config = Some(mv match {
        case b: BaseVerifier => b.config
        case _ => Verifier.config
      })
      updateStops()
      breakpoints
    }
    listener.breakpointsChanged(statuses)
  }

  override def beforeExec(s: State, stmt: ast.Stmt, v: Verifier): Unit = {
    aborted.foreach(r => throw new DebugRunAborted(r))
    if (!BreakpointResolver.isExecuted(stmt)) return
    val location = StatementLocation.of(stmt).getOrElse(return)

    // Several statements may share a position, e.g. when a plugin desugars one statement into several; stop only
    // at the first of them. The same statement executed again (on another path) is a new stop, though.
    val previous = synchronized(lastExecuted.put(v.uniqueId, (stmt, location)))
    if (previous.exists { case (prevStmt, prevLocation) => prevLocation == location && !(prevStmt eq stmt) }) return

    val depth = depthOf(location)
    val stepEnds = stepRequest.exists(r => r.verifierId == v.uniqueId && r.ends(depth))
    pauseIfRequested(s, v, location, stepEnds, depth, Some(stmt), DebugSourcePos.from(stmt), None)(
      _.openPausedState(s, v, stmt))
  }

  override def beforeCheck(s: State, assertion: ast.Exp, pve: PartialVerificationError, v: Verifier): Unit = {
    aborted.foreach(r => throw new DebugRunAborted(r))
    // Most consumed conjuncts are not specifications; avoid looking up their location if nothing could stop anyway.
    if (stops.isEmpty && stepRequest.isEmpty && !pauseRequested) return
    val location = StatementLocation.of(assertion).getOrElse(return)
    val kind = synchronized(resolver).flatMap(_.specification(location)).getOrElse(return)
    val isCall = kind.isInstanceOf[SpecificationKind.Precondition]
    // Specifications are not part of proof scripts, so they are at depth 0.
    val stepEnds = stepRequest.exists(r => r.verifierId == v.uniqueId && r.ends(0) && (r.intoCalls || !isCall))
    val description = describe(kind, pve, v)
    pauseIfRequested(s, v, location, stepEnds, 0, None, DebugSourcePos.from(assertion), Some(description))(
      _.openPausedCheck(s, v, assertion, description))
  }

  override def failed(s: State, v: Verifier, failure: Failure): Unit = {
    aborted.foreach(r => throw new DebugRunAborted(r))
    if (!_pauseOnFailures) return
    val (mv, cfg) = synchronized((mainVerifier, config)) match {
      case (Some(m), Some(c)) => (m, c)
      case _ => return
    }
    val session = newSession(List(failure), mv, cfg)
    val opened = session.openObligation(0)
    val reason = failure.message.reason
    val depth = synchronized(lastExecuted.get(v.uniqueId)).map { case (_, l) => depthOf(l) }.getOrElse(0)
    pauseAt(new DebugPause(PauseReason.Failure(reason.readableMessage), None, DebugSourcePos.from(reason.pos),
      s.currentMember.map(_.name), session, opened.messages), v.uniqueId, depth)
  }

  // --- Internals ---------------------------------------------------------------------------------------------

  /**
    * Pauses verifier `v` in state `s` at `location` if a breakpoint there stops (and its condition may hold), if a
    * step ends there, or if the user asked to pause; `open` makes the state the obligation of a session.
    */
  private def pauseIfRequested(s: State, v: Verifier, location: StatementLocation, stepEnds: Boolean, depth: Int,
                               stmt: Option[ast.Stmt], position: Option[DebugSourcePos], check: Option[String])
                              (open: SiliconDebugSession => DebugCommandResult): Unit = {
    val ids = stops.getOrElse(location, Seq.empty)
    if (ids.isEmpty && !stepEnds && !pauseRequested) return
    val (mv, cfg) = synchronized((mainVerifier, config)) match {
      case (Some(m), Some(c)) => (m, c)
      case _ => return
    }

    // The state has to be captured here, on the verifier's thread: the path conditions are mutable and change as
    // soon as the verifier continues. The session is only opened if it is needed, since that starts a prover.
    val messages = mutable.ListBuffer.empty[DebugMessage]
    var session: Option[SiliconDebugSession] = None
    def openSession(): SiliconDebugSession = session.getOrElse {
      val opened = newSession(Nil, mv, cfg)
      messages ++= open(opened).messages
      session = Some(opened)
      opened
    }

    val currentConditions = conditions
    val hitIds = ids.filter(id => currentConditions.get(id).forall(c => mayHold(openSession(), c, messages)))
    val reason: Option[PauseReason] =
      if (hitIds.nonEmpty) Some(PauseReason.Breakpoint(hitIds))
      else if (stepEnds) Some(PauseReason.Step)
      else if (pauseRequested) Some(PauseReason.Pause)
      else None
    reason match {
      case Some(r) =>
        // Even if the state cannot be opened, the user asked to stop here; the messages say what went wrong.
        val opened = openSession()
        pauseAt(new DebugPause(r, stmt, position, s.currentMember.map(_.name), opened, messages.toSeq, check),
          v.uniqueId, depth)
      case None =>
        session.foreach(_.close())
    }
  }

  /** Which specification is about to be checked, e.g. "the precondition of `m` (call on line 12)". */
  private def describe(kind: SpecificationKind, pve: PartialVerificationError, v: Verifier): String = kind match {
    case SpecificationKind.Precondition(m) =>
      // The call being executed is the last statement the verifier started.
      val callLine = synchronized(lastExecuted.get(v.uniqueId)).collect { case (_: ast.MethodCall, l) => l.line }
      s"the precondition of `$m`" + callLine.map(l => s" (call on line $l)").getOrElse("")
    case SpecificationKind.Postcondition(m) => s"the postcondition of `$m`"
    case SpecificationKind.LoopInvariant =>
      Try(pve.dueTo(DummyReason).id).toOption match {
        case Some("invariant.not.established") => "the loop invariant, on entry to the loop"
        case Some("invariant.not.preserved") => "the loop invariant, after the loop body"
        case _ => "the loop invariant"
      }
  }

  private def status(file: String, id: Int, line: Int): BreakpointStatus =
    BreakpointStatus(id, file, line, resolver.flatMap(_.resolve(file, line)))

  private def updateStops(): Unit = {
    stops = resolver match {
      case None => Map.empty
      case Some(r) =>
        requested.toSeq
          .flatMap { case (file, bps) => bps.flatMap { case (id, req) => r.resolve(file, req.line).map(_ -> id) } }
          .groupMap(_._1)(_._2)
    }
    conditions = requested.values.flatten.collect { case (id, BreakpointRequest(_, Some(c))) => id -> c }.toMap
  }

  /**
    * Whether `condition` may hold in the state of `session`, i.e. is not provably false. A condition that cannot
    * be checked is treated as holding, with a message why.
    */
  private def mayHold(session: SiliconDebugSession, condition: String, messages: mutable.ListBuffer[DebugMessage]): Boolean = {
    val res = session.assertText(s"!($condition)")
    res.proved match {
      case Some(negationHolds) => !negationHolds
      case None =>
        val reason = res.messages.filter(_.severity == DebugMessageSeverity.Error).map(_.text).mkString(" ")
        messages += DebugMessage.error(s"The breakpoint condition `$condition` could not be checked: $reason")
        true
    }
  }

  private def depthOf(location: StatementLocation): Int = synchronized(resolver).map(_.depth(location)).getOrElse(0)

  private def newSession(failures: List[Failure], mv: MainVerifier, cfg: Config): SiliconDebugSession = {
    val hasFrontendState =
      FrontendStateCache.resolver != null && FrontendStateCache.pprogram != null && FrontendStateCache.translator != null
    new SiliconDebugSession(failures,
      Option.when(hasFrontendState)(FrontendStateCache.resolver),
      Option.when(hasFrontendState)(FrontendStateCache.pprogram),
      Option.when(hasFrontendState)(FrontendStateCache.translator), mv, cfg)
  }

  /** Blocks the calling verifier until the verification continues. */
  private def pauseAt(pause: DebugPause, verifierId: String, depth: Int): Unit = {
    synchronized {
      stepRequest = None
      pauseRequested = false
      currentPause = Some(pause)
      pausedIn = Some((verifierId, depth))
      stepsBack = 0
    }
    listener.paused(pause)
    synchronized {
      while (currentPause.contains(pause)) wait()
      pausedIn = None
    }
    aborted.foreach(r => throw new DebugRunAborted(r))
  }

  /** The pause `stepsBack` before the live one in `verifierId`'s history, if kept; see [[history]]. */
  private def historyEntry(verifierId: String, stepsBack: Int): Option[DebugPause] =
    history.get(verifierId).flatMap(h => h.lift(h.size - stepsBack))

  /** Remembers `pause`, the verifier's previous pause, for [[stepBack]]; evicts and closes the oldest one kept once
    * there are more than [[maxHistoryPerVerifier]]. */
  private def pushHistory(verifierId: String, pause: DebugPause): Unit = {
    val buf = history.getOrElseUpdate(verifierId, mutable.ArrayDeque.empty)
    buf.append(pause)
    while (buf.size > maxHistoryPerVerifier) buf.removeHead().session.close()
  }

  /** Closes every session kept for [[stepBack]] and forgets them. */
  private def closeHistory(): Unit = {
    history.values.foreach(_.foreach(_.session.close()))
    history.clear()
  }

  /** Tells the listener about the pause [[stepBack]]/[[stepForward]] just moved to, if any. */
  private def notifyPauseChanged(): Unit = pause.foreach(listener.paused)
}
