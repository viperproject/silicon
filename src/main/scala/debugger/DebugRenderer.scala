// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

package viper.silicon.debugger

/**
  * Renders an [[ObligationModel]] as text. This reproduces exactly what the debugger's CLI printed before the
  * model was introduced; the same model is also sent to IDEs in structured form.
  */
object DebugRenderer {

  def renderObligation(m: ObligationModel): String =
    "\n" +
      renderErrorInfo(m.originalError) +
      renderSection("Branch Conditions", m.branchConditions, emptyText = Some("(none)")) +
      renderSection("Store", m.store) +
      m.heaps.map(h => renderHeap(h)).mkString +
      renderAxioms(m.axioms) +
      renderDeclarations(m.declarations) +
      renderAssumptions(m) +
      renderRemoved(m.removed) +
      renderAssertion(m.assertion)

  def renderErrorInfo(e: ErrorInfoModel): String =
    "Original Error: " +
      s"\n\t\t${e.posString}" +
      e.memberName.map(n => s" (inside $n)").getOrElse("") +
      s"\n\t\t${e.message}\n\n"

  /** A flat section, whose entries are printed one per line: branch conditions, the store. */
  private def renderSection(title: String, nodes: Seq[ExportNode], emptyText: Option[String] = None): String = {
    val entries = if (nodes.isEmpty && emptyText.isDefined) emptyText.toSeq else nodes.map(n => n.label + renderOrigin(n))
    s"$title:\n\t\t${entries.mkString("\n\t\t")}\n\n"
  }

  /** A heap with its chunks one per line, followed by the intermediate heaps recorded while building it. */
  private def renderHeap(h: DebugHeapModel, depth: Int = 0): String = {
    val indent = "\t" * depth
    val chunks =
      if (!h.showChunks) ""
      else if (h.chunks.isEmpty) s"$indent\t\t(Empty heap)\n"
      else h.chunks.map(c => s"$indent\t\t${renderHandle(c)}${c.label}${renderOrigin(c)}\n").mkString
    s"$indent${h.title}:\n" +
      h.details.map(d => s"$indent\t$d\n").mkString +
      chunks + "\n" +
      h.intermediateHeaps.map(ih => renderHeap(ih, depth + 1)).mkString
  }

  private def renderHandle(n: ExportNode): String = n.handle.map(h => s"[$h] ").getOrElse("")

  /**
    * Marks what the user changed with debugger commands, so that it can be told apart from what comes from the
    * program; for a node the user did not change, says where the dependency analysis says it came from, if it ran.
    */
  private def renderOrigin(n: ExportNode, verb: String = "added"): String =
    n.origin.map(c => s"    ($verb by: $c)")
      .orElse(n.dependencySource.map(s => s"    (from: $s)"))
      .getOrElse("")

  private def renderRemoved(removed: Seq[ExportNode]): String =
    if (removed.isEmpty) ""
    else s"Removed in the debugger: ${removed.map(n =>
      if (n.kind == ExportNodeKind.Chunk) s"\n\t${n.label}${renderOrigin(n, "removed")}"
      else renderNode(n, 0, originVerb = "removed")).mkString}\n\n"

  private def renderAxioms(axioms: Seq[ExportNode]): String =
    if (axioms.isEmpty) ""
    else s"Axioms: ${axioms.zipWithIndex.map { case (a, i) =>
      s"\n\t[A$i] ${a.label}:\n\t\t${a.children.map(_.label).mkString("\n\t\t")}\n"
    }.mkString}\n\n"

  private def renderDeclarations(decls: Seq[ExportNode]): String =
    if (decls.isEmpty) "" else s"Declarations: ${decls.map(d => s"\n\t${d.label}").mkString}\n\n"

  /** The assumptions from the program, then a section for each debugger command that added assumptions. */
  private def renderAssumptions(m: ObligationModel): String = {
    val program = m.programAssumptions
    (if (program.isEmpty) "" else s"Assumptions: ${renderNodes(program, 0)}\n\n") +
      m.userAssumptionsByCommand.map { case (command, nodes) =>
        // The title names the command, so the assumptions need not.
        s"Assumptions added by $command: ${renderNodes(nodes.map(_.copy(origin = None)), 0)}\n\n"
      }.mkString
  }

  private def renderAssertion(assertion: ExportNode): String =
    if (assertion.kind == ExportNodeKind.Literal) assertion.label
    else s"Assertion:\n\t${renderNode(assertion, 0)}\n\n"

  def renderNodes(nodes: Seq[ExportNode], depth: Int, showIds: Boolean = true): String =
    nodes.map(renderNode(_, depth, showIds)).mkString

  def renderNode(n: ExportNode, depth: Int, showIds: Boolean = true, originVerb: String = "added"): String =
    if (n.kind == ExportNodeKind.Literal) n.label
    else {
      // Only assumptions have ids the user can refer to; for other nodes they would just be noise.
      val id = if (showIds) "[" + n.id + "] " else ""
      val usedMarker = if (n.usedInProof) " (used in proof)" else ""
      "\n\t" + ("\t" * depth) + id + n.label + renderOrigin(n, originVerb) + usedMarker + n.childSeparator +
        renderChildren(n, depth, showIds)
    }

  private def renderChildren(n: ExportNode, depth: Int, showIds: Boolean): String = {
    if (n.childCount == 0) ""
    else if (n.childrenElided) "[...]"
    else {
      val truncated = if (n.children.size < n.childCount) "\n\t" + ("\t" * (depth + 1)) + "[...]" else ""
      renderNodes(n.children, depth + 1, showIds) + truncated
    }
  }

  /** The counterexample as a tree, for clients that prefer it over Silicon's own textual rendering. */
  def renderCounterexample(ce: CounterexampleModel): String = {
    val staleNote = if (ce.stale) "(possibly out of date, the assumptions have changed since)\n" else ""
    if (ce.sections.isEmpty) staleNote + ce.renderedText
    else staleNote + ce.sections.map(s => s"${s.title}:${renderNodes(s.nodes, 0, showIds = false)}\n").mkString("\n")
  }

  def renderFailureList(failures: Seq[DebugFailureInfo]): String =
    failures.map(f => s"[${f.index}]: ${f.message} (${f.posString})\n").mkString("\n")

  def renderMessages(messages: Seq[DebugMessage]): String =
    messages.map(_.text).mkString("\n")

  def renderResult(r: DebugCommandResult): String = renderMessages(r.messages)
}
