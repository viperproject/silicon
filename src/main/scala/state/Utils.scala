// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

package viper.silicon.state

import scala.collection.mutable
import viper.silicon.resources.FieldID
import viper.silicon.state.terms._
import viper.silicon.state.chunks.{BasicChunk, QuantifiedFieldChunk}
import viper.silver.ast

package object utils {
  /** Computes the disjointness assumptions between `ref` and all Ref/Set[Ref]/Seq[Ref]-typed
    * values in the store and heap, each paired with its corresponding expression (if available).
    * Terms and expressions are collected together, keyed by term, so that each assumed term is
    * paired with the expression it was derived from.
    *
    * Field snapshots without an expression of their own are described by the corresponding field
    * access, labelled with `heapLabel` (the debug label of the heap `s.h`).
    * Expressions are only built if `refExp` and `heapLabel` are defined, i.e. in debug mode.
    *
    * Note: the method accounts for `ref` occurring in `σ`, i.e. it will not generate the
    * unsatisfiable constraint `ref != ref`.
    */
  def computeReferenceDisjointnesses(s: State, ref: Term, refExp: Option[ast.Exp], heapLabel: Option[String])
                                    : Seq[(Term, Option[ast.Exp])] = {

    val refs = mutable.LinkedHashMap[Term, Option[ast.Exp]]()
    val refSets = mutable.LinkedHashMap[Term, Option[ast.Exp]]()
    val refSeqs = mutable.LinkedHashMap[Term, Option[ast.Exp]]()

    /* Each term is recorded once; an entry with an expression is preferred over one without */
    def collect(t: Term, e: Option[ast.Exp]): Unit = {
      t.sort match {
        case sorts.Ref => if (t != ref && refs.get(t).forall(_.isEmpty)) refs(t) = e
        case sorts.Set(sorts.Ref) => if (refSets.get(t).forall(_.isEmpty)) refSets(t) = e
        case sorts.Seq(sorts.Ref) => if (refSeqs.get(t).forall(_.isEmpty)) refSeqs(t) = e
        case _ =>
      }
    }

    /* The value of field `fieldName` of `rcvrExp` in the heap `s.h` */
    def fieldValueExp(fieldName: String, rcvrExp: Option[ast.Exp]): Option[ast.Exp] =
      for (label <- heapLabel; r <- rcvrExp; fld <- s.program.findFieldOptionally(fieldName))
        yield ast.DebugLabelledOld(ast.FieldAccess(r, fld)(), label)()

    /* Collect all Ref/Set[Ref]/Seq[Ref]-typed values from the store */
    s.g.values.values.foreach { case (t, e) => collect(t, e) }

    /* Collect all Ref/Set[Ref]/Seq[Ref]-typed terms from heap chunks */
    s.h.values.foreach {
      case bc: BasicChunk =>
        bc.args.zipWithIndex.foreach { case (a, i) => collect(a, bc.argsExp.map(_(i))) }
        val snapExp = bc.resourceID match {
          case FieldID => bc.snapExp.orElse(fieldValueExp(bc.id.name, bc.argsExp.map(_.head)))
          case _ => bc.snapExp
        }
        collect(bc.snap, snapExp)
      case qch: QuantifiedFieldChunk =>
        /* Terms from quantified chunks contain the implicitly quantified receiver `?r`,
         * hence, they can only be used under quantifiers that bind `?r`.
         * An exception are quantified chunks that (definitely) provide permissions to
         * a single location (i.e. for a single receiver) only.
         */
        qch.singletonRcvr.foreach(rcvr => {
          collect(rcvr, qch.singletonRcvrExp)
          collect(qch.valueAt(rcvr), fieldValueExp(qch.id.name, qch.singletonRcvrExp))
        })
      case _ =>
    }

    def mkExp(e: Option[ast.Exp])(f: (ast.Exp, ast.Exp) => ast.Exp): Option[ast.Exp] =
      for (r <- refExp; x <- e) yield f(r, x)

    val disjointnessAssumptions = mutable.ListBuffer[(Term, Option[ast.Exp])]()

    refs foreach { case (r, e) =>
      disjointnessAssumptions += ((ref !== r) -> mkExp(e)((re, x) => ast.NeCmp(re, x)())) }
    refSets foreach { case (rs, e) =>
      disjointnessAssumptions += (Not(SetIn(ref, rs)) -> mkExp(e)((re, x) => ast.Not(ast.AnySetContains(re, x)())())) }
    refSeqs foreach { case (rs, e) =>
      disjointnessAssumptions += (Not(SeqIn(rs, ref)) -> mkExp(e)((re, x) => ast.Not(ast.SeqContains(re, x)())())) }

    disjointnessAssumptions.result()
  }

  def subterms(t: Term): Seq[Term] = t match {
    case _: Symbol | _: Literal | _: MagicWandChunkTerm => Nil
    case op: BinaryOp[Term@unchecked] => List(op.p0, op.p1)
    case op: UnaryOp[Term@unchecked] => List(op.p)
    case ite: Ite => List(ite.t0, ite.t1, ite.t2)
    case and: And => and.ts
    case or: Or => or.ts
    case _: PermLiteral => Nil
    case fp: FractionPerm => List(fp.n, fp.d)
    case ivp: IsValidPermVal => List(ivp.t)
    case irp: IsReadPermVar => List(irp.v)
    case app: Application[_] => app.args
    case sr: SeqRanged => List(sr.p0, sr.p1)
    case ss: SeqSingleton => List(ss.p)
    case su: SeqUpdate => List(su.t0, su.t1, su.t2)
    case mu: MapUpdate => List(mu.base, mu.key, mu.value)
    case ss: SingletonSet => List(ss.p)
    case ss: SingletonMultiset => List(ss.p)
    case sw: SortWrapper => List(sw.t)
    case _: Distinct => Seq.empty // d.ts.toList
    case q: Quantification => q.vars ++ List(q.body) ++ q.triggers.flatMap(_.p)
    case l: Let =>
      val (vs, ts) = l.bindings.toSeq.unzip
      vs ++ ts :+ l.body
    case Domain(_, fvf) => fvf :: Nil
    case HasDomain(_, fvf, _) => fvf :: Nil
    case Lookup(_, fvf, at) => fvf :: at :: Nil
    case PermLookup(_, pm, at) => pm :: at :: Nil
    case PredicateDomain(_, psf) => psf :: Nil
    case HasPredicateDomain(_, psf, _) => psf :: Nil
    case PredicateLookup(_, psf, args) => Seq(psf) ++ args
    case PredicatePermLookup(_, pm, args) => Seq(pm) ++ args
    case FieldTrigger(_, fvf, at) => fvf :: at :: Nil
    case PredicateTrigger(_, psf, args) => psf +: args
    case MagicWandSnapshot(s) => s :: Nil
    case HeapLookup(h, at) => h :: at :: Nil
    case HeapUpdate(h, at, v) => h :: at :: v :: Nil
    case IdenticalOnKnownLocations(oh, nh, m) => oh :: nh :: m :: Nil
    case GoodMask(m) => m :: Nil
    case GoodFieldMask(m, _) => m :: Nil
    case SnapToHeap(sn, _, _) => sn :: Nil
    case HeapToSnap(hp, msk, _) => hp :: msk :: Nil
    case HeapSingleton(at, vl, _) => at :: vl :: Nil
    case MergeSingle(heap, mask, _, value) => heap :: mask :: value :: Nil
    case DummyHeap(_) => Nil
    case MaskSum(m1, m2) => m1 :: m2 :: Nil
    case MaskDiff(m1, m2) => m1 :: m2 :: Nil
    case MaskAdd(mask, at, addition) => mask :: at :: addition :: Nil
    case MergeHeaps(h1, m1, h2, m2) => h1 :: m1 :: h2 :: m2 :: Nil
    case HeapsOverlap(h1, m1, h2, m2) => h1 :: m1 :: h2 :: m2 :: Nil
  }

  /** Like `transform(term, pre)()`: replaces each subterm for which `pre` is defined (without
    * transforming the result further) and rebuilds the other subterms from their transformed
    * subterms. Terms are DAGs, and transforming one as a tree takes exponential time, e.g., for
    * terms from chains of lets whose variables are used several times (and loses the sharing);
    * each shared subterm is therefore transformed once. pre must therefore not depend on where a
    * subterm occurs. `transformed` maps subterms to their transformations, and can be shared by
    * several calls with the same pre.
    */
  def transformShared[T <: Term](term: T,
                                 pre: PartialFunction[Term, Term],
                                 transformed: java.util.IdentityHashMap[Term, Term] = new java.util.IdentityHashMap[Term, Term]())
                                : T = {
    def go(t: Term): Term = {
      val known = transformed.get(t)
      if (known != null) {
        known
      } else {
        // If pre is not defined for t, rebuild t only, from its transformed subterms
        val res = pre.applyOrElse(t, (t: Term) => transform(t, { case sub if sub ne t => go(sub) })(_ eq t))
        transformed.put(t, res)
        res
      }
    }
    go(term).asInstanceOf[T]
  }

  /** @see [[viper.silver.ast.utility.Simplifier.simplify]] */
  def transform[T <: Term](term: T,
                           pre: PartialFunction[Term, Term] = PartialFunction.empty)
                          (recursive: Term => Boolean = !pre.isDefinedAt(_),
                           post: PartialFunction[Term, Term] = PartialFunction.empty)
                          : T = {

    def go[D <: Term](term: D): D = transform(term, pre)(recursive, post)

    def goTriggers(trigger: Trigger) = Trigger(trigger.p map go)

    def recurse(term: Term): Term = term match {
      case _: Var | _: Function | _: Literal | _: MagicWandChunkTerm | _: Distinct | _: AppHint => term

      case Quantification(quantifier, variables, body, triggers, name, isGlobal, weight) =>
        Quantification(quantifier, variables map go, go(body), triggers map goTriggers, name, isGlobal, weight)

      case Plus(t0, t1) => Plus(go(t0), go(t1))
      case Minus(t0, t1) => Minus(go(t0), go(t1))
      case Times(t0, t1) => Times(go(t0), go(t1))
      case Div(t0, t1) => Div(go(t0), go(t1))
      case Mod(t0, t1) => Mod(go(t0), go(t1))
      case Not(t) => Not(go(t))
      case Or(ts) => Or(ts map go : _*)
      case And(ts) => And(ts map go : _*)
      case Implies(t0, t1) => Implies(go(t0), go(t1))
      case Iff(t0, t1) => Iff(go(t0), go(t1))
      case Ite(t0, t1, t2) => Ite(go(t0), go(t1), go(t2))
      case BuiltinEquals(t0, t1) =>
        val t0New = go(t0)
        val t1New = go(t1)
        /* Rewriting equalities is potentially ambiguous: if the sort of the arguments of a
         * built-in equality changes from a primitive to a non-primitive sort, e.g. from Int
         * to Set[E], then users might or might not expect that the built-in equality is
         * replaced by the sort-specific, custom equality.
         *
         * For now, such potentially ambiguous transformations are rejected by the following
         * assertions.
         */
        assert(t0New.sort == t0.sort, s"Unexpected sort change: from ${t0.sort} to ${t0New.sort}")
        BuiltinEquals(t0New, t1New)
      case CustomEquals(t0, t1) =>
        val t0New = go(t0)
        val t1New = go(t1)
        /* See comments for built-in equality.
         *
         * Difference here: instead of creating a new CustomEquality instance directly, the
         * factory method Equals.apply could be used to create, depending on the new sort of the
         * arguments, either a built-in or a custom equality.
         */
        assert(t0New.sort == t0.sort, s"Unexpected sort change: from ${t0.sort} to ${t0New.sort}")
        CustomEquals(t0New, t1New)
      case Less(t0, t1) => Less(go(t0), go(t1))
      case AtMost(t0, t1) => AtMost(go(t0), go(t1))
      case Greater(t0, t1) => Greater(go(t0), go(t1))
      case AtLeast(t0, t1) => AtLeast(go(t0), go(t1))
      case _: PermLiteral => term
      case FractionPerm(n, d) => FractionPerm(go(n), go(d))
      case IsValidPermVal(t) => IsValidPermVal(go(t))
      case IsReadPermVar(v) => IsReadPermVar(go(v))
      case PermTimes(p0, p1) => PermTimes(go(p0), go(p1))
      case IntPermTimes(p0, p1) => IntPermTimes(go(p0), go(p1))
      case PermIntDiv(p0, p1) => PermIntDiv(go(p0), go(p1))
      case PermPermDiv(p0, p1) => PermPermDiv(go(p0), go(p1))
      case PermPlus(p0, p1) => PermPlus(go(p0), go(p1))
      case PermMinus(p0, p1) => PermMinus(go(p0), go(p1))
      case PermLess(p0, p1) => PermLess(go(p0), go(p1))
      case PermAtMost(p0, p1) => PermAtMost(go(p0), go(p1))
      case PermMin(p0, p1) => PermMin(go(p0), go(p1))
      case App(f, ts) => App(f, ts map go)
      case SeqRanged(t0, t1) => SeqRanged(go(t0), go(t1))
      case SeqSingleton(t) => SeqSingleton(go(t))
      case SeqAppend(t0, t1) => SeqAppend(go(t0), go(t1))
      case SeqDrop(t0, t1) => SeqDrop(go(t0), go(t1))
      case SeqTake(t0, t1) => SeqTake(go(t0), go(t1))
      case SeqLength(t) => SeqLength(go(t))
      case SeqAt(t0, t1) => SeqAt(go(t0), go(t1))
      case SeqIn(t0, t1) => SeqIn(go(t0), go(t1))
      case SeqInTrigger(t0, t1) => SeqInTrigger(go(t0), go(t1))
      case SeqUpdate(t0, t1, t2) => SeqUpdate(go(t0), go(t1), go(t2))
      case SingletonSet(t) => SingletonSet(go(t))
      case SetAdd(t0, t1) => SetAdd(go(t0), go(t1))
      case SetUnion(t0, t1) => SetUnion(go(t0), go(t1))
      case SetIntersection(t0, t1) => SetIntersection(go(t0), go(t1))
      case SetSubset(t0, t1) => SetSubset(go(t0), go(t1))
      case SetDifference(t0, t1) => SetDifference(go(t0), go(t1))
      case SetIn(t0, t1) => SetIn(go(t0), go(t1))
      case SetCardinality(t) => SetCardinality(go(t))
      case SetDisjoint(t0, t1) => SetDisjoint(go(t0), go(t1))
      case SingletonMultiset(t) => SingletonMultiset(go(t))
      case MultisetUnion(t0, t1) => MultisetUnion(go(t0), go(t1))
      case MultisetIntersection(t0, t1) => MultisetIntersection(go(t0), go(t1))
      case MultisetSubset(t0, t1) => MultisetSubset(go(t0), go(t1))
      case MultisetDifference(t0, t1) => MultisetDifference(go(t0), go(t1))
      case MultisetCardinality(t) => MultisetCardinality(go(t))
      case MultisetCount(t0, t1) => MultisetCount(go(t0), go(t1))
      case MultisetAdd(t1, t2) => MultisetAdd(go(t1), go(t2))
      case MapLookup(t0, t1) => MapLookup(go(t0), go(t1))
      case MapCardinality(t) => MapCardinality(go(t))
      case MapUpdate(t0, t1, t2) => MapUpdate(go(t0), go(t1), go(t2))
      case MapDomain(t) => MapDomain(go(t))
      case MapRange(t) => MapRange(go(t))
      case MagicWandSnapshot(t) => MagicWandSnapshot(go(t))
      case MWSFLookup(t0, t1) => MWSFLookup(go(t0), go(t1))
      case MagicWandToken(t0, t1) => MagicWandToken(go(t0), go(t1))
      case Combine(t0, t1) => Combine(go(t0), go(t1))
      case First(t) => First(go(t))
      case Second(t) => Second(go(t))
      case SortWrapper(t, s) => SortWrapper(go(t), s)
//      case Distinct(ts) => Distinct(ts map go)
      case Let(bindings, body) => Let(bindings map (p => go(p._1) -> go(p._2)), go(body))
      case Domain(f, fvf) => Domain(f, go(fvf))
      case HasDomain(f, fvf, g) => HasDomain(f, go(fvf), g)
      case Lookup(f, fvf, at) => Lookup(f, go(fvf), go(at))
      case PermLookup(field, pm, at) => PermLookup(field, go(pm), go(at))
      case FieldTrigger(f, fvf, at) => FieldTrigger(f, go(fvf), go(at))

      case PredicateDomain(p, psf) => PredicateDomain(p, go(psf))
      case HasPredicateDomain(p, psf, g) => HasPredicateDomain(p, go(psf), g)
      case PredicateLookup(p, psf, args) => PredicateLookup(p, go(psf), args map go)
      case PredicatePermLookup(predname, pm, args) => PredicatePermLookup(predname, go(pm), args map go)
      case PredicateTrigger(p, psf, args) => PredicateTrigger(p, go(psf), args map go)
      case HeapLookup(hp, at) => HeapLookup(go(hp), go(at))
      case HeapUpdate(hp, at, vl) => HeapUpdate(go(hp), go(at), go(vl))
      case ZeroMask => ZeroMask
      case PredZeroMask => PredZeroMask
      case MaskSum(m1, m2) => MaskSum(go(m1), go(m2))
      case MaskAdd(m, at, add) => MaskAdd(go(m), go(at), go(add))
      case MaskDiff(m1, m2) => MaskDiff(go(m1), go(m2))
      case SnapToHeap(snp, r, s) => SnapToHeap(go(snp), r, s)
      case HeapSingleton(at, vl, s) => HeapSingleton(go(at), go(vl), s)
      case HeapToSnap(hp, msk, r) => HeapToSnap(go(hp), go(msk), r)
      case MergeHeaps(h1, m1, h2, m2) => MergeHeaps(go(h1), go(m1), go(h2), go(m2))
      case MergeSingle(hp, msk, at, vl) => MergeSingle(go(hp), go(msk), go(at), go(vl))
      case IdenticalOnKnownLocations(oh, nh, msk) => IdenticalOnKnownLocations(go(oh), go(nh), go(msk))
      case GoodMask(m) => GoodMask(go(m))
      case GoodFieldMask(m, u) => GoodFieldMask(go(m), u)
      case DummyHeap(_) => term
      case PermNegation(p) => PermNegation(go(p))
    }

    val beforeRecursion = pre.applyOrElse(term, identity[Term])

    val afterRecursion =
      if (recursive(term)) recurse(beforeRecursion)
      else beforeRecursion

    post.applyOrElse(afterRecursion, identity[Term]).asInstanceOf[T]
  }
}
