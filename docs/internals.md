# Silicon internals: the tricky parts

## Introduction

This document covers the parts of [Silicon](https://github.com/viperproject/silicon) that are hard to work out from the code alone: invariants not visible in the code, design decisions and their history, approaches that were tried and dropped, and pitfalls that catch new contributors. It is written for new Silicon developers who know Viper as users and know how symbolic execution with heap chunks works in general.

The sections build on each other roughly in this order: what happens to a program before Silicon's symbolic execution sees it, the order in which members are verified, the core machinery (rules, state, terms, prover interaction), and then the encodings and modes that most often cause trouble.

Bare file paths are relative to `src/main/scala/` in Silicon, or to `src/main/scala/viper/silver/` in [Silver](https://github.com/viperproject/silver), which holds the Viper AST, parser and shared utilities. Links to Silver point to its `master` branch.

## Before symbolic execution

Several transformations run before Silicon's symbolic execution sees a program, and some of them live in Silver. Where a transformation runs decides which inputs it applies to: a program parsed from text and an AST built directly by a frontend such as Gobra or Prusti do not go through the same steps.

### Parse AST to Viper AST (Silver)

Two desugarings run while the parse AST is translated in [`parser/Translator.scala`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/parser/Translator.scala). **They only apply to programs parsed from text.** A frontend that builds a `viper.silver.ast.Program` directly skips them and must produce the desugared form itself.

- **Quantified permission desugaring** ([`QuantifiedPermissions.desugarSourceQuantifiedPermissionSyntax`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/ast/utility/QuantifiedPermissions.scala)). Both backends support only one shape: `forall xs :: {triggers} cond ==> acc(loc, p)`, with exactly one access predicate per quantifier. The desugaring splits conjunctions into separate quantifiers, moves left-hand sides of implications and conditions of conditional expressions into `cond`, flattens nested quantified permission assertions (combining their triggers), and splits an `[inhale, exhale]` body into separate quantifiers.
- **Impure assume rewriting** ([`ImpureAssumeRewriter`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/ast/utility/ImpureAssumeRewriter.scala)). `assume` with an impure assertion becomes a pure inhale. For example, `assume acc(x.f, p) && acc(y.f, p)` becomes `perm(x.f) >= p && perm(y.f) >= helper(x == y, p, p)`, where a generated domain function adds `p` to the required amount when `x == y`. So `assume acc(x.f, 1/2) && acc(x.f, 1/2)` means `perm(x.f) >= write`, as separating conjunction requires. Quantified permissions inside an assume use generated inverse functions; access predicates inside magic wands are left alone.

The rewriter turns **every** `Assume` into an `Inhale`, including pure ones. Silicon's executor has no case for `ast.Assume` and raises "Unexpected statement". A frontend that emits `Assume` nodes without running the rewriter crashes Silicon.

### Plugins (Silver)

Plugin hooks ([`plugin/SilverPlugin.scala`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/plugin/SilverPlugin.scala), called from [`frontend/SilFrontend.scala`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/frontend/SilFrontend.scala)) run at several stages: `beforeParse` (raw text), `beforeResolve` and `beforeTranslate` (parse AST), `beforeVerify` (Viper AST), and after verification `mapEntityVerificationResult`, `mapVerificationResult` and `beforeFinish`. Plugins working on the Viper AST already see desugared QPs, and inhales instead of assumes.

Frontends that build Viper ASTs directly skip the text and parse-AST stages. Some call only `beforeVerify`; others use [`ViperFrontendAPI`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/frontend/ViperFrontendAPI.scala), which lets Silver's infrastructure call the plugin hooks for them. **For a plugin to work for all frontends, everything important has to happen in `beforeVerify`.**

### Silicon's own preprocessing

[`Silicon.verify`](../src/main/scala/Silicon.scala) runs a consistency check. [`DefaultMainVerifier.verify`](../src/main/scala/verifier/DefaultMainVerifier.scala) then:

- computes triggers for all quantifiers up front, bottom-up, because trigger generation is not thread-safe and methods are later verified in parallel;
- applies [`ConditionalPermissionRewriter`](../src/main/scala/extensions/ConditionalPermissionRewriter.scala) if `--conditionalizePermissions` is set;

## Verification order

Functions are verified first, one after another, then predicates, one after another, then methods in parallel. All three stages are driven by [`DefaultMainVerifier.verify`](../src/main/scala/verifier/DefaultMainVerifier.scala):

1. **Functions** run on the main verifier's own prover. Each function's axioms are emitted as soon as it is verified, so later functions can use them.
2. **Predicates** run on the same prover.
3. **Methods** (and CFGs) are queued as tasks on [`VerificationPoolManager`](../src/main/scala/verifier/VerificationPoolManager.scala) and run on pooled worker verifiers. Before that, function and predicate declarations and *all* function axioms are sent to every worker, so every method sees the full set.

Verifying functions in parallel has been tried on a branch. It needs major changes, and the speedup is limited: a function needs its callees' axioms, so most of the work is inherently sequential.

### Function order: heights

Functions are ordered by **height** ([`Functions.heights`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/ast/utility/Functions.scala) in Silver). Silver builds the call graph (an edge `f → g` means `f` calls `g` in its body or specification), collapses each strongly connected component (each group of mutually recursive functions) into one node, and assigns heights from a topological sort. If `f` calls `g` and they are not mutually recursive, `g` gets a **greater** height. Silicon verifies **from greatest to smallest height**, so callees are verified before their callers and their axioms are available. The same heights decide whether a call in a function body uses the full or the limited version of the callee (see [Function encoding](#function-encoding)).

### The asymmetry for mutually recursive functions

Functions in one strongly connected component share a height and are verified **in declaration order**. Because axioms are emitted right after each function, this is asymmetric: if `f` and `g` are mutually recursive and `f` is declared first, `g` is verified with `f`'s axioms, but `f` without `g`'s. Whether a program verifies can depend on declaration order. Carbon handles mutually recursive functions symmetrically.

### Calls through predicate unfoldings: `--alternativeFunctionVerificationOrder`

Suppose `foo` contains `unfolding P(...) in ...` and the body of [`P`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/ast/utility/rewriter/TRegex.scala) calls `bar`. Does `foo` call `bar`, so that `bar` must be verified first?

- **By default, no.** Only direct calls in `foo`'s body and specification count ([`Functions.allSubexpressions`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/ast/utility/Functions.scala)). This misses real dependencies: `foo` may need `bar`'s axioms before they exist ([Silicon issue #355](https://github.com/viperproject/silicon/issues/355)).
- **With `--alternativeFunctionVerificationOrder`, yes.** Bodies of predicates unfolded by `foo` are included, recursively (`allSubexpressionsIncludingUnfoldings`). This catches those dependencies, but creates extra cycles: previously ordered functions become "mutually recursive", with the asymmetry above and limited calls between them. Test [`all/issues/silicon/unofficial007`](https://github.com/viperproject/silver/blob/master/src/test/resources/all/issues/silicon/unofficial007.vpr) fails with the flag on; several real-world examples fail with it off.

Neither option is better in general, which is why both remain.

## Core machinery

### The four primitives

Silicon's symbolic execution is built on four mutually recursive operations in continuation-passing style:

- **`exec`** ([`rules/Executor.scala`](../src/main/scala/rules/Executor.scala)) executes statements or a whole method CFG and passes the resulting state on.
- **`eval`** ([`rules/Evaluator.scala`](../src/main/scala/rules/Evaluator.scala)) evaluates a Viper expression to a symbolic term. Field reads, `perm(...)`, function applications and the like check permissions but don't change the heap.
- **`produce`** ([`rules/Producer.scala`](../src/main/scala/rules/Producer.scala)) adds an assertion to the state: chunks go into the heap, pure parts become path conditions. Used for `inhale`, preconditions at method entry, postconditions after a call, unfolding, and so on. The caller supplies the snapshot (`sf`) that becomes the values of the produced resources.
- **`consume`** ([`rules/Consumer.scala`](../src/main/scala/rules/Consumer.scala)) removes an assertion from the state: permissions are taken from the heap, pure parts are checked, not assumed. With `returnSnap`, it returns a snapshot of what was removed. Used for `exhale`, `assert`, call preconditions, folding, and so on.

### State vs. Verifier

**[`State`](../src/main/scala/state/State.scala)** is an immutable case class; rules change it with `s.copy(...)` and pass the copy on. Only two fields really matter for symbolic execution: the store `g` (variables to terms) and the heap `h` (chunks). Most other fields are either:

- *mode flags and context*: `currentMember`, `moreCompleteExhale`, `moreJoins`, `parallelizeBranches`, `retrying`/`retryLevel`, `isInPackage`, `underJoin`, `quantifiedVariables`, `permissionScalingFactor`, and others; or
- *caches*: `smCache` (QP snapshot maps), `pmCache` (QP permission maps), `ssCache` (MCE summarising snapshots). They matter for **completeness** as well as performance. If a snapshot map occurs in a quantifier trigger, instantiation may only happen when another term uses *exactly the same* snapshot map term. A fresh but equivalent map where a cached one should have been reused can make proofs fail.

**[`Verifier`](../src/main/scala/verifier/Verifier.scala)** is mutable and holds the services: the `decider` (prover connection and path condition stack), symbol converter, chunk factory, snapshot and heap supporters, logger. Usually one instance goes through a whole member. **The exception is branch parallelisation:** with `parallelizeBranches`, [`Brancher`](../src/main/scala/rules/Brancher.scala) may run the else branch on a different pooled verifier after copying over path conditions, declarations and prover options (see [Parallelism](#parallelism-and-determinism)). That is why every continuation receives a `Verifier`. **Always use the verifier your continuation was given (`v1`, `v2`, …), never one captured from an outer scope.** Code using an outer `v` usually passes tests that don't parallelise and fails in confusing ways when they do.

### `partiallyConsumedHeap`

During a consume there are two heaps:

- `s.h` is the heap as it was *before* the consume. [`consumeR`](../src/main/scala/rules/Consumer.scala) threads the shrinking heap as an explicit `h` parameter and only stores it into `s.h` when the whole consume is done.
- `s.partiallyConsumedHeap` is the heap with everything consumed *so far* removed, updated after each access predicate or quantified permission.

Most expressions are evaluated in `s.h`. That is what makes `exhale acc(x.f) && x.f > 0` work: when `x.f > 0` is evaluated, the chunk is gone from `partiallyConsumedHeap` but still in `s.h`.

Permission introspection, `perm(...)` and `forperm`, is evaluated in `partiallyConsumedHeap` when it is set. So in `exhale acc(x.f, 1/2) && perm(x.f) == 1/2 && acc(x.f, 1/2)`, `perm(x.f)` sees the amount left after the first half is removed, which matches Viper's semantics.

When `consume` finishes, it restores `partiallyConsumedHeap` to its previous value. This matters for nested consumes, such as a function precondition consumed while evaluating part of an outer exhale.

### Scoped state changes and manual resets

Rules often change the state temporarily and restore it afterwards, for example adding bound variables to the store for a quantifier body, or switching heaps inside `old(...)`. There are two mechanisms:

- **`State.preserveAfterLocalEvaluation(pre, post)`** takes `pre` and copies from `post` only the fields meant to outlive a local evaluation: `functionRecorder`, `possibleTriggers`, `smCache`, `constrainableARPs`, and for debugging `debugOldHeaps` and `temporaryHeapRecord`. [`evalQuantified`](../src/main/scala/rules/Evaluator.scala) uses it at the end. Everything else goes back to `pre`.
- **Manual resets** in the middle of rules, such as `s4.copy(h = s.h, g = s.g, quantifiedVariables = s.quantifiedVariables)`, spread through the evaluator, consumer and magic wand code.

Typical cases: a function application or method call replaces the store with one that maps the callee's parameters to the argument terms (`Evaluator`, [`Executor`](../src/main/scala/rules/Executor.scala)) and restores the caller's store afterwards; evaluating `old(...)` or a labelled old expression swaps in the old heap (`evalInOldState`) and restores the current heap afterwards. Note that [`preserveAfterLocalEvaluation`](../src/main/scala/state/State.scala) keeps `smCache` but not `pmCache` or `ssCache`, which is probably an oversight.

**When you add a field to `State`**, decide whether it should survive a local evaluation (add it to `preserveAfterLocalEvaluation`) or be reset (check the manual resets). Also check `State.merge` and the [`Joiner`](../src/main/scala/rules/Joiner.scala), which combine states from different branches and need to know about every field.

## Terms: size, simplification, macros and the Z3 API

### Simplification on construction

Silicon has no separate simplification pass over terms. The companion objects' `apply` methods in [`state/Terms.scala`](../src/main/scala/state/Terms.scala) are smart constructors that simplify while building: `Plus(t, Zero)` returns `t`, `Plus` of two literals returns their sum, `And(...)` flattens nested conjunctions, drops `True`, removes duplicates and collapses to `False` if any conjunct is `False`. None of this calls the SMT solver.

- Adding a simplification is almost always worth it. Smaller terms help everywhere: SMT performance, readable SMT logs, syntactic chunk matching before the prover is asked.
- Pattern matching on the arguments is fine; they were built by the same constructors and are already simplified. Avoid anything that traverses whole argument terms, such as `t.replace(...)` or `t.contains(...)`: an attempt to use such operations in a smart constructor did not scale at all, because terms are constructed constantly.
- Construct terms with the companion `apply`, never `new`; otherwise you skip simplification and the flyweight mechanism below. Constructors are `private[terms]`, which mostly enforces this.

### Why term size matters

Every term sent to the prover is serialised: rendered to SMT-LIB text with the default StdIO prover, or translated to Z3 expression objects with the Z3 API. For large terms, **serialisation can be the main bottleneck**, ahead of solving. The main sources of large terms are more complete exhale (MCE), quantified permissions (QP) and mask-heap mode. Each has a way to replace a large term with a short name.

### Naming large terms

- **SMT macros** ([`decider.freshMacro`](../src/main/scala/decider/Decider.scala)) emit a `define-fun` and use its application. The macro is fully defined, so no information is lost. The main users are `pTaken` in the QP exhale ([`QuantifiedChunkSupport`](../src/main/scala/rules/QuantifiedChunkSupport.scala)) and `mce_pTaken` in MCE ([`MoreCompleteExhaleSupporter`](../src/main/scala/rules/MoreCompleteExhaleSupporter.scala)), both naming `Ite(cond, PermMin(provided, needed), NoPerm)`, the amount taken from one chunk. Without them the remaining-permission term `needed - taken₁ - taken₂ - …` would contain every earlier step and grow quadratically with the number of chunks. The macros take the quantified variables in scope as arguments.
- **Fresh symbols with defining assumptions** (`decider.fresh` / `appliedFresh`) introduce a new symbol, assume equations defining it, and return the symbol. MCE's summarising snapshots (`ss`) and QP snapshot and permission maps (`sm`, `pm`) work this way, applied to the quantified variables in scope.

The pTaken macros are **not** introduced:

- during **function verification**, because the term may mention `result`, which is not defined outside the function's axioms;
- when a **counterexample** is requested, because the counterexample code must evaluate the remaining permission as arithmetic;
- (MCE only) under the **Z3 API**. The macros exist to avoid serialising huge terms, which is not a problem with the API: each term is translated once and cached, and a fresh macro is a new term the cache can never reuse. The QP code has the same condition commented out (`// && !Verifier.config.useFlyweight`);
- (MCE only) when the term is a permission **literal**.

In both mechanisms, **simplification on construction stops at the name**: smart constructors see an opaque `App`, not the structure behind it.

### On-the-fly aliases in mask-heap mode (`HasVarRepr`)

Mask-heap terms (`HeapUpdate`, `MaskAdd`, `MergeSingle`, `HeapToSnap`, `SnapToHeap`) chain into very large terms. These classes mix in [`HasVarRepr`](../src/main/scala/state/Terms.scala), which has a **mutable** field `varRepr: Option[App]`. [`Decider.createAlias`](../src/main/scala/decider/Decider.scala) defines a nullary macro `tmpTerm` for the term and stores its application there; [`TermToSMTLib2Converter`](../src/main/scala/decider/TermToSMTLib2Converter.scala) then renders the name instead of the term.

- Aliases are only created with no quantified variables in scope, no wand being packaged, and during method verification. A nullary macro is a global constant; a body mentioning a bound variable would refer outside its binder (the code comment names the wand snapshot root), and in functions the body could mention `result`.
- This is the one place a term is **mutated after construction**: the same object renders differently before and after `createAlias`.

[`TermToZ3APIConverter`](../src/main/scala/decider/TermToZ3APIConverter.scala) ignores `varRepr`. That is intended: with the API, terms are not serialised as text, so the alias isn't needed.

### Z3 via API and flyweight terms

Using Z3 through its Java API (`--prover Z3-API`) is almost always faster than StdIO. It is not the default only because the native Z3 library has to be in the expected place.

The Z3 API used to slow down a lot when the same expression was constructed many times. So [`TermToZ3APIConverter`](../src/main/scala/decider/TermToZ3APIConverter.scala) translates each Silicon term once and caches the result in `termCache`. For that cache to work, each Silicon term must exist only once, which is what [`ConditionalFlyweight`](../src/main/scala/state/Terms.scala) provides. When `Verifier.config.useFlyweight` is on (exactly when the prover is `Z3-API`), term construction looks up a global per-class `TrieMap` pool (`createIfNonExistent`) and returns an existing object if there is one; equality and `hashCode` then use object identity, so the cache is effectively an identity map. With StdIO, flyweighting is off and terms use structural equality, because the pool lookups would only cost time.

When adding a term class: extend `ConditionalFlyweight`, create instances only through `apply` / `createIfNonExistent`, and never add mutable state that affects equality. `HasVarRepr` gets away with mutability only because `varRepr` is not part of `equalityDefiningMembers`.

## Timeouts: `assertTimeout` vs. `checkTimeout`

Use `assertTimeout` for anything that becomes a verification error if it fails, and `checkTimeout` for questions that only guide symbolic execution.

- **Asserts** ([`decider.assert`](../src/main/scala/decider/Decider.scala), `--assertTimeout`, default: no timeout) are proof obligations whose failure is reported: a postcondition, an `assert`, sufficient permission, a call's precondition. Giving up early means a spurious error.
- **Checks** (`decider.check`, `--checkTimeout`, default 10 ms) guide execution: is this branch feasible? Is this chunk's receiver equal to `x`? Is this amount positive? Is this QP chunk relevant? A failed check only means less information: a dead branch explored, or a chunk not found and an error or incompleteness later. Checks are frequent and must stay cheap.

The main exception is the prover-based **chunk lookup** in greedy mode ([`chunkSupporter.findChunk`](../src/main/scala/rules/ChunkSupporter.scala) → `findChunkWithProver`) and related checks. They use `checkTimeout` even though a failed lookup leads to an "insufficient permission" error, because the search runs one check per candidate chunk. Some QP checks known to be expensive use `10 * checkTimeout`, such as the chunk-relevance subset/superset checks in [`QuantifiedChunkSupport`](../src/main/scala/rules/QuantifiedChunkSupport.scala).

## Function encoding

### Verify once, record, then axiomatise

Each heap-dependent function is verified once, as its own unit ([`supporters/functions/FunctionVerificationUnit.scala`](../src/main/scala/supporters/functions/FunctionVerificationUnit.scala)), in two phases:

1. **Phase 1** checks that the specifications are well-defined. Afterwards, Silicon emits the axioms that don't need the body: limited, stateless and postcondition axioms, and the postcondition's precondition-propagation axiom.
2. **Phase 2** checks the body's well-definedness and that it satisfies the postcondition. **Only if this succeeds** are the definitional axiom and the body's precondition-propagation axiom emitted, so callers never use an unverified body.

While a function is verified, [`State.functionRecorder`](../src/main/scala/state/State.scala) is an [`ActualFunctionRecorder`](../src/main/scala/supporters/functions/FunctionRecorder.scala); every rule touching the heap reports to it. During method verification it is `NoopFunctionRecorder`: the same calls happen and do nothing. The recorder collects:

- for each heap-dependent expression, keyed by AST node **and** enclosing `let`/quantifier context, the snapshot it evaluated to on each branch, with that branch's conditions (`locToSnaps`);
- for each function application, the snapshot passed to the callee (`fappToSnaps`);
- fresh symbols and their definitions: snapshot and permission maps, inverse functions, constrained ARP variables, macros.

The recorder has a `depth`, increased when a callee's precondition is consumed or a predicate body is produced. Expression-to-snapshot mappings are recorded only at depth 0, since only those expressions belong to the function being axiomatised. Fresh symbols are recorded at depths 0 and 1, because symbols from a directly unfolded predicate or direct callee can appear in depth-0 snapshots; the comment at the top of `ActualFunctionRecorder` explains why deeper ones can't.

### Translating to axioms

The axioms are produced by [`ExpressionTranslator`](../src/main/scala/supporters/ExpressionTranslator.scala), not the evaluator. It duplicates much of the [`Evaluator`](../src/main/scala/rules/Evaluator.scala), but is a plain AST-to-term translation that **assumes well-definedness**: no permission checks, branching or state. Heap-dependent parts are handled by the subclass [`HeapAccessReplacingExpressionTranslator`](../src/main/scala/supporters/functions/HeapAccessReplacingExpressionTranslator.scala), using the recorder's data: if `e.f` became `v1` on the branch with condition `b` and `v2` on `!b`, `e.f` translates to `b ? v1 : v2`. Function applications use their recorded snapshot.

A change to the evaluator often needs a matching change in `ExpressionTranslator`, and vice versa. If they drift apart, method-side and function-side encodings disagree, which shows up as incompleteness or as resolution warnings (below).

### SMT symbols and axioms

For `function foo(args): T requires P ensures Q { e }`, Silicon declares `foo(s, args)`, `foo%limited(s, args)`, `foo%stateless(args)` and `foo%precondition(s, args)` (names from [`FunctionSupporter`](../src/main/scala/rules/FunctionSupporter.scala)), and emits ([`FunctionData.scala`](../src/main/scala/supporters/functions/FunctionData.scala)):

```
// limited axiom
forall s, args :: {foo(s, args)}  foo(s, args) == foo%limited(s, args)

// stateless/trigger axiom
forall s, args :: {foo%limited(s, args)}  foo%stateless(args)

// postcondition axiom (result := foo%limited(s, args))
forall s, args :: {foo%limited(s, args)}  foo%precondition(s, args) ==> Q

// definitional axiom (only if phase 2 succeeded)
forall s, args :: {foo(s, args)} {foo%stateless(args), P%trigger(...)}
  foo%precondition(s, args) ==> foo(s, args) == body

// precondition-propagation axioms for body and postcondition (below)
```

- In `body`, a call uses the **limited** version if the callee's height is less than or equal to the caller's, which means recursive and mutually recursive calls; other calls use the full version. Unfolding a definition therefore goes one level per `foo(...)` term, without matching loops. Calls to `@opaque` functions are always limited unless marked `@reveal`.
- The postcondition axiom is triggered on `foo%limited`. By the limited axiom, every application of `foo` also yields `foo%limited`, so the postcondition is available for every call, including recursive ones in the body.
- The extra trigger `{foo%stateless(args), P%trigger(...)}` lets a body containing `unfolding P(...) in ...` be instantiated when [`P`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/ast/utility/rewriter/TRegex.scala) is unfolded, not only when `foo` is applied. Opaque functions don't get these triggers.
- Definitions of fresh symbols recorded during verification are placed *inside* the definitional and postcondition axioms, quantified over the same `s, args` ("nested definitional axioms").

The limited functions and the trigger mechanism come from Heule, Kassios, Müller and Summers, [*Verification Condition Generation for Permission Logics with Abstract Predicates and Abstraction Functions*](https://pm.inf.ethz.ch/publications/HeuleKassiosMuellerSummers12.pdf) (FM 2012, Section 5.1), which presents them for a total-heap encoding like Carbon's. There, a heap-independent trigger function (`#lengthtrig(this)`) is tied to the limited function by its own axiom, a predicate trigger (`#validtrig(this)`) is assumed when the predicate is folded or unfolded, and the definitional axiom gets the extra trigger `{#lengthtrig(this), #validtrig(this)}`. The prover then unrolls a definition only as deep as the program has unfolded the predicate. In Silicon these correspond to `foo%stateless(args)` and `P%trigger(...)`.

### Why `foo%precondition` exists

There are no permissions at the SMT level, so an axiom guarded only by the pure part of the precondition is unsound:

```
predicate P() { false }

function oof(): Bool
  requires P()
  ensures false
{ unfolding P() in true }
```

`oof` verifies, because unfolding `P()` produces `false`. With no pure precondition, the axiom would be `forall s :: {oof(s)} true ==> oof(s) == true && false`, which makes the SMT context inconsistent as soon as any `oof(...)` term appears. Test [`all/issues/silicon/0376.vpr`](https://github.com/viperproject/silver/blob/master/src/test/resources/all/issues/silicon/0376.vpr) in Silver covers this case.

So every axiom is guarded by the uninterpreted `foo%precondition(s, args)`. It is assumed in only one place: at a call site in [`Evaluator`](../src/main/scala/rules/Evaluator.scala), **after** the callee's precondition, permissions included, has been successfully consumed.

### Propagating `foo%precondition`

Inside `foo`'s body or postcondition there may be calls to `bar`, whose axioms are guarded by `bar%precondition(...)`. Nothing would assume that, so `bar`'s axioms would be useless when reasoning about `foo`. The precondition-propagation axioms fix this:

```
forall s, args :: {foo(s, args)}  foo%precondition(s, args) ==> T(body)
forall s, args :: {foo%limited(s, args)}  foo%precondition(s, args) ==> T(Q)
```

`T` is [`FunctionPreconditionTransformer`](../src/main/scala/state/FunctionPreconditionTransformer.scala). It collects `bar%precondition(...)` for every function application while keeping control flow: `a && b` gives `T(a) && (a ==> T(b))`, `c ? x : y` gives `T(c) && (c ? T(x) : T(y))`. Quantifiers become `forall`, even existentials, matching what the well-definedness check enforces. If `foo`'s precondition holds, `foo` verified, so every call in it had its precondition satisfied.

As of December 2026, Carbon does not represent permission preconditions in its function encoding, so it is in principle vulnerable to this unsoundness. In cases like `oof` it currently seems to be prevented by how Carbon's axioms are triggered.

### Unresolved expressions

If the translator finds no recorded snapshot for a heap-dependent expression, usually because the expression is evaluated on a dead branch, it reports an [`InternalWarningMessage`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/reporter/Message.scala) ("could not resolve…") and uses a fresh `$unresolved` symbol. If the evaluated branch is actually reachable, the warning may point to a recorder/translator mismatch. 

### Mask-heap mode

In mask-heap mode, functions use [`MaskHeapFunctionEncoding`](../src/main/scala/supporters/functions/MaskHeapFunctionEncoding.scala): instead of one snapshot `s`, a function takes **one heap argument per resource in its precondition** (`stateArgs`), plus frame functions and frame axioms (`auxiliaryFunctions`, `auxiliaryAxioms`).

## Quantifier handling

### Evaluating a quantifier

[`evalQuantified`](../src/main/scala/rules/Evaluator.scala) evaluates a quantifier body like this:

1. Declare a fresh symbol per bound variable, add it to the store and push it onto [`State.quantifiedVariables`](../src/main/scala/state/State.scala).
2. In a local scope (`locallyWithResult`), assume the guard, then evaluate body and triggers: an ordinary symbolic evaluation for *arbitrary but fixed* values of the bound variables, including well-definedness checks (permissions for field reads, function preconditions).
3. Take the assumptions and definitions created along the way (for example, in MCE mode reading `s[i].f` creates a summarising snapshot and its definition) from the path conditions recorded since the scope began, before it is popped.
4. Assume them afterwards, outside the scope, as the quantifier's **auxiliary assumptions**.

### Definitions must depend on the bound variables

Any fresh symbol introduced while evaluating the body must be **a function of the bound variables**. A constant `t` with `t == s[i].f` for arbitrary `i`, once lifted out, amounts to `t == s[0].f`, `t == s[1].f`, and so on, which is unsound. So Silicon declares `t(i)` with `t(i) == …s[i].f…`, via [`decider.appliedFresh`](../src/main/scala/decider/Decider.scala) and `s.relevantQuantifiedVariables(...)`.

The same applies where the context is implicitly quantified:

- **function verification**: the function's arguments and its snapshot `?s` (`functionRecorderQuantifiedVariables`), which the function axioms quantify over;
- **wand packaging**: the wand's snapshot (`packagingWandSnapshots`).

Whenever you introduce a fresh symbol in a rule, ask whether it can end up under a binder. If so, it must take these variables as arguments.

### Global vs. non-global auxiliary assumptions

[`PathConditions.quantified`](../src/main/scala/decider/PathConditions.scala) splits the collected assumptions:

- **Non-global** assumptions are wrapped as `forall vars :: {triggers} bc ==> (a1 && a2 && …)`, with *the same triggers as the evaluated quantifier* (`bc` is the branch condition they were recorded under). Their triggers first go through [`makeTriggersHeapIndependent`](../src/main/scala/supporters/QuantifierSupporter.scala). They become available only when something triggers them, like the quantifier itself.
- **Global** assumptions are assumed directly and are always available. They are the ones global by construction (`PathConditions.isGlobal`: quantifiers marked `isGlobal` such as definitions of `t(i)` or of snapshot and permission maps, [`IsReadPermVar`](../src/main/scala/state/Terms.scala), global domain facts), plus any assumption that mentions no bound variable and was recorded under a branch condition that mentions none; those are moved over, guarded by the branch condition.

Because non-global assumptions need a trigger, as much as possible is made **global**. When adding a new kind of definition, check whether it can be a global quantifier, as the snapshot map definitions are, so it doesn't depend on the evaluated quantifier being triggered.

For existential quantifiers, the non-global assumptions only say callee preconditions hold for *some* witness, but well-definedness was checked for *all* values. So `forall vars :: T(body)`, built with [`FunctionPreconditionTransformer`](../src/main/scala/state/FunctionPreconditionTransformer.scala), is assumed as well.

## State consolidation and retries

### What consolidation does

State consolidation ([`rules/StateConsolidator.scala`](../src/main/scala/rules/StateConsolidator.scala)) makes implicit heap information explicit:

- **Merging chunks.** Two chunks for the same resource whose arguments can be proven equal become one chunk with the summed permission, and their snapshots are equated.
- **Assuming permission-derived properties:** non-null receivers for chunks with positive permission, field permission upper bounds (at most 1, when `mayAssumeUpperBounds`), and disjointness (two field chunks whose permissions sum to more than 1 have different receivers). QP fields get the analogous bound (`assumeUpperPermissionBoundForQPFields`).

It repeats until nothing changes, since equated snapshots can make more chunks mergeable, and covers `s.h` and all `reserveHeaps`. While a wand is packaged, the merged versions of the *outer* reserve heaps are discarded (see the comment in `consolidate`): the derived facts are valid, but the merged heaps would carry assumptions about the wand's LHS past the package.

### When it runs

- **Full consolidation (`consolidate`)** is quadratic, because it considers every pair of chunks for a resource, and calls the prover. It runs **on demand**, mainly when an operation wrapped in `tryOrFail` fails (below).
- **Optional consolidation ([`consolidateOptionally`](../src/main/scala/rules/StateConsolidator.scala))** is called at branch points ([`Brancher`](../src/main/scala/rules/Brancher.scala)) and in a few evaluator places, such as before `old` expressions. What it does depends on the mode; by default only when `s.retrying` is set.
- **Merge on produce (`merge`).** Whenever a chunk is produced ([`chunkSupporter.produce`](../src/main/scala/rules/ChunkSupporter.scala), unfolding, QP chunk creation, loop invariant contexts), it is compared against the existing heap and merged with an alias if one is found; then its single-chunk properties are assumed. This costs a heap scan per produced chunk, possibly with prover calls. [Silicon issue #1038](https://github.com/viperproject/silicon/issues/1038) questions that cost. The reason to pay it is **completeness**:

```
field val: Int

predicate P(x: Ref) {
  acc(x.val, 1/2) && x.val > 0
}

method m(x: Ref)
  requires acc(x.val, 1/2)
  requires P(x)
{
  unfold P(x)
  fold P(x)
  assert x.val > 0
}
```

Before the unfold, there is a chunk `x.val ↦ s1` (1/2) outside the predicate. Unfolding produces `x.val ↦ s2` (1/2) and `s2 > 0`. Merging on produce combines them into one full-permission chunk and **assumes `s1 == s2`**, which carries `x.val > 0` across. Without it, `fold P(x)` may take its half from the `s2` chunk, leaving only `s1`, about which nothing is known, and the assert fails. Consolidation on failure can't help: by then the `s2` chunk is folded away and there is nothing to merge with. Permission to one location both inside and outside a predicate is common, and **merging has to happen while both chunks are in the heap**; the only reliable moment is when the second one is produced.

### Modes

Chosen with `--stateConsolidationMode` or per member with an annotation ([`AnnotationSupporter.getStateConsolidationMode`](../src/main/scala/supporters/AnnotationSupporter.scala), mode names or numbers):

| Mode | Failure-driven `consolidate` | Optional consolidation | Merge on produce |
| --- | --- | --- | --- |
| `minimal` (0) | none | none | none (chunks appended) |
| `default` (1) | full | only when retrying | yes |
| `retrying` (2) | only when retrying | only when retrying | yes |
| `minimalRetrying` (3) | only when retrying | only when retrying | none, no QP bounds |
| `moreCompleteExhale` (4) | field permission bounds only, when retrying | same | yes (default merge) |
| `lastRetry` (5) | only on last retry | same | yes |
| `retryingFailOnly` (6) | only when retrying | never | yes |
| `lastRetryFailOnly` (7) | only on last retry | never | yes |

The `moreCompleteExhale` mode is meant for MCE. During consolidation it skips merging and disjointness and only assumes non-QP field permission bounds. **It is not selected automatically** when MCE is on. It keeps the default merge on produce, which still helps under MCE by keeping the number of chunks down. Its doc comment warns that skipping the rest is incomplete with QPs (test [`quantifiedpermissions/sets/generalised_shape`](https://github.com/viperproject/silver/blob/master/src/test/resources/quantifiedpermissions/sets/generalised_shape.vpr)). Mask-heap mode uses its own consolidator and allows only the default mode.

### Retries (`tryOrFail`)

[`ExecutionFlowController.tryOrFail{0,1,2}`](../src/main/scala/rules/ExecutionFlowController.scala) wraps operations that may fail only because the state is not consolidated enough:

1. Run the action with `retryLevel + 1`.
2. If it **succeeded locally** (the continuation was reached), or the result is not fatal (for example, the branch was infeasible), keep the result.
3. Otherwise pop path conditions back to before the attempt, **consolidate**, and rerun with `retrying = true` at the **original** `retryLevel`. Unless the exhale mode (config or annotation) is greedy, MCE is switched on for the retry (`moreCompleteExhale = true`); this is how exhale mode `2`, MCE on demand, works. The same holds for `moreCompleteExhaleQP` and `--exhaleModeQP`.

[`State.isLastRetry`](../src/main/scala/state/State.scala) is `retryLevel == 0`. Some things happen only on the last retry: reporting branch failures, continuing after an error to find more, and the `lastRetry` consolidation modes.

`tryOrFail` currently wraps: a whole `consume` ([`Consumer.consume`](../src/main/scala/rules/Consumer.scala)), each pure assertion check during a consume, `assert false`, each single-chunk and QP-chunk consume and lookup ([`ChunkSupporter`](../src/main/scala/rules/ChunkSupporter.scala), [`QuantifiedChunkSupport`](../src/main/scala/rules/QuantifiedChunkSupport.scala)), field permission exhale, and the wand-chunk search in [`MagicWandSupporter`](../src/main/scala/rules/MagicWandSupporter.scala).

**The wrappers nest, so attempts multiply.** In `exhale acc(x.f)` both the whole consume and the chunk consume inside it are wrapped. If the chunk consume fails, it is consolidated and retried; if that fails too, the outer consume retries everything, running the inner one again, possibly twice. With *n* levels the innermost action can run up to 2ⁿ times. This often explains slow error reports, and is a reason not to add `tryOrFail` lightly.

Known gap (TODO in `tryOrFailWithResult`): if the action branches and the first branch succeeds, `localActionSuccess` is set, so a failure in the second branch is **not** retried.

## More complete exhale (MCE)

The default *greedy* mode reads `e.f` from one chunk whose receiver equals `e`, found syntactically or with the prover. MCE (`--exhaleMode 1`, or `2` for MCE only on retry) instead *summarises* all chunks that might be relevant ([`MoreCompleteExhaleSupporter.summarise`](../src/main/scala/rules/MoreCompleteExhaleSupporter.scala)).

With chunks `r1.f ↦ v1` (permission `p1`) and `r2.f ↦ v2` (permission `p2`), reading `e.f` returns a fresh **summarising snapshot** `t` with:

```
(e == r1 && p1 > 0) ==> t == v1
(e == r2 && p2 > 0) ==> t == v2
```

This is more complete than greedy mode, since the prover can work out the value without knowing which chunk `e` aliases. Inside a quantified context, `t` is a function of the quantified variables in scope (see [Quantifier handling](#quantifier-handling)).

### MCE breaks triggers that read the heap

If the read occurs in a trigger, `forall i: Int :: {e.f[i]} ...` becomes `forall i: Int :: {Seq_Index(t, i)} ...` at the SMT level. The definition of `t` is one of this quantifier's auxiliary assumptions, so outside it nothing is provably equal to `t`. No ground term matches, the quantifier never fires, and proofs that need it fail.

### Fix: reuse a definitely aliased chunk

[`summariseOnly`](../src/main/scala/rules/MoreCompleteExhaleSupporter.scala) returns an existing snapshot instead of a fresh `t` whenever it can:

1. If a definition simplifies syntactically to `t == vi` (identical arguments, literally positive permission), `vi` is used directly.
2. Otherwise it looks for a *definite alias*: a chunk whose arguments the prover can show equal to `e` and whose permission it can show positive. That chunk's snapshot is used.

Only if both fail is a fresh `t` declared. The result is tagged `ReusedSummarisingSnapshot` or `FreshSummarisingSnapshot`. When the receiver is known, the trigger mentions the same term as the rest of the context, as in greedy mode.

Summaries are cached in [`State.ssCache`](../src/main/scala/state/State.scala), keyed by resource, relevant chunks and arguments. The key includes chunk order, so the same chunks in another order miss the cache (TODO in the code).

## Quantified permissions

The QP encoding (quantified chunks, inverse functions, snapshot and permission maps, the QP consume algorithm) is described in detail in [Malte Schwerhoff's PhD thesis](http://malte.schwerhoff.de/docs/phd_thesis.pdf). This section covers only what changed since.

### Image functions

For `forall x :: c(x) ==> acc(e(x).f, p)`, Silicon introduces a fresh inverse `inv` and an image function `img`:

```
forall x :: {e(x)}    c(x) ==> inv(e(x)) == x && img(e(x))
forall r :: {inv(r)}  c(inv(r)) && img(r) ==> e(inv(r)) == r
```

The chunk holds `p` for every `r` with `c(inv(r)) && img(r)`; `img(r)` means "`r` is in the image of `e`".

The thesis encoding had no `img`. Then the second axiom claims that *every* `r` with `c(inv(r))` is `e(something)`: it assumes `e` is surjective onto that set, which injectivity (all the well-definedness check establishes) doesn't give. Take an injective `loc: Int -> Ref` and

```
inhale forall i: Int :: acc(loc(2 * i).f)
```

The receivers are only `loc(0), loc(2), loc(4), …`. Without `img`, the axiom gives `forall r :: loc(2 * inv(r)) == r`. For `r = loc(1)`, injectivity yields `2 * inv(loc(1)) == 1`, which no integer satisfies, so the encoding is inconsistent and everything after the inhale verifies.

`img` was first added in [PR #666](https://github.com/viperproject/silicon/pull/666) (November 2022), only for bound variables whose type might be *finite*; Int and Ref were exempt on the grounds that they have the same cardinality as Ref. The example shows equal cardinality is not the point: assuming surjectivity is. [Silicon issue #833](https://github.com/viperproject/silicon/issues/833) (test [`all/issues/silicon/0833.vpr`](https://github.com/viperproject/silver/blob/master/src/test/resources/all/issues/silicon/0833.vpr) in Silver) is a real case: two QPs over `i: Int` with condition `true` each effectively gave 1/2 to *every* reference, and with a third 1/2 from the precondition, `assert false` verified. **Since [PR #834](https://github.com/viperproject/silicon/pull/834) (May 2024), image functions are used for every bound variable.** Code that creates inverse functions ([`getFreshInverseFunctions`](../src/main/scala/rules/QuantifiedChunkSupport.scala) and its callers in `QuantifiedChunkSupport` and [`HavocSupporter`](../src/main/scala/rules/HavocSupporter.scala)) must carry the `img` terms through into the chunk's condition. The doc comment on `getFreshInverseFunctions` still describes the old behaviour and should be updated.

### Greedy QP exhale (`--exhaleModeQP 0`)

The greedy QP mode was added by Markus Limbeck and is described in chapter 4 of his Master's thesis, [*Enhancing Deductive Verification of Unbounded Heap Data Structures*](https://ethz.ch/content/dam/ethz/special-interest/infk/chair-program-method/pm/documents/Education/Theses/Markus_Limbeck_MS_Report.pdf) (March 2025). The thesis calls the flag `--exhaleMode`; in the code it is the separate `--exhaleModeQP`.

**The problem.** The standard QP consume goes through relevant chunks in order and takes what it can from each. Each step makes the remaining-permission expression more complex, and the result depends heavily on chunk order. A chunk counts as irrelevant only if it provably gives no permission at the consumed locations, a universal property that is often hard to prove, so many irrelevant chunks are processed anyway.

**The greedy variant** keeps a chunk only if its location set contains the consumed set or is contained in it: two cheap universal checks (the subset/superset checks in [`QuantifiedChunkSupport`](../src/main/scala/rules/QuantifiedChunkSupport.scala), with `10 * checkTimeout`; in standard mode `chunkRelevant` is just `s.moreCompleteExhaleQP`, so every chunk counts). Partial overlap is not handled; the thesis argues it is rare, since a QP usually ranges over one collection such as one array. Filtering before removal means fewer chunks are split and permission terms stay simpler.

**Modes:** `0` greedy, `1` standard (default), `2` greedy with a standard retry on failure, via `tryOrFail` (see [Retries](#retries-tryorfail)).

**Chunk bookkeeping.** Greedy mode depends on merging consumed-from QP chunks back together, so quantified chunks carry extra fields:

- `tag`: inherited from the chunk a piece was split from; allows merging without SMT calls, but misses splits the user wrote explicitly.
- `singletonArguments` / `singletonRcvr`: a single-location QP chunk keeps its location, so it can be treated like a non-quantified chunk without inverse axioms. [`StateConsolidator.mergeChunks1`](../src/main/scala/rules/StateConsolidator.scala) keeps it only if both merged chunks have syntactically the same one, because other code assumes it covers the whole chunk.
- `orgCondition`: the original condition, allowing merges across method calls at the cost of harder SMT checks.
- `hints`: used to choose a good chunk order.

Per [`Config`](../src/main/scala/Config.scala), the greedy modes also enable tag- and original-condition-based merging of QP chunks during consolidation. Merged chunks keep the inverse functions of both parts (`combinedInvs`), because internal property axioms are triggered by them.

**Trade-off.** Greedy mode can fail where the standard algorithm succeeds, mainly with disjunctive permission conditions or values split across chunks. A common workaround is making the needed chunk explicit, for example with an `if` on its condition. It is worth trying when QP-heavy code is slow.

## Mask-heap mode (`--maskHeapMode`)

Mask-heap mode implements SE-TR from [*Verification Algorithms for Automated Separation Logic Verifiers*](https://pm.inf.ethz.ch/publications/EilersSchwerhoffMueller24.pdf) (Eilers, Schwerhoff, Müller). It is **experimental** and, like greedy QP mode, mainly worth trying when QPs cause performance problems.

**Representation.** Instead of one chunk per location, there is one **[`BasicMaskHeapChunk`](../src/main/scala/state/chunks/Chunks.scala) per resource** (each field, predicate and wand type), holding two SMT-level maps: a **mask** (receiver or arguments to permission) and a **heap** (receiver or arguments to value or snapshot). The heap is still a `Heap` of chunks, with exactly one chunk per field and predicate at all times. **Magic wands are the exception:** a wand type may have *no* chunk, meaning no such wand is held ([`findOrCreateMaskHeapChunk`](../src/main/scala/rules/MaskHeapSupporter.scala) creates one on demand). Reading `x.f` asserts the mask is positive at `x` and returns the heap value there; consuming checks the mask and lowers it; a global axiom bounds masks by 1, which encodes non-aliasing.

**Trade-off.** With one heap/mask pair per resource, SE-TR needs no state consolidation, at the price of more complex SMT queries over maps. In the paper's evaluation it beat the chunk-based approach mainly on examples that use quantified resources heavily (on one such group: incomplete on 6 of 16 examples vs. 15 of 16), while overall it was incomplete on 7.4% of 537 examples vs. 5.4% and usually slightly slower.

**In the code:**

- `MaskHeapSupporter` implements the heap operations, with its own consolidator ([`MaskHeapStateConsolidator`](../src/main/scala/rules/StateConsolidator.scala)) that merges the per-resource chunks. Large heap and mask terms are aliased on the fly with [`HasVarRepr`](../src/main/scala/state/Terms.scala) (see [Terms](#terms-size-simplification-macros-and-the-z3-api)).
- Functions use [`MaskHeapFunctionEncoding`](../src/main/scala/supporters/functions/MaskHeapFunctionEncoding.scala) (see [Function encoding](#function-encoding)).
- [`Config`](../src/main/scala/Config.scala) rejects many options together with `--maskHeapMode`: `--exhaleMode`, `--exhaleModeQP`, `--enableMoreCompleteExhale`, `--counterexample`, `--enableDebugging`, any non-default `--stateConsolidationMode`, and `--enablePredicateTriggersOnInhale` (no effect). `--simplifyOnConsume` only works with it.

## Magic wands: packaging and the token

The overall approach to `package` is described in Schwerhoff and Summers, *Lightweight Support for Magic Wands in an Automatic Verifier* (ECOOP 2015), and in chapters 3 and 5 of [Malte Schwerhoff's thesis](http://malte.schwerhoff.de/docs/phd_thesis.pdf). The doc comment on [`MagicWandSupporter.packageWand`](../src/main/scala/rules/MagicWandSupporter.scala) also points to Nils Becker's Bachelor report.

### The basic idea

To package `A --* B`, Silicon:

1. **assumes the LHS** `A` with a fresh, unknown snapshot (`freshSnapRoot`) in a separate heap;
2. **runs the proof script** and consumes `B`, taking whatever `B` needs beyond `A` from the current state; that becomes the wand's footprint. This uses the `reserveHeaps` stack, which during packaging is `[hUsed, hOps, hLHS, …outer heaps]`; the code depends on this exact layout (see the `[State RHS]` comments);
3. **records the result** as a wand chunk whose snapshot is a *magic wand snap function* (MWSF) `mwsf`, mapping LHS snapshots to RHS snapshots.

If packaging branches, for example on values in the LHS, each branch may define `mwsf` differently and end in a different state. The branches are merged, with LHS-dependent branch conditions replaced by conditions on unknown snapshots.

### The problem: what was learned from the assumed LHS

Step 1 assumes something that **may not hold**. `A` may be unsatisfiable (`acc(x.f) && acc(x.f)`) or contradict the current state. Everything derived during packaging, including path conditions, the definition of `mwsf` and facts about values in `A`, depends on that assumption. **None of it may survive the package unguarded**; otherwise a wand with an impossible LHS would add `false`, or a weaker unjustified fact, to the state.

Before the token existed, Silicon used heuristics to decide which recorded path conditions to keep after packaging. That was neither sound nor complete.

### The token (`MW_token`)

Since [PR #1007](https://github.com/viperproject/silicon/pull/1007) (September 2026), Silicon uses `MW_token(mwsf, lhs)` ([`MagicWandToken`](../src/main/scala/state/Terms.scala) in `state/Terms.scala`), meaning: *the LHS of the wand whose MWSF is `mwsf` has actually been provided, with snapshot `lhs`.* After packaging, Silicon assumes

```
forall lhs :: {MW_token(mwsf, lhs)}
  MW_token(mwsf, lhs) ==> (bcs_1(lhs) && pcs_1(lhs)) || … || (bcs_n(lhs) && pcs_n(lhs))
```

where `bcs_i` and `pcs_i` are the branch and path conditions recorded on packaging branch *i*, including its definition of `mwsf`, written over the LHS snapshot.

The token is assumed only in **`applyWand`**, after the LHS has really been consumed, for the snapshot of what was consumed: `MW_token(mwsf, snapLhs)`. At that point the LHS is known to hold with those values, so releasing the packaging facts is sound.

One exception: **definitions** made during packaging, such as new snapshot and permission maps ([`Decider.assumeDefinition`](../src/main/scala/decider/Decider.scala)), are often needed right after the package, for example to know what was taken from the surrounding heaps. Definitions that **don't mention** `freshSnapRoot` are kept unguarded, as definitions, so an enclosing package keeps them too. Those that do are available only through the token.

When changing package code, every new fact derived during packaging must either go under the token or be a definition independent of the LHS.

## Parallelism and determinism

### Workers and prover instances

Silicon creates a pool of **worker verifiers**, one per logical core by default (`Runtime.availableProcessors()`), configurable with `--numberOfParallelVerifiers`. Each worker is a [`WorkerVerifier`](../src/main/scala/verifier/WorkerVerifier.scala) with its **own SMT solver instance**, and therefore its own [`Decider`](../src/main/scala/decider/Decider.scala) and everything in it: path condition stack, declared fresh symbols, term-to-SMT converter and caches, prover options. A worker takes a task from the pool, updates its solver's path conditions and runs the task.

Functions and predicates run sequentially on the **main verifier's separate prover** before any method starts (see [Verification order](#verification-order)). Their declarations and axioms are then sent to all workers (`pooledVerifiers`) and methods are queued.

### Parallel branches (`--parallelizeBranches`)

With `--parallelizeBranches`, branches inside a method can run in parallel. When [`Brancher.branch`](../src/main/scala/rules/Brancher.scala) finds both branches feasible, it runs the then-branch itself and **queues the else-branch on the pool** ([`queueVerificationTask`](../src/main/scala/verifier/VerificationPoolManager.scala)); a free worker picks it up.

This is enabled only for **branches in the method CFG** between two conditional edges with conditions `c` and `!c` ([`Executor.follow`](../src/main/scala/rules/Executor.scala)). With `--moreJoins 2` (`all`), if-branches that are joined afterwards also go through `Brancher` with parallelisation enabled. Elsewhere it is explicitly switched off by copying the state with `parallelizeBranches = false`: branches in `produce`, short-circuiting `==>`/`&&` evaluation, single conditional CFG edges, wand packaging. Each restores the flag for its continuation. **A new place that branches must decide whether parallel execution is safe there, and switch it off the same way if not.**

When the branch is reached, the offloading verifier records its fresh function and macro declarations, prover options, a copy of its path condition stack and the error count so far. The receiving verifier then:

1. declares the functions and macros it lacks. **Macros must be declared in their original order**, because a macro body can refer to earlier macros; that is why `freshMacros` is a `Vector`, while functions can be a `Set`;
2. calls [`Decider.setPcs`](../src/main/scala/decider/Decider.scala), which pops its solver to the base level and replays the path conditions **layer by layer, pushing after each layer**, so later `pop`s in the branch remove the right assumptions.

Two more details:

- **The waiting verifier may do other work.** While blocked on the else-branch's result, the fork-join pool may hand it another task. `Brancher` notices the changed path conditions afterwards and restores its path conditions (`setPcs`), error count and prover options.
- **Declarations made elsewhere.** With `--moreJoins 2`, a parallelised branch can be under a join (`s.underJoin`): either the joined if-branch itself, or a branch nested inside one. If the else-branch ran on another verifier, that verifier's new functions and macros are copied back, since the joined state may mention them.

[`Config`](../src/main/scala/Config.scala) rejects `--parallelizeBranches` together with `--ideModeAdvanced`. That mode enables the [`SymbExLogger`](../src/main/scala/logger/SymbExLogger.scala), which records the whole symbolic execution of a method and does not work with several threads per method.

### Determinism

Apart from scheduling, Silicon is designed to be deterministic:

- **Z3 runs with resource limits, not timeouts.** By default, timeouts are converted to Z3 `rlimit` values (`--z3ResourcesPerMillisecond`, default 10000), so a query gives the same result regardless of machine load. `--proverEnableTimeBounds` switches back to real timeouts and loses this.
- **No iteration over collections with unspecified order.** Hence `InsertionOrderedSet` everywhere instead of `Set`: iteration order decides the order of assumptions and declarations sent to the solver, which can change results. Likewise, don't use objects with non-deterministic `hashCode`s (such as default identity hashes) as keys where iteration order matters.

**Anything that introduces non-determinism without branch parallelisation is a bug.**

Remaining sources of non-determinism:

- **Method scheduling.** Which worker gets which method depends on timing. Workers pop a method's assumptions when it ends, but **declarations stay**, so a method can start with different leftover declarations in the solver, which occasionally changes its behaviour.
- **Parallel branches** add more: which verifier runs which branch, with what context, depends on timing.

When debugging apparent non-determinism, first try `--numberOfParallelVerifiers 1` without `--parallelizeBranches`.

## Appendix: Viper AST simplification (Silver)

Silver has a simplifier for Viper ASTs, [`ast/utility/Simplifier.scala`](https://github.com/viperproject/silver/blob/master/src/main/scala/viper/silver/ast/utility/Simplifier.scala), doing constant folding and local rewrites such as `!true` → `false` and `!(a == b)` → `a != b`. Viper does not simplify the code it is given; the only exception is code generated by the termination plugin. The simplifier is meant for frontends and plugins that generate Viper code. Its `assumeWelldefinedness` flag matters: by default it won't drop a subexpression that might be ill-defined, since that could hide a well-definedness error such as a missing permission or a division by zero. Set it only when the expression is known to be well-defined.
