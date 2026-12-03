# Verification of the turnkey adapters (2026-12-03, third arena session)

`lean/adapter/` holds submission files for three desk problems. Each becomes a complete proof the
moment the checker admits the pinned external library (see `policy-proposal.md`); under today's lint
each is rejected at its gated import lines and nowhere else. This note records what has been
checked mechanically and what has not.

## The adapters

| file | desk problem | gated imports | size |
|---|---|---|---|
| `lean/adapter/PoincareConjecture.poincare_conjecture.lean` | `poincare_conjecture` | 1 | 6,886 lines |
| `lean/adapter/PoincareConjecture.poincare_conjecture.frenzymath.lean` | `poincare_conjecture` | 2 | 6,895 lines |
| `lean/adapter/PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean` | `…variants.smooth_implication` | 1 | 6,750 lines |
| `lean/adapter/minimal/PoincareConjecture.poincare_conjecture.lean` | `poincare_conjecture` | 3 | 30 lines |
| `lean/adapter/minimal/…variants.smooth_for_three.lean` | `…variants.smooth_for_three` | 3 | 30 lines |
| `lean/adapter/minimal/…variants.smooth_implication.lean` | `…variants.smooth_implication` | 2 | 60 lines |
| `lean/adapter/superseded/…variants.smooth_for_three.lean` | — | — | wrong; kept as a warning |

The long-form adapters inline the desk's merged compactness proof (R3.H1) and the simple
connectivity of the sphere, so they need one allow-listed module. The short-form adapters take both
facts from the library as well (`compactSpace_of_homotopyEquiv_sphere`,
`simplyConnectedSpace_sphere_of_two_le`) and need two or three.

## 1. Lint

`lean/adapter/verify.sh` runs the desk's own `tools/lint.py` on all six adapters under their own
problem ids, copying each to `proofs/<id>.lean` and removing it again. Last run:

```
adapter/PoincareConjecture.poincare_conjecture.lean: lint ok=False gated=1 (expected 1) other=[]
adapter/PoincareConjecture.poincare_conjecture.frenzymath.lean: lint ok=False gated=2 (expected 2) other=[]
adapter/PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean: lint ok=False gated=1 (expected 1) other=[]
minimal/PoincareConjecture.poincare_conjecture.lean: lint ok=False gated=3 (expected 3) other=[]
minimal/PoincareConjecture.poincare_conjecture.variants.smooth_for_three.lean: lint ok=False gated=3 (expected 3) other=[]
minimal/PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean: lint ok=False gated=2 (expected 2) other=[]
ADAPTERS VERIFIED: only the policy-gated imports remain
```

## 2. Whole-file compilation against stand-ins

`tools/make_stub.py <adapter> <out>` turns an adapter into a Mathlib-only file: verbatim copies of
the upstream definitions (`ConjectureFor`, `SmoothConjectureFor`, universe polymorphism included)
and every external declaration replaced by a `sorry`-ed stand-in with the library's exact signature.
The stand-ins are inserted right after the adapter's own `open` line, so the adapter's scopes are
what elaborates them; nothing else changes except the statement of the final theorem (`type_of% @X`
becomes the copied type).

`lean/adapter/tests/compile_stubs.sh` compiles each stub against a reduced import list: the
transitive closure of the Mathlib modules that define the identifiers used, computed by
`tools/min_imports.py` (3,989 modules and 1.06 GB of `.olean` for the long-form adapters, 3,014 and
0.80 GB for the short-form ones, against 6 GB for `import Mathlib`). That is what makes the check
possible on this 2 GB sandbox. The command, including the four modules that define notations or
instances the identifier scan cannot see, is documented at the top of the script.

| stub | adapter | result |
|---|---|---|
| `AdapterWithStubEndpoint.lean` | main, long form | exit 0, 456 s, 0 errors, 1 `sorry` |
| `AdapterWithStubEndpointFrenzymath.lean` | main, frenzymath | exit 0, 443 s, 0 errors, 1 `sorry` |
| `AdapterWithStubEndpoint.smooth_implication.lean` | smooth_implication, long form | exit 0, 445 s, 0 errors, 1 `sorry` |
| `MinimalWithStubEndpoint.lean` | main, short form | exit 0, 199 s, 0 errors, 3 `sorry` |
| `MinimalWithStubEndpoint.smooth_for_three.lean` | smooth_for_three, short form | exit 0, 206 s, 0 errors, 3 `sorry` |
| `MinimalWithStubEndpoint.smooth_implication.lean` | smooth_implication, short form | exit 0, 248 s, 0 errors, 3 `sorry` |

Every `sorry` is a stand-in: no error and no `sorry` outside a stand-in occurs in any adapter.

The two long-form main adapters were compiled with the stub generator's previous header, which
differs from the committed stubs only in the copied `SmoothConjectureFor` (now universe-polymorphic,
as upstream); that definition is not used by either file. The other four rows were compiled with
the committed files.

## 3. Final steps against mock endpoints (second session, unchanged)

`lean/adapter/tests/`, compiled with `lake env lean`, no errors:

* `VariantAEndpoint.lean` — `exact DifferentialGeometry.Topology.poincare_conjecture M` with the
  endpoint's exact signature;
* `VariantBEndpoint.lean` and `SecondCountabilityBridge.lean` — the frenzymath endpoint with its
  extra `SecondCountableTopology M` hypothesis, discharged by
  `ChartedSpace.secondCountable_of_sigmaCompact M`;
* `VariantSmooth.lean` — `OMA.H1Local` and the final steps of both smooth variants.

These tests used a local copy of `SmoothConjectureFor` with `M : Type`. That copy is weaker than
the upstream definition and hid a real bug; see section 6.

## 4. Provenance of the inlined material (static, exact)

* The `SphereLoops` section (9 declarations) and the R3.H1 material (303 declarations) are copied
  from merged desk files.
* The R3.H1 region of the long-form main adapter has the same 303 declaration names in the same
  order as `proofs/PoincareConjecture.poincare_conjecture.R3.H1.lean`; the only difference is the
  last one, `OMA.solution` → `OMA.compactnessBridge`. The 271 lines of its proof body are
  byte-identical, and so are all `open`, `namespace` and `end` lines.
* No declaration name occurs in both regions, so the concatenation cannot clash.
* The only mentions of the reduction namespace or the upstream API in the whole file are the
  first import line and `type_of% @PoincareConjecture.poincare_conjecture` in the final theorem.
* `smooth_pullback` and the `ULift` argument of `apply_smoothing` are copied from the desk's merged
  reduction `reductions/PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.lean`,
  with `ℝ^3` written out (the notation needs the `EuclideanGeometry` scope, which the adapters do
  not open).

## 5. Signatures

Checked against `liao9yuan/differential-geometry-mathdb @ 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`
(Apache-2.0), which is `qinz1yang/differential-geometry` v0.1.3 plus the v0.1.4 homotopy-sphere
compactness bridge:

* `DifferentialGeometry.Topology.poincare_conjecture` — verbatim in
  `resources/formalization/dg_Poincare.lean` from `DifferentialGeometry/Topology/ThreeManifold/Poincare.lean`;
  it is universe-polymorphic (`M : Type u`), and the MathDB adapter `Submission.lean` proves
  `ConjectureFor 3` from it with axioms `propext`, `Classical.choice`, `Quot.sound`.
* `DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere` —
  `DifferentialGeometry/Topology/Homology/Spheres/HomotopySphereCompactness.lean:9`.
* `DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le` —
  `DifferentialGeometry/Topology/Sphere/SphereSimplyConnected.lean:344`. The library's own
  `Submission.lean` applies both exactly as the short-form adapters do.
* `DifferentialGeometry.Topology.PiecewiseLinear.exists_isManifold_three` —
  `DifferentialGeometry/Topology/PiecewiseLinear/Moise352Producer.lean` (41 lines).
* `DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds` —
  `DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Skeleton/PoincareEndgame.lean:103`.
* `PoincareConjecture.topologicalPoincareSkeleton` (frenzymath) — taken from the paper and the
  desk's `SecondCountabilityBridge.lean`, not from a checkout; the repository (151 MB) was
  deliberately not cloned.

## 6. Bugs the verification found

1. **Missing scope (second session).** `OMA.H1Local` uses `M ≃ₕ …`, which is
   `scoped infixl:25 " ≃ₕ " => ContinuousMap.HomotopyEquiv`. Without the scope it is lexed as `≃`
   followed by a subscript and fails with *"elaboration function for
   `Mathlib.Tactic.subscriptTerm` has not been implemented"*. Fixed by adding
   `open scoped ContinuousMap Manifold` after the imports of every adapter. The reduced-import
   stubs reproduce this: `Mathlib.Topology.Homotopy.Equiv` and
   `Mathlib.Geometry.Manifold.Instances.Real` (for `𝓡`) must be in the list.
2. **Universe polymorphism (this session).** Upstream's `SmoothConjectureFor` quantifies over
   `M : Type u`, so `poincare_conjecture.variants.smooth_for_three` and
   `…variants.smooth_implication` are universe-polymorphic. Two adapters were wrong:
   * the long-form `smooth_for_three` adapter proved compactness with `OMA.compactnessBridge`,
     which is stated for `M : Type`; it is now under `lean/adapter/superseded/`, and the short-form
     adapter uses the polymorphic library lemma;
   * both `smooth_implication` adapters applied the hypothesis `H : SmoothConjectureFor.{u} 3` to
     the `Type 0` manifold of `ConjectureFor 3`. They now follow the desk's merged reduction
     `smooth_implication.R1`: lift to `ULift.{u} M`, pull the smooth atlas back along
     `Homeomorph.ulift`, apply `H` there.

   Both bugs are invisible to a stub that copies `SmoothConjectureFor` with `M : Type`. The stub
   generator now copies it verbatim, universe included, and the stand-ins for
   `smoothPoincareConjecture_holds` and `exists_isManifold_three` are polymorphic like the library's
   declarations. With that change the stubs fail exactly where the earlier adapters were wrong.
3. **Missing `ContDiff` scope (this session).** The final section of the long-form
   `smooth_implication` adapter spells `∞`, which is `scoped[ContDiff]`; the scope had only been
   opened inside the inlined R3.H1 namespaces. Fixed by
   `open scoped ContinuousMap Manifold ContDiff` after the imports.

## Not checked

* The external library inside the checker's project: every external declaration is a `sorry` in the
  stubs, and the pinned library's `.olean` files are not available here.
* The desk's `tools/check.sh` end to end. `lake build FormalConjectures.Millennium.Poincare` needs
  the modules of `FormalConjecturesForMathlib` (66 of 266 built when the attempt was stopped on this
  2 GB sandbox). `tools/lint.py` is the only part of the checker that has been run here.
* The frenzymath endpoint's signature (see section 5).

## Remaining risk

Only the external endpoints themselves: that the pinned library builds in the checker's project and
that its statements are what the papers and the MathDB adapter say. For the qinz development the
statements are quoted from the sources at the pinned revision and the axiom audit is documented
(arXiv:2609.33842 §3; `resources/formalization/native-target-axioms.log`); for the frenzymath
development there is an independent `leanchecker --fresh` replay (Zenodo 23288534).

## Addendum (session 3): full-file elaboration of the qinz adapter PASSED

`/home/user/atest.lean` (session-3 workspace) = this adapter with the gated import replaced by a
verbatim stub of the qinz endpoint signature and the FC target inlined (its `ℝ^n` notation expanded
to `EuclideanSpace ℝ (Fin n)` per ForMathlib `Geometry/Euclidean.lean:22`), compiled with
`lake env lean` (Lean v4.33.1 + Mathlib v4.33.1): **exit 0, zero errors**, 13 warnings (2 sorry
stubs + 11 style nits in the verbatim R3 regions). Details: desk-analysis Addendum 4. The scope
fix of session-2 item 5 was applied identically here (`open scoped ContinuousMap Manifold`).

## Addendum (arena session 2): stale stub harnesses repaired

The two `AdapterWithStubEndpoint*.lean` files were stale: their local copy of `ConjectureFor`
used the `ℝ^n` notation, which is defined in `FormalConjecturesForMathlib/Geometry/Euclidean.lean`
(not in Mathlib), and their `OMA.H1Local` sat in a sibling namespace without the
`ContinuousMap` scope. Both produced spurious errors (`HPow Type ℕ`, `≃ₕ` subscript,
and a downstream `intro` failure). They now (a) expand `ℝ^n` to
`EuclideanSpace ℝ (Fin n)` in the local target copy and (b) open
`scoped ContinuousMap Manifold` at top level, matching the real adapters and the
session-3 `/home/user/atest.lean` check. Recompilation of both full files is running;
results will be appended. `lean/orphan/verify.sh` is now a self-contained reproducer
for the orphan five-lemma step (stub reduction module + `#print axioms`).

## Addendum (arena session 2, timer complete): full qinz stub compile PASSED

After repairing the stale harness, `AdapterWithStubEndpoint.lean` (complete qinz adapter,
external import replaced by the exact-signature `sorry` stub, `ConjectureFor` inlined with
`EuclideanSpace` expanded) compiled with `lake env lean` on Lean v4.33.1 + Mathlib v4.33.1:
**exit 0**, no errors; only the expected `sorry` warning for the stand-in endpoint and style
warnings from the verbatim merged regions. This checks the entire 6,909-line assembly
(imports, `SphereLoops`, R3.H1 compactness bridge, final `OMA.solution`) end to end.
The frenzymath full-file stub compile is running; result to be appended.

## Addendum (arena session 2, timer complete): frenzymath full compile + orphan audit

* `AdapterWithStubEndpointFrenzymath.lean` (complete 6,909-line adapter with the exact
  `topologicalPoincareSkeleton` signature stubbed) compiled with `lake env lean`:
  **exit 0**, no errors, only expected `sorry`/style warnings. Both full adapter assemblies
  are now end-to-end checked in this session.
* `lean/orphan/verify.sh` (self-contained stub reduction module + `#print axioms`) completed:
  the orphan five-lemma step's `OMA.solution` depends on exactly
  `[propext, Classical.choice, Quot.sound]` (log: `resources/notes/orphan-verify.log`).
