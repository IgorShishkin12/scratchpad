# Verification of the turnkey adapters (2026-12-03, second arena session)

The two submission files in `lean/adapter/` are the proof of
`PoincareConjecture.poincare_conjecture` that becomes valid the moment the checker admits the
pinned external library (see `policy-proposal.md`). This note records what has been checked
mechanically and what has not.

## Checked

1. **Lint.** `lean/adapter/verify.sh` runs the desk's own `tools/lint.py` on both files: the only
   errors are the policy-gated import lines (1 for the qinz variant, 2 for the frenzymath variant).
   Both files are about 316 KiB, under the 512 KiB cap.

2. **Provenance of the inlined material (static, exact).**
   * The `SphereLoops` section (9 declarations) and the R3.H1 material (303 declarations) are
     copied from merged desk files.
   * The R3.H1 region of the adapter has the same 303 declaration names in the same order as
     `proofs/PoincareConjecture.poincare_conjecture.R3.H1.lean`; the only difference is the last
     one, `OMA.solution` → `OMA.compactnessBridge`. The 271 lines of its proof body are
     byte-identical, and so are all `open`, `namespace` and `end` lines.
   * No declaration name occurs in both regions, so the concatenation cannot clash.
   * The only mentions of the reduction namespace or the upstream API in the whole file are the
     first import line and `type_of% @PoincareConjecture.poincare_conjecture` in the final theorem;
     the proof body never names the old hypothesis `H1`, so retargeting it to `OMA.H1Local`
     (identical body) cannot break elaboration.

3. **Final step, elaborated by Lean against mock endpoints** (`lean/adapter/tests/`, compiled in
   this sandbox with `lake env lean`, no errors):
   * `VariantAEndpoint.lean` — `exact DifferentialGeometry.Topology.poincare_conjecture M` with the
     endpoint's exact signature;
   * `VariantBEndpoint.lean` and `SecondCountabilityBridge.lean` — the frenzymath endpoint with its
     extra `SecondCountableTopology M` hypothesis, discharged by
     `ChartedSpace.secondCountable_of_sigmaCompact M`.

4. **Endpoint signatures.** `DifferentialGeometry.Topology.poincare_conjecture` is quoted verbatim
   from `DifferentialGeometry/Topology/ThreeManifold/Poincare.lean` (qinz v0.1.3) in
   `resources/formalization/dg_Poincare.lean`; the mock in `VariantAEndpoint.lean` is that
   signature. The MathDB adapter `Submission.lean` proves `ConjectureFor 3` from it with axioms
   `propext`, `Classical.choice`, `Quot.sound`.

5. **Bug found and fixed (2026-12-03, second session).** `OMA.H1Local` is defined at the top of
   every adapter, before any `open`, and uses `M ≃ₕ …`. That notation is
   `scoped infixl:25 " ≃ₕ " => ContinuousMap.HomotopyEquiv`, so without the scope it is lexed as
   `≃` followed by a subscript and fails with *"elaboration function for
   `Mathlib.Tactic.subscriptTerm` has not been implemented"* (no Mathlib module implements that
   elaborator). The merged reduction `…R3.lean` opens `scoped ContinuousMap Manifold` before its
   own `H1`; the adapters did not. Fixed by adding `open scoped ContinuousMap Manifold` after the
   imports of all four adapters; `lean/adapter/tests/VariantSmooth.lean` now elaborates `H1Local`
   and both variant final steps with that scope open.

6. **Two more policy-gated adapters.** `smooth_for_three` and `smooth_implication` are separate
   desk problems whose only open content is the smooth Poincaré theorem and Moise's theorem.
   `lean/adapter/PoincareConjecture.poincare_conjecture.variants.smooth_for_three.lean` and
   `…variants.smooth_implication.lean` prove them from the same pinned library
   (`smoothPoincareConjecture_holds` and `exists_isManifold_three`); both lint clean except for the
   one gated import, and their final steps are compiled in `VariantSmooth.lean` against mock
   endpoints with the exact external signatures. The desk's only open step of `smooth_implication`
   (`smooth_implication.R1.H2`) is literally `exists_isManifold_three` with an extra unused
   hypothesis. One allow-listed dependency would therefore close three desk problems.

## Not checked: the whole file in one compilation

`lean/adapter/tests/AdapterWithStubEndpoint.lean` (and `…Frenzymath.lean`) is the complete adapter
with the external import replaced by a `sorry`-ed stand-in of the exact endpoint signature and a
verbatim copy of the upstream `ConjectureFor`; compiling it checks everything except the external
theorem itself. On this 2 GB sandbox the attempt thrashes: with `import Mathlib` the elaborator's
working set is the whole Mathlib `.olean` set (about 6 GB), the page cache holds about 1.1 GB, and
the process re-reads 6.2 GB every 25 s at 14 % CPU. A small-import compile of the three test files
takes about 3 min 15 s each, almost all of it loading imports.

To run the whole-file check on a machine with at least 8 GB of memory:

```bash
cd <open-math-agents>/.oma/formal-conjectures
lake env lean <scratchpad>/lean/adapter/tests/AdapterWithStubEndpoint.lean
# expected: only the warning for the single `sorry` in the stand-in endpoint
```

## Remaining risk

Only the external endpoint itself: that the library builds in the checker's project and that its
statement is what the paper and the MathDB adapter say. Both are documented (arXiv:2609.33842 §3;
`resources/formalization/native-target-axioms.log`), and for the frenzymath development there is an
independent `leanchecker --fresh` replay (Zenodo 23288534).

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
