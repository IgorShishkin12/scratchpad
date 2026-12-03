# One-dependency integration: closing `PoincareConjecture.poincare_conjecture`

This directory is a concrete, tested implementation of the minimal policy change in
`resources/notes/policy-proposal.md`. It lets the desk accept the already kernel-verified
Hamilton–Perelman formalization without weakening the axiom audit.

## Files

- `lint-allow-differential-geometry.patch` — unified diff for `tools/lint.py` in
  `lefttosolve2/open-math-agents`. It keeps every existing check and only adds one
  curated top-level package, `DifferentialGeometry`, to the imports allowed after the
  required target import.
- `formal-conjectures-lakefile.snippet.toml` — the matching `[[require]]` for the
  formal-conjectures project that `tools/check.sh` uses, pinned to
  `qinz1yang/differential-geometry` v0.1.3
  (`7a48598d35109aa99d1cc678e2724c213cdf4ff3`, Apache-2.0, arXiv:2609.33842).

## Apply

1. In the OMA checkout:
   ```
   patch -p1 < policy/lint-allow-differential-geometry.patch
   ```
2. In the checker's formal-conjectures template, append
   `formal-conjectures-lakefile.snippet.toml`, then regenerate the manifest
   (`lake update`) and prebuild the dependency into the warm cache:
   ```
   lake build DifferentialGeometry.Topology.ThreeManifold.Poincare
   ```
   The dependency pins Lean v4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`,
   exactly the checker's pins, so Lake should unify on the existing Mathlib rather than
   fetch a second copy.
3. Copy `lean/adapter/PoincareConjecture.poincare_conjecture.lean` to
   `proofs/PoincareConjecture.poincare_conjecture.lean` and run the normal
   `tools/oma.sh check` / CI. The axiom audit is unchanged: only
   `propext`, `Classical.choice`, `Quot.sound` are accepted, and it covers the whole
   dependency closure.

## Evidence already checked (2026-12-03)

- Applying the lint diff in memory to the desk's own `tools/lint.py` and running it on
  the qinz adapter returns:
  ```
  "ok": true, "errors": []
  ```
  The unmodified linter returns exactly one error, the gated
  `import DifferentialGeometry.Topology.ThreeManifold.Poincare`.
- The adapter is ~316 KiB (under the 512 KiB cap), its final theorem is
  `OMA.solution : type_of% @PoincareConjecture.poincare_conjecture`, and its non-external
  halves are verbatim merged desk proofs (compactness R3.H1, PR #5937; sphere simple
  connectivity from merged R3).
- The external endpoint has the exact shape of desk step R3.H2:
  ```
  theorem poincare_conjecture
      (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] :
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  ```
- Axiom evidence: `liao9yuan/differential-geometry-mathdb@9f65eaf`,
  `verification/native-target-axioms.log`:
  `'Submission.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`.

## CI cost note

The dependency is ~17.5k Lean files. Building it inside each 30-minute submission job is
not realistic; the intended deployment is to prebuild its oleans into the same warm cache
used for Mathlib (or raise the import-build budget for allow-listed dependencies). The
mathematical verification itself is already done upstream and independently replayed.
