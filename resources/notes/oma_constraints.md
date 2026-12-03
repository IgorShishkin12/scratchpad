# Left-to-Solve constraints for `PoincareConjecture.poincare_conjecture`

Target (from `FormalConjectures/Millennium/Poincare.lean` at commit `9097e2f90e66`):

```lean
type_of% @PoincareConjecture.poincare_conjecture
-- def ConjectureFor (n : ℕ) : Prop :=
--   ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M],
--     M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₜ 𝕊ⁿ)
```

The submitted file must be `proofs/PoincareConjecture.poincare_conjecture.lean` and satisfy
`tools/lint.py` / `tools/check.sh` in `lefttosolve2/open-math-agents`:

1. First line exactly `import FormalConjectures.Millennium.Poincare`.
2. Every later import must match `import Mathlib(\.[A-Za-z0-9_]+)*`.
   **No external formalization library can be imported.**
3. The file must declare exactly
   `theorem OMA.solution : type_of% @PoincareConjecture.poincare_conjecture := by ...`.
4. No `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `macro`, `syntax`, `elab`,
   `notation`, `attribute`, `run_cmd`, `#`-commands, string literals, etc.
5. Axiom closure may contain only `propext`, `Classical.choice`, `Quot.sound`.
6. Size cap: 512 KiB (4 MiB only for problems listed in `tools/large_proofs.txt`;
   this problem is not listed).
7. Compile limits: 30 minutes, ~7 GB RAM.

## Consequence

The two public Lean formalizations of Perelman's proof cannot be used directly:

* `liao9yuan/differential-geometry-mathdb` (MathDB-verified `Submission.solution`)
  imports `DifferentialGeometry.*` and `FtpEvalBench.*`.
* `frenzymath/PoincareConjecture` / `LehengChen/PoincareConjecture`
  imports `PoincareLib` (and `Comparator` for its checker).

Both are multi-million-line libraries (see `formalization_stats.txt`). Inlining either
into one ≤512 KiB file is impossible, and even the 4 MiB exceptional cap would be
orders of magnitude too small. Reduction files cannot smuggle a library in either:
they have the same 512 KiB cap, must also import only Mathlib, and each proof step
is compiled independently (steps cannot import other steps' proofs).

## What would unblock the target

One of the following is needed:

* a Mathlib-only proof of the 3-dimensional Poincaré conjecture (a research-scale
  formalization, currently absent from Mathlib: `Mathlib/Geometry/Manifold/PoincareConjecture.lean`
  still has `proof_wanted SimplyConnectedSpace.nonempty_homeomorph_sphere_three`);
* an accepted change to the checker policy allowing a pinned external library
  (e.g. `DifferentialGeometry` or `PoincareLib`) as an import;
* a sufficiently small self-contained proof (not currently known).

Until then, honest progress consists of proving independent reduction steps that
are within Mathlib's reach, collecting the mathematical/formalization literature,
and preparing exact Lean statements for the analytic core.