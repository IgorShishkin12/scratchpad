# Punctured high-dimensional homotopy sphere is simply connected

Target: `PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1`
(step H1 of reduction `...dimension_ge_five.R2.H2.R1`, 3 points).

`PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1.lean`
is the OMA submission file: one file, 66,852 bytes, first import the required
`OMAReductions...` module, then Mathlib modules only.  It was checked with the
repository's `tools/lint.py` (ok), compiled against the exact step statement,
and `#print axioms OMA.solution` reports only `propext`, `Classical.choice`,
`Quot.sound`.

Proof outline:

1. The unit sphere `Sⁿ`, `n ≥ 2`, is simply connected (ported from
   `will1491/Poincare-High-Dim`, `Submission/Topology/Spheres/SphereSimplyConnected.lean`).
   Hence the homotopy-equivalent manifold `M` is simply connected.
2. A chart-disk push-off argument (same source, `GeneralPosition` and `PushOff`)
   modifies any path or null-homotopy so that it misses a small chart disk around
   the deleted point `p`, fixing it wherever it was already outside the disk.
3. For a path in `M \ {p}`, choose the chart disk disjoint from the endpoints;
   for a null-homotopy of a loop in `M \ {p}`, choose it disjoint from the loop's
   compact range.  The pushed path/homotopy therefore stays in `M \ {p}`.

The two analytic ingredients are Stone–Weierstrass approximation by `C¹` maps on
the square and the Hausdorff-dimension form of Sard's theorem (the pinned
Mathlib v4.33.1 has the `ContDiff` version).

`Combined.lean` is the Mathlib-only library; `ProofH1.lean` is the new argument.
