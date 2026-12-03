# Addendum: the second-countability bridge IS a one-liner

`desk-analysis-2026-12-03.md` §4B notes that the frenzymath endpoint
(`PoincareConjecture.TopologicalPoincare`) carries an extra
`[SecondCountableTopology M]` hypothesis and says the bridge from the desk's
compact charted form is "not a one-liner in current Mathlib". It is:

```lean
ChartedSpace.secondCountable_of_sigmaCompact M (H := EuclideanSpace ℝ (Fin 3))
```

`CompactSpace M` gives `SigmaCompactSpace M` (`CompactSpace.sigmaCompact`,
priority 200), and `EuclideanSpace ℝ (Fin 3)` is second countable, so
`Mathlib/Geometry/Manifold/ChartedSpace.lean:234` applies directly.

Verified locally on the desk toolchain (Lean v4.33.1 / Mathlib 0df444a):

- `lean/adapter/tests/SecondCountabilityBridge.lean` — the bridge and the
  compact+simply-connected shape elaborate (only the expected `sorry`).
- `lean/adapter/tests/VariantBEndpoint.lean` — the exact final-step pattern
  `exact PoincareConjecture.topologicalPoincareSkeleton M` typechecks against a
  faithful local copy of `TopologicalPoincare` (only the mock endpoint's
  `sorry`).
- `lean/adapter/tests/VariantAEndpoint.lean` — the exact final-step pattern of
  the qinz adapter (`exact DifferentialGeometry.Topology.poincare_conjecture M`,
  including `h.simplyConnectedSpace`) typechecks against a faithful local copy
  of the qinz endpoint type (only the mock `sorry`s).

Consequence: **both** external formalizations now have a turnkey adapter:

| adapter | gated imports | extra bridge |
|---|---|---|
| `PoincareConjecture.poincare_conjecture.lean` (qinz, arXiv:2609.33842) | 1 (`DifferentialGeometry.Topology.ThreeManifold.Poincare`) | none (endpoint matches R3.H2 exactly) |
| `PoincareConjecture.poincare_conjecture.frenzymath.lean` (Zhang et al., arXiv:2610.08329) | 2 (`PoincareConjecture.Statement`, `PoincareConjecture.Proofs.Main`) | one line, verified above |

`lean/adapter/verify.sh` lints both: the only errors are the gated imports.

## Size / checker-fit check

Both adapters are ≈316 KiB (323,742 / 324,004 bytes), under the 512 KiB proof cap
(`tools/lint.py`; the id is not in `tools/large_proofs.txt`). `verify.sh` confirms
no other lint errors, so under an external-import allowlist both are immediately
submittable as `proofs/PoincareConjecture.poincare_conjecture.lean`.
