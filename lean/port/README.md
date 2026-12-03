# Single-file Mathlib-only port: simple connectivity of S²

Target step: `PoincareConjecture.poincare_conjecture.variants.dimension_two.R2.H2`
(`SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)`).

`build_port.py` reads a checkout of
[liao9yuan/differential-geometry-mathdb](https://github.com/liao9yuan/differential-geometry-mathdb)
(the Ziyang Qin / Yuan Liao / Ayush Khaitan / Bennett Chow Hamilton–Perelman
formalization) and emits one self-contained proof file:

```
python3 build_port.py /path/to/differential-geometry-mathdb \
  PoincareConjecture.poincare_conjecture.variants.dimension_two.R2.H2.lean
```

The 20-module `DifferentialGeometry` import closure of
`DifferentialGeometry.Topology.FundamentalGroup.Sphere` (5,436 lines, ~250 KB)
is inlined in dependency order, with each module wrapped in a section so that
`open` and `set_option` scopes stay module-local.  Only imports are changed;
`set_option autoImplicit false` is dropped (the checker already uses
`autoImplicit = false`), `set_option backward.isDefEq.respectTransparency false
in` prefixes are dropped, and `@[instance_reducible]` is dropped, because the
submission linter rejects them.  Whether the proofs still elaborate without
those options is exactly what the compile check tests.

The mathematical content is the classical van Kampen argument: stereographic
projection identifies S² minus a point with ℝ², S² minus two points is path
connected, and `simplyConnectedSpace_of_open_cover` finishes.  This is the
`Topology.VanKampen` development from the DifferentialGeometry project,
which is not in Mathlib at the pinned commit.

Status: generated file passes `tools/lint.py`; kernel/compile verification in
progress (the pinned `FormalConjecturesUtil` imports the whole
`FormalConjecturesForMathlib` library, so the first check builds ~8.7k modules).
