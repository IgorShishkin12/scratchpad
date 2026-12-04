# Minimal build of the exact target

The root `PoincareConjecture.lean` is the complete proof of
`PoincareConjecture.poincare_conjecture` (`ConjectureFor 3`), not the `sorry`
skeleton. It needs the pinned Hamilton--Perelman library because the desk's
current lint policy only permits Mathlib imports in a submitted proof file.

```
lake build PoincareConjecture
lake env lean verify/PoincareVerify.lean   # #print axioms OMA.solution
```

Pins:

- Lean `leanprover/lean4:v4.33.1`;
- formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`;
- DifferentialGeometry / `PoincareLib`
  `IgorShishkin12/differential-geometry-mathdb@5ddc0d9b4567ef04734bb6110441f7fb4969e090`
  (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`);
- expected axiom report: `[propext, Classical.choice, Quot.sound]`.

For the desk, `lean/adapter/ready/PoincareConjecture.poincare_conjecture.minimal.extlib.lean`
is the same proof in the 2.5 kB external-library submission form. It becomes
lint-valid when lefttosolve2/open-math-agents#170553 (single pinned external
library imports) is merged and the `PoincareLib` archive is listed in
`tools/external_libs.txt`.
