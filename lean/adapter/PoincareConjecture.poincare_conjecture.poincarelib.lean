import FormalConjectures.Millennium.Poincare
import PoincareLib

/-!
# Poincaré conjecture, dimension three

Target: `PoincareConjecture.poincare_conjecture`, i.e. `ConjectureFor 3` in
`FormalConjectures.Millennium.Poincare` (formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`).

The mathematical formalization is the Apache-2.0 DifferentialGeometry library
of Qin, Liao, Khaitan and Chow (arXiv:2609.33842), pinned at
`IgorShishkin12/differential-geometry-mathdb@4c30e899af97e97f5a8882134cd4b60f26ffcd6f`
(Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`).  Its
`PoincareLib` wrapper exports the Ricci-flow endpoint, the compactness bridge for
homotopy spheres, and simple connectivity of the sphere.

The target assumes a homotopy equivalence, so compactness of the source and
simple connectivity of the target sphere are exactly the two side conditions
needed to apply the endpoint.
-/
open scoped ContinuousMap Manifold

theorem OMA.solution : type_of% @PoincareConjecture.poincare_conjecture := by
  intro M _ _ _ h
  let : CompactSpace M :=
    DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere h
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by decide : 2 ≤ 3)
  let : SimplyConnectedSpace M := h.simplyConnectedSpace
  exact DifferentialGeometry.Topology.poincare_conjecture M
