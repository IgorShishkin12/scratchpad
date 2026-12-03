/-
# TURNKEY SUBMISSION (short form) — POLICY GATED (does NOT pass the current lint: see notes)
#
# Target: PoincareConjecture.poincare_conjecture.variants.smooth_for_three  (SmoothConjectureFor 3)
# Desk:   lefttosolve2/open-math-agents,
#         proofs/PoincareConjecture.poincare_conjecture.variants.smooth_for_three.lean
#
# Replaces ../superseded/PoincareConjecture.poincare_conjecture.variants.smooth_for_three.lean,
# which is wrong: `SmoothConjectureFor` is universe-polymorphic (`M : Type u`) while that file
# proves compactness with `OMA.compactnessBridge`, stated for `M : Type`.  Here compactness comes
# from the library lemma `compactSpace_of_homotopyEquiv_sphere`, which is polymorphic.
#
# Pinned dependency: liao9yuan/differential-geometry-mathdb @ 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568
# (Apache-2.0).  Toolchain v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are the same
# in that revision and in the desk pin formal-conjectures@9097e2f9.
-/

/- STUB COPY for local verification: every external declaration is a `sorry`-ed stand-in. -/
import Mathlib

open scoped ContinuousMap Manifold

namespace PoincareConjecture
open scoped ContDiff
universe u

/-- Verbatim copy of the upstream definition (FormalConjectures/Millennium/Poincare.lean). -/
def ConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Verbatim copy of the upstream definition (FormalConjectures/Millennium/Poincare.lean), including
its universe polymorphism. -/
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

end PoincareConjecture

namespace DifferentialGeometry.Topology

universe u

/-- Stand-in for `DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere`
(DifferentialGeometry/Topology/Homology/Spheres/HomotopySphereCompactness.lean). -/
theorem compactSpace_of_homotopyEquiv_sphere {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : CompactSpace M := by
  sorry

/-- Stand-in for `DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le`
(DifferentialGeometry/Topology/Sphere/SphereSimplyConnected.lean). -/
theorem simplyConnectedSpace_sphere_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
  sorry

end DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open scoped ContDiff
universe u

/-- Stand-in for `DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds`
(arXiv:2609.33842). -/
theorem smoothPoincareConjecture_holds
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M] :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  sorry

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology


theorem OMA.solution : PoincareConjecture.SmoothConjectureFor 3 := by
  intro M _ _ _ _ h
  let : CompactSpace M :=
    DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere h
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by decide : 2 ≤ 3)
  let : SimplyConnectedSpace M := h.simplyConnectedSpace
  exact DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds M
