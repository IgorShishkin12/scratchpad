/-
# TURNKEY SUBMISSION (short form) — POLICY GATED (does NOT pass the current lint: see notes)
#
# Target: PoincareConjecture.poincare_conjecture.variants.smooth_implication
#         (SmoothConjectureFor 3 → ConjectureFor 3)
# Desk:   lefttosolve2/open-math-agents,
#         proofs/PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean
#
# Replaces ../PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean, which is
# wrong: `SmoothConjectureFor` is universe-polymorphic (`M : Type u`), so its hypothesis cannot be
# applied to the `Type 0` manifold of `ConjectureFor 3`.  The proof is the desk's own merged
# reduction `smooth_implication.R1`: lift the manifold to `ULift.{u} M`, pull the smooth atlas back
# along `Homeomorph.ulift`, and apply the hypothesis there.  Compactness and Moise's theorem come
# from the pinned library, so the file is about 60 lines instead of 6.7k, at the price of two
# allow-listed imports instead of one (resources/notes/policy-proposal.md).
#
# Pinned dependency: liao9yuan/differential-geometry-mathdb @ 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568
# (Apache-2.0).  Toolchain v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are the same
# in that revision and in the desk pin formal-conjectures@9097e2f9.
-/

/- STUB COPY for local verification: every external declaration is a `sorry`-ed stand-in. -/
import Mathlib

open scoped ContinuousMap Manifold ContDiff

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

namespace DifferentialGeometry.Topology.PiecewiseLinear

open scoped ContDiff
universe u

/-- Stand-in for `DifferentialGeometry.Topology.PiecewiseLinear.exists_isManifold_three`
(arXiv:2609.33842). -/
theorem exists_isManifold_three {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      letI := C
      IsManifold (𝓡 3) ∞ M := by
  sorry

end DifferentialGeometry.Topology.PiecewiseLinear


namespace OMA

universe u

/-- Pulling the atlas back along a homeomorphism preserves its transition maps. -/
lemma smooth_pullback {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (e : N ≃ₜ M) :
    ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N, letI := c; IsManifold (𝓡 3) ∞ N := by
  let chart (x : N) := e.transOpenPartialHomeomorph (chartAt (EuclideanSpace ℝ (Fin 3)) (e x))
  let c : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N := {
    atlas := Set.range chart
    chartAt := chart
    mem_chart_source := fun x => ChartedSpace.mem_chart_source (e x)
    chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  refine ⟨c, ?_⟩
  letI := c
  refine { compatible := ?_ }
  intro f g hf hg
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨y, rfl⟩ := hg
  change (chart x).symm.trans (chart y) ∈ _
  have cancel : e.toOpenPartialHomeomorph.symm.trans e.toOpenPartialHomeomorph =
      OpenPartialHomeomorph.refl M := by
    rw [←Homeomorph.symm_toOpenPartialHomeomorph, ←Homeomorph.trans_toOpenPartialHomeomorph]
    simp
  dsimp only [chart]
  rw [Homeomorph.transOpenPartialHomeomorph_eq_trans, Homeomorph.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ←OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm, cancel,
    OpenPartialHomeomorph.refl_trans]
  exact HasGroupoid.compatible (ChartedSpace.chart_mem_atlas _) (ChartedSpace.chart_mem_atlas _)

/-- The smooth Poincare conjecture at any universe implies the topological one in `Type`: lift the
manifold to `ULift.{u} M`, pull the smooth atlas back, and apply the hypothesis there.  Compactness
and Moise's theorem are the gated library lemmas. -/
theorem apply_smoothing (H : PoincareConjecture.SmoothConjectureFor.{u} 3) :
    PoincareConjecture.ConjectureFor 3 := by
  intro M _ _ _ h
  let e : ULift.{u} M ≃ₜ M := Homeomorph.ulift
  letI : CompactSpace M := DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere h
  obtain ⟨atlas, compat⟩ := DifferentialGeometry.Topology.PiecewiseLinear.exists_isManifold_three (M := M)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M := atlas
  letI : IsManifold (𝓡 3) ∞ M := compat
  obtain ⟨lifted, liftedCompat⟩ := smooth_pullback e
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ULift.{u} M) := lifted
  letI : IsManifold (𝓡 3) ∞ (ULift.{u} M) := liftedCompat
  obtain ⟨d⟩ := H (ULift.{u} M) (e.toHomotopyEquiv.trans h)
  exact ⟨e.symm.trans d.toHomeomorph⟩

end OMA

theorem OMA.solution : PoincareConjecture.SmoothConjectureFor 3 → PoincareConjecture.ConjectureFor 3 := by
  intro H
  exact OMA.apply_smoothing H
