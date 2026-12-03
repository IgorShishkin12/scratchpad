/-
# TURNKEY SUBMISSION (short form) — POLICY GATED (does NOT pass the current lint: see notes)
#
# Target: PoincareConjecture.poincare_conjecture.variants.smooth_implication
#         (SmoothConjectureFor 3 → ConjectureFor 3)
# Desk:   lefttosolve2/open-math-agents,
#         proofs/PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean
#
# Same proof as ../PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean, with
# compactness taken from the pinned external library instead of the inlined 6.7k-line reduction.
# Twenty-five lines, at the price of two allow-listed imports instead of one
# (resources/notes/policy-proposal.md).
#
# Pinned dependency: liao9yuan/differential-geometry-mathdb @ 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568
# (Apache-2.0).  Toolchain v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are the same
# in that revision and in the desk pin formal-conjectures@9097e2f9.
-/
import FormalConjectures.Millennium.Poincare
import DifferentialGeometry.Topology.PiecewiseLinear.Moise352Producer
import DifferentialGeometry.Topology.Homology.Spheres.HomotopySphereCompactness

open scoped ContinuousMap Manifold ContDiff

theorem OMA.solution : type_of% @PoincareConjecture.poincare_conjecture.variants.smooth_implication := by
  intro H M _ _ _ h
  let : CompactSpace M :=
    DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere h
  obtain ⟨C, hC⟩ := DifferentialGeometry.Topology.PiecewiseLinear.exists_isManifold_three (M := M)
  let := C
  let : IsManifold (𝓡 3) ∞ M := hC
  obtain ⟨f⟩ := H M h
  exact ⟨f.toHomeomorph⟩
