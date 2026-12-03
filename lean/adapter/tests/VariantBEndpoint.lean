import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open scoped Manifold ContDiff

namespace PoincareConjecture

abbrev ThreeSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

def TopologicalPoincare : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [CompactSpace M] [SimplyConnectedSpace M], Nonempty (M ≃ₜ ThreeSphere)

theorem topologicalPoincareSkeleton : TopologicalPoincare := by sorry

end PoincareConjecture

-- exact final-step pattern of adapter variant B
example (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [SimplyConnectedSpace M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact M (H := EuclideanSpace ℝ (Fin 3))
  exact PoincareConjecture.topologicalPoincareSkeleton M
