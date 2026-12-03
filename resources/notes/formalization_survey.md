# Survey of existing Lean formalizations of Poincaré

## 1. DifferentialGeometry / MathDB (Qin, Liao, Khaitan, Chow)

* Repo: https://github.com/liao9yuan/differential-geometry-mathdb
* Pinned commit used by MathDB: `9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`
* Upstream: `qinz1yang/differential-geometry` v0.1.3 (`7a48598d35109aa99d1cc678e2724c213cdf4ff3`)
* Paper: arXiv:2609.33842 (referenced by OMA reductions)
* Size at pinned commit: **17,592 Lean files, 4,711,996 lines** (273 MB).
* MathDB problem: https://mathdb.com/p/316224/poincare-conjecture
* Verified `Submission.solution` axiom log: only `propext`, `Classical.choice`, `Quot.sound`.

Endpoint (`DifferentialGeometry/Topology/ThreeManifold/Poincare.lean`):

```lean
theorem poincare_conjecture
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨C, hC⟩ := PiecewiseLinear.exists_isManifold_three (M := M)
  let := C
  let : IsManifold (𝓡 3) ∞ M := hC
  obtain ⟨f⟩ := PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds M
  exact ⟨f.toHomeomorph⟩
```

The adapter `Submission.lean` proves MathDB's frozen `Problem.Target` (definitionally
`ConjectureFor 3`) by:
1. `DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere h`
2. `DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by decide : 2 ≤ 3)`
3. `h.simplyConnectedSpace`
4. `DifferentialGeometry.Topology.poincare_conjecture M`

It imports `FtpEvalBench.YPoincare_poincare_conjecture`, which is not available in OMA.

## 2. PoincareLib / PoincareConjecture (frenzymath, LehengChen)

* Repos:
  * https://github.com/frenzymath/PoincareConjecture
  * https://github.com/LehengChen/PoincareConjecture
* Mathlib-only library, Lean `v4.33.1`, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
* Size: **23,554 Lean files, 3,061,670 lines** (`PoincareLib`); the older
  chapter-organized `PoincareMT` tree is 27,236 files / 3,520,659 lines.
* Follows Morgan–Tian, *Ricci Flow and the Poincaré Conjecture*.
* Endpoints (`PoincareLib/Topology/Manifold/Poincare.lean`):

```lean
theorem smoothPoincareSkeleton : SmoothPoincare.{u} := by
  exact m75SmoothPoincare m90SmoothEndpointInputs

theorem topologicalPoincareSkeleton : TopologicalPoincare.{u} := by
  obtain ⟨C⟩ := m90FinalAssemblyFromMilestones.{u}
  exact C.topological
```

Statements (`PoincareConjecture/Statement.lean`):

```lean
def SmoothPoincare : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [CompactSpace M] [SimplyConnectedSpace M],
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) M ThreeSphere ∞)

def TopologicalPoincare : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [CompactSpace M] [SimplyConnectedSpace M], Nonempty (M ≃ₜ ThreeSphere)
```

The comparator setup independently checks the endpoints with Lean's kernel and
Nanoda, allowing only `propext`, `Classical.choice`, `Quot.sound`.

## 3. OMA's own partial progress

The desk already has three reductions of the main target:

* `R1`: H1 (proved) + H2 (proved) + H3 (smooth structure, open) + H4 (smooth Poincaré, open)
* `R2`: H1 (compactness, proved) + H2 (finite-π₁ spherical space form statement, open)
* `R3`: H1 (compactness, proved) + H2 (compact simply connected Poincaré, open)

`R3` is the cleanest adapter: H1 is proved in
`proofs/PoincareConjecture.poincare_conjecture.R3.H1.lean`, and H2 is exactly the
compact simply connected endpoint of both external formalizations. Proving H2 is
still the whole Perelman formalization.

## 4. Useful Mathlib-only fragments already in OMA

Several merged OMA proofs contain reusable topology developed for this problem:

* `R3.H1` / `R2.H1`: compactness of a homotopy 3-sphere, including top homology of
  noncompact connected manifolds and simple connectivity of spheres.
* `R2.H2.R1.H1`: existence of a universal cover with finite fibers when π₁ is finite.
* `R1.H4.R1.H1`: `SimplyConnectedSpace` of the unit 3-sphere.
* `dimension_two.R1.H3`: `SimplyConnectedSpace` of the unit 2-sphere (same Bernstein
  polynomial / radial projection argument; the `S m` family covers all spheres).
* `R1.H3.R2.H2`: assembling smooth atlases on connected components into a global atlas.

These are the realistic building blocks for future Mathlib-side reductions.