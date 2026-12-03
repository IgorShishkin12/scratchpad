import Lw.Combined

open Metric Set unitInterval
open scoped Manifold ContDiff ContinuousMap

namespace PoincareHighDim

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

lemma exists_chartDisk_at (p : M) {U : Set M} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ e : Disk n → M, IsChartDisk e ∧ p ∈ e '' diskInterior n ∧ Set.range e ⊆ U := by
  let φ := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hp_source : p ∈ φ.source := mem_chart_source _ _
  let V := U ∩ φ.source
  have hVopen : IsOpen V := hU.inter φ.open_source
  have hVsub : V ⊆ φ.source := inter_subset_right
  have hφVopen : IsOpen (φ '' V) := φ.isOpen_image_of_subset_source hVopen hVsub
  have hc_mem : φ p ∈ φ '' V := ⟨p, ⟨hp, hp_source⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hφVopen (φ p) hc_mem
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hsub_ball : closedBall (φ p) r ⊆ φ '' V :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hsub_target : closedBall (φ p) r ⊆ φ.target := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hsub_ball hy
    exact φ.map_source hv.2
  let e : Disk n → M := fun x => φ.symm (φ p + r • (x : EuclideanSpace ℝ (Fin n)))
  have he : IsChartDisk e :=
    ⟨φ, φ p, r, chart_mem_atlas _ p, hr, hsub_target, fun x => rfl⟩
  refine ⟨e, he, ?_, ?_⟩
  · refine ⟨0, ?_, ?_⟩
    · exact mem_diskInterior.mpr (by simp)
    · show e 0 = p
      simp [e, φ.left_inv hp_source]
  · rintro _ ⟨x, rfl⟩
    have hx : φ p + r • (x : EuclideanSpace ℝ (Fin n)) ∈ closedBall (φ p) r := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
      calc r * ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ r * 1 := by
            gcongr
            exact mem_closedBall_zero_iff.mp x.2
        _ = r := mul_one r
    obtain ⟨v, hv, hvEq⟩ := hsub_ball hx
    have hxs : v ∈ φ.source := hv.2
    have hxe : e x = v := by
      dsimp [e]
      rw [← hvEq, φ.left_inv hxs]
    rw [hxe]
    exact hv.1


/-- Removing a point from a simply connected manifold of dimension at least three leaves it
simply connected. -/
theorem isSimplyConnected_compl_singleton {n : ℕ} (hn : 3 ≤ n) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SimplyConnectedSpace M] (p : M) :
    IsSimplyConnected ({p}ᶜ : Set M) := by
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  constructor
  · rw [isPathConnected_iff]
    constructor
    · -- the complement is nonempty: use a boundary point of a chart disk around `p`
      obtain ⟨e, he, hpint, -⟩ := exists_chartDisk_at (n := n) p isOpen_univ (mem_univ p)
      let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
      have hv : ‖v‖ = 1 := by simp [v]
      let x : Disk n := ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩
      have hxmem : x ∈ diskSphere n := mem_diskSphere.mpr hv
      have hxnot : x ∉ diskInterior n := by
        rw [mem_diskInterior, not_lt]
        exact (mem_diskSphere.mp hxmem).ge
      refine ⟨e x, ?_⟩
      change e x ≠ p
      intro hxp
      obtain ⟨y, hyint, hey⟩ := hpint
      have hxy : x = y := he.injective (hxp.trans hey.symm)
      exact hxnot (hxy ▸ hyint)
    · intro x hx y hy
      have hxp : x ≠ p := by simpa using hx
      have hyp : y ≠ p := by simpa using hy
      have hpU : p ∈ ({x}ᶜ ∩ {y}ᶜ : Set M) :=
        ⟨fun h => hxp h.symm, fun h => hyp h.symm⟩
      obtain ⟨e, he, hpint, herange⟩ := exists_chartDisk_at (n := n) p
        (isOpen_compl_singleton.inter isOpen_compl_singleton) hpU
      have hxout : x ∉ e '' diskInterior n := by
        intro h
        exact (herange (Set.image_subset_range e (diskInterior n) h)).1 rfl
      have hyout : y ∉ e '' diskInterior n := by
        intro h
        exact (herange (Set.image_subset_range e (diskInterior n) h)).2 rfl
      obtain ⟨γ⟩ := PathConnectedSpace.joined x y
      obtain ⟨F', hF', havoid, hfix, -⟩ := he.exists_push_off (by omega : 3 ≤ n)
        (F := fun z : I × I => γ z.2) (γ.continuous.comp continuous_snd)
      refine ⟨⟨⟨fun t => F' (0, t), hF'.comp (continuous_const.prodMk continuous_id)⟩,
        ?_, ?_⟩, ?_⟩
      · show F' (0, 0) = x
        rw [hfix (0, 0) (by change γ 0 ∉ _; rw [γ.source]; exact hxout)]
        exact γ.source
      · show F' (0, 1) = y
        rw [hfix (0, 1) (by change γ 1 ∉ _; rw [γ.target]; exact hyout)]
        exact γ.target
      · intro t
        change F' (0, t) ≠ p
        intro h
        apply havoid (0, t)
        rw [h]
        exact hpint
  · intro x q hq
    have hqrange : ∀ t, q t ∈ Set.range q := fun t => ⟨t, rfl⟩
    have hp_not_range : p ∉ Set.range q := by
      rintro ⟨t, ht⟩
      have hne : q t ≠ p := by simpa using hq t
      exact hne ht
    have hclosed : IsClosed (Set.range q) := (isCompact_range q.continuous).isClosed
    obtain ⟨e, he, hpint, herange⟩ := exists_chartDisk_at (n := n) p hclosed.isOpen_compl hp_not_range
    have hxrange : x ∈ Set.range q := ⟨0, q.source⟩
    have hxout : x ∉ e '' diskInterior n := by
      intro h
      exact herange (Set.image_subset_range e (diskInterior n) h) hxrange
    obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic q (Path.refl x)
    obtain ⟨F', hF', havoid, hfix, -⟩ := he.exists_push_off (by omega : 3 ≤ n)
      (F := fun z : I × I => G z) G.continuous
    have htop (s : I) : G (0, s) ∉ e '' diskInterior n := by
      rw [G.apply_zero]
      intro h
      exact herange (Set.image_subset_range e (diskInterior n) h) (hqrange s)
    refine ⟨{ toFun := F'
              continuous_toFun := hF'
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_
              prop' := fun t s hs => ?_ }, ?_⟩
    · rw [hfix (0, s) (htop s)]
      exact G.apply_zero s
    · rw [hfix (1, s) (by rw [G.apply_one]; exact hxout)]
      exact G.apply_one s
    · rcases hs with rfl | rfl
      · show F' (t, 0) = q 0
        rw [hfix (t, 0) (by rw [G.source]; exact hxout)]
        show G (t, 0) = q 0
        rw [G.source, q.source]
      · show F' (t, 1) = q 1
        rw [hfix (t, 1) (by rw [G.target]; exact hxout)]
        show G (t, 1) = q 1
        rw [G.target, q.target]
    · intro z
      change F' z ≠ p
      intro h
      apply havoid z
      rw [h]
      exact hpint

end PoincareHighDim

namespace PoincareHighDim

open scoped ContinuousMap

/-- The punctured-manifold hypothesis of step
`PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1`. -/
def H1_punctured : Prop := ∀ n : ℕ, 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
  (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) → ∀ p : M,
  SimplyConnectedSpace ↥(({p} : Set M)ᶜ)

theorem h1_punctured : H1_punctured := by
  intro n hn M _ _ _ e p
  haveI : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    simplyConnectedSpace_sphere_of_two_le (k := n) (by omega)
  haveI : SimplyConnectedSpace M := e.simplyConnectedSpace
  exact isSimplyConnected_compl_singleton (by omega : 3 ≤ n) p

end PoincareHighDim
