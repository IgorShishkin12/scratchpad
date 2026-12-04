import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2_H3_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Reusable geometry & algebraic-curve lemmas for Wave-6A Erdos101 Targets 1, 2, 3
-/

namespace Scratch101W6A1

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial BigOperators

private lemma line_eq_of_mem_of_ne {p q r : ℝ²} (_hpq : p ≠ q) (hpr : p ≠ r)
    (hr : r ∈ line[ℝ, p, q]) : line[ℝ, p, q] = line[ℝ, p, r] :=
  (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p q) hr hpr).symm

private lemma exists_lineMap_of_mem_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    ∃ t : ℝ, r = (1 - t) • p + t • q := by
  have hmem : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
  rw [direction_affineSpan, vectorSpan_pair] at hmem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨-s, ?_⟩
  rw [vsub_eq_sub, vsub_eq_sub] at hs
  have h1 : r = p + s • (p - q) := by rw [hs]; abel
  rw [h1]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma mem_line_of_bary {p q r : ℝ²} {t : ℝ} (hr : r = (1 - t) • p + t • q) :
    r ∈ line[ℝ, p, q] := by
  have heq : AffineMap.lineMap p q t = r := by
    rw [hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  exact heq ▸ AffineMap.lineMap_mem_affineSpan_pair t p q

private lemma bary_from_line_x {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q])
    (hpq : p 0 ≠ q 0) (hpr : p 0 ≠ r 0) (hqr : q 0 ≠ r 0) :
    ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ r = (1 - t) • p + t • q ∧
      t = (r 0 - p 0) / (q 0 - p 0) := by
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hr
  have hx : r 0 = (1 - t) * p 0 + t * q 0 := by
    have := congrArg (fun v : ℝ² => v 0) hlin
    simpa using this
  have hden : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  have ht_eq : t = (r 0 - p 0) / (q 0 - p 0) := by
    rw [eq_div_iff hden]; linarith
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; simp at hx; exact hpr hx.symm
  have ht1 : t ≠ 1 := by
    intro h1; subst h1; simp at hx; exact hqr hx.symm
  exact ⟨t, ht0, ht1, hlin, ht_eq⟩

private lemma slope_det_of_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    (r 1 - p 1) * (q 0 - p 0) = (q 1 - p 1) * (r 0 - p 0) := by
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hr
  have hx : r 0 = (1 - t) * p 0 + t * q 0 := by
    have := congrArg (fun v : ℝ² => v 0) hlin; simpa using this
  have hy : r 1 = (1 - t) * p 1 + t * q 1 := by
    have := congrArg (fun v : ℝ² => v 1) hlin; simpa using this
  rw [hx, hy]; ring

-- ============================================================================
-- Target 1: Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R1.H2 (.R2, .R3)
-- ============================================================================
theorem t1_card_union3 :
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]

end Scratch101W6A1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2_H3_R2.H1 := by exact _root_.Scratch101W6A1.t1_card_union3
