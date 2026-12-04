import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R2_H2_R1
import Mathlib

/-!
Step `Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R2.H2.R1.H1`.

A closed arithmetic side-condition of its reduction, discharged from the
division-with-remainder identities for `p ^ j`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R2_H2_R1.H1 := by
  intro p n j hp
  have hd : 0 < p ^ j := pow_pos hp j
  have hr : n % p ^ j < p ^ j := Nat.mod_lt n hd
  have hsum : n % p ^ j + p ^ j * (n / p ^ j) = n := Nat.mod_add_div n (p ^ j)
  have e1 : (2 * (n / p ^ j) + 1) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + p ^ j := by ring
  have e2 : (2 * (n / p ^ j) + 2) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + 2 * p ^ j := by ring
  have e3 : 2 * (n / p ^ j) * p ^ j = 2 * (p ^ j * (n / p ^ j)) := by ring
  by_cases hc : p ^ j ≤ 2 * (n % p ^ j)
  · have h1 : (2 * (n / p ^ j) + 1) * p ^ j ≤ 2 * n := by
      first | nlinarith [hsum, e1, hr, hc] | omega
    have h2 : 2 * n < (2 * (n / p ^ j) + 2) * p ^ j := by
      first | nlinarith [hsum, e2, hr, hc] | omega
    have h3 : 2 * (n / p ^ j) + 1 ≤ (2 * n) / p ^ j := (Nat.le_div_iff_mul_le hd).mpr h1
    have h4 : (2 * n) / p ^ j < 2 * (n / p ^ j) + 2 := (Nat.div_lt_iff_lt_mul hd).mpr h2
    first
      | (rw [if_pos hc]; omega)
      | (simp only [if_pos hc]; omega)
      | (split_ifs <;> omega)
  · have hcr : 2 * (n % p ^ j) < p ^ j := by omega
    have h1 : 2 * (n / p ^ j) * p ^ j ≤ 2 * n := by
      first | nlinarith [hsum, e3, hr] | omega
    have h2 : 2 * n < (2 * (n / p ^ j) + 1) * p ^ j := by
      first | nlinarith [hsum, e1, hr, hcr] | omega
    have h3 : 2 * (n / p ^ j) ≤ (2 * n) / p ^ j := (Nat.le_div_iff_mul_le hd).mpr h1
    have h4 : (2 * n) / p ^ j < 2 * (n / p ^ j) + 1 := (Nat.div_lt_iff_lt_mul hd).mpr h2
    first
      | (rw [if_neg hc]; omega)
      | (simp only [if_neg hc]; omega)
      | (split_ifs <;> omega)
