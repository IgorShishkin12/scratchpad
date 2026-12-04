import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R1_H2_R1
import Mathlib

/-!
Step `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R1.H2.R1.H1`.

A closed arithmetic side-condition of its reduction, discharged from the
division-with-remainder identities.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R1_H2_R1.H1 := by
  intro n p r
  first
    | (have h1 : n / p / p ^ r = n / (p * p ^ r) := Nat.div_div n p (p ^ r)
       have h2 : p * p ^ r = p ^ r * p := Nat.mul_comm p (p ^ r)
       have h3 : p ^ r * p = p ^ (r + 1) := (Nat.pow_succ p r).symm
       rw [h1, h2, h3])
    | (rw [Nat.pow_succ, ← Nat.div_div, Nat.mul_comm])
