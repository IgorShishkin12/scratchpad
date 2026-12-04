import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Step `Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H1`.

A closed arithmetic side-condition of its reduction, discharged from the
division-with-remainder identities.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1.H1 := by
  intro p i r j hyp
  constructor
  · intro h
    by_cases hp : p = 0
    · subst hp
      simp only [zero_mul, zero_pow, Ne, zero_ne_one, IsEmpty.forall_iff] at hyp
      omega
    · have hpos : 0 < p := Nat.pos_of_ne_zero hp
      have h1 : p * p ^ j ≤ p * (2 * r + 1) := by
        rw [Nat.pow_succ] at h
        nlinarith
      exact Nat.le_of_mul_le_mul_left h1 hpos
  · intro h
    rw [Nat.pow_succ]
    nlinarith
