import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
Step `Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R2.H2.R1.H1.R1.H1`.

Carry-propagation side-condition of its reduction, discharged from the
division-with-remainder identities for `p ^ r` and `p`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro p m r hyp
  by_cases h0 : p = 0
  · subst h0
    have hz : 0 ^ (r + 1) = 0 := zero_pow (Nat.succ_pos r)
    first
      | (rw [hz]; exact Nat.zero_le _)
      | (simp only [hz, Nat.mod_zero]; exact Nat.zero_le _)
      | omega
  · have hpos : 0 < p := by omega
    by_cases h1 : p = 1
    · subst h1
      first
        | (simp only [Nat.one_pow, Nat.div_one, Nat.mod_one, mul_zero] at hyp; omega)
        | (simp only [Nat.one_pow, Nat.div_one, Nat.mod_one] at hyp; omega)
        | omega
    · have h2 : 1 < p := by omega
      have hd : 0 < p ^ r := pow_pos hpos r
      have hA : m / p ^ r % p < p := Nat.mod_lt _ hpos
      have hB : m % p ^ r < p ^ r := Nat.mod_lt m hd
      have hC : (m / p ^ r % p) * p ^ r + m % p ^ r < p ^ r * p := by
        first | nlinarith [hA, hB] | nlinarith [hA, hB, hd, h2] | omega
      have e1 : m = (m / p ^ r) * p ^ r + m % p ^ r := by
        have t := Nat.mod_add_div m (p ^ r)
        omega
      have e2 : m / p ^ r = (m / p ^ r / p) * p + m / p ^ r % p := by
        have t := Nat.mod_add_div (m / p ^ r) p
        omega
      have f1 : (m / p ^ r % p) * p ^ r = p ^ r * (m / p ^ r % p) := by ring
      have f2 : (m / p ^ r / p) * p * p ^ r = (m / p ^ r / p) * (p ^ r * p) := by ring
      have f3 : p ^ r * p = p * p ^ r := by ring
      have h1' : m = (m / p ^ r % p) * p ^ r + m % p ^ r + (m / p ^ r / p) * (p ^ r * p) := by
        first | nlinarith [e1, e2, f1, f2, f3] | omega
      have key : m % (p ^ r * p) = (m / p ^ r % p) * p ^ r + m % p ^ r := by
        first
          | (rw [h1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hC])
          | (rw [h1', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hC])
          | (rw [show m = ((m / p ^ r % p) * p ^ r + m % p ^ r) + (m / p ^ r / p) * (p ^ r * p)
                    from h1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hC])
      have hE : p ^ (r + 1) = p ^ r * p := Nat.pow_succ p r
      first
        | (rw [hE, key]; nlinarith [hyp, hA, hB, hC])
        | (rw [hE, key]; have hm := Nat.mul_le_mul_right (p ^ r) hyp; nlinarith [hm, hA, hB, hC])
        | (rw [hE, key]; omega)
