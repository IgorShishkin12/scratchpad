import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1
import Mathlib

/-! Probe: the shape of Configuration.IsPrimePow and the Nat.Prime to Prime bridge. -/

namespace ProbeD

example : Configuration.IsPrimePow 4 := ⟨2, 2, Nat.prime_iff.mp Nat.prime_two, by decide, by decide⟩
example : Configuration.IsPrimePow 4 := ⟨2, 2, by decide, by decide, by decide⟩
example : Configuration.IsPrimePow 4 := ⟨2, 2, Nat.prime_two, by decide, by decide⟩
example : Configuration.IsPrimePow 4 := Configuration.IsPrimePow.mk 2 2 (Nat.prime_iff.mp Nat.prime_two) (by decide) (by decide)
example : Configuration.IsPrimePow 4 := by decide
example : Configuration.IsPrimePow 4 := by
  refine ⟨2, 2, ?_, by decide, by decide⟩
  exact Nat.prime_iff.mp Nat.prime_two
example : Configuration.IsPrimePow 4 := by
  refine ⟨2, 2, ?_, by decide, by decide⟩
  exact Configuration.instDecidableIsPrimePow
example : Configuration.IsPrimePow 4 := by
  apply Configuration.isPrimePow_iff.mpr
  exact ⟨2, 2, Nat.prime_two, by decide, by decide⟩
example : Configuration.IsPrimePow 4 := by
  exact Configuration.isPrimePow_nat_prime_pow Nat.prime_two (by decide : 0 < 2) (by decide)
example : Nat.Prime 2 → Configuration.Prime 2 := by
  exact Nat.prime_iff.mp
example : Nat.Prime 2 → Configuration.Prime 2 := by
  exact fun h => Configuration.Prime.mk h
example (p : Nat) : Nat.Prime p ↔ Configuration.Prime p := by
  exact Nat.prime_iff
example (p : Nat) : Nat.Prime p ↔ Configuration.Prime p := by
  exact Configuration.prime_iff_nat_prime
example (n : Nat) : Configuration.IsPrimePow n ↔ ∃ p m : Nat, Nat.Prime p ∧ 0 < m ∧ p ^ m = n := by
  exact Configuration.isPrimePow_iff
example (n : Nat) (h : Configuration.IsPrimePow n) : 2 ≤ n := by
  exact Configuration.IsPrimePow.two_le h
example (n : Nat) : Decidable (Configuration.IsPrimePow n) := by
  exact Configuration.instDecidableIsPrimePow n
example (n : Nat) : Decidable (Configuration.IsPrimePow n) := by
  exact Configuration.decidableIsPrimePow n

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1.H1 := by
  trivial

end ProbeD
