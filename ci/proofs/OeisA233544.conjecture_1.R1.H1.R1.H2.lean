import OMAReductions.R_OeisA233544_conjecture_1_R1_H1_R1
import Mathlib

/-! Probe: reveal the exact statement of several Finset/Nat lemmas by stating them wrongly on
purpose; each declaration fails independently and the error prints the lemma's real type. -/

namespace ProbeB

open Finset Nat ArithmeticFunction

example : ∀ (s : Finset ℕ), 0 = s.card := by exact Finset.card_eq_sum_ones
example : ∀ (s : Finset ℕ), 0 = s.card := by exact Finset.card_eq_sum_boole
example : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p], 0 = s.card := by exact Finset.card_le_sum_boole
example : ∀ (s : Finset ℕ) (f : ℕ → ℕ), 0 = s.card := by exact Finset.sum_const
example : ∀ (s : Finset ℕ) (b : ℕ), 0 = s.card := by exact Finset.card_nsmul
example : ∀ (s : Finset ℕ) (f : ℕ → ℕ) (b : ℕ), 0 = s.card := by exact Finset.sum_le_card_nsmul
example : ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ), 0 = s.card := by exact Finset.le_sum
example : ∀ (s : Finset ℕ) (a : ℕ) (f : ℕ → ℕ), 0 = s.card := by exact Finset.single_le_sum
example : ∀ x : ℕ, 0 = σ 1 x := by exact Nat.sum_divisors_eq_sigma
example : ∀ x : ℕ, 0 = σ 1 x := by exact ArithmeticFunction.sigma_one_eq_sum_divisors
example : ∀ x : ℕ, 0 = σ 1 x := by exact ArithmeticFunction.sigma_apply
example : ∀ x : ℕ, 0 = σ 1 x := by exact Nat.sigma_apply
example : ∀ x : ℕ, 0 = x.divisors.card := by exact Nat.divisors
example : ∀ x d : ℕ, False := by exact Nat.mem_divisors
example : ∀ m : ℕ, 0 = m.totient := by exact Nat.totient
example : ∀ m : ℕ, 0 = m.totient := by exact Nat.totient_def
example : ∀ m : ℕ, 0 = m.totient := by exact Nat.totient_eq_card_totient
example : ∀ m i : ℕ, False := by exact Nat.mem_totient
example : ∀ m i : ℕ, False := by exact Nat.coprime_iff_gcd_eq_one
example : Configuration.IsPrimePow 4 := by exact Configuration.decidableIsPrimePow
example : Configuration.IsPrimePow 4 := by exact Configuration.instDecidableIsPrimePow
example : Configuration.IsPrimePow 4 := by decide
example : ∀ p : ℕ, False := by exact Nat.prime_iff_primeNat
example : ∀ p : ℕ, False := by exact Nat.prime_iff_prime
example : ∀ (s : Finset ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ), 0 = s.card := by exact Finset.sum_bij
example : ∀ (s t : Finset ℕ), s.card ≤ t.card := by exact Finset.card_le_card
example : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (t : Finset ℕ), s.card ≤ t.card := by exact Finset.card_le_card_of_subset
example : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p], 0 = s.card := by exact Finset.sum_filter
example : ∀ x : ℕ, 0 = x := by exact Nat.le_of_dvd
example : ∀ (n : ℕ), False := by exact Finset.mem_Icc

theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R1_H1_R1.H1 := by
  intro n h1 h2 h3
  trivial

end ProbeB
