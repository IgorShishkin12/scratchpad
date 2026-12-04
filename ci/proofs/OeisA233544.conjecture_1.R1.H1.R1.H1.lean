import OMAReductions.R_OeisA233544_conjecture_1_R1_H1_R1
import Mathlib

/-! Probe: sigma, divisors and totient as explicit finset sums. -/

namespace ProbeC

open ArithmeticFunction Finset Nat

example (x : ℕ) (hx : 0 < x) : σ 1 x = ∑ d ∈ Finset.Icc 1 x, if x % d == true then d else 0 := by
  rw [Nat.sum_divisors_eq_sigma]
example (x : ℕ) (hx : 0 < x) : σ 1 x = ∑ d ∈ x.divisors, d := by
  rw [Nat.sum_divisors_eq_sigma]
example (x : ℕ) (hx : 0 < x) : ∑ d ∈ x.divisors, d = σ 1 x := by
  exact Nat.sum_divisors hx
example (x : ℕ) : σ 1 x = ∑ d ∈ x.divisors, d := by
  exact ArithmeticFunction.sigma_one_apply x
example (x d : ℕ) : d ∈ x.divisors ↔ d ∣ x ∧ 0 < x := by
  exact Nat.mem_divisors
example (x d : ℕ) : d ∈ x.divisors ↔ d ∣ x ∧ 1 ≤ d ∧ d ≤ x := by
  exact Nat.mem_divisors_le _ (fun h => absurd h (by simp))
example (m : ℕ) : m.totient = ((Finset.Ico 1 (m + 1)).filter (fun i => Nat.Coprime i m)).card := by
  exact Nat.totient_eq_card_coprime
example (m : ℕ) : m.totient = ((Finset.range (m + 1)).filter (fun i => Nat.Coprime i m)).card := by
  exact Nat.totient_eq_card_coprime
example (m i : ℕ) : Nat.Coprime i m ↔ Nat.gcd i m = 1 := by
  exact Nat.coprime_iff_gcd_eq_one
example (s : Finset ℕ) (p : ℕ → Bool) :
    ∑ i ∈ s, (if p i then 1 else 0) = (s.filter (fun i => p i)).card := by
  exact Finset.sum_boole
example (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, (if p i then 1 else 0) := by
  exact Finset.card_eq_sum_ones s p
example (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) (ha : a ∈ s)
    (hb : ∀ b ∈ s, a ≤ b → f a ≤ f b) : f a ≤ ∑ i ∈ s, f i := by
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp) ha
example (x : ℕ) : (List.range' 2 (x - 2)).length = x - 2 := by
  exact List.length_range'
example (x b : ℕ) : b ∈ List.range' 2 (x - 2) ↔ 2 ≤ b ∧ b < x := by
  exact List.mem_range'

theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R1_H1_R1.H1 := by
  intro n h1 h2 h3
  trivial

end ProbeC
