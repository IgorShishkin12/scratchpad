import OMAReductions.R_OeisA233544_conjecture_1_R1_H1_R1
import Mathlib

/-! Probe: which Mathlib/formal-conjectures lemmas exist and with which types.
Every `by exact` line reports an independent error, and a "unknown identifier" error means
the name does not exist while a type-mismatch error reveals the actual type. -/

namespace ProbeA

open ArithmeticFunction Finset Nat

-- sigma 1 as an explicit divisor sum
example : ∀ x : ℕ, σ 1 x = ∑ d ∈ x.divisors, d := by exact Nat.sum_divisors_eq_sigma
example : ∀ x : ℕ, σ 1 x = ∑ d ∈ x.divisors, d := by exact ArithmeticFunction.sigma_one_eq_sum_divisors
example : ∀ x : ℕ, σ 1 x = ∑ d ∈ x.divisors, d := by exact ArithmeticFunction.sigma_apply
example : ∀ x : ℕ, σ 1 x = ∑ d ∈ x.divisors, d := by exact ArithmeticFunction.sigma_one_apply
example : ∀ x : ℕ, σ 1 x = ∑ d ∈ x.divisors, d := by exact Nat.sigma_one_eq_sum_divisors
example : ∀ x : ℕ, σ 1 x = ∑ d ∈ x.divisors, d := by exact ArithmeticFunction.sum_divisors_eq_sigma

-- Nat.divisors representation
example : ∀ x : ℕ, x.divisors = (Finset.Icc 1 x).filter (fun d => d ∣ x) := by exact Nat.divisors
example : ∀ x : ℕ, x.divisors = (Finset.range (x + 1)).filter (fun d => d ∣ x) := by exact Nat.divisors
example : ∀ x d : ℕ, d ∈ x.divisors ↔ d ∣ x ∧ 1 ≤ d ∧ d ≤ x := by exact Nat.mem_divisors
example : ∀ x d : ℕ, d ∈ x.divisors ↔ d ∣ x ∧ 0 < d := by exact Nat.mem_divisors
example : ∀ x d : ℕ, d ∈ x.divisors ↔ d ∣ x ∧ 1 ≤ d ∧ d ≤ x := by exact Nat.mem_divisors_iff_dvd_and_le
example : ∀ x : ℕ, x.divisors = (List.range' 1 x).toFinset.filter (fun d => d ∣ x) := by exact Nat.divisors

-- totient as an explicit count
example : ∀ m : ℕ, m.totient = ((Finset.Ico 1 (m + 1)).filter (fun i => Nat.Coprime i m)).card := by exact Nat.totient
example : ∀ m : ℕ, m.totient = ((Finset.Ico 1 (m + 1)).filter (fun i => Nat.Coprime i m)).card := by exact Nat.totient_def
example : ∀ m : ℕ, m.totient = ((Finset.Ico 1 (m + 1)).filter (fun i => Nat.Coprime i m)).card := by exact Nat.totient_eq_card_totient
example : ∀ m : ℕ, m.totient = ((Finset.range (m + 1)).filter (fun i => Nat.gcd i m = 1)).card := by exact Nat.totient_eq_card_coprime
example : ∀ m i : ℕ, i ∈ Finset.Ico 1 (m + 1) ∧ Nat.Coprime i m ↔ True := by exact Nat.mem_totient
example : ∀ m i : ℕ, Nat.Coprime i m ↔ Nat.gcd i m = 1 := by exact Nat.coprime_iff_gcd_eq_one
example : ∀ m i : ℕ, Nat.Coprime i m ↔ Nat.gcd i m = 1 := by exact Nat.coprime_iff_gcd_eq_one'
example : ∀ m i : ℕ, Nat.Coprime i m ↔ Nat.gcd i m = 1 := by exact Nat.gcd_eq_one_iff_coprime

-- Finset sum of a boole predicate
example : ∀ (s : Finset ℕ) (p : ℕ → Bool), ∑ i ∈ s, (if p i then 1 else 0) = (s.filter (fun i => p i)).card := by exact Finset.sum_boole
example : ∀ (s : Finset ℕ) (p : ℕ → Bool), (s.filter (fun i => p i)).card = ∑ i ∈ s, (if p i then 1 else 0) := by exact Finset.card_filter_eq_sum_boole
example : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p], (s.filter p).card = ∑ i ∈ s, (if p i then 1 else 0) := by exact Finset.card_eq_sum_ones

-- Configuration.IsPrimePow shape and decidability
example : Configuration.IsPrimePow 4 := by exact ⟨2, 2, Nat.prime_two, by decide, by decide⟩
example : Configuration.IsPrimePow 4 := by exact ⟨2, 2, by decide, by decide, by decide⟩
example : Configuration.IsPrimePow 4 := by exact ⟨2, 2, by decide, by decide⟩
example : Configuration.IsPrimePow 4 := by exact ⟨Nat.prime_two, by decide, by decide⟩
example : Configuration.IsPrimePow 4 := by decide
example : Configuration.IsPrimePow 4 := by exact inferInstance
example : DecidablePred Configuration.IsPrimePow := by exact inferInstance
example : DecidablePred Configuration.IsPrimePow := by exact Configuration.decidableIsPrimePow
example : DecidablePred Configuration.IsPrimePow := by exact Configuration.instDecidableIsPrimePow
example : ∀ p : ℕ, Nat.Prime p → Configuration.Prime p := by exact Nat.prime_iff_primeNat.mp
example : ∀ p : ℕ, Nat.Prime p → Configuration.Prime p := by exact Nat.prime_iff_primeNat.1
example : ∀ p : ℕ, Nat.Prime p → Configuration.Prime p := by exact Nat.prime_iff_prime.1
example : Configuration.Prime 2 := by exact Nat.prime_iff_primeNat.mp Nat.prime_two

-- interval_cases on a Finset membership
example : ∀ n ∈ Finset.Icc 2 4, n ≤ 4 := by
  intro n hn
  interval_cases n
  all_goals decide

theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R1_H1_R1.H1 := by
  intro n h1 h2 h3
  trivial

end ProbeA
