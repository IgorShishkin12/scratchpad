import OMAReductions.R_OeisA233544_conjecture_3_R1_H2_R1
import Mathlib

namespace Probe

open ArithmeticFunction Finset Nat

example (m : ℕ) : m.totient = ((Finset.Ico 1 (m + 1)).filter (fun i => Nat.gcd i m = 1)).card := by
  rw [Nat.totient_eq_card_coprime]
example (m : ℕ) : ((Finset.Ico 1 (m + 1)).filter (fun i => Nat.gcd i m = 1)).card =
    ∑ i ∈ Finset.Ico 1 (m + 1), if Nat.beq (Nat.gcd i m) 1 then 1 else 0 := by
  rw [Finset.card_eq_sum_ones]
example (x : ℕ) : σ 1 x = ∑ d ∈ Finset.Icc 1 x, if Nat.beq (x % d) 0 then d else 0 := by
  rw [Nat.sum_divisors_eq_sigma, Nat.sum_divisors]
example (s : Finset ℕ) (p : ℕ → Bool) :
    ∑ i ∈ s, (if p i then 1 else 0) = (s.filter (fun i => p i)).card := by
  rw [Finset.sum_boole]
example (x : ℕ) (hx : 0 < x) : 0 < σ 1 x := by
  exact ArithmeticFunction.sigma_pos x hx
example (x : ℕ) : x.divisors.Nonempty ↔ x ≠ 0 := by
  exact Nat.divisors_nonempty x
example (p : ℕ) (hp : Nat.Prime p) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp.ne_zero (by decide)]

end Probe

theorem OMA.solution : OMA.R_OeisA233544_conjecture_3_R1_H2_R1.H1 := by
  intro n h1 h2
  trivial
