import OMAReductions.R_OeisA233544_conjecture_1_R1_H1_R2
import Mathlib

namespace ProbeT

open Finset Nat

example (m : ℕ) : m.totient = ((Finset.Ico 1 (m + 1)).filter (fun i => Nat.Coprime i m)).card := by
  exact Nat.totient_eq_card_coprime m
example (m : ℕ) : m.totient = ((Finset.range (m + 1)).filter (fun i => Nat.Coprime i m)).card := by
  exact Nat.totient_eq_card_coprime m
example (m : ℕ) : m.totient = (Finset.filter (fun i => Nat.gcd i m = 1) (Finset.Ico 1 (m + 1))).card := by
  exact Nat.totient m
example (m i : ℕ) : Nat.Coprime i m ↔ Nat.gcd i m = 1 := by
  exact Nat.coprime_iff_gcd_eq_one
example (m i : ℕ) : Nat.Coprime i m ↔ Nat.gcd i m = 1 := by
  exact Nat.coprime_iff_gcd_eq_one.symm
example (m i : ℕ) : i.gcd m = 1 ↔ Nat.Coprime i m := by
  exact Nat.gcd_eq_one_iff_coprime
example (m : ℕ) (hm : 0 < m) : 0 < m.totient := by
  exact Nat.totient_pos.mpr hm
example (m : ℕ) : m.totient = ((Finset.Icc 1 m).filter (fun i => Nat.beq (Nat.gcd i m) 1)).card := by
  rw [Nat.totient_eq_card_coprime]

theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R1_H1_R2.H1 := by
  intro n h1 h2 h3
  trivial

end ProbeT
