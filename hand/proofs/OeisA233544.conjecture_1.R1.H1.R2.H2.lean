import OMAReductions.R_OeisA233544_conjecture_1_R1_H1_R2
import Mathlib

namespace ProbeF

open Finset Nat

example (s : Finset ℕ) (p : ℕ → Bool) :
    ∑ i ∈ s, (if p i then 1 else 0) = (s.filter (fun i => p i)).card := by
  exact Finset.sum_boole (p := p)
example (s : Finset ℕ) (p : ℕ → Bool) :
    (s.filter (fun i => p i)).card = ∑ i ∈ s, (if p i then 1 else 0) := by
  exact (Finset.sum_boole (p := p)).symm
example (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, (if p i then 1 else 0) := by
  exact Finset.card_eq_sum_ones (p := p)
example (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) (ha : a ∈ s) :
    f a ≤ ∑ i ∈ s, f i := by
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
example (s t : Finset ℕ) (h : s ⊆ t) : s.card ≤ t.card := by
  exact Finset.card_le_card h
example (x b : ℕ) : b ∈ List.range' 2 (x - 2) ↔ 2 ≤ b ∧ b < x - 2 + 2 := by
  exact List.mem_range'
example (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ s, f i ≤ 1) : ∑ i ∈ s, f i ≤ s.card := by
  exact Finset.sum_le_card_nsmul s f 1 hf
example (n : ℕ) (h : n ∈ Finset.Icc 2 5) : True := by
  interval_cases n
  all_goals trivial

theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R1_H1_R2.H2 := by
  intro n h1 h2 h3
  trivial

end ProbeF
