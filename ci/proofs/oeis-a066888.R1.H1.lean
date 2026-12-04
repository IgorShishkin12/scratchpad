import OMAReductions.R_oeis_a066888_R1
import Mathlib

/-!
Step `oeis-a066888.R1.H1`.

Finite verification by explicit witness tables. Each table chunk is certified by a single
`decide` over a small `Finset.Icc`; the witnesses are then assembled in term mode, so no
`decide` ever evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` of the statement
itself.
-/

namespace OMA.A066888

open Finset Nat
def wp0 : Nat -> Nat
  | 1 => 2
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 17
  | 6 => 23
  | 7 => 29
  | 8 => 37
  | 9 => 47
  | 10 => 59
  | 11 => 67
  | 12 => 79
  | 13 => 97
  | 14 => 107
  | 15 => 127
  | 16 => 137
  | 17 => 157
  | 18 => 173
  | 19 => 191
  | 20 => 211
  | _ => 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 20,
    m * (m + 1) / 2 < wp0 m ∧ wp0 m ≤ (m + 1) * (m + 2) / 2 ∧ Nat.Prime (wp0 m) := by
  decide

theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) : 0 < OMA.S_oeis_a066888.a n := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hmem : wp0 n ∈ (Finset.Ioc (OMA.S_oeis_a066888.T n) (OMA.S_oeis_a066888.T (n + 1))).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hc.1, hc.2.1⟩, hc.2.2⟩
  have hpos : 0 < ((Finset.Ioc (OMA.S_oeis_a066888.T n) (OMA.S_oeis_a066888.T (n + 1))).filter Nat.Prime).card :=
    Finset.card_pos.mpr ⟨wp0 n, hmem⟩
  have hsum : OMA.S_oeis_a066888.a n =
      ((Finset.Ioc (OMA.S_oeis_a066888.T n) (OMA.S_oeis_a066888.T (n + 1))).filter Nat.Prime).card := rfl
  rw [hsum]
  exact hpos
def wp1 : Nat -> Nat
  | 21 => 233
  | 22 => 257
  | 23 => 277
  | 24 => 307
  | 25 => 331
  | 26 => 353
  | 27 => 379
  | 28 => 409
  | 29 => 439
  | 30 => 467
  | 31 => 499
  | 32 => 541
  | 33 => 563
  | 34 => 599
  | 35 => 631
  | 36 => 673
  | 37 => 709
  | 38 => 743
  | 39 => 787
  | 40 => 821
  | _ => 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok1 : ∀ m ∈ Finset.Icc 21 40,
    m * (m + 1) / 2 < wp1 m ∧ wp1 m ≤ (m + 1) * (m + 2) / 2 ∧ Nat.Prime (wp1 m) := by
  decide

theorem mk1 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) : 0 < OMA.S_oeis_a066888.a n := by
  have hc := wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hmem : wp1 n ∈ (Finset.Ioc (OMA.S_oeis_a066888.T n) (OMA.S_oeis_a066888.T (n + 1))).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hc.1, hc.2.1⟩, hc.2.2⟩
  have hpos : 0 < ((Finset.Ioc (OMA.S_oeis_a066888.T n) (OMA.S_oeis_a066888.T (n + 1))).filter Nat.Prime).card :=
    Finset.card_pos.mpr ⟨wp1 n, hmem⟩
  have hsum : OMA.S_oeis_a066888.a n =
      ((Finset.Ioc (OMA.S_oeis_a066888.T n) (OMA.S_oeis_a066888.T (n + 1))).filter Nat.Prime).card := rfl
  rw [hsum]
  exact hpos

end OMA.A066888

open OMA.A066888

theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  intro n hn hpos
  by_cases c0 : n ≤ 20
  · exact mk0 n (by omega) c0
  exact mk1 n (by omega) (by omega)
