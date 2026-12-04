import OMAReductions.R_mo_258197_R1
import Mathlib

/-!
Step `mo-258197.R1.H1`.

Finite verification by explicit witness tables. Each chunk of the table is certified by a
single `decide` over a small `Finset.Icc`, and the witnesses are then assembled in term
mode, so `decide` never evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` coming
from the statement itself.
-/

namespace OMA.Mo258197

open Finset Nat

def wi0 : Nat -> Nat
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 0
  | 8 => 1
  | 9 => 0
  | 10 => 3
  | 11 => 1
  | 12 => 2
  | 13 => 0
  | 14 => 4
  | 15 => 0
  | 16 => 0
  | 17 => 2
  | 18 => 0
  | 19 => 2
  | 20 => 1
  | 21 => 0
  | 22 => 0
  | 23 => 1
  | 24 => 2
  | 25 => 0
  | 26 => 1
  | _ => 0
def wj0 : Nat -> Nat
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 4
  | 6 => 3
  | 7 => 2
  | 8 => 2
  | 9 => 3
  | 10 => 5
  | 11 => 8
  | 12 => 3
  | 13 => 3
  | 14 => 5
  | 15 => 6
  | 16 => 5
  | 17 => 4
  | 18 => 2
  | 19 => 3
  | 20 => 4
  | 21 => 5
  | 22 => 2
  | 23 => 7
  | 24 => 5
  | 25 => 3
  | 26 => 4
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 2 26,
    wi0 m < m ∧ wj0 m < m ∧ wi0 m ≠ wj0 m ∧
      (m ^ 2 - m + 1 + 2 * wi0 m).Prime ∧ (m ^ 2 - m + 1 + 2 * wj0 m).Prime := by
  decide

theorem mk0 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 26) :
    2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hmem1 : wi0 n ∈ (Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc.1, hc.2.2.2.1⟩
  have hmem2 : wj0 n ∈ (Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc.2.1, hc.2.2.2.2⟩
  have h1 : 1 < ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card :=
    Finset.one_lt_card.mpr ⟨wi0 n, hmem1, wj0 n, hmem2, hc.2.2.1⟩
  omega

def wi1 : Nat -> Nat
  | 27 => 3
  | 28 => 0
  | 29 => 4
  | 30 => 3
  | 31 => 3
  | 32 => 2
  | 33 => 2
  | 34 => 0
  | 35 => 1
  | 36 => 8
  | 37 => 14
  | 38 => 1
  | 39 => 0
  | 40 => 3
  | 41 => 8
  | 42 => 0
  | 43 => 2
  | 44 => 4
  | 45 => 3
  | 46 => 5
  | 47 => 8
  | 48 => 5
  | 49 => 2
  | 50 => 4
  | 51 => 0
  | _ => 0
def wj1 : Nat -> Nat
  | 27 => 8
  | 28 => 2
  | 29 => 5
  | 30 => 5
  | 31 => 5
  | 32 => 8
  | 33 => 3
  | 34 => 3
  | 35 => 5
  | 36 => 9
  | 37 => 17
  | 38 => 8
  | 39 => 2
  | 40 => 5
  | 41 => 11
  | 42 => 5
  | 43 => 8
  | 44 => 7
  | 45 => 6
  | 46 => 6
  | 47 => 20
  | 48 => 6
  | 49 => 9
  | 50 => 8
  | 51 => 3
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok1 : ∀ m ∈ Finset.Icc 27 51,
    wi1 m < m ∧ wj1 m < m ∧ wi1 m ≠ wj1 m ∧
      (m ^ 2 - m + 1 + 2 * wi1 m).Prime ∧ (m ^ 2 - m + 1 + 2 * wj1 m).Prime := by
  decide

theorem mk1 (n : ℕ) (hlo : 27 ≤ n) (hhi : n ≤ 51) :
    2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card := by
  have hc := wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hmem1 : wi1 n ∈ (Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc.1, hc.2.2.2.1⟩
  have hmem2 : wj1 n ∈ (Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc.2.1, hc.2.2.2.2⟩
  have h1 : 1 < ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card :=
    Finset.one_lt_card.mpr ⟨wi1 n, hmem1, wj1 n, hmem2, hc.2.2.1⟩
  omega

def wi2 : Nat -> Nat
  | 52 => 2
  | 53 => 5
  | 54 => 8
  | 55 => 0
  | 56 => 1
  | 57 => 5
  | 58 => 0
  | 59 => 5
  | 60 => 0
  | 61 => 5
  | 62 => 5
  | 63 => 0
  | 64 => 8
  | 65 => 8
  | 66 => 3
  | 67 => 0
  | 68 => 2
  | 69 => 5
  | 70 => 0
  | 71 => 1
  | 72 => 0
  | 73 => 2
  | 74 => 2
  | 75 => 3
  | 76 => 0
  | _ => 0
def wj2 : Nat -> Nat
  | 52 => 3
  | 53 => 10
  | 54 => 12
  | 55 => 14
  | 56 => 4
  | 57 => 8
  | 58 => 3
  | 59 => 13
  | 60 => 3
  | 61 => 6
  | 62 => 7
  | 63 => 2
  | 64 => 9
  | 65 => 20
  | 66 => 18
  | 67 => 9
  | 68 => 5
  | 69 => 14
  | 70 => 15
  | 71 => 8
  | 72 => 3
  | 73 => 8
  | 74 => 5
  | 75 => 6
  | 76 => 5
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok2 : ∀ m ∈ Finset.Icc 52 76,
    wi2 m < m ∧ wj2 m < m ∧ wi2 m ≠ wj2 m ∧
      (m ^ 2 - m + 1 + 2 * wi2 m).Prime ∧ (m ^ 2 - m + 1 + 2 * wj2 m).Prime := by
  decide

theorem mk2 (n : ℕ) (hlo : 52 ≤ n) (hhi : n ≤ 76) :
    2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card := by
  have hc := wok2 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hmem1 : wi2 n ∈ (Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc.1, hc.2.2.2.1⟩
  have hmem2 : wj2 n ∈ (Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc.2.1, hc.2.2.2.2⟩
  have h1 : 1 < ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card :=
    Finset.one_lt_card.mpr ⟨wi2 n, hmem1, wj2 n, hmem2, hc.2.2.1⟩
  omega

def wi3 : Nat -> Nat
  | 77 => 2
  | 78 => 0
  | 79 => 0
  | 80 => 1
  | 81 => 0
  | 82 => 5
  | 83 => 8
  | 84 => 2
  | 85 => 5
  | 86 => 5
  | 87 => 2
  | 88 => 6
  | 89 => 4
  | 90 => 0
  | 91 => 0
  | 92 => 2
  | 93 => 3
  | 94 => 2
  | 95 => 1
  | 96 => 3
  | 97 => 3
  | 98 => 2
  | 99 => 8
  | 100 => 0
  | _ => 0
def wj3 : Nat -> Nat
  | 77 => 4
  | 78 => 2
  | 79 => 5
  | 80 => 4
  | 81 => 5
  | 82 => 8
  | 83 => 10
  | 84 => 5
  | 85 => 9
  | 86 => 10
  | 87 => 3
  | 88 => 8
  | 89 => 10
  | 90 => 3
  | 91 => 9
  | 92 => 7
  | 93 => 8
  | 94 => 5
  | 95 => 5
  | 96 => 6
  | 97 => 5
  | 98 => 7
  | 99 => 9
  | 100 => 3
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok3 : ∀ m ∈ Finset.Icc 77 100,
    wi3 m < m ∧ wj3 m < m ∧ wi3 m ≠ wj3 m ∧
      (m ^ 2 - m + 1 + 2 * wi3 m).Prime ∧ (m ^ 2 - m + 1 + 2 * wj3 m).Prime := by
  decide

theorem mk3 (n : ℕ) (hlo : 77 ≤ n) (hhi : n ≤ 100) :
    2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card := by
  have hc := wok3 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hmem1 : wi3 n ∈ (Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc.1, hc.2.2.2.1⟩
  have hmem2 : wj3 n ∈ (Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc.2.1, hc.2.2.2.2⟩
  have h1 : 1 < ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card :=
    Finset.one_lt_card.mpr ⟨wi3 n, hmem1, wj3 n, hmem2, hc.2.2.1⟩
  omega

end OMA.Mo258197

open OMA.Mo258197

theorem OMA.solution : OMA.R_mo_258197_R1.H1 := by
  intro n h2 h100
  by_cases c0 : n ≤ 26
  · exact mk0 n (by omega) c0
  by_cases c1 : n ≤ 51
  · exact mk1 n (by omega) c1
  by_cases c2 : n ≤ 76
  · exact mk2 n (by omega) c2
  exact mk3 n (by omega) (by omega)
