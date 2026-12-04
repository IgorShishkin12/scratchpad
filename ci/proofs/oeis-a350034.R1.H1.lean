import OMAReductions.R_oeis_a350034_R1
import Mathlib

/-!
Step `oeis-a350034.R1.H1`.

Finite verification by explicit witness tables. Each table chunk is certified by a single
`decide` over a small `Finset.Icc`; the witnesses are then assembled in term mode, so no
`decide` ever evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` of the statement
itself.
-/

namespace OMA.A350034

open Finset Nat
def wk0 : Nat -> Nat
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 11
  | 6 => 1
  | 7 => 3
  | 8 => 3
  | 9 => 2
  | 10 => 12
  | 11 => 7
  | 12 => 2
  | 13 => 9
  | 14 => 4
  | 15 => 12
  | 16 => 4
  | 17 => 6
  | 18 => 2
  | 19 => 6
  | 20 => 13
  | 21 => 4
  | 22 => 8
  | 23 => 16
  | 24 => 3
  | 25 => 6
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 25, OMA.S_oeis_a350034.a^[wk0 m] m = 1 := by
  decide

theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 25) : ∃ k : ℕ, OMA.S_oeis_a350034.a^[k] n = 1 :=
  ⟨wk0 n, wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩
def wk1 : Nat -> Nat
  | 26 => 10
  | 27 => 3
  | 28 => 5
  | 29 => 13
  | 30 => 12
  | 31 => 12
  | 32 => 5
  | 33 => 8
  | 34 => 7
  | 35 => 12
  | 36 => 2
  | 37 => 14
  | 38 => 7
  | 39 => 10
  | 40 => 14
  | 41 => 9
  | 42 => 4
  | 43 => 4
  | 44 => 9
  | 45 => 13
  | 46 => 17
  | 47 => 21
  | 48 => 4
  | 49 => 11
  | 50 => 7
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok1 : ∀ m ∈ Finset.Icc 26 50, OMA.S_oeis_a350034.a^[wk1 m] m = 1 := by
  decide

theorem mk1 (n : ℕ) (hlo : 26 ≤ n) (hhi : n ≤ 50) : ∃ k : ℕ, OMA.S_oeis_a350034.a^[k] n = 1 :=
  ⟨wk1 n, wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩
def wk2 : Nat -> Nat
  | 51 => 7
  | 52 => 11
  | 53 => 19
  | 54 => 3
  | 55 => 19
  | 56 => 6
  | 57 => 7
  | 58 => 14
  | 59 => 18
  | 60 => 13
  | 61 => 9
  | 62 => 13
  | 63 => 5
  | 64 => 6
  | 65 => 13
  | 66 => 8
  | 67 => 8
  | 68 => 8
  | 69 => 17
  | 70 => 13
  | 71 => 20
  | 72 => 3
  | 73 => 11
  | 74 => 15
  | 75 => 7
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok2 : ∀ m ∈ Finset.Icc 51 75, OMA.S_oeis_a350034.a^[wk2 m] m = 1 := by
  decide

theorem mk2 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 75) : ∃ k : ℕ, OMA.S_oeis_a350034.a^[k] n = 1 :=
  ⟨wk2 n, wok2 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩
def wk3 : Nat -> Nat
  | 76 => 8
  | 77 => 15
  | 78 => 10
  | 79 => 10
  | 80 => 15
  | 81 => 4
  | 82 => 10
  | 83 => 15
  | 84 => 5
  | 85 => 22
  | 86 => 5
  | 87 => 14
  | 88 => 10
  | 89 => 17
  | 90 => 13
  | 91 => 10
  | 92 => 18
  | 93 => 13
  | 94 => 22
  | 95 => 45
  | 96 => 5
  | 97 => 6
  | 98 => 12
  | 99 => 9
  | 100 => 8
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok3 : ∀ m ∈ Finset.Icc 76 100, OMA.S_oeis_a350034.a^[wk3 m] m = 1 := by
  decide

theorem mk3 (n : ℕ) (hlo : 76 ≤ n) (hhi : n ≤ 100) : ∃ k : ℕ, OMA.S_oeis_a350034.a^[k] n = 1 :=
  ⟨wk3 n, wok3 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩

end OMA.A350034

open OMA.A350034

theorem OMA.solution : OMA.R_oeis_a350034_R1.H1 := by
  intro n h100 h1
  by_cases c0 : n ≤ 25
  · exact mk0 n (by omega) c0
  by_cases c1 : n ≤ 50
  · exact mk1 n (by omega) c1
  by_cases c2 : n ≤ 75
  · exact mk2 n (by omega) c2
  exact mk3 n (by omega) (by omega)
