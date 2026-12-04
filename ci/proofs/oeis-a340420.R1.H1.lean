import OMAReductions.R_oeis_a340420_R1
import Mathlib

/-!
Step `oeis-a340420.R1.H1`.

Finite verification by explicit witness tables. Each table chunk is certified by a single
`decide` over a small `Finset.Icc`; the witnesses are then assembled in term mode, so no
`decide` ever evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` of the statement
itself.
-/

namespace OMA.A340420

open Finset Nat
def wk0 : Nat -> Nat
  | 1 => 0
  | 2 => 1
  | 3 => 7
  | 4 => 2
  | 5 => 5
  | 6 => 8
  | 7 => 16
  | 8 => 3
  | 9 => 4
  | 10 => 6
  | 11 => 14
  | 12 => 9
  | 13 => 9
  | 14 => 17
  | 15 => 18
  | 16 => 4
  | 17 => 12
  | 18 => 5
  | 19 => 20
  | 20 => 7
  | 21 => 8
  | 22 => 15
  | 23 => 16
  | 24 => 10
  | 25 => 11
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 25, OMA.S_oeis_a340420.step^[wk0 m] m = 1 := by
  decide

theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 25) : ∃ k : ℕ, OMA.S_oeis_a340420.step^[k] n = 1 :=
  ⟨wk0 n, wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩
def wk1 : Nat -> Nat
  | 26 => 10
  | 27 => 11
  | 28 => 18
  | 29 => 18
  | 30 => 19
  | 31 => 19
  | 32 => 5
  | 33 => 6
  | 34 => 13
  | 35 => 14
  | 36 => 6
  | 37 => 21
  | 38 => 21
  | 39 => 22
  | 40 => 8
  | 41 => 22
  | 42 => 9
  | 43 => 9
  | 44 => 16
  | 45 => 17
  | 46 => 17
  | 47 => 17
  | 48 => 11
  | 49 => 12
  | 50 => 12
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok1 : ∀ m ∈ Finset.Icc 26 50, OMA.S_oeis_a340420.step^[wk1 m] m = 1 := by
  decide

theorem mk1 (n : ℕ) (hlo : 26 ≤ n) (hhi : n ≤ 50) : ∃ k : ℕ, OMA.S_oeis_a340420.step^[k] n = 1 :=
  ⟨wk1 n, wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩
def wk2 : Nat -> Nat
  | 51 => 13
  | 52 => 11
  | 53 => 11
  | 54 => 12
  | 55 => 13
  | 56 => 19
  | 57 => 20
  | 58 => 19
  | 59 => 32
  | 60 => 20
  | 61 => 20
  | 62 => 20
  | 63 => 21
  | 64 => 6
  | 65 => 7
  | 66 => 7
  | 67 => 27
  | 68 => 14
  | 69 => 15
  | 70 => 15
  | 71 => 15
  | 72 => 7
  | 73 => 16
  | 74 => 22
  | 75 => 23
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok2 : ∀ m ∈ Finset.Icc 51 75, OMA.S_oeis_a340420.step^[wk2 m] m = 1 := by
  decide

theorem mk2 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 75) : ∃ k : ℕ, OMA.S_oeis_a340420.step^[k] n = 1 :=
  ⟨wk2 n, wok2 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩
def wk3 : Nat -> Nat
  | 76 => 22
  | 77 => 23
  | 78 => 23
  | 79 => 36
  | 80 => 9
  | 81 => 10
  | 82 => 23
  | 83 => 24
  | 84 => 10
  | 85 => 11
  | 86 => 10
  | 87 => 11
  | 88 => 17
  | 89 => 30
  | 90 => 18
  | 91 => 19
  | 92 => 18
  | 93 => 19
  | 94 => 18
  | 95 => 19
  | 96 => 12
  | 97 => 19
  | 98 => 13
  | 99 => 14
  | 100 => 13
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok3 : ∀ m ∈ Finset.Icc 76 100, OMA.S_oeis_a340420.step^[wk3 m] m = 1 := by
  decide

theorem mk3 (n : ℕ) (hlo : 76 ≤ n) (hhi : n ≤ 100) : ∃ k : ℕ, OMA.S_oeis_a340420.step^[k] n = 1 :=
  ⟨wk3 n, wok3 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩

end OMA.A340420

open OMA.A340420

theorem OMA.solution : OMA.R_oeis_a340420_R1.H1 := by
  intro n h100 h1
  by_cases c0 : n ≤ 25
  · exact mk0 n (by omega) c0
  by_cases c1 : n ≤ 50
  · exact mk1 n (by omega) c1
  by_cases c2 : n ≤ 75
  · exact mk2 n (by omega) c2
  exact mk3 n (by omega) (by omega)
