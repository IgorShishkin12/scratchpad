import OMAReductions.R_OeisA218585_conjecture_1_R2
import Mathlib

/-!
Step `OeisA218585.conjecture_1.R2.H1`.

Finite verification by explicit witness tables. Each table chunk is certified by a single
`decide` over a small `Finset.Icc`; the witnesses are then assembled in term mode, so no
`decide` ever evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` of the statement
itself.
-/

namespace OMA.A218585

open Finset Nat
def wx0 : Nat -> Nat
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 3
  | _ => 0

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 2 7,
    wx0 m ∈ Finset.Icc 1 (m / 2) ∧
      Nat.Prime (wx0 m ^ 2 + wx0 m * (m - wx0 m) + (m - wx0 m) ^ 2) := by
  decide

theorem mk0 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 7) (hne : n ≠ 8) : 0 < OeisA218585.a n := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA218585.a n = ∑ x ∈ Finset.Icc 1 (n / 2),
      (if Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if Nat.Prime (wx0 n ^ 2 + wx0 n * (n - wx0 n) + (n - wx0 n) ^ 2) then 1 else 0) := by
    rw [if_pos hc.2]
  have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc.1
  omega
def wx1 : Nat -> Nat
  | 9 => 4
  | 10 => 3
  | 11 => 3
  | 12 => 5
  | 13 => 6
  | 14 => 5
  | 15 => 4
  | 16 => 7
  | 17 => 6
  | 18 => 1
  | 19 => 9
  | 20 => 3
  | 21 => 10
  | 22 => 9
  | 23 => 11
  | 24 => 11
  | 25 => 7
  | 26 => 9
  | 27 => 13
  | 28 => 9
  | 29 => 14
  | 30 => 11
  | 31 => 13
  | 32 => 15
  | 33 => 14
  | _ => 0

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok1 : ∀ m ∈ Finset.Icc 9 33,
    wx1 m ∈ Finset.Icc 1 (m / 2) ∧
      Nat.Prime (wx1 m ^ 2 + wx1 m * (m - wx1 m) + (m - wx1 m) ^ 2) := by
  decide

theorem mk1 (n : ℕ) (hlo : 9 ≤ n) (hhi : n ≤ 33) (hne : n ≠ 8) : 0 < OeisA218585.a n := by
  have hc := wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA218585.a n = ∑ x ∈ Finset.Icc 1 (n / 2),
      (if Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if Nat.Prime (wx1 n ^ 2 + wx1 n * (n - wx1 n) + (n - wx1 n) ^ 2) then 1 else 0) := by
    rw [if_pos hc.2]
  have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc.1
  omega
def wx2 : Nat -> Nat
  | 34 => 13
  | 35 => 17
  | 36 => 13
  | 37 => 16
  | 38 => 17
  | 39 => 16
  | 40 => 19
  | 41 => 15
  | 42 => 19
  | 43 => 18
  | 44 => 21
  | 45 => 19
  | 46 => 9
  | 47 => 23
  | 48 => 19
  | 49 => 24
  | 50 => 23
  | 51 => 25
  | 52 => 25
  | 53 => 24
  | 54 => 23
  | 55 => 27
  | 56 => 23
  | 57 => 28
  | 58 => 25
  | _ => 0

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok2 : ∀ m ∈ Finset.Icc 34 58,
    wx2 m ∈ Finset.Icc 1 (m / 2) ∧
      Nat.Prime (wx2 m ^ 2 + wx2 m * (m - wx2 m) + (m - wx2 m) ^ 2) := by
  decide

theorem mk2 (n : ℕ) (hlo : 34 ≤ n) (hhi : n ≤ 58) (hne : n ≠ 8) : 0 < OeisA218585.a n := by
  have hc := wok2 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA218585.a n = ∑ x ∈ Finset.Icc 1 (n / 2),
      (if Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if Nat.Prime (wx2 n ^ 2 + wx2 n * (n - wx2 n) + (n - wx2 n) ^ 2) then 1 else 0) := by
    rw [if_pos hc.2]
  have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc.1
  omega
def wx3 : Nat -> Nat
  | 59 => 27
  | 60 => 23
  | 61 => 30
  | 62 => 29
  | 63 => 25
  | 64 => 25
  | 65 => 32
  | 66 => 31
  | 67 => 31
  | 68 => 33
  | 69 => 34
  | 70 => 31
  | 71 => 32
  | 72 => 35
  | 73 => 34
  | 74 => 35
  | 75 => 37
  | 76 => 33
  | 77 => 38
  | 78 => 37
  | 79 => 33
  | 80 => 39
  | 81 => 37
  | 82 => 37
  | 83 => 41
  | _ => 0

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok3 : ∀ m ∈ Finset.Icc 59 83,
    wx3 m ∈ Finset.Icc 1 (m / 2) ∧
      Nat.Prime (wx3 m ^ 2 + wx3 m * (m - wx3 m) + (m - wx3 m) ^ 2) := by
  decide

theorem mk3 (n : ℕ) (hlo : 59 ≤ n) (hhi : n ≤ 83) (hne : n ≠ 8) : 0 < OeisA218585.a n := by
  have hc := wok3 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA218585.a n = ∑ x ∈ Finset.Icc 1 (n / 2),
      (if Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if Nat.Prime (wx3 n ^ 2 + wx3 n * (n - wx3 n) + (n - wx3 n) ^ 2) then 1 else 0) := by
    rw [if_pos hc.2]
  have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc.1
  omega
def wx4 : Nat -> Nat
  | 84 => 31
  | 85 => 42
  | 86 => 39
  | 87 => 41
  | 88 => 37
  | 89 => 41
  | 90 => 43
  | 91 => 45
  | 92 => 41
  | 93 => 40
  | 94 => 39
  | 95 => 44
  | 96 => 41
  | 97 => 48
  | 98 => 47
  | 99 => 49
  | 100 => 43
  | _ => 0

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok4 : ∀ m ∈ Finset.Icc 84 100,
    wx4 m ∈ Finset.Icc 1 (m / 2) ∧
      Nat.Prime (wx4 m ^ 2 + wx4 m * (m - wx4 m) + (m - wx4 m) ^ 2) := by
  decide

theorem mk4 (n : ℕ) (hlo : 84 ≤ n) (hhi : n ≤ 100) (hne : n ≠ 8) : 0 < OeisA218585.a n := by
  have hc := wok4 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA218585.a n = ∑ x ∈ Finset.Icc 1 (n / 2),
      (if Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if Nat.Prime (wx4 n ^ 2 + wx4 n * (n - wx4 n) + (n - wx4 n) ^ 2) then 1 else 0) := by
    rw [if_pos hc.2]
  have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc.1
  omega

end OMA.A218585

open OMA.A218585

theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  intro n h2 h100 hne
  rcases lt_trichotomy n 8 with h | h | h
  · exact mk0 n (by omega) (by omega) hne
  · exact absurd h hne
  · by_cases c1 : n ≤ 33
    · exact mk1 n (by omega) c1 hne
    by_cases c2 : n ≤ 58
    · exact mk2 n (by omega) c2 hne
    by_cases c3 : n ≤ 83
    · exact mk3 n (by omega) c3 hne
    exact mk4 n (by omega) (by omega) hne
