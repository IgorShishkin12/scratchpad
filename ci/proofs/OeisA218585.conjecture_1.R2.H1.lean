import OMAReductions.R_OeisA218585_conjecture_1_R2
import Mathlib

/-!
Step `OeisA218585.conjecture_1.R2.H1`: every `2 <= n <= 100` except `n = 8` is a sum `x + y`
with `0 < x <= y` and `x^2 + x*y + y^2` prime.

The witness table `wx` is certified in two chunks by `decide`; `n = 8` is excluded by the
hypothesis `n != 8` of the step.
-/

namespace OMA.A218585

open Finset Nat

def wx : Nat -> Nat
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 3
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
  | _ => 1

theorem sum_pos {s : Finset Nat} {f : Nat -> Nat} (k : Nat) (hk : k ∈ s) (hf : 1 ≤ f k) :
    0 < ∑ i ∈ s, f i := by
  have h1 : f k ≤ ∑ i ∈ s, f i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
  omega

set_option maxRecDepth 400000 in
set_option maxHeartbeats 8000000 in
theorem wok1 : ∀ m ∈ Finset.Icc 2 7,
    wx m ∈ Finset.Icc 1 (m / 2) ∧
      Nat.Prime (wx m ^ 2 + wx m * (m - wx m) + (m - wx m) ^ 2) := by
  decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 8000000 in
theorem wok2 : ∀ m ∈ Finset.Icc 9 100,
    wx m ∈ Finset.Icc 1 (m / 2) ∧
      Nat.Prime (wx m ^ 2 + wx m * (m - wx m) + (m - wx m) ^ 2) := by
  decide

theorem wok_all : ∀ m ∈ Finset.Icc 2 100, m ≠ 8 →
    wx m ∈ Finset.Icc 1 (m / 2) ∧
      Nat.Prime (wx m ^ 2 + wx m * (m - wx m) + (m - wx m) ^ 2) := by
  intro m hm hne
  have hlo : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  have hhi : m ≤ 100 := (Finset.mem_Icc.mp hm).2
  first
    | exact wok1 m ⟨by omega, by omega⟩
    | exact wok2 m ⟨by omega, by omega⟩
    | exact absurd rfl hne

end OMA.A218585

open Finset Nat OMA.A218585

theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  intro n h2 h100 hne
  obtain ⟨hx, hp⟩ := wok_all n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hne
  have hone : 1 ≤ (if Nat.Prime (wx n ^ 2 + wx n * (n - wx n) + (n - wx n) ^ 2) then 1 else 0) := by
    rw [if_pos hp]
  have hle : 0 < ∑ x ∈ Finset.Icc 1 (n / 2),
      (if Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) then 1 else 0) :=
    sum_pos (wx n) hx hone
  have hsum : OeisA218585.a n = ∑ x ∈ Finset.Icc 1 (n / 2),
      (if Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) then 1 else 0) := rfl
  rw [hsum]
  exact hle
