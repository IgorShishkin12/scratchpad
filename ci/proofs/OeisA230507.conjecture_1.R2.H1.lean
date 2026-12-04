import OMAReductions.R_OeisA230507_conjecture_1_R2
import Mathlib

/-!
Step `OeisA230507.conjecture_1.R2.H1`.

Finite verification by explicit witness tables. Each chunk of the table is certified by a
single `decide` over a small `Finset.Icc`, and the witnesses are then assembled in term
mode, so `decide` never evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` coming
from the statement itself.
-/

namespace OMA.A230507

open Finset Nat

def wx0 : Nat -> Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 1
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 5
  | 16 => 5
  | 17 => 5
  | 18 => 6
  | 19 => 5
  | 20 => 5
  | 21 => 6
  | 22 => 5
  | 23 => 5
  | 24 => 6
  | 25 => 5
  | 26 => 6
  | 27 => 9
  | _ => 1
def wy0 : Nat -> Nat
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 5
  | 12 => 5
  | 13 => 5
  | 14 => 6
  | 15 => 5
  | 16 => 5
  | 17 => 6
  | 18 => 6
  | 19 => 5
  | 20 => 6
  | 21 => 6
  | 22 => 6
  | 23 => 9
  | 24 => 9
  | 25 => 9
  | 26 => 9
  | 27 => 9
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 3 27,
    1 ≤ wx0 m ∧ wx0 m ≤ m / 3 ∧ wx0 m ≤ wy0 m ∧ wy0 m ≤ (m - wx0 m) / 2 ∧
      (2 * wx0 m + 1).Prime ∧ (2 * wx0 m ^ 3 + 1).Prime ∧
      (2 * wy0 m + 1).Prime ∧ (2 * wy0 m ^ 3 + 1).Prime ∧
      (2 * (m - wx0 m - wy0 m) + 1).Prime ∧ (2 * (m - wx0 m - wy0 m) ^ 3 + 1).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem mk0 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 27) : 0 < OeisA230507.a n := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA230507.a n = ∑ x ∈ Finset.Icc 1 (n / 3),
      ∑ y ∈ Finset.Icc x ((n - x) / 2),
        (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if (2 * wx0 n + 1).Prime ∧ (2 * wx0 n ^ 3 + 1).Prime ∧ (2 * wy0 n + 1).Prime ∧
        (2 * wy0 n ^ 3 + 1).Prime ∧ (2 * (n - wx0 n - wy0 n) + 1).Prime ∧
        (2 * (n - wx0 n - wy0 n) ^ 3 + 1).Prime then 1 else 0) := by
    rw [if_pos ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩]
  have hmem : wy0 n ∈ Finset.Icc (wx0 n) ((n - wx0 n) / 2) :=
    Finset.mem_Icc.mpr ⟨hc.2.2.1, hc.2.2.2.1⟩
  have hinner : (if (2 * wx0 n + 1).Prime ∧ (2 * wx0 n ^ 3 + 1).Prime ∧ (2 * wy0 n + 1).Prime ∧
        (2 * wy0 n ^ 3 + 1).Prime ∧ (2 * (n - wx0 n - wy0 n) + 1).Prime ∧
        (2 * (n - wx0 n - wy0 n) ^ 3 + 1).Prime then 1 else 0) ≤
      ∑ y ∈ Finset.Icc (wx0 n) ((n - wx0 n) / 2),
        (if (2 * wx0 n + 1).Prime ∧ (2 * wx0 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx0 n - y) + 1).Prime ∧
          (2 * (n - wx0 n - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum (f := fun y => if (2 * wx0 n + 1).Prime ∧ (2 * wx0 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx0 n - y) + 1).Prime ∧
          (2 * (n - wx0 n - y) ^ 3 + 1).Prime then 1 else 0)
      (fun _ _ => Nat.zero_le _) hmem
  have houter : (∑ y ∈ Finset.Icc (wx0 n) ((n - wx0 n) / 2),
        (if (2 * wx0 n + 1).Prime ∧ (2 * wx0 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx0 n - y) + 1).Prime ∧
          (2 * (n - wx0 n - y) ^ 3 + 1).Prime then 1 else 0)) ≤
      ∑ x ∈ Finset.Icc 1 (n / 3),
        ∑ y ∈ Finset.Icc x ((n - x) / 2),
          (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum
      (f := fun x => ∑ y ∈ Finset.Icc x ((n - x) / 2), (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hc.1, hc.2.1⟩)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans hone hinner) houter)

def wx1 : Nat -> Nat
  | 28 => 6
  | 29 => 9
  | 30 => 5
  | 31 => 9
  | 32 => 6
  | 33 => 11
  | 34 => 5
  | 35 => 6
  | 36 => 5
  | 37 => 6
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 11
  | 43 => 11
  | 44 => 9
  | 45 => 5
  | 46 => 6
  | 47 => 6
  | 48 => 11
  | 49 => 9
  | 50 => 9
  | 51 => 11
  | 52 => 11
  | _ => 1
def wy1 : Nat -> Nat
  | 28 => 11
  | 29 => 9
  | 30 => 5
  | 31 => 11
  | 32 => 6
  | 33 => 11
  | 34 => 9
  | 35 => 9
  | 36 => 11
  | 37 => 11
  | 38 => 9
  | 39 => 9
  | 40 => 11
  | 41 => 11
  | 42 => 11
  | 43 => 11
  | 44 => 9
  | 45 => 20
  | 46 => 20
  | 47 => 20
  | 48 => 11
  | 49 => 20
  | 50 => 20
  | 51 => 20
  | 52 => 20
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok1 : ∀ m ∈ Finset.Icc 28 52,
    1 ≤ wx1 m ∧ wx1 m ≤ m / 3 ∧ wx1 m ≤ wy1 m ∧ wy1 m ≤ (m - wx1 m) / 2 ∧
      (2 * wx1 m + 1).Prime ∧ (2 * wx1 m ^ 3 + 1).Prime ∧
      (2 * wy1 m + 1).Prime ∧ (2 * wy1 m ^ 3 + 1).Prime ∧
      (2 * (m - wx1 m - wy1 m) + 1).Prime ∧ (2 * (m - wx1 m - wy1 m) ^ 3 + 1).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem mk1 (n : ℕ) (hlo : 28 ≤ n) (hhi : n ≤ 52) : 0 < OeisA230507.a n := by
  have hc := wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA230507.a n = ∑ x ∈ Finset.Icc 1 (n / 3),
      ∑ y ∈ Finset.Icc x ((n - x) / 2),
        (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if (2 * wx1 n + 1).Prime ∧ (2 * wx1 n ^ 3 + 1).Prime ∧ (2 * wy1 n + 1).Prime ∧
        (2 * wy1 n ^ 3 + 1).Prime ∧ (2 * (n - wx1 n - wy1 n) + 1).Prime ∧
        (2 * (n - wx1 n - wy1 n) ^ 3 + 1).Prime then 1 else 0) := by
    rw [if_pos ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩]
  have hmem : wy1 n ∈ Finset.Icc (wx1 n) ((n - wx1 n) / 2) :=
    Finset.mem_Icc.mpr ⟨hc.2.2.1, hc.2.2.2.1⟩
  have hinner : (if (2 * wx1 n + 1).Prime ∧ (2 * wx1 n ^ 3 + 1).Prime ∧ (2 * wy1 n + 1).Prime ∧
        (2 * wy1 n ^ 3 + 1).Prime ∧ (2 * (n - wx1 n - wy1 n) + 1).Prime ∧
        (2 * (n - wx1 n - wy1 n) ^ 3 + 1).Prime then 1 else 0) ≤
      ∑ y ∈ Finset.Icc (wx1 n) ((n - wx1 n) / 2),
        (if (2 * wx1 n + 1).Prime ∧ (2 * wx1 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx1 n - y) + 1).Prime ∧
          (2 * (n - wx1 n - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum (f := fun y => if (2 * wx1 n + 1).Prime ∧ (2 * wx1 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx1 n - y) + 1).Prime ∧
          (2 * (n - wx1 n - y) ^ 3 + 1).Prime then 1 else 0)
      (fun _ _ => Nat.zero_le _) hmem
  have houter : (∑ y ∈ Finset.Icc (wx1 n) ((n - wx1 n) / 2),
        (if (2 * wx1 n + 1).Prime ∧ (2 * wx1 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx1 n - y) + 1).Prime ∧
          (2 * (n - wx1 n - y) ^ 3 + 1).Prime then 1 else 0)) ≤
      ∑ x ∈ Finset.Icc 1 (n / 3),
        ∑ y ∈ Finset.Icc x ((n - x) / 2),
          (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum
      (f := fun x => ∑ y ∈ Finset.Icc x ((n - x) / 2), (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hc.1, hc.2.1⟩)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans hone hinner) houter)

def wx2 : Nat -> Nat
  | 53 => 11
  | 54 => 5
  | 55 => 9
  | 56 => 9
  | 57 => 11
  | 58 => 11
  | 59 => 9
  | 60 => 20
  | 61 => 20
  | 62 => 20
  | 63 => 21
  | 64 => 9
  | 65 => 9
  | 66 => 20
  | 67 => 20
  | 68 => 21
  | 69 => 20
  | 70 => 20
  | 71 => 21
  | 72 => 20
  | 73 => 21
  | 74 => 9
  | 75 => 20
  | 76 => 21
  | 77 => 21
  | _ => 1
def wy2 : Nat -> Nat
  | 53 => 21
  | 54 => 20
  | 55 => 20
  | 56 => 21
  | 57 => 20
  | 58 => 21
  | 59 => 21
  | 60 => 20
  | 61 => 20
  | 62 => 21
  | 63 => 21
  | 64 => 26
  | 65 => 26
  | 66 => 20
  | 67 => 21
  | 68 => 21
  | 69 => 20
  | 70 => 21
  | 71 => 21
  | 72 => 26
  | 73 => 26
  | 74 => 30
  | 75 => 26
  | 76 => 26
  | 77 => 26
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok2 : ∀ m ∈ Finset.Icc 53 77,
    1 ≤ wx2 m ∧ wx2 m ≤ m / 3 ∧ wx2 m ≤ wy2 m ∧ wy2 m ≤ (m - wx2 m) / 2 ∧
      (2 * wx2 m + 1).Prime ∧ (2 * wx2 m ^ 3 + 1).Prime ∧
      (2 * wy2 m + 1).Prime ∧ (2 * wy2 m ^ 3 + 1).Prime ∧
      (2 * (m - wx2 m - wy2 m) + 1).Prime ∧ (2 * (m - wx2 m - wy2 m) ^ 3 + 1).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem mk2 (n : ℕ) (hlo : 53 ≤ n) (hhi : n ≤ 77) : 0 < OeisA230507.a n := by
  have hc := wok2 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA230507.a n = ∑ x ∈ Finset.Icc 1 (n / 3),
      ∑ y ∈ Finset.Icc x ((n - x) / 2),
        (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if (2 * wx2 n + 1).Prime ∧ (2 * wx2 n ^ 3 + 1).Prime ∧ (2 * wy2 n + 1).Prime ∧
        (2 * wy2 n ^ 3 + 1).Prime ∧ (2 * (n - wx2 n - wy2 n) + 1).Prime ∧
        (2 * (n - wx2 n - wy2 n) ^ 3 + 1).Prime then 1 else 0) := by
    rw [if_pos ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩]
  have hmem : wy2 n ∈ Finset.Icc (wx2 n) ((n - wx2 n) / 2) :=
    Finset.mem_Icc.mpr ⟨hc.2.2.1, hc.2.2.2.1⟩
  have hinner : (if (2 * wx2 n + 1).Prime ∧ (2 * wx2 n ^ 3 + 1).Prime ∧ (2 * wy2 n + 1).Prime ∧
        (2 * wy2 n ^ 3 + 1).Prime ∧ (2 * (n - wx2 n - wy2 n) + 1).Prime ∧
        (2 * (n - wx2 n - wy2 n) ^ 3 + 1).Prime then 1 else 0) ≤
      ∑ y ∈ Finset.Icc (wx2 n) ((n - wx2 n) / 2),
        (if (2 * wx2 n + 1).Prime ∧ (2 * wx2 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx2 n - y) + 1).Prime ∧
          (2 * (n - wx2 n - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum (f := fun y => if (2 * wx2 n + 1).Prime ∧ (2 * wx2 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx2 n - y) + 1).Prime ∧
          (2 * (n - wx2 n - y) ^ 3 + 1).Prime then 1 else 0)
      (fun _ _ => Nat.zero_le _) hmem
  have houter : (∑ y ∈ Finset.Icc (wx2 n) ((n - wx2 n) / 2),
        (if (2 * wx2 n + 1).Prime ∧ (2 * wx2 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx2 n - y) + 1).Prime ∧
          (2 * (n - wx2 n - y) ^ 3 + 1).Prime then 1 else 0)) ≤
      ∑ x ∈ Finset.Icc 1 (n / 3),
        ∑ y ∈ Finset.Icc x ((n - x) / 2),
          (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum
      (f := fun x => ∑ y ∈ Finset.Icc x ((n - x) / 2), (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hc.1, hc.2.1⟩)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans hone hinner) houter)

def wx3 : Nat -> Nat
  | 78 => 26
  | 79 => 21
  | 80 => 21
  | 81 => 26
  | 82 => 26
  | 83 => 9
  | 84 => 26
  | 85 => 26
  | 86 => 26
  | 87 => 29
  | 88 => 29
  | 89 => 29
  | 90 => 30
  | 91 => 26
  | 92 => 1
  | 93 => 29
  | 94 => 29
  | 95 => 30
  | 96 => 26
  | 97 => 9
  | 98 => 6
  | 99 => 29
  | 100 => 30
  | 101 => 6
  | 102 => 29
  | _ => 1
def wy3 : Nat -> Nat
  | 78 => 26
  | 79 => 29
  | 80 => 29
  | 81 => 26
  | 82 => 26
  | 83 => 30
  | 84 => 29
  | 85 => 29
  | 86 => 30
  | 87 => 29
  | 88 => 29
  | 89 => 30
  | 90 => 30
  | 91 => 30
  | 92 => 5
  | 93 => 29
  | 94 => 30
  | 95 => 30
  | 96 => 35
  | 97 => 44
  | 98 => 6
  | 99 => 35
  | 100 => 35
  | 101 => 9
  | 102 => 29
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok3 : ∀ m ∈ Finset.Icc 78 102,
    1 ≤ wx3 m ∧ wx3 m ≤ m / 3 ∧ wx3 m ≤ wy3 m ∧ wy3 m ≤ (m - wx3 m) / 2 ∧
      (2 * wx3 m + 1).Prime ∧ (2 * wx3 m ^ 3 + 1).Prime ∧
      (2 * wy3 m + 1).Prime ∧ (2 * wy3 m ^ 3 + 1).Prime ∧
      (2 * (m - wx3 m - wy3 m) + 1).Prime ∧ (2 * (m - wx3 m - wy3 m) ^ 3 + 1).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem mk3 (n : ℕ) (hlo : 78 ≤ n) (hhi : n ≤ 102) : 0 < OeisA230507.a n := by
  have hc := wok3 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA230507.a n = ∑ x ∈ Finset.Icc 1 (n / 3),
      ∑ y ∈ Finset.Icc x ((n - x) / 2),
        (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if (2 * wx3 n + 1).Prime ∧ (2 * wx3 n ^ 3 + 1).Prime ∧ (2 * wy3 n + 1).Prime ∧
        (2 * wy3 n ^ 3 + 1).Prime ∧ (2 * (n - wx3 n - wy3 n) + 1).Prime ∧
        (2 * (n - wx3 n - wy3 n) ^ 3 + 1).Prime then 1 else 0) := by
    rw [if_pos ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩]
  have hmem : wy3 n ∈ Finset.Icc (wx3 n) ((n - wx3 n) / 2) :=
    Finset.mem_Icc.mpr ⟨hc.2.2.1, hc.2.2.2.1⟩
  have hinner : (if (2 * wx3 n + 1).Prime ∧ (2 * wx3 n ^ 3 + 1).Prime ∧ (2 * wy3 n + 1).Prime ∧
        (2 * wy3 n ^ 3 + 1).Prime ∧ (2 * (n - wx3 n - wy3 n) + 1).Prime ∧
        (2 * (n - wx3 n - wy3 n) ^ 3 + 1).Prime then 1 else 0) ≤
      ∑ y ∈ Finset.Icc (wx3 n) ((n - wx3 n) / 2),
        (if (2 * wx3 n + 1).Prime ∧ (2 * wx3 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx3 n - y) + 1).Prime ∧
          (2 * (n - wx3 n - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum (f := fun y => if (2 * wx3 n + 1).Prime ∧ (2 * wx3 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx3 n - y) + 1).Prime ∧
          (2 * (n - wx3 n - y) ^ 3 + 1).Prime then 1 else 0)
      (fun _ _ => Nat.zero_le _) hmem
  have houter : (∑ y ∈ Finset.Icc (wx3 n) ((n - wx3 n) / 2),
        (if (2 * wx3 n + 1).Prime ∧ (2 * wx3 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx3 n - y) + 1).Prime ∧
          (2 * (n - wx3 n - y) ^ 3 + 1).Prime then 1 else 0)) ≤
      ∑ x ∈ Finset.Icc 1 (n / 3),
        ∑ y ∈ Finset.Icc x ((n - x) / 2),
          (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum
      (f := fun x => ∑ y ∈ Finset.Icc x ((n - x) / 2), (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hc.1, hc.2.1⟩)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans hone hinner) houter)

def wx4 : Nat -> Nat
  | 103 => 29
  | 104 => 30
  | 105 => 35
  | 106 => 9
  | 107 => 1
  | 108 => 29
  | 109 => 30
  | 110 => 6
  | 111 => 5
  | 112 => 6
  | 113 => 6
  | 114 => 35
  | 115 => 9
  | 116 => 9
  | 117 => 29
  | 118 => 30
  | 119 => 2
  | 120 => 5
  | 121 => 9
  | 122 => 6
  | 123 => 35
  | 124 => 9
  | 125 => 9
  | 126 => 20
  | 127 => 20
  | _ => 1
def wy4 : Nat -> Nat
  | 103 => 30
  | 104 => 30
  | 105 => 35
  | 106 => 11
  | 107 => 20
  | 108 => 35
  | 109 => 35
  | 110 => 9
  | 111 => 20
  | 112 => 20
  | 113 => 21
  | 114 => 35
  | 115 => 20
  | 116 => 21
  | 117 => 44
  | 118 => 44
  | 119 => 21
  | 120 => 29
  | 121 => 26
  | 122 => 30
  | 123 => 44
  | 124 => 29
  | 125 => 30
  | 126 => 20
  | 127 => 21
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok4 : ∀ m ∈ Finset.Icc 103 127,
    1 ≤ wx4 m ∧ wx4 m ≤ m / 3 ∧ wx4 m ≤ wy4 m ∧ wy4 m ≤ (m - wx4 m) / 2 ∧
      (2 * wx4 m + 1).Prime ∧ (2 * wx4 m ^ 3 + 1).Prime ∧
      (2 * wy4 m + 1).Prime ∧ (2 * wy4 m ^ 3 + 1).Prime ∧
      (2 * (m - wx4 m - wy4 m) + 1).Prime ∧ (2 * (m - wx4 m - wy4 m) ^ 3 + 1).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem mk4 (n : ℕ) (hlo : 103 ≤ n) (hhi : n ≤ 127) : 0 < OeisA230507.a n := by
  have hc := wok4 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA230507.a n = ∑ x ∈ Finset.Icc 1 (n / 3),
      ∑ y ∈ Finset.Icc x ((n - x) / 2),
        (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if (2 * wx4 n + 1).Prime ∧ (2 * wx4 n ^ 3 + 1).Prime ∧ (2 * wy4 n + 1).Prime ∧
        (2 * wy4 n ^ 3 + 1).Prime ∧ (2 * (n - wx4 n - wy4 n) + 1).Prime ∧
        (2 * (n - wx4 n - wy4 n) ^ 3 + 1).Prime then 1 else 0) := by
    rw [if_pos ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩]
  have hmem : wy4 n ∈ Finset.Icc (wx4 n) ((n - wx4 n) / 2) :=
    Finset.mem_Icc.mpr ⟨hc.2.2.1, hc.2.2.2.1⟩
  have hinner : (if (2 * wx4 n + 1).Prime ∧ (2 * wx4 n ^ 3 + 1).Prime ∧ (2 * wy4 n + 1).Prime ∧
        (2 * wy4 n ^ 3 + 1).Prime ∧ (2 * (n - wx4 n - wy4 n) + 1).Prime ∧
        (2 * (n - wx4 n - wy4 n) ^ 3 + 1).Prime then 1 else 0) ≤
      ∑ y ∈ Finset.Icc (wx4 n) ((n - wx4 n) / 2),
        (if (2 * wx4 n + 1).Prime ∧ (2 * wx4 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx4 n - y) + 1).Prime ∧
          (2 * (n - wx4 n - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum (f := fun y => if (2 * wx4 n + 1).Prime ∧ (2 * wx4 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx4 n - y) + 1).Prime ∧
          (2 * (n - wx4 n - y) ^ 3 + 1).Prime then 1 else 0)
      (fun _ _ => Nat.zero_le _) hmem
  have houter : (∑ y ∈ Finset.Icc (wx4 n) ((n - wx4 n) / 2),
        (if (2 * wx4 n + 1).Prime ∧ (2 * wx4 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx4 n - y) + 1).Prime ∧
          (2 * (n - wx4 n - y) ^ 3 + 1).Prime then 1 else 0)) ≤
      ∑ x ∈ Finset.Icc 1 (n / 3),
        ∑ y ∈ Finset.Icc x ((n - x) / 2),
          (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum
      (f := fun x => ∑ y ∈ Finset.Icc x ((n - x) / 2), (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hc.1, hc.2.1⟩)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans hone hinner) houter)

def wx5 : Nat -> Nat
  | 128 => 21
  | 129 => 5
  | 130 => 9
  | 131 => 1
  | 132 => 44
  | 133 => 21
  | 134 => 9
  | 135 => 20
  | 136 => 21
  | 137 => 21
  | 138 => 26
  | 139 => 9
  | 140 => 20
  | 141 => 26
  | 142 => 26
  | 143 => 21
  | 144 => 29
  | 145 => 29
  | 146 => 30
  | 147 => 26
  | 148 => 26
  | 149 => 21
  | 150 => 29
  | 151 => 30
  | 152 => 26
  | _ => 1
def wy5 : Nat -> Nat
  | 128 => 21
  | 129 => 29
  | 130 => 35
  | 131 => 44
  | 132 => 44
  | 133 => 26
  | 134 => 30
  | 135 => 29
  | 136 => 29
  | 137 => 30
  | 138 => 26
  | 139 => 44
  | 140 => 21
  | 141 => 29
  | 142 => 30
  | 143 => 26
  | 144 => 29
  | 145 => 30
  | 146 => 30
  | 147 => 35
  | 148 => 26
  | 149 => 29
  | 150 => 35
  | 151 => 35
  | 152 => 30
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok5 : ∀ m ∈ Finset.Icc 128 152,
    1 ≤ wx5 m ∧ wx5 m ≤ m / 3 ∧ wx5 m ≤ wy5 m ∧ wy5 m ≤ (m - wx5 m) / 2 ∧
      (2 * wx5 m + 1).Prime ∧ (2 * wx5 m ^ 3 + 1).Prime ∧
      (2 * wy5 m + 1).Prime ∧ (2 * wy5 m ^ 3 + 1).Prime ∧
      (2 * (m - wx5 m - wy5 m) + 1).Prime ∧ (2 * (m - wx5 m - wy5 m) ^ 3 + 1).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem mk5 (n : ℕ) (hlo : 128 ≤ n) (hhi : n ≤ 152) : 0 < OeisA230507.a n := by
  have hc := wok5 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA230507.a n = ∑ x ∈ Finset.Icc 1 (n / 3),
      ∑ y ∈ Finset.Icc x ((n - x) / 2),
        (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if (2 * wx5 n + 1).Prime ∧ (2 * wx5 n ^ 3 + 1).Prime ∧ (2 * wy5 n + 1).Prime ∧
        (2 * wy5 n ^ 3 + 1).Prime ∧ (2 * (n - wx5 n - wy5 n) + 1).Prime ∧
        (2 * (n - wx5 n - wy5 n) ^ 3 + 1).Prime then 1 else 0) := by
    rw [if_pos ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩]
  have hmem : wy5 n ∈ Finset.Icc (wx5 n) ((n - wx5 n) / 2) :=
    Finset.mem_Icc.mpr ⟨hc.2.2.1, hc.2.2.2.1⟩
  have hinner : (if (2 * wx5 n + 1).Prime ∧ (2 * wx5 n ^ 3 + 1).Prime ∧ (2 * wy5 n + 1).Prime ∧
        (2 * wy5 n ^ 3 + 1).Prime ∧ (2 * (n - wx5 n - wy5 n) + 1).Prime ∧
        (2 * (n - wx5 n - wy5 n) ^ 3 + 1).Prime then 1 else 0) ≤
      ∑ y ∈ Finset.Icc (wx5 n) ((n - wx5 n) / 2),
        (if (2 * wx5 n + 1).Prime ∧ (2 * wx5 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx5 n - y) + 1).Prime ∧
          (2 * (n - wx5 n - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum (f := fun y => if (2 * wx5 n + 1).Prime ∧ (2 * wx5 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx5 n - y) + 1).Prime ∧
          (2 * (n - wx5 n - y) ^ 3 + 1).Prime then 1 else 0)
      (fun _ _ => Nat.zero_le _) hmem
  have houter : (∑ y ∈ Finset.Icc (wx5 n) ((n - wx5 n) / 2),
        (if (2 * wx5 n + 1).Prime ∧ (2 * wx5 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx5 n - y) + 1).Prime ∧
          (2 * (n - wx5 n - y) ^ 3 + 1).Prime then 1 else 0)) ≤
      ∑ x ∈ Finset.Icc 1 (n / 3),
        ∑ y ∈ Finset.Icc x ((n - x) / 2),
          (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum
      (f := fun x => ∑ y ∈ Finset.Icc x ((n - x) / 2), (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hc.1, hc.2.1⟩)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans hone hinner) houter)

def wx6 : Nat -> Nat
  | 153 => 29
  | 154 => 29
  | 155 => 30
  | 156 => 35
  | 157 => 26
  | 158 => 29
  | 159 => 29
  | 160 => 30
  | 161 => 30
  | 162 => 21
  | 163 => 29
  | 164 => 30
  | 165 => 35
  | 166 => 35
  | 167 => 26
  | 168 => 29
  | 169 => 30
  | 170 => 30
  | 171 => 30
  | 172 => 29
  | 173 => 30
  | 174 => 44
  | 175 => 35
  | 176 => 30
  | 177 => 5
  | _ => 1
def wy6 : Nat -> Nat
  | 153 => 29
  | 154 => 30
  | 155 => 30
  | 156 => 35
  | 157 => 35
  | 158 => 30
  | 159 => 44
  | 160 => 44
  | 161 => 35
  | 162 => 30
  | 163 => 35
  | 164 => 35
  | 165 => 44
  | 166 => 35
  | 167 => 30
  | 168 => 44
  | 169 => 44
  | 170 => 44
  | 171 => 30
  | 172 => 44
  | 173 => 44
  | 174 => 44
  | 175 => 44
  | 176 => 35
  | 177 => 86
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok6 : ∀ m ∈ Finset.Icc 153 177,
    1 ≤ wx6 m ∧ wx6 m ≤ m / 3 ∧ wx6 m ≤ wy6 m ∧ wy6 m ≤ (m - wx6 m) / 2 ∧
      (2 * wx6 m + 1).Prime ∧ (2 * wx6 m ^ 3 + 1).Prime ∧
      (2 * wy6 m + 1).Prime ∧ (2 * wy6 m ^ 3 + 1).Prime ∧
      (2 * (m - wx6 m - wy6 m) + 1).Prime ∧ (2 * (m - wx6 m - wy6 m) ^ 3 + 1).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem mk6 (n : ℕ) (hlo : 153 ≤ n) (hhi : n ≤ 177) : 0 < OeisA230507.a n := by
  have hc := wok6 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA230507.a n = ∑ x ∈ Finset.Icc 1 (n / 3),
      ∑ y ∈ Finset.Icc x ((n - x) / 2),
        (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if (2 * wx6 n + 1).Prime ∧ (2 * wx6 n ^ 3 + 1).Prime ∧ (2 * wy6 n + 1).Prime ∧
        (2 * wy6 n ^ 3 + 1).Prime ∧ (2 * (n - wx6 n - wy6 n) + 1).Prime ∧
        (2 * (n - wx6 n - wy6 n) ^ 3 + 1).Prime then 1 else 0) := by
    rw [if_pos ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩]
  have hmem : wy6 n ∈ Finset.Icc (wx6 n) ((n - wx6 n) / 2) :=
    Finset.mem_Icc.mpr ⟨hc.2.2.1, hc.2.2.2.1⟩
  have hinner : (if (2 * wx6 n + 1).Prime ∧ (2 * wx6 n ^ 3 + 1).Prime ∧ (2 * wy6 n + 1).Prime ∧
        (2 * wy6 n ^ 3 + 1).Prime ∧ (2 * (n - wx6 n - wy6 n) + 1).Prime ∧
        (2 * (n - wx6 n - wy6 n) ^ 3 + 1).Prime then 1 else 0) ≤
      ∑ y ∈ Finset.Icc (wx6 n) ((n - wx6 n) / 2),
        (if (2 * wx6 n + 1).Prime ∧ (2 * wx6 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx6 n - y) + 1).Prime ∧
          (2 * (n - wx6 n - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum (f := fun y => if (2 * wx6 n + 1).Prime ∧ (2 * wx6 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx6 n - y) + 1).Prime ∧
          (2 * (n - wx6 n - y) ^ 3 + 1).Prime then 1 else 0)
      (fun _ _ => Nat.zero_le _) hmem
  have houter : (∑ y ∈ Finset.Icc (wx6 n) ((n - wx6 n) / 2),
        (if (2 * wx6 n + 1).Prime ∧ (2 * wx6 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx6 n - y) + 1).Prime ∧
          (2 * (n - wx6 n - y) ^ 3 + 1).Prime then 1 else 0)) ≤
      ∑ x ∈ Finset.Icc 1 (n / 3),
        ∑ y ∈ Finset.Icc x ((n - x) / 2),
          (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum
      (f := fun x => ∑ y ∈ Finset.Icc x ((n - x) / 2), (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hc.1, hc.2.1⟩)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans hone hinner) houter)

def wx7 : Nat -> Nat
  | 178 => 35
  | 179 => 29
  | 180 => 30
  | 181 => 35
  | 182 => 1
  | 183 => 44
  | 184 => 44
  | 185 => 30
  | 186 => 5
  | 187 => 44
  | 188 => 6
  | 189 => 26
  | 190 => 35
  | 191 => 9
  | 192 => 20
  | 193 => 21
  | 194 => 30
  | 195 => 5
  | 196 => 11
  | 197 => 6
  | 198 => 26
  | 199 => 44
  | 200 => 9
  | _ => 1
def wy7 : Nat -> Nat
  | 178 => 44
  | 179 => 30
  | 180 => 30
  | 181 => 35
  | 182 => 86
  | 183 => 44
  | 184 => 44
  | 185 => 44
  | 186 => 86
  | 187 => 44
  | 188 => 86
  | 189 => 29
  | 190 => 44
  | 191 => 86
  | 192 => 86
  | 193 => 86
  | 194 => 44
  | 195 => 95
  | 196 => 86
  | 197 => 95
  | 198 => 86
  | 199 => 44
  | 200 => 95
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok7 : ∀ m ∈ Finset.Icc 178 200,
    1 ≤ wx7 m ∧ wx7 m ≤ m / 3 ∧ wx7 m ≤ wy7 m ∧ wy7 m ≤ (m - wx7 m) / 2 ∧
      (2 * wx7 m + 1).Prime ∧ (2 * wx7 m ^ 3 + 1).Prime ∧
      (2 * wy7 m + 1).Prime ∧ (2 * wy7 m ^ 3 + 1).Prime ∧
      (2 * (m - wx7 m - wy7 m) + 1).Prime ∧ (2 * (m - wx7 m - wy7 m) ^ 3 + 1).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem mk7 (n : ℕ) (hlo : 178 ≤ n) (hhi : n ≤ 200) : 0 < OeisA230507.a n := by
  have hc := wok7 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hsum : OeisA230507.a n = ∑ x ∈ Finset.Icc 1 (n / 3),
      ∑ y ∈ Finset.Icc x ((n - x) / 2),
        (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) := rfl
  rw [hsum]
  have hone : 1 ≤ (if (2 * wx7 n + 1).Prime ∧ (2 * wx7 n ^ 3 + 1).Prime ∧ (2 * wy7 n + 1).Prime ∧
        (2 * wy7 n ^ 3 + 1).Prime ∧ (2 * (n - wx7 n - wy7 n) + 1).Prime ∧
        (2 * (n - wx7 n - wy7 n) ^ 3 + 1).Prime then 1 else 0) := by
    rw [if_pos ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩]
  have hmem : wy7 n ∈ Finset.Icc (wx7 n) ((n - wx7 n) / 2) :=
    Finset.mem_Icc.mpr ⟨hc.2.2.1, hc.2.2.2.1⟩
  have hinner : (if (2 * wx7 n + 1).Prime ∧ (2 * wx7 n ^ 3 + 1).Prime ∧ (2 * wy7 n + 1).Prime ∧
        (2 * wy7 n ^ 3 + 1).Prime ∧ (2 * (n - wx7 n - wy7 n) + 1).Prime ∧
        (2 * (n - wx7 n - wy7 n) ^ 3 + 1).Prime then 1 else 0) ≤
      ∑ y ∈ Finset.Icc (wx7 n) ((n - wx7 n) / 2),
        (if (2 * wx7 n + 1).Prime ∧ (2 * wx7 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx7 n - y) + 1).Prime ∧
          (2 * (n - wx7 n - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum (f := fun y => if (2 * wx7 n + 1).Prime ∧ (2 * wx7 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx7 n - y) + 1).Prime ∧
          (2 * (n - wx7 n - y) ^ 3 + 1).Prime then 1 else 0)
      (fun _ _ => Nat.zero_le _) hmem
  have houter : (∑ y ∈ Finset.Icc (wx7 n) ((n - wx7 n) / 2),
        (if (2 * wx7 n + 1).Prime ∧ (2 * wx7 n ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - wx7 n - y) + 1).Prime ∧
          (2 * (n - wx7 n - y) ^ 3 + 1).Prime then 1 else 0)) ≤
      ∑ x ∈ Finset.Icc 1 (n / 3),
        ∑ y ∈ Finset.Icc x ((n - x) / 2),
          (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0) :=
    Finset.single_le_sum
      (f := fun x => ∑ y ∈ Finset.Icc x ((n - x) / 2), (if (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime ∧ (2 * y + 1).Prime ∧
          (2 * y ^ 3 + 1).Prime ∧ (2 * (n - x - y) + 1).Prime ∧
          (2 * (n - x - y) ^ 3 + 1).Prime then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hc.1, hc.2.1⟩)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans hone hinner) houter)

end OMA.A230507

open OMA.A230507

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_OeisA230507_conjecture_1_R2.H1 := by
  intro n h2 h200
  by_cases c0 : n ≤ 27
  · exact mk0 n (by omega) c0
  by_cases c1 : n ≤ 52
  · exact mk1 n (by omega) c1
  by_cases c2 : n ≤ 77
  · exact mk2 n (by omega) c2
  by_cases c3 : n ≤ 102
  · exact mk3 n (by omega) c3
  by_cases c4 : n ≤ 127
  · exact mk4 n (by omega) c4
  by_cases c5 : n ≤ 152
  · exact mk5 n (by omega) c5
  by_cases c6 : n ≤ 177
  · exact mk6 n (by omega) c6
  exact mk7 n (by omega) (by omega)
