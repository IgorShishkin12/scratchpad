import OMAReductions.R_OeisA238568_conjecture_3_R2
import Mathlib

/-!
Step `OeisA238568.conjecture_3.R2.H1`: every `6 < n <= 100` has `0 < k < n` with
`n^2 + primeCounting (k*n) - 1` prime.

The table `kw` supplies the smallest such `k`; the primality of `n^2 + primeCounting (k*n) - 1`
is checked by `decide` in chunks of three values, since `primeCounting` itself is a filter over
an interval of length `k*n`.

-/

namespace OMA.A238568c3

open Finset Nat

def kw : Nat -> Nat
  | 7 => 5
  | 8 => 1
  | 9 => 3
  | 10 => 1
  | 11 => 3
  | 12 => 6
  | 13 => 10
  | 14 => 4
  | 15 => 4
  | 16 => 5
  | 17 => 4
  | 18 => 5
  | 19 => 12
  | 20 => 4
  | 21 => 4
  | 22 => 1
  | 23 => 3
  | 24 => 4
  | 25 => 6
  | 26 => 12
  | 27 => 16
  | 28 => 7
  | 29 => 3
  | 30 => 4
  | 31 => 1
  | 32 => 11
  | 33 => 16
  | 34 => 3
  | 35 => 7
  | 36 => 9
  | 37 => 7
  | 38 => 7
  | 39 => 6
  | 40 => 2
  | 41 => 1
  | 42 => 15
  | 43 => 2
  | 44 => 1
  | 45 => 6
  | 46 => 1
  | 47 => 12
  | 48 => 13
  | 49 => 8
  | 50 => 13
  | 51 => 7
  | 52 => 4
  | 53 => 14
  | 54 => 11
  | 55 => 8
  | 56 => 8
  | 57 => 24
  | 58 => 4
  | 59 => 8
  | 60 => 6
  | 61 => 9
  | 62 => 15
  | 63 => 11
  | 64 => 24
  | 65 => 17
  | 66 => 1
  | 67 => 1
  | 68 => 5
  | 69 => 2
  | 70 => 2
  | 71 => 3
  | 72 => 7
  | 73 => 17
  | 74 => 16
  | 75 => 2
  | 76 => 23
  | 77 => 9
  | 78 => 8
  | 79 => 2
  | 80 => 1
  | 81 => 9
  | 82 => 2
  | 83 => 1
  | 84 => 3
  | 85 => 1
  | 86 => 5
  | 87 => 1
  | 88 => 18
  | 89 => 9
  | 90 => 1
  | 91 => 18
  | 92 => 3
  | 93 => 3
  | 94 => 14
  | 95 => 11
  | 96 => 1
  | 97 => 1
  | 98 => 19
  | 99 => 20
  | 100 => 3
  | _ => 1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok1 : ∀ m ∈ Finset.Icc 7 9,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok2 : ∀ m ∈ Finset.Icc 10 12,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok3 : ∀ m ∈ Finset.Icc 13 15,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok4 : ∀ m ∈ Finset.Icc 16 18,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok5 : ∀ m ∈ Finset.Icc 19 21,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok6 : ∀ m ∈ Finset.Icc 22 24,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok7 : ∀ m ∈ Finset.Icc 25 27,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok8 : ∀ m ∈ Finset.Icc 28 30,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok9 : ∀ m ∈ Finset.Icc 31 33,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok10 : ∀ m ∈ Finset.Icc 34 36,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok11 : ∀ m ∈ Finset.Icc 37 39,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok12 : ∀ m ∈ Finset.Icc 40 42,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok13 : ∀ m ∈ Finset.Icc 43 45,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok14 : ∀ m ∈ Finset.Icc 46 48,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok15 : ∀ m ∈ Finset.Icc 49 51,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok16 : ∀ m ∈ Finset.Icc 52 54,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok17 : ∀ m ∈ Finset.Icc 55 57,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok18 : ∀ m ∈ Finset.Icc 58 60,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok19 : ∀ m ∈ Finset.Icc 61 63,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok20 : ∀ m ∈ Finset.Icc 64 66,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok21 : ∀ m ∈ Finset.Icc 67 69,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok22 : ∀ m ∈ Finset.Icc 70 72,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok23 : ∀ m ∈ Finset.Icc 73 75,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok24 : ∀ m ∈ Finset.Icc 76 78,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok25 : ∀ m ∈ Finset.Icc 79 81,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok26 : ∀ m ∈ Finset.Icc 82 84,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok27 : ∀ m ∈ Finset.Icc 85 87,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok28 : ∀ m ∈ Finset.Icc 88 90,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok29 : ∀ m ∈ Finset.Icc 91 93,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok30 : ∀ m ∈ Finset.Icc 94 96,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok31 : ∀ m ∈ Finset.Icc 97 99,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem wok32 : ∀ m ∈ Finset.Icc 100 100,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  decide

theorem wok_all : ∀ m ∈ Finset.Icc 7 100,
    0 < kw m ∧ kw m < m ∧ Nat.Prime (m ^ 2 + Nat.primeCounting (kw m * m) - 1) := by
  intro m hm
  have hlo : 7 ≤ m := (Finset.mem_Icc.mp hm).1
  have hhi : m ≤ 100 := (Finset.mem_Icc.mp hm).2
  first
    | exact wok1 m ⟨by omega, by omega⟩
    | exact wok2 m ⟨by omega, by omega⟩
    | exact wok3 m ⟨by omega, by omega⟩
    | exact wok4 m ⟨by omega, by omega⟩
    | exact wok5 m ⟨by omega, by omega⟩
    | exact wok6 m ⟨by omega, by omega⟩
    | exact wok7 m ⟨by omega, by omega⟩
    | exact wok8 m ⟨by omega, by omega⟩
    | exact wok9 m ⟨by omega, by omega⟩
    | exact wok10 m ⟨by omega, by omega⟩
    | exact wok11 m ⟨by omega, by omega⟩
    | exact wok12 m ⟨by omega, by omega⟩
    | exact wok13 m ⟨by omega, by omega⟩
    | exact wok14 m ⟨by omega, by omega⟩
    | exact wok15 m ⟨by omega, by omega⟩
    | exact wok16 m ⟨by omega, by omega⟩
    | exact wok17 m ⟨by omega, by omega⟩
    | exact wok18 m ⟨by omega, by omega⟩
    | exact wok19 m ⟨by omega, by omega⟩
    | exact wok20 m ⟨by omega, by omega⟩
    | exact wok21 m ⟨by omega, by omega⟩
    | exact wok22 m ⟨by omega, by omega⟩
    | exact wok23 m ⟨by omega, by omega⟩
    | exact wok24 m ⟨by omega, by omega⟩
    | exact wok25 m ⟨by omega, by omega⟩
    | exact wok26 m ⟨by omega, by omega⟩
    | exact wok27 m ⟨by omega, by omega⟩
    | exact wok28 m ⟨by omega, by omega⟩
    | exact wok29 m ⟨by omega, by omega⟩
    | exact wok30 m ⟨by omega, by omega⟩
    | exact wok31 m ⟨by omega, by omega⟩
    | exact wok32 m ⟨by omega, by omega⟩

end OMA.A238568c3

open Finset Nat OMA.A238568c3

theorem OMA.solution : OMA.R_OeisA238568_conjecture_3_R2.H1 := by
  intro n h6 h100
  obtain ⟨c1, c2, c3⟩ := wok_all n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact ⟨kw n, c1, c2, c3⟩
