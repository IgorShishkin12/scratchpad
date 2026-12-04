import OMAReductions.R_oeis_a007491_R2
import Mathlib

/-!
Step `oeis-a007491.R2.H2`.

Finite verification by explicit witness tables. Each table chunk is certified by a single
`decide` over a small `Finset.Icc`; the witnesses are then assembled in term mode, so no
`decide` ever evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` of the statement
itself.
-/

namespace OMA.A007491

open Finset Nat
def wp0 : Nat -> Nat
  | 1 => 2
  | 2 => 5
  | 3 => 11
  | 4 => 17
  | 5 => 29
  | 6 => 37
  | 7 => 53
  | 8 => 67
  | 9 => 83
  | 10 => 101
  | 11 => 127
  | 12 => 149
  | 13 => 173
  | 14 => 197
  | 15 => 227
  | 16 => 257
  | 17 => 293
  | 18 => 331
  | 19 => 367
  | 20 => 401
  | 21 => 443
  | 22 => 487
  | 23 => 541
  | 24 => 577
  | 25 => 631
  | _ => 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 25,
    m ^ 2 < wp0 m ∧ wp0 m < (m + 1) ^ 2 ∧ Nat.Prime (wp0 m) := by
  decide

theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 25) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wp0 n, hc.1, hc.2.1, hc.2.2⟩
def wp1 : Nat -> Nat
  | 26 => 677
  | 27 => 733
  | 28 => 787
  | 29 => 853
  | 30 => 907
  | 31 => 967
  | 32 => 1031
  | 33 => 1091
  | 34 => 1163
  | 35 => 1229
  | 36 => 1297
  | 37 => 1373
  | 38 => 1447
  | 39 => 1523
  | 40 => 1601
  | 41 => 1693
  | 42 => 1777
  | 43 => 1861
  | 44 => 1949
  | 45 => 2027
  | 46 => 2129
  | 47 => 2213
  | 48 => 2309
  | 49 => 2411
  | 50 => 2503
  | _ => 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok1 : ∀ m ∈ Finset.Icc 26 50,
    m ^ 2 < wp1 m ∧ wp1 m < (m + 1) ^ 2 ∧ Nat.Prime (wp1 m) := by
  decide

theorem mk1 (n : ℕ) (hlo : 26 ≤ n) (hhi : n ≤ 50) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hc := wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wp1 n, hc.1, hc.2.1, hc.2.2⟩
def wp2 : Nat -> Nat
  | 51 => 2609
  | 52 => 2707
  | 53 => 2819
  | 54 => 2917
  | 55 => 3037
  | 56 => 3137
  | 57 => 3251
  | 58 => 3371
  | 59 => 3491
  | 60 => 3607
  | 61 => 3727
  | 62 => 3847
  | 63 => 3989
  | 64 => 4099
  | 65 => 4229
  | 66 => 4357
  | 67 => 4493
  | 68 => 4637
  | 69 => 4783
  | 70 => 4903
  | 71 => 5051
  | 72 => 5189
  | 73 => 5333
  | 74 => 5477
  | 75 => 5639
  | _ => 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok2 : ∀ m ∈ Finset.Icc 51 75,
    m ^ 2 < wp2 m ∧ wp2 m < (m + 1) ^ 2 ∧ Nat.Prime (wp2 m) := by
  decide

theorem mk2 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 75) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hc := wok2 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wp2 n, hc.1, hc.2.1, hc.2.2⟩
def wp3 : Nat -> Nat
  | 76 => 5779
  | 77 => 5939
  | 78 => 6089
  | 79 => 6247
  | 80 => 6421
  | 81 => 6563
  | 82 => 6733
  | 83 => 6899
  | 84 => 7057
  | 85 => 7229
  | 86 => 7411
  | 87 => 7573
  | 88 => 7753
  | 89 => 7927
  | 90 => 8101
  | 91 => 8287
  | 92 => 8467
  | 93 => 8663
  | 94 => 8837
  | 95 => 9029
  | 96 => 9221
  | 97 => 9413
  | 98 => 9613
  | 99 => 9803
  | 100 => 10007
  | _ => 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok3 : ∀ m ∈ Finset.Icc 76 100,
    m ^ 2 < wp3 m ∧ wp3 m < (m + 1) ^ 2 ∧ Nat.Prime (wp3 m) := by
  decide

theorem mk3 (n : ℕ) (hlo : 76 ≤ n) (hhi : n ≤ 100) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hc := wok3 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wp3 n, hc.1, hc.2.1, hc.2.2⟩

end OMA.A007491

open OMA.A007491

theorem OMA.solution : OMA.R_oeis_a007491_R2.H2 := by
  intro n h100 h1
  by_cases c0 : n ≤ 25
  · exact mk0 n (by omega) c0
  by_cases c1 : n ≤ 50
  · exact mk1 n (by omega) c1
  by_cases c2 : n ≤ 75
  · exact mk2 n (by omega) c2
  exact mk3 n (by omega) (by omega)
