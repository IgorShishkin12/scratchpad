import OMAReductions.R_oeis_a038664_R1
import Mathlib

/-!
Step `oeis-a038664.R1.H1`.

Finite verification by explicit witness tables. Each table chunk is certified by a single
`decide` over a small `Finset.Icc`; the witnesses are then assembled in term mode, so no
`decide` ever evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` of the statement
itself.
-/

namespace OMA.A038664

open Finset Nat
def wp0 : Nat -> Nat
  | 1 => 3
  | 2 => 7
  | 3 => 23
  | 4 => 89
  | 5 => 139
  | 6 => 199
  | 7 => 113
  | 8 => 1831
  | 9 => 523
  | 10 => 887
  | 11 => 1129
  | 12 => 1669
  | 13 => 2477
  | 14 => 2971
  | 15 => 4297
  | 16 => 5591
  | 17 => 1327
  | 18 => 9551
  | 19 => 30593
  | 20 => 19333
  | _ => 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 20,
    Nat.Prime (wp0 m) ∧ Nat.Prime (wp0 m + 2 * m) ∧
      ∀ q ∈ Finset.Ioo (wp0 m) (wp0 m + 2 * m), ¬ Nat.Prime q := by
  decide

theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2 * n) ∧
      ∀ q : ℕ, p < q → q < p + 2 * n → ¬ Nat.Prime q := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wp0 n, hc.1, hc.2.1, fun q hq1 hq2 => hc.2.2 q (Finset.mem_Ioo.mpr ⟨hq1, hq2⟩)⟩
def wp1 : Nat -> Nat
  | 21 => 16141
  | 22 => 15683
  | 23 => 81463
  | 24 => 28229
  | 25 => 31907
  | 26 => 19609
  | 27 => 35617
  | 28 => 82073
  | 29 => 44293
  | 30 => 43331
  | 31 => 34061
  | 32 => 89689
  | 33 => 162143
  | 34 => 134513
  | 35 => 173359
  | 36 => 31397
  | 37 => 404597
  | 38 => 212701
  | 39 => 188029
  | 40 => 542603
  | _ => 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok1 : ∀ m ∈ Finset.Icc 21 40,
    Nat.Prime (wp1 m) ∧ Nat.Prime (wp1 m + 2 * m) ∧
      ∀ q ∈ Finset.Ioo (wp1 m) (wp1 m + 2 * m), ¬ Nat.Prime q := by
  decide

theorem mk1 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2 * n) ∧
      ∀ q : ℕ, p < q → q < p + 2 * n → ¬ Nat.Prime q := by
  have hc := wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wp1 n, hc.1, hc.2.1, fun q hq1 hq2 => hc.2.2 q (Finset.mem_Ioo.mpr ⟨hq1, hq2⟩)⟩

end OMA.A038664

open OMA.A038664

theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := by
  intro n h1 h40
  by_cases c0 : n ≤ 20
  · exact mk0 n (by omega) c0
  exact mk1 n (by omega) (by omega)
