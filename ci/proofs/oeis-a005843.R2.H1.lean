import OMAReductions.R_oeis_a005843_R2
import Mathlib

/-!
Step `oeis-a005843.R2.H1`.

Finite verification by explicit witness tables. Each table chunk is certified by a single
`decide` over a small `Finset.Icc`; the witnesses are then assembled in term mode, so no
`decide` ever evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` of the statement
itself.
-/

namespace OMA.A005843

open Finset Nat
def wg0 : Nat -> Nat × Nat
  | 3 => (3, 3)
  | 4 => (3, 5)
  | 5 => (3, 7)
  | 6 => (5, 7)
  | 7 => (3, 11)
  | 8 => (3, 13)
  | 9 => (5, 13)
  | 10 => (3, 17)
  | 11 => (3, 19)
  | 12 => (5, 19)
  | 13 => (3, 23)
  | 14 => (5, 23)
  | 15 => (7, 23)
  | 16 => (3, 29)
  | 17 => (3, 31)
  | 18 => (5, 31)
  | 19 => (7, 31)
  | 20 => (3, 37)
  | 21 => (5, 37)
  | 22 => (3, 41)
  | 23 => (3, 43)
  | 24 => (5, 43)
  | 25 => (3, 47)
  | 26 => (5, 47)
  | 27 => (7, 47)
  | _ => (2, 2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 3 27,
    (wg0 m).1 < 2 * m + 1 ∧ (wg0 m).2 < 2 * m + 1 ∧ Nat.Prime (wg0 m).1 ∧
      Nat.Prime (wg0 m).2 ∧ (wg0 m).1 + (wg0 m).2 = 2 * m := by
  decide

theorem mk0 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 27) :
    ∃ p ∈ Finset.range (2 * n + 1), ∃ q ∈ Finset.range (2 * n + 1),
      p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨(wg0 n).1, Finset.mem_range.mpr hc.1, (wg0 n).2, Finset.mem_range.mpr hc.2.1,
    hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
def wg1 : Nat -> Nat × Nat
  | 28 => (3, 53)
  | 29 => (5, 53)
  | 30 => (7, 53)
  | 31 => (3, 59)
  | 32 => (3, 61)
  | 33 => (5, 61)
  | 34 => (7, 61)
  | 35 => (3, 67)
  | 36 => (5, 67)
  | 37 => (3, 71)
  | 38 => (3, 73)
  | 39 => (5, 73)
  | 40 => (7, 73)
  | 41 => (3, 79)
  | 42 => (5, 79)
  | 43 => (3, 83)
  | 44 => (5, 83)
  | 45 => (7, 83)
  | 46 => (3, 89)
  | 47 => (5, 89)
  | 48 => (7, 89)
  | 49 => (19, 79)
  | 50 => (3, 97)
  | 51 => (5, 97)
  | _ => (2, 2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok1 : ∀ m ∈ Finset.Icc 28 51,
    (wg1 m).1 < 2 * m + 1 ∧ (wg1 m).2 < 2 * m + 1 ∧ Nat.Prime (wg1 m).1 ∧
      Nat.Prime (wg1 m).2 ∧ (wg1 m).1 + (wg1 m).2 = 2 * m := by
  decide

theorem mk1 (n : ℕ) (hlo : 28 ≤ n) (hhi : n ≤ 51) :
    ∃ p ∈ Finset.range (2 * n + 1), ∃ q ∈ Finset.range (2 * n + 1),
      p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  have hc := wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨(wg1 n).1, Finset.mem_range.mpr hc.1, (wg1 n).2, Finset.mem_range.mpr hc.2.1,
    hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

end OMA.A005843

open OMA.A005843

theorem OMA.solution : OMA.R_oeis_a005843_R2.H1 := by
  intro n h3 h51
  by_cases c0 : n ≤ 27
  · exact mk0 n (by omega) c0
  exact mk1 n (by omega) (by omega)
