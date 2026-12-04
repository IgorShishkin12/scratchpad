import OMAReductions.R_oeis_a210650_R1
import Mathlib

/-!
Step `oeis-a210650.R1.H1`.

Finite verification by an explicit witness table certified with `decide` over a small
`Finset.Icc`; only literal arithmetic and literal primality tests are ever evaluated.
-/

namespace OMA.A210650

open Finset Nat

def wk0 : Nat -> Nat
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 3
  | 10 => 2
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | 15 => 2
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 3
  | 21 => 3
  | 22 => 5
  | 23 => 5
  | _ => 1

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 2 23,
    0 < wk0 m ∧ wk0 m < m ∧
      (((2 ^ wk0 m - 1) * 2 ^ m - 1).Prime ∨ ((2 ^ wk0 m - 1) * 2 ^ m + 1).Prime ∨
        ((2 ^ wk0 m + 1) * 2 ^ m - 1).Prime ∨ ((2 ^ wk0 m + 1) * 2 ^ m + 1).Prime) := by
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem mk0 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 23) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      (((2 ^ k - 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k - 1) * 2 ^ n + 1).Prime ∨
        ((2 ^ k + 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n + 1).Prime) := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk0 n, hc.1, hc.2.1, hc.2.2⟩

end OMA.A210650

open OMA.A210650

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a210650_R1.H1 := by
  intro n h23 h1
  exact mk0 n (by omega) (by omega)
