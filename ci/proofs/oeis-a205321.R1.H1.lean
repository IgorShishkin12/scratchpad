import OMAReductions.R_oeis_a205321_R1
import Mathlib

/-!
Step `oeis-a205321.R1.H1`.

Finite verification by an explicit witness table certified with `decide` over a small
`Finset.Icc`; only literal arithmetic and literal primality tests are ever evaluated.
-/

namespace OMA.A205321

open Finset Nat

def wk0 : Nat -> Nat
  | 1 => 1
  | 2 => 11
  | 3 => 1
  | 4 => 11
  | 5 => 4
  | 6 => 11
  | 7 => 13
  | 8 => 116
  | 9 => 34
  | 10 => 14
  | 11 => 241
  | 12 => 44
  | _ => 1

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 12,
    ((2 ^ m + wk0 m) * 2 ^ m - 1).Prime ∧ ((2 ^ m + wk0 m) * 2 ^ m + 1).Prime := by
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 12) :
    ∃ k : ℕ, ((2 ^ n + k) * 2 ^ n - 1).Prime ∧ ((2 ^ n + k) * 2 ^ n + 1).Prime := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk0 n, hc.1, hc.2⟩

end OMA.A205321

open OMA.A205321

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a205321_R1.H1 := by
  intro n h12 h1
  exact mk0 n (by omega) (by omega)
