import OMAReductions.R_oeis_a214498_R1
import Mathlib

/-!
Step `oeis-a214498.R1.H1`.

Finite verification by an explicit witness table certified with `decide` over a small
`Finset.Icc`; only literal arithmetic and literal primality tests are ever evaluated.
-/

namespace OMA.A214498

open Finset Nat

def wk0 : Nat -> Nat
  | 1 => 3
  | 2 => 6
  | 3 => 3
  | 4 => 12
  | 5 => 78
  | 6 => 18
  | 7 => 18
  | 8 => 141
  | 9 => 18
  | 10 => 54
  | _ => 1

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 10,
    ((3 ^ m + wk0 m) * 2 ^ m - 1).Prime ∧ ((3 ^ m + wk0 m) * 2 ^ m + 1).Prime := by
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 10) :
    ∃ k : ℕ, ((3 ^ n + k) * 2 ^ n - 1).Prime ∧ ((3 ^ n + k) * 2 ^ n + 1).Prime := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk0 n, hc.1, hc.2⟩

end OMA.A214498

open OMA.A214498

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a214498_R1.H1 := by
  intro n h10 hpos
  exact mk0 n (by omega) (by omega)
