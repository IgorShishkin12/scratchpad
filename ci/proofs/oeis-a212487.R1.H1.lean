import OMAReductions.R_oeis_a212487_R1
import Mathlib

/-!
Step `oeis-a212487.R1.H1`.

Finite verification by an explicit witness table certified with `decide` over a small
`Finset.Icc`; only literal arithmetic and literal primality tests are ever evaluated.
-/

namespace OMA.A212487

open Finset Nat

def wk0 : Nat -> Nat
  | 1 => 1
  | 2 => 17
  | 3 => 85
  | 4 => 47
  | 5 => 19
  | 6 => 71
  | _ => 1

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 6,
    0 < wk0 m ∧ Nat.Prime ((5 ^ m + wk0 m) * 5 ^ m - 1) ∧
      Nat.Prime ((5 ^ m + wk0 m) * 5 ^ m + 1) := by
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 6) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((5 ^ n + k) * 5 ^ n - 1) ∧
      Nat.Prime ((5 ^ n + k) * 5 ^ n + 1) := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk0 n, hc.1, hc.2.1, hc.2.2⟩

end OMA.A212487

open OMA.A212487

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a212487_R1.H1 := by
  intro n h6 hpos
  exact mk0 n (by omega) (by omega)
