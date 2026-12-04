import OMAReductions.R_oeis_a214496_R1
import Mathlib

/-!
Step `oeis-a214496.R1.H1`.

Finite verification by an explicit witness table certified with `decide` over a small
`Finset.Icc`; only literal arithmetic and literal primality tests are ever evaluated.
-/

namespace OMA.A214496

open Finset Nat

def wk0 : Nat -> Nat
  | 1 => 1
  | 2 => 3
  | 3 => 3
  | 4 => 7
  | 5 => 21
  | 6 => 29
  | 7 => 113
  | 8 => 31
  | _ => 1

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 8,
    0 < wk0 m ∧ Nat.Prime ((3 ^ m + wk0 m) * 3 ^ m - 1) ∧
      Nat.Prime ((3 ^ m + wk0 m) * 3 ^ m + 1) := by
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 8) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((3 ^ n + k) * 3 ^ n - 1) ∧
      Nat.Prime ((3 ^ n + k) * 3 ^ n + 1) := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk0 n, hc.1, hc.2.1, hc.2.2⟩

end OMA.A214496

open OMA.A214496

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a214496_R1.H1 := by
  intro n h8 hpos
  exact mk0 n (by omega) (by omega)
