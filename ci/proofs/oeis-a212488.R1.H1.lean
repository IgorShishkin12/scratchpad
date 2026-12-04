import OMAReductions.R_oeis_a212488_R1
import Mathlib

/-!
Step `oeis-a212488.R1.H1`.

Finite verification by an explicit witness table certified with `decide` over a small
`Finset.Icc`; only literal arithmetic and literal primality tests are ever evaluated.
-/

namespace OMA.A212488

open Finset Nat

def wk0 : Nat -> Nat
  | 2 => 1
  | 3 => 11
  | 4 => 1
  | 5 => 17
  | 6 => 85
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok0 : ∀ m ∈ Finset.Icc 2 6,
    0 < wk0 m ∧ Nat.Prime ((5 ^ m - wk0 m) * 5 ^ m - 1) ∧
      Nat.Prime ((5 ^ m - wk0 m) * 5 ^ m + 1) := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mk0 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 6) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((5 ^ n - k) * 5 ^ n - 1) ∧
      Nat.Prime ((5 ^ n - k) * 5 ^ n + 1) := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk0 n, hc.1, hc.2.1, hc.2.2⟩

end OMA.A212488

open OMA.A212488

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a212488_R1.H1 := by
  intro n h6 h1
  exact mk0 n (by omega) (by omega)
