import OMAReductions.R_oeis_a095017_R1
import Mathlib

/-!
Step `oeis-a095017.R1.H1`.

Finite verification by an explicit witness table certified with `decide` over a small
`Finset.Icc`; only literal arithmetic and literal primality tests are ever evaluated.
-/

namespace OMA.A095017

open Finset Nat

def wk0 : Nat -> Nat
  | 1 => 3
  | 2 => 5
  | 3 => 11
  | 4 => 17
  | 5 => 41
  | 6 => 71
  | 7 => 137
  | 8 => 269
  | 9 => 521
  | 10 => 1031
  | 11 => 2081
  | 12 => 4127
  | 13 => 8219
  | 14 => 16451
  | 15 => 32801
  | 16 => 65537
  | 17 => 131111
  | 18 => 262151
  | 19 => 524351
  | 20 => 1048889
  | 21 => 2097257
  | 22 => 4194581
  | 23 => 8388617
  | 24 => 16777289
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 24,
    2 ^ m < wk0 m ∧ wk0 m ≤ 2 ^ (m + 1) ∧ (wk0 m).Prime ∧ (wk0 m + 2).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 24) :
    ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p.Prime ∧ (p + 2).Prime := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk0 n, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

end OMA.A095017

open OMA.A095017

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a095017_R1.H1 := by
  intro n h24 h1
  exact mk0 n (by omega) (by omega)
