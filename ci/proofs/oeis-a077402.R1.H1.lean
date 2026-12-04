import OMAReductions.R_oeis_a077402_R1
import Mathlib

/-!
Step `oeis-a077402.R1.H1`.

Finite verification by explicit witness tables. Each table chunk is certified by a single
`decide` over a small `Finset.Icc`; the witnesses are then assembled in term mode, so no
`decide` ever evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` of the statement
itself.
-/

namespace OMA.A077402

open Finset Nat
def Lv : Nat -> Nat
  | 0 => 103
  | 1 => 230
  | 2 => 436
  | 3 => 776
  | 4 => 2424
  | 5 => 3856
  | 6 => 7400
  | 7 => 20856
  | 8 => 30928
  | 9 => 60920
  | 10 => 220248
  | 11 => 242704
  | 12 => 432896
  | 13 => 857152
  | 14 => 1460408
  | 15 => 2754688
  | 16 => 5134016
  | 17 => 16206744
  | 18 => 24437488
  | 19 => 44623424
  | 20 => 138104472
  | 21 => 201737128
  | 22 => 401511824
  | 23 => 1438324704
  | 24 => 1601682040
  | 25 => 2820726320
  | 26 => 5622321088
  | 27 => 9733224632
  | 28 => 17917000600
  | 29 => 34475635424
  | 30 => 100652787840
  | 31 => 137615536984
  | 32 => 270735106472
  | 33 => 541310836048
  | 34 => 1035984433280
  | 35 => 3014219587200
  | 36 => 5278550577568
  | 37 => 9552754035144
  | 38 => 11083877908552
  | 39 => 18876174180872
  | 40 => 37655177775760
  | 41 => 61401043354136
  | 42 => 120505341833176
  | 43 => 215393976023024
  | 44 => 657126361739424
  | 45 => 974514398286784
  | 46 => 1925416292663168
  | 47 => 6887166283787040
  | 48 => 7762656003425200
  | 49 => 13816885280874080
  | 50 => 26891833982297176
  | _ => 103

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wstep : ∀ q ∈ Finset.Icc 0 49,
    OMA.S_oeis_a077402.revAdd3 (Lv q) = Lv (q + 1) := by
  decide

theorem weq : ∀ m : ℕ, m ≤ 50 → OMA.S_oeis_a077402.revAdd3^[m] 103 = Lv m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro h
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact wstep m (Finset.mem_Icc.mpr ⟨Nat.zero_le m, by omega⟩)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wnp : ∀ m ∈ Finset.Icc 0 50, ¬ OMA.S_oeis_a077402.isPalBase3 (Lv m) := by
  decide

end OMA.A077402

open OMA.A077402

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := by
  intro k hk
  rw [weq k (by omega)]
  exact wnp k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, by omega⟩)
