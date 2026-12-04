import OMAReductions.R_oeis_a357039_R1
import Mathlib

/-!
Step `oeis-a357039.R1.H1`.

Finite verification by explicit witness tables. Each chunk of the table is certified by a
single `decide` over a small `Finset.Icc`, and the witnesses are then assembled in term
mode, so `decide` never evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` coming
from the statement itself.
-/

namespace OMA.A357039

open Finset Nat

def wx0 : Nat -> Nat
  | 2 => 4
  | 3 => 9
  | 4 => 15
  | 5 => 21
  | 6 => 8
  | 7 => 33
  | 8 => 12
  | 9 => 65
  | 10 => 51
  | 11 => 57
  | 12 => 20
  | 13 => 69
  | 14 => 115
  | 15 => 161
  | 16 => 16
  | 17 => 93
  | 18 => 155
  | 19 => 217
  | 20 => 111
  | 21 => 185
  | 22 => 24
  | 23 => 129
  | 24 => 44
  | 25 => 141
  | 26 => 235
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok0 : ∀ m ∈ Finset.Icc 2 26,
    OMA.S_oeis_a357039.ad (wx0 m) = 2 * m := by
  decide

theorem mk0 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 26) :
    ∃ x : ℕ, OMA.S_oeis_a357039.ad x = 2 * n :=
  ⟨wx0 n, wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩

def wx1 : Nat -> Nat
  | 27 => 329
  | 28 => 52
  | 29 => 265
  | 30 => 36
  | 31 => 177
  | 32 => 183
  | 33 => 305
  | 34 => 40
  | 35 => 201
  | 36 => 68
  | 37 => 213
  | 38 => 219
  | 39 => 365
  | 40 => 32
  | 41 => 237
  | 42 => 395
  | 43 => 249
  | 44 => 415
  | 45 => 581
  | 46 => 56
  | 47 => 445
  | 48 => 92
  | 49 => 1501
  | 50 => 291
  | 51 => 485
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok1 : ∀ m ∈ Finset.Icc 27 51,
    OMA.S_oeis_a357039.ad (wx1 m) = 2 * m := by
  decide

theorem mk1 (n : ℕ) (hlo : 27 ≤ n) (hhi : n ≤ 51) :
    ∃ x : ℕ, OMA.S_oeis_a357039.ad x = 2 * n :=
  ⟨wx1 n, wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩

def wx2 : Nat -> Nat
  | 52 => 303
  | 53 => 309
  | 54 => 81
  | 55 => 321
  | 56 => 48
  | 57 => 545
  | 58 => 339
  | 59 => 565
  | 60 => 116
  | 61 => 1417
  | 62 => 84
  | 63 => 1469
  | 64 => 124
  | 65 => 381
  | 66 => 635
  | 67 => 393
  | 68 => 655
  | 69 => 917
  | 70 => 88
  | 71 => 417
  | 72 => 695
  | 73 => 973
  | 74 => 1507
  | 75 => 1529
  | 76 => 148
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok2 : ∀ m ∈ Finset.Icc 52 76,
    OMA.S_oeis_a357039.ad (wx2 m) = 2 * m := by
  decide

theorem mk2 (n : ℕ) (hlo : 52 ≤ n) (hhi : n ≤ 76) :
    ∃ x : ℕ, OMA.S_oeis_a357039.ad x = 2 * n :=
  ⟨wx2 n, wok2 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩

def wx3 : Nat -> Nat
  | 77 => 453
  | 78 => 72
  | 79 => 1057
  | 80 => 471
  | 81 => 135
  | 82 => 104
  | 83 => 489
  | 84 => 164
  | 85 => 501
  | 86 => 835
  | 87 => 1169
  | 88 => 80
  | 89 => 865
  | 90 => 1211
  | 91 => 537
  | 92 => 543
  | 93 => 905
  | 94 => 132
  | 95 => 1969
  | 96 => 64
  | 97 => 573
  | 98 => 579
  | 99 => 965
  | 100 => 591
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok3 : ∀ m ∈ Finset.Icc 77 100,
    OMA.S_oeis_a357039.ad (wx3 m) = 2 * m := by
  decide

theorem mk3 (n : ℕ) (hlo : 77 ≤ n) (hhi : n ≤ 100) :
    ∃ x : ℕ, OMA.S_oeis_a357039.ad x = 2 * n :=
  ⟨wx3 n, wok3 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)⟩

end OMA.A357039

open OMA.A357039

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n h100 h2
  first
    | exact mk0 n (by omega) (by omega)
    | exact mk1 n (by omega) (by omega)
    | exact mk2 n (by omega) (by omega)
    | exact mk3 n (by omega) (by omega)
