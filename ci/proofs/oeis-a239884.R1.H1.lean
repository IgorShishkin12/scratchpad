import OMAReductions.R_oeis_a239884_R1
import Mathlib

/-!
Step `oeis-a239884.R1.H1`.

Finite verification by explicit witness tables. Each chunk of the table is certified by a
single `decide` over a small `Finset.Icc`, and the witnesses are then assembled in term
mode, so `decide` never evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` coming
from the statement itself.
-/

namespace OMA.A239884

open Finset Nat

def wk0 : Nat -> Nat
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 4
  | 6 => 3
  | 7 => 3
  | 8 => 3
  | 9 => 2
  | 10 => 2
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok0 : ∀ m ∈ Finset.Icc 1 10,
    1 ≤ wk0 m ∧ wk0 m ≤ m ∧
      IsSquare (Nat.primeCounting (Nat.primeCounting (wk0 m * m))) := by
  decide

theorem mk0 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 10) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsSquare (Nat.primeCounting (Nat.primeCounting (k * n))) := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk0 n, hc.1, hc.2.1, hc.2.2⟩

def wk1 : Nat -> Nat
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 6
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok1 : ∀ m ∈ Finset.Icc 11 20,
    1 ≤ wk1 m ∧ wk1 m ≤ m ∧
      IsSquare (Nat.primeCounting (Nat.primeCounting (wk1 m * m))) := by
  decide

theorem mk1 (n : ℕ) (hlo : 11 ≤ n) (hhi : n ≤ 20) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsSquare (Nat.primeCounting (Nat.primeCounting (k * n))) := by
  have hc := wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk1 n, hc.1, hc.2.1, hc.2.2⟩

def wk2 : Nat -> Nat
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok2 : ∀ m ∈ Finset.Icc 21 30,
    1 ≤ wk2 m ∧ wk2 m ≤ m ∧
      IsSquare (Nat.primeCounting (Nat.primeCounting (wk2 m * m))) := by
  decide

theorem mk2 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 30) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsSquare (Nat.primeCounting (Nat.primeCounting (k * n))) := by
  have hc := wok2 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk2 n, hc.1, hc.2.1, hc.2.2⟩

def wk3 : Nat -> Nat
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 3
  | 35 => 3
  | 36 => 3
  | 37 => 7
  | 38 => 7
  | 39 => 7
  | 40 => 13
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok3 : ∀ m ∈ Finset.Icc 31 40,
    1 ≤ wk3 m ∧ wk3 m ≤ m ∧
      IsSquare (Nat.primeCounting (Nat.primeCounting (wk3 m * m))) := by
  decide

theorem mk3 (n : ℕ) (hlo : 31 ≤ n) (hhi : n ≤ 40) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsSquare (Nat.primeCounting (Nat.primeCounting (k * n))) := by
  have hc := wok3 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk3 n, hc.1, hc.2.1, hc.2.2⟩

def wk4 : Nat -> Nat
  | 41 => 6
  | 42 => 2
  | 43 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok4 : ∀ m ∈ Finset.Icc 41 50,
    1 ≤ wk4 m ∧ wk4 m ≤ m ∧
      IsSquare (Nat.primeCounting (Nat.primeCounting (wk4 m * m))) := by
  decide

theorem mk4 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 50) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsSquare (Nat.primeCounting (Nat.primeCounting (k * n))) := by
  have hc := wok4 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk4 n, hc.1, hc.2.1, hc.2.2⟩

def wk5 : Nat -> Nat
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 5
  | 56 => 16
  | 57 => 9
  | 58 => 9
  | 59 => 9
  | 60 => 9
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok5 : ∀ m ∈ Finset.Icc 51 60,
    1 ≤ wk5 m ∧ wk5 m ≤ m ∧
      IsSquare (Nat.primeCounting (Nat.primeCounting (wk5 m * m))) := by
  decide

theorem mk5 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 60) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsSquare (Nat.primeCounting (Nat.primeCounting (k * n))) := by
  have hc := wok5 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk5 n, hc.1, hc.2.1, hc.2.2⟩

def wk6 : Nat -> Nat
  | 61 => 4
  | 62 => 4
  | 63 => 4
  | 64 => 4
  | 65 => 4
  | 66 => 4
  | 67 => 4
  | 68 => 4
  | 69 => 4
  | 70 => 13
  | _ => 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem wok6 : ∀ m ∈ Finset.Icc 61 70,
    1 ≤ wk6 m ∧ wk6 m ≤ m ∧
      IsSquare (Nat.primeCounting (Nat.primeCounting (wk6 m * m))) := by
  decide

theorem mk6 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 70) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsSquare (Nat.primeCounting (Nat.primeCounting (k * n))) := by
  have hc := wok6 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk6 n, hc.1, hc.2.1, hc.2.2⟩

end OMA.A239884

open OMA.A239884

theorem OMA.solution : OMA.R_oeis_a239884_R1.H1 := by
  intro n h70 h1
  first
    | exact mk0 n (by omega) (by omega)
    | exact mk1 n (by omega) (by omega)
    | exact mk2 n (by omega) (by omega)
    | exact mk3 n (by omega) (by omega)
    | exact mk4 n (by omega) (by omega)
    | exact mk5 n (by omega) (by omega)
    | exact mk6 n (by omega) (by omega)
