import OMAReductions.R_oeis_a361930_R1
import Mathlib

/-!
Step `oeis-a361930.R1.H1`.

Finite verification by explicit witness tables. Each chunk of the table is certified by a
single `decide` over a small `Finset.Icc`, and the witnesses are then assembled in term
mode, so `decide` never evaluates a `Finset.sum`, `Finset.filter` or `Finset.card` coming
from the statement itself.
-/

namespace OMA.A361930

open Finset Nat

def wp0 : Nat -> Nat
  | 5 => 139
  | 7 => 67
  | 11 => 1747
  | 13 => 547
  | _ => 0
def wq0 : Nat -> Nat
  | 5 => 19
  | 7 => 47
  | 11 => 113
  | 13 => 167
  | _ => 0
def wr0 : Nat -> Nat
  | 5 => 5
  | 7 => 5
  | 11 => 5
  | 13 => 5
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 5 16,
    ¬ m.Prime ∨ (Nat.Prime (wp0 m) ∧ Nat.Prime (wq0 m) ∧ Nat.Prime (wr0 m) ∧
      wp0 m + wq0 m ^ 2 + wr0 m ^ 3 = m ^ 4) := by
  decide

theorem mk0 (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 16) (hP : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = n ^ 4 := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  rcases hc with hn | hc
  · exact absurd hP hn
  · exact ⟨wp0 n, wq0 n, wr0 n, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

def wp1 : Nat -> Nat
  | 17 => 3307
  | 19 => 1097
  | 23 => 1399
  | _ => 0
def wq1 : Nat -> Nat
  | 17 => 283
  | 19 => 359
  | 23 => 523
  | _ => 0
def wr1 : Nat -> Nat
  | 17 => 5
  | 19 => 7
  | 23 => 17
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok1 : ∀ m ∈ Finset.Icc 17 28,
    ¬ m.Prime ∨ (Nat.Prime (wp1 m) ∧ Nat.Prime (wq1 m) ∧ Nat.Prime (wr1 m) ∧
      wp1 m + wq1 m ^ 2 + wr1 m ^ 3 = m ^ 4) := by
  decide

theorem mk1 (n : ℕ) (hlo : 17 ≤ n) (hhi : n ≤ 28) (hP : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = n ^ 4 := by
  have hc := wok1 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  rcases hc with hn | hc
  · exact absurd hP hn
  · exact ⟨wp1 n, wq1 n, wr1 n, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

def wp2 : Nat -> Nat
  | 29 => 2029
  | 31 => 15187
  | 37 => 5347
  | _ => 0
def wq2 : Nat -> Nat
  | 29 => 839
  | 31 => 953
  | 37 => 1367
  | _ => 0
def wr2 : Nat -> Nat
  | 29 => 11
  | 31 => 5
  | 37 => 5
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok2 : ∀ m ∈ Finset.Icc 29 40,
    ¬ m.Prime ∨ (Nat.Prime (wp2 m) ∧ Nat.Prime (wq2 m) ∧ Nat.Prime (wr2 m) ∧
      wp2 m + wq2 m ^ 2 + wr2 m ^ 3 = m ^ 4) := by
  decide

theorem mk2 (n : ℕ) (hlo : 29 ≤ n) (hhi : n ≤ 40) (hP : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = n ^ 4 := by
  have hc := wok2 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  rcases hc with hn | hc
  · exact absurd hP hn
  · exact ⟨wp2 n, wq2 n, wr2 n, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

def wp3 : Nat -> Nat
  | 41 => 39857
  | 43 => 41851
  | 47 => 8707
  | _ => 0
def wq3 : Nat -> Nat
  | 41 => 1669
  | 43 => 1831
  | 47 => 2207
  | _ => 0
def wr3 : Nat -> Nat
  | 41 => 7
  | 43 => 29
  | 47 => 5
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok3 : ∀ m ∈ Finset.Icc 41 52,
    ¬ m.Prime ∨ (Nat.Prime (wp3 m) ∧ Nat.Prime (wq3 m) ∧ Nat.Prime (wr3 m) ∧
      wp3 m + wq3 m ^ 2 + wr3 m ^ 3 = m ^ 4) := by
  decide

theorem mk3 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 52) (hP : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = n ^ 4 := by
  have hc := wok3 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  rcases hc with hn | hc
  · exact absurd hP hn
  · exact ⟨wp3 n, wq3 n, wr3 n, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

def wp4 : Nat -> Nat
  | 53 => 33547
  | 59 => 81203
  | 61 => 14537
  | _ => 0
def wq4 : Nat -> Nat
  | 53 => 2803
  | 59 => 3469
  | 61 => 3719
  | _ => 0
def wr4 : Nat -> Nat
  | 53 => 5
  | 59 => 13
  | 61 => 7
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok4 : ∀ m ∈ Finset.Icc 53 64,
    ¬ m.Prime ∨ (Nat.Prime (wp4 m) ∧ Nat.Prime (wq4 m) ∧ Nat.Prime (wr4 m) ∧
      wp4 m + wq4 m ^ 2 + wr4 m ^ 3 = m ^ 4) := by
  decide

theorem mk4 (n : ℕ) (hlo : 53 ≤ n) (hhi : n ≤ 64) (hP : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = n ^ 4 := by
  have hc := wok4 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  rcases hc with hn | hc
  · exact absurd hP hn
  · exact ⟨wp4 n, wq4 n, wr4 n, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

def wp5 : Nat -> Nat
  | 67 => 52501
  | 71 => 7993
  | 73 => 62581
  | _ => 0
def wq5 : Nat -> Nat
  | 67 => 4483
  | 71 => 5039
  | 73 => 5323
  | _ => 0
def wr5 : Nat -> Nat
  | 67 => 11
  | 71 => 23
  | 73 => 11
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok5 : ∀ m ∈ Finset.Icc 65 76,
    ¬ m.Prime ∨ (Nat.Prime (wp5 m) ∧ Nat.Prime (wq5 m) ∧ Nat.Prime (wr5 m) ∧
      wp5 m + wq5 m ^ 2 + wr5 m ^ 3 = m ^ 4) := by
  decide

theorem mk5 (n : ℕ) (hlo : 65 ≤ n) (hhi : n ≤ 76) (hP : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = n ^ 4 := by
  have hc := wok5 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  rcases hc with hn | hc
  · exact absurd hP hn
  · exact ⟨wp5 n, wq5 n, wr5 n, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

def wp6 : Nat -> Nat
  | 79 => 149297
  | 83 => 82507
  | _ => 0
def wq6 : Nat -> Nat
  | 79 => 6229
  | 83 => 6883
  | _ => 0
def wr6 : Nat -> Nat
  | 79 => 7
  | 83 => 5
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok6 : ∀ m ∈ Finset.Icc 77 88,
    ¬ m.Prime ∨ (Nat.Prime (wp6 m) ∧ Nat.Prime (wq6 m) ∧ Nat.Prime (wr6 m) ∧
      wp6 m + wq6 m ^ 2 + wr6 m ^ 3 = m ^ 4) := by
  decide

theorem mk6 (n : ℕ) (hlo : 77 ≤ n) (hhi : n ≤ 88) (hP : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = n ^ 4 := by
  have hc := wok6 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  rcases hc with hn | hc
  · exact absurd hP hn
  · exact ⟨wp6 n, wq6 n, wr6 n, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

def wp7 : Nat -> Nat
  | 89 => 31337
  | 97 => 106013
  | _ => 0
def wq7 : Nat -> Nat
  | 89 => 7919
  | 97 => 9403
  | _ => 0
def wr7 : Nat -> Nat
  | 89 => 7
  | 97 => 19
  | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem wok7 : ∀ m ∈ Finset.Icc 89 100,
    ¬ m.Prime ∨ (Nat.Prime (wp7 m) ∧ Nat.Prime (wq7 m) ∧ Nat.Prime (wr7 m) ∧
      wp7 m + wq7 m ^ 2 + wr7 m ^ 3 = m ^ 4) := by
  decide

theorem mk7 (n : ℕ) (hlo : 89 ≤ n) (hhi : n ≤ 100) (hP : n.Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = n ^ 4 := by
  have hc := wok7 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  rcases hc with hn | hc
  · exact absurd hP hn
  · exact ⟨wp7 n, wq7 n, wr7 n, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

end OMA.A361930

open OMA.A361930

theorem OMA.solution : OMA.R_oeis_a361930_R1.H1 := by
  intro n h100 hP h5
  by_cases c0 : n ≤ 16
  · exact mk0 n (by omega) c0 hP
  by_cases c1 : n ≤ 28
  · exact mk1 n (by omega) c1 hP
  by_cases c2 : n ≤ 40
  · exact mk2 n (by omega) c2 hP
  by_cases c3 : n ≤ 52
  · exact mk3 n (by omega) c3 hP
  by_cases c4 : n ≤ 64
  · exact mk4 n (by omega) c4 hP
  by_cases c5 : n ≤ 76
  · exact mk5 n (by omega) c5 hP
  by_cases c6 : n ≤ 88
  · exact mk6 n (by omega) c6 hP
  exact mk7 n (by omega) (by omega) hP
