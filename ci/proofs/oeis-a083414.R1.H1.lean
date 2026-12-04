import OMAReductions.R_oeis_a083414_R1
import Mathlib

/-!
Step `oeis-a083414.R1.H1`.

A083414 restricted to `n ≤ 30`: for `1 < n` and every `k` with `1 ≤ k ≤ n` coprime to `n`,
an explicit `i < n` with `i * n + k` prime is tabulated and certified by `decide`.
-/

namespace OMA.CoprimePrimeFin

/-- For each `n`, the witnesses `i` for `k = 1, ..., n` (index `k - 1`). -/
def tbl : ℕ → List ℕ
  | 2 => [1, 0]
  | 3 => [2, 0, 0]
  | 4 => [1, 0, 0, 0]
  | 5 => [2, 0, 0, 3, 0]
  | 6 => [1, 0, 0, 0, 0, 0]
  | 7 => [4, 0, 0, 1, 0, 1, 0]
  | 8 => [2, 0, 0, 0, 0, 0, 0, 0]
  | 9 => [2, 0, 0, 1, 0, 0, 0, 1, 0]
  | 10 => [1, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  | 11 => [2, 0, 0, 3, 0, 1, 0, 1, 2, 3, 0]
  | 12 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 13 => [4, 0, 0, 1, 0, 1, 0, 3, 4, 1, 0, 7, 0]
  | 14 => [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  | 15 => [2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]
  | 16 => [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0]
  | 17 => [6, 0, 0, 5, 0, 1, 0, 3, 2, 3, 0, 1, 0, 1, 4, 3, 0]
  | 18 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 19 => [10, 0, 0, 1, 0, 5, 0, 5, 2, 1, 0, 1, 0, 3, 2, 3, 0, 1, 0]
  | 20 => [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 21 => [2, 0, 0, 3, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0]
  | 22 => [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]
  | 23 => [2, 0, 0, 3, 0, 1, 0, 1, 4, 3, 0, 5, 0, 1, 2, 5, 0, 1, 0, 1, 2, 5, 0]
  | 24 => [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 25 => [4, 0, 0, 1, 0, 1, 0, 3, 2, 0, 0, 1, 0, 3, 0, 1, 0, 1, 0, 0, 2, 1, 0, 5, 0]
  | 26 => [2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0]
  | 27 => [4, 0, 0, 1, 0, 0, 0, 3, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 3, 0, 0, 2, 1, 0]
  | 28 => [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0]
  | 29 => [2, 0, 0, 5, 0, 5, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 3, 2, 3, 0, 1, 2, 3, 10, 5, 0]
  | 30 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => [0]

/-- The witness for the pair `(n, k)`. -/
def wi (n k : ℕ) : ℕ := (tbl n).getD (k - 1) 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∀ k ∈ Finset.Icc 1 2,
    Nat.gcd k 2 ≠ 1 ∨ (wi 2 k < 2 ∧ Nat.Prime (wi 2 k * 2 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∀ k ∈ Finset.Icc 1 3,
    Nat.gcd k 3 ≠ 1 ∨ (wi 3 k < 3 ∧ Nat.Prime (wi 3 k * 3 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∀ k ∈ Finset.Icc 1 4,
    Nat.gcd k 4 ≠ 1 ∨ (wi 4 k < 4 ∧ Nat.Prime (wi 4 k * 4 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c5 : ∀ k ∈ Finset.Icc 1 5,
    Nat.gcd k 5 ≠ 1 ∨ (wi 5 k < 5 ∧ Nat.Prime (wi 5 k * 5 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c6 : ∀ k ∈ Finset.Icc 1 6,
    Nat.gcd k 6 ≠ 1 ∨ (wi 6 k < 6 ∧ Nat.Prime (wi 6 k * 6 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c7 : ∀ k ∈ Finset.Icc 1 7,
    Nat.gcd k 7 ≠ 1 ∨ (wi 7 k < 7 ∧ Nat.Prime (wi 7 k * 7 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c8 : ∀ k ∈ Finset.Icc 1 8,
    Nat.gcd k 8 ≠ 1 ∨ (wi 8 k < 8 ∧ Nat.Prime (wi 8 k * 8 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c9 : ∀ k ∈ Finset.Icc 1 9,
    Nat.gcd k 9 ≠ 1 ∨ (wi 9 k < 9 ∧ Nat.Prime (wi 9 k * 9 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c10 : ∀ k ∈ Finset.Icc 1 10,
    Nat.gcd k 10 ≠ 1 ∨ (wi 10 k < 10 ∧ Nat.Prime (wi 10 k * 10 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c11 : ∀ k ∈ Finset.Icc 1 11,
    Nat.gcd k 11 ≠ 1 ∨ (wi 11 k < 11 ∧ Nat.Prime (wi 11 k * 11 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c12 : ∀ k ∈ Finset.Icc 1 12,
    Nat.gcd k 12 ≠ 1 ∨ (wi 12 k < 12 ∧ Nat.Prime (wi 12 k * 12 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c13 : ∀ k ∈ Finset.Icc 1 13,
    Nat.gcd k 13 ≠ 1 ∨ (wi 13 k < 13 ∧ Nat.Prime (wi 13 k * 13 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c14 : ∀ k ∈ Finset.Icc 1 14,
    Nat.gcd k 14 ≠ 1 ∨ (wi 14 k < 14 ∧ Nat.Prime (wi 14 k * 14 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c15 : ∀ k ∈ Finset.Icc 1 15,
    Nat.gcd k 15 ≠ 1 ∨ (wi 15 k < 15 ∧ Nat.Prime (wi 15 k * 15 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c16 : ∀ k ∈ Finset.Icc 1 16,
    Nat.gcd k 16 ≠ 1 ∨ (wi 16 k < 16 ∧ Nat.Prime (wi 16 k * 16 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c17 : ∀ k ∈ Finset.Icc 1 17,
    Nat.gcd k 17 ≠ 1 ∨ (wi 17 k < 17 ∧ Nat.Prime (wi 17 k * 17 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c18 : ∀ k ∈ Finset.Icc 1 18,
    Nat.gcd k 18 ≠ 1 ∨ (wi 18 k < 18 ∧ Nat.Prime (wi 18 k * 18 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c19 : ∀ k ∈ Finset.Icc 1 19,
    Nat.gcd k 19 ≠ 1 ∨ (wi 19 k < 19 ∧ Nat.Prime (wi 19 k * 19 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c20 : ∀ k ∈ Finset.Icc 1 20,
    Nat.gcd k 20 ≠ 1 ∨ (wi 20 k < 20 ∧ Nat.Prime (wi 20 k * 20 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c21 : ∀ k ∈ Finset.Icc 1 21,
    Nat.gcd k 21 ≠ 1 ∨ (wi 21 k < 21 ∧ Nat.Prime (wi 21 k * 21 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c22 : ∀ k ∈ Finset.Icc 1 22,
    Nat.gcd k 22 ≠ 1 ∨ (wi 22 k < 22 ∧ Nat.Prime (wi 22 k * 22 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c23 : ∀ k ∈ Finset.Icc 1 23,
    Nat.gcd k 23 ≠ 1 ∨ (wi 23 k < 23 ∧ Nat.Prime (wi 23 k * 23 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c24 : ∀ k ∈ Finset.Icc 1 24,
    Nat.gcd k 24 ≠ 1 ∨ (wi 24 k < 24 ∧ Nat.Prime (wi 24 k * 24 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c25 : ∀ k ∈ Finset.Icc 1 25,
    Nat.gcd k 25 ≠ 1 ∨ (wi 25 k < 25 ∧ Nat.Prime (wi 25 k * 25 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c26 : ∀ k ∈ Finset.Icc 1 26,
    Nat.gcd k 26 ≠ 1 ∨ (wi 26 k < 26 ∧ Nat.Prime (wi 26 k * 26 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c27 : ∀ k ∈ Finset.Icc 1 27,
    Nat.gcd k 27 ≠ 1 ∨ (wi 27 k < 27 ∧ Nat.Prime (wi 27 k * 27 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c28 : ∀ k ∈ Finset.Icc 1 28,
    Nat.gcd k 28 ≠ 1 ∨ (wi 28 k < 28 ∧ Nat.Prime (wi 28 k * 28 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c29 : ∀ k ∈ Finset.Icc 1 29,
    Nat.gcd k 29 ≠ 1 ∨ (wi 29 k < 29 ∧ Nat.Prime (wi 29 k * 29 + k)) := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c30 : ∀ k ∈ Finset.Icc 1 30,
    Nat.gcd k 30 ≠ 1 ∨ (wi 30 k < 30 ∧ Nat.Prime (wi 30 k * 30 + k)) := by
  decide

end OMA.CoprimePrimeFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a083414_R1.H1 := by
  intro n hn h1n k hk1 hkn hcop
  have hi : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk1, hkn⟩
  interval_cases n
  · exact absurd h1n (by omega)
  · exact absurd h1n (by omega)
  · have hg : Nat.gcd k 2 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c2 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 2 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 3 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c3 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 3 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 4 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c4 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 4 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 5 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c5 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 5 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 6 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c6 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 6 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 7 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c7 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 7 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 8 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c8 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 8 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 9 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c9 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 9 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 10 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c10 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 10 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 11 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c11 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 11 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 12 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c12 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 12 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 13 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c13 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 13 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 14 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c14 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 14 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 15 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c15 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 15 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 16 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c16 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 16 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 17 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c17 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 17 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 18 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c18 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 18 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 19 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c19 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 19 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 20 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c20 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 20 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 21 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c21 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 21 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 22 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c22 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 22 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 23 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c23 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 23 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 24 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c24 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 24 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 25 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c25 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 25 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 26 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c26 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 26 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 27 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c27 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 27 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 28 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c28 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 28 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 29 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c29 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 29 k, hp.1, hp.2⟩
  · have hg : Nat.gcd k 30 = 1 := hcop
    have hc := OMA.CoprimePrimeFin.c30 k hi
    rcases hc with hne | hp
    · exact absurd hg hne
    · exact ⟨OMA.CoprimePrimeFin.wi 30 k, hp.1, hp.2⟩
