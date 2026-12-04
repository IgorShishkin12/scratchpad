import OMAReductions.R_OeisA233544_conjecture_1_R2

/-!
Step `OeisA233544.conjecture_1.R2.H1`: `0 < a n` for every `1 < n ≤ 256`.

For each `n` of the certified range an explicit index `k ≤ 8` with `2 * k ^ 2 ≤ n` is exhibited such
that `σ 1 (k ^ 2) + (n - k ^ 2).totient` is prime. `σ 1 x` is rewritten to the sum over
`Nat.divisors x` and the totient to `Nat.totient_eq_card_coprime`; both are then expressed as
explicit `Finset` sums over `Finset.range`, which `decide` evaluates.
-/

set_option maxRecDepth 1000000 in
namespace OMA.A233544

open OeisA233544 Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Witness index for each `n` of the certified finite range. -/
def kw : Nat -> Nat
  | 16 => 2
  | 17 => 2
  | 21 => 2
  | 25 => 2
  | 26 => 2
  | 31 => 3
  | 34 => 4
  | 36 => 2
  | 40 => 2
  | 45 => 2
  | 46 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 4
  | 57 => 2
  | 65 => 2
  | 66 => 2
  | 67 => 2
  | 69 => 3
  | 70 => 3
  | 71 => 2
  | 73 => 4
  | 79 => 2
  | 81 => 2
  | 82 => 2
  | 85 => 2
  | 86 => 2
  | 88 => 2
  | 91 => 3
  | 93 => 3
  | 97 => 2
  | 103 => 2
  | 105 => 2
  | 106 => 3
  | 113 => 3
  | 117 => 4
  | 121 => 2
  | 122 => 4
  | 124 => 3
  | 129 => 2
  | 130 => 2
  | 131 => 3
  | 137 => 5
  | 139 => 2
  | 141 => 3
  | 142 => 4
  | 144 => 5
  | 145 => 6
  | 148 => 3
  | 156 => 2
  | 157 => 2
  | 160 => 3
  | 161 => 2
  | 162 => 3
  | 163 => 3
  | 165 => 2
  | 166 => 2
  | 169 => 4
  | 171 => 2
  | 173 => 2
  | 175 => 5
  | 176 => 3
  | 177 => 2
  | 178 => 5
  | 181 => 3
  | 184 => 4
  | 186 => 2
  | 188 => 3
  | 189 => 2
  | 193 => 3
  | 197 => 2
  | 201 => 8
  | 202 => 2
  | 204 => 3
  | 205 => 2
  | 206 => 2
  | 208 => 2
  | 211 => 2
  | 213 => 4
  | 214 => 3
  | 216 => 6
  | 220 => 2
  | 221 => 4
  | 226 => 2
  | 232 => 2
  | 236 => 3
  | 237 => 2
  | 241 => 2
  | 243 => 4
  | 245 => 6
  | 246 => 5
  | 247 => 3
  | 248 => 2
  | 249 => 4
  | 250 => 4
  | 254 => 2
  | 256 => 2  | _ => 1

theorem mem_Icc_iff_range (x d : Nat) : d ∈ Finset.Icc 1 x ↔ d ∈ Finset.range (x + 1) := by
  rw [Finset.mem_Icc, Finset.mem_range, Nat.succ_le_iff, Nat.lt_succ_iff]

theorem sigma_one_eq_range (x : Nat) :
    σ 1 x = ∑ d ∈ Finset.range (x + 1), if d ∣ x then d else 0 := by
  have h1 : σ 1 x = ∑ d ∈ x.divisors, d := ArithmeticFunction.sigma_one_apply x
  have h2 : ∑ d ∈ x.divisors, d =
      ∑ d ∈ Finset.Ico 1 (x + 1), if d ∣ x then d else 0 := by
    rw [Nat.divisors, Finset.sum_filter]
  have h3 : ∑ d ∈ Finset.Ico 1 (x + 1), (if d ∣ x then d else 0) =
      ∑ d ∈ Finset.range (x + 1), if d ∣ x then d else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_Ico, mem_range, Nat.succ_le_iff, Nat.lt_succ_iff]
  rw [h1, h2, h3]

/-- The totient as an explicit count over `range m`. -/
theorem btot_eq (m : Nat) :
    (∑ i ∈ Finset.range m, if m.Coprime i then 1 else 0) = m.totient := by
  rw [Nat.totient_eq_card_coprime, ← Finset.card_eq_sum_ones]

theorem sum_pos {s : Finset Nat} {f : Nat -> Nat} (k : Nat) (hk : k ∈ s) (hf : 1 ≤ f k) :
    0 < ∑ i ∈ s, f i := by
  have h1 : ∑ i ∈ s.erase k, f i + f k = ∑ i ∈ s, f i := Finset.sum_erase_add f s hk
  have h2 : 0 ≤ ∑ i ∈ s.erase k, f i := Finset.sum_nonneg fun _ _ => Nat.zero_le _
  omega

end OMA.A233544

open OMA.A233544
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R2.H1 := by
  intro n hn1 hn2
  have hwit : ∀ m ∈ Finset.Icc 2 256,
      1 ≤ OMA.A233544.kw m ∧ OMA.A233544.kw m ≤ m ∧ OMA.A233544.kw m ≤ 8 ∧
        2 * OMA.A233544.kw m ^ 2 ≤ m ∧
        Nat.Prime ((∑ d ∈ Finset.range (OMA.A233544.kw m ^ 2 + 1),
              if d ∣ OMA.A233544.kw m ^ 2 then d else 0)
          + ∑ i ∈ Finset.range (m - OMA.A233544.kw m ^ 2), if m.Coprime i then 1 else 0) := by
    decide
  obtain ⟨hk1, hkn, hk8, hk, hp⟩ := hwit n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hs : σ 1 (OMA.A233544.kw n ^ 2) = ∑ d ∈ Finset.range (OMA.A233544.kw n ^ 2 + 1),
      if d ∣ OMA.A233544.kw n ^ 2 then d else 0 :=
    OMA.A233544.sigma_one_eq_range (OMA.A233544.kw n ^ 2)
  have hb : (∑ i ∈ Finset.range (n - OMA.A233544.kw n ^ 2),
      if (n - OMA.A233544.kw n ^ 2).Coprime i then 1 else 0) =
      (n - OMA.A233544.kw n ^ 2).totient := OMA.A233544.btot_eq (n - OMA.A233544.kw n ^ 2)
  have hprime : Nat.Prime (σ 1 (OMA.A233544.kw n ^ 2) + (n - OMA.A233544.kw n ^ 2).totient) := by
    rw [hs, hb]
    exact hp
  have hmem : OMA.A233544.kw n ∈
      (Finset.Icc 1 n).filter (fun j => 2 * j ^ 2 ≤ n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, hk⟩
  have hone : 1 ≤ (if Nat.Prime (σ 1 (OMA.A233544.kw n ^ 2) +
      (n - OMA.A233544.kw n ^ 2).totient) then 1 else 0) := by
    rw [if_pos hprime]
  have hle : 1 ≤ ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 2 * j ^ 2 ≤ n),
      (if Nat.Prime (σ 1 (j ^ 2) + (n - j ^ 2).totient) then 1 else 0) :=
    OMA.A233544.sum_pos _ hmem hone
  have hsum : ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 2 * j ^ 2 ≤ n),
      (if Nat.Prime (σ 1 (j ^ 2) + (n - j ^ 2).totient) then 1 else 0) =
      OeisA233544.a n := by
    rw [OeisA233544.a]
  rw [← hsum]
  exact hle
