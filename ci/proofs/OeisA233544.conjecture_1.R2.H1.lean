import OMAReductions.R_OeisA233544_conjecture_1_R2

-- Step OeisA233544.conjecture_1.R2.H1: a(n) > 0 for every 1 < n <= 256.
-- For each n in the range an explicit index k with 2*k^2 <= n is exhibited such that
-- sigma(k^2) + totient(n - k^2) is prime. Both arithmetic functions are mirrored as
-- explicit Finset sums so that the primality check is discharged by decide.
-- Credit: @IgorShishkin12

namespace OMA.A233544

open OeisA233544 Finset Nat

/-- Witness index for each n of the certified finite range. -/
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

private theorem mem_divisors_iff (x d : Nat) :
    d ∈ x.divisors ↔ d ∣ x ∧ 1 ≤ d ∧ d ≤ x := by
  rw [Nat.divisors]
  simp only [mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, h1, by omega⟩, fun ⟨h3, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

private theorem sigma_one_eq (x : Nat) :
    σ 1 x = ∑ d ∈ Finset.Icc 1 x, if x % d == true then d else 0 := by
  rw [ArithmeticFunction.sigma_apply]
  refine Finset.sum_bij (fun d _ ↦ d) (fun d hd ↦ (mem_divisors_iff x d).mp hd)
    (fun d hd ↦ (mem_divisors_iff x d).mpr hd) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem btot_eq (m : Nat) :
    (∑ i ∈ Finset.Icc 1 m, if Nat.beq (Nat.gcd i m) 1 then 1 else 0) = m.totient := by
  have h1 : ∑ i ∈ Finset.Icc 1 m, (if Nat.beq (Nat.gcd i m) 1 then 1 else 0) =
      ((Finset.Icc 1 m).filter (fun i ↦ Nat.beq (Nat.gcd i m) 1)).card := by
    rw [← Finset.sum_boole]
    congr 1; ext i; simp only [Finset.mem_filter]; exact Iff.rfl
  have h2 : ((Finset.Icc 1 m).filter (fun i ↦ Nat.beq (Nat.gcd i m) 1)) =
      ((Finset.Icc 1 m).filter (fun i ↦ Nat.gcd i m = 1)) := by
    ext i; simp only [mem_filter, Nat.beq_eq_true]
  have h3 : ((Finset.Icc 1 m).filter (fun i ↦ Nat.gcd i m = 1)) =
      ((Finset.Icc 1 m).filter (fun i ↦ Nat.Coprime i m)) := by
    congr 1; ext i; exact Nat.coprime_iff_gcd_eq_one
  rw [h1, h2, h3, ← Nat.totient_eq_card_totient, Nat.totient]
  congr 1; ext i; simp only [mem_filter, mem_Icc, Nat.mem_Ico]
  exact ⟨fun ⟨⟨h1', _⟩, h2'⟩ ↦ ⟨h1', by omega, h2'⟩, fun ⟨h1', _, h2'⟩ ↦ ⟨⟨h1', by omega⟩, h2'⟩⟩

private theorem pos_of_witness (n k : Nat)
    (hk : k ∈ (Finset.Icc 1 n).filter (fun j ↦ 2 * j ^ 2 ≤ n))
    (hp : Nat.Prime (σ 1 (k ^ 2) + (n - k ^ 2).totient)) : 0 < a n := by
  have hs : σ 1 (k ^ 2) =
      ∑ d ∈ Finset.Icc 1 (k ^ 2), if k ^ 2 % d == true then d else 0 := sigma_one_eq (k ^ 2)
  have hb : (∑ i ∈ Finset.Icc 1 (n - k ^ 2),
      if Nat.beq (Nat.gcd i (n - k ^ 2)) 1 then 1 else 0) = (n - k ^ 2).totient :=
    btot_eq (n - k ^ 2)
  have hkey : Nat.Prime (∑ d ∈ Finset.Icc 1 (k ^ 2), if k ^ 2 % d == true then d else 0
      + ∑ i ∈ Finset.Icc 1 (n - k ^ 2),
          if Nat.beq (Nat.gcd i (n - k ^ 2)) 1 then 1 else 0) := by
    rw [hs, hb]; exact hp
  have hone : (if Nat.Prime (σ 1 (k ^ 2) + (n - k ^ 2).totient) then 1 else 0) = 1 := if_pos hp
  have hle : 1 ≤ ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ 2 * j ^ 2 ≤ n),
      (if Nat.Prime (σ 1 (j ^ 2) + (n - j ^ 2).totient) then 1 else 0) :=
    Finset.single_le_sum (fun _ _ ↦ by omega) hone hk
  have hsum : ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ 2 * j ^ 2 ≤ n),
      (if Nat.Prime (σ 1 (j ^ 2) + (n - j ^ 2).totient) then 1 else 0) = a n := by
    rw [a]
  rw [← hsum]
  exact hle

theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R2.H1 := by
  intro n hn1 hn2
  have hwit : ∀ m ∈ Finset.Icc 2 256,
      let k := kw m
      2 * k ^ 2 ≤ m ∧
        Nat.Prime (∑ d ∈ Finset.Icc 1 (k ^ 2), if k ^ 2 % d == true then d else 0
          + ∑ i ∈ Finset.Icc 1 (m - k ^ 2),
              if Nat.beq (Nat.gcd i (m - k ^ 2)) 1 then 1 else 0) := by
    decide
  obtain ⟨hk, hp⟩ := hwit n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact pos_of_witness n (kw n)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
      have hpos : 1 ≤ kw n := by
        have h2 := hk
        have h3 : 2 * kw n ^ 2 ≤ n := hk.1
        omega
      exact hpos, by
      have h3 : 2 * kw n ^ 2 ≤ n := hk.1
      nlinarith⟩, hk⟩) hp

end OMA.A233544
