import OMAReductions.R_OeisA230507_conjecture_1_R2
import Mathlib

/-!
Step `OeisA230507.conjecture_1.R2.H1`: `0 < a n` for every `2 < n <= 200`.

Instead of evaluating the double sum defining `a n`, a witness pair `(x, y)` is tabulated for each
value and the corresponding summand is shown to be `1`. Since all summands are non-negative,
`Finset.single_le_sum` gives `0 < a n` at both levels of the sum.

-/

namespace OMA.A230507

open Finset Nat

def w : Nat -> Nat × Nat
  | 3 => (1, 1)
  | 4 => (1, 1)
  | 5 => (1, 2)
  | 6 => (2, 2)
  | 7 => (1, 1)
  | 8 => (1, 2)
  | 9 => (2, 2)
  | 10 => (2, 2)
  | 11 => (1, 5)
  | 12 => (2, 5)
  | 13 => (1, 6)
  | 14 => (2, 6)
  | 15 => (5, 5)
  | 16 => (5, 5)
  | 17 => (5, 6)
  | 18 => (6, 6)
  | 19 => (1, 9)
  | 20 => (2, 9)
  | 21 => (6, 6)
  | 22 => (2, 9)
  | 23 => (5, 9)
  | 24 => (6, 9)
  | 25 => (5, 9)
  | 26 => (6, 9)
  | 27 => (9, 9)
  | 28 => (6, 11)
  | 29 => (9, 9)
  | 30 => (1, 9)
  | 31 => (9, 11)
  | 32 => (1, 11)
  | 33 => (11, 11)
  | 34 => (5, 9)
  | 35 => (6, 9)
  | 36 => (5, 11)
  | 37 => (6, 11)
  | 38 => (9, 9)
  | 39 => (9, 9)
  | 40 => (9, 11)
  | 41 => (1, 20)
  | 42 => (2, 20)
  | 43 => (1, 21)
  | 44 => (2, 21)
  | 45 => (5, 20)
  | 46 => (6, 20)
  | 47 => (5, 21)
  | 48 => (6, 21)
  | 49 => (9, 20)
  | 50 => (9, 20)
  | 51 => (11, 20)
  | 52 => (11, 20)
  | 53 => (11, 21)
  | 54 => (2, 26)
  | 55 => (9, 20)
  | 56 => (9, 21)
  | 57 => (5, 26)
  | 58 => (6, 26)
  | 59 => (1, 29)
  | 60 => (20, 20)
  | 61 => (20, 20)
  | 62 => (20, 21)
  | 63 => (21, 21)
  | 64 => (6, 29)
  | 65 => (5, 30)
  | 66 => (20, 20)
  | 67 => (20, 21)
  | 68 => (21, 21)
  | 69 => (11, 29)
  | 70 => (20, 21)
  | 71 => (21, 21)
  | 72 => (20, 26)
  | 73 => (21, 26)
  | 74 => (9, 30)
  | 75 => (20, 26)
  | 76 => (21, 26)
  | 77 => (21, 26)
  | 78 => (26, 26)
  | 79 => (21, 29)
  | 80 => (20, 30)
  | 81 => (26, 26)
  | 82 => (26, 26)
  | 83 => (9, 30)
  | 84 => (26, 29)
  | 85 => (26, 29)
  | 86 => (26, 30)
  | 87 => (29, 29)
  | 88 => (29, 29)
  | 89 => (29, 30)
  | 90 => (30, 30)
  | 91 => (21, 35)
  | 92 => (1, 5)
  | 93 => (29, 29)
  | 94 => (29, 30)
  | 95 => (30, 30)
  | 96 => (26, 35)
  | 97 => (9, 44)
  | 98 => (1, 11)
  | 99 => (29, 35)
  | 100 => (30, 35)
  | 101 => (6, 9)
  | 102 => (29, 29)
  | 103 => (29, 30)
  | 104 => (30, 30)
  | 105 => (35, 35)
  | 106 => (9, 11)
  | 107 => (1, 20)
  | 108 => (20, 44)
  | 109 => (21, 44)
  | 110 => (6, 9)
  | 111 => (5, 20)
  | 112 => (5, 21)
  | 113 => (1, 26)
  | 114 => (26, 44)
  | 115 => (9, 20)
  | 116 => (1, 29)
  | 117 => (29, 44)
  | 118 => (30, 44)
  | 119 => (2, 21)
  | 120 => (5, 29)
  | 121 => (5, 30)
  | 122 => (1, 35)
  | 123 => (35, 44)
  | 124 => (9, 29)
  | 125 => (9, 30)
  | 126 => (5, 35)
  | 127 => (6, 35)
  | 128 => (21, 21)
  | 129 => (5, 29)
  | 130 => (9, 35)
  | 131 => (1, 44)
  | 132 => (44, 44)
  | 133 => (21, 26)
  | 134 => (9, 30)
  | 135 => (5, 44)
  | 136 => (6, 44)
  | 137 => (21, 30)
  | 138 => (26, 26)
  | 139 => (9, 44)
  | 140 => (1, 44)
  | 141 => (11, 44)
  | 142 => (21, 35)
  | 143 => (21, 26)
  | 144 => (29, 29)
  | 145 => (29, 30)
  | 146 => (30, 30)
  | 147 => (26, 35)
  | 148 => (9, 44)
  | 149 => (9, 44)
  | 150 => (20, 44)
  | 151 => (21, 44)
  | 152 => (21, 35)
  | 153 => (29, 29)
  | 154 => (29, 30)
  | 155 => (30, 30)
  | 156 => (26, 44)
  | 157 => (26, 35)
  | 158 => (29, 30)
  | 159 => (29, 44)
  | 160 => (30, 44)
  | 161 => (21, 44)
  | 162 => (21, 30)
  | 163 => (20, 44)
  | 164 => (21, 44)
  | 165 => (35, 44)
  | 166 => (26, 44)
  | 167 => (21, 35)
  | 168 => (29, 44)
  | 169 => (30, 44)
  | 170 => (30, 44)
  | 171 => (30, 30)
  | 172 => (29, 44)
  | 173 => (1, 86)
  | 174 => (2, 86)
  | 175 => (35, 44)
  | 176 => (21, 44)
  | 177 => (5, 86)
  | 178 => (6, 86)
  | 179 => (29, 30)
  | 180 => (30, 30)
  | 181 => (9, 86)
  | 182 => (1, 86)
  | 183 => (11, 86)
  | 184 => (2, 86)
  | 185 => (30, 44)
  | 186 => (5, 86)
  | 187 => (6, 86)
  | 188 => (6, 86)
  | 189 => (11, 44)
  | 190 => (9, 86)
  | 191 => (1, 95)
  | 192 => (20, 86)
  | 193 => (21, 86)
  | 194 => (2, 96)
  | 195 => (5, 95)
  | 196 => (6, 95)
  | 197 => (5, 96)
  | 198 => (26, 86)
  | 199 => (9, 95)
  | 200 => (9, 95)
  | _ => (1, 1)

theorem sum_pos {s : Finset Nat} {f : Nat -> Nat} (k : Nat) (hk : k ∈ s) (hf : 1 ≤ f k) :
    0 < ∑ i ∈ s, f i := by
  have h1 : f k ≤ ∑ i ∈ s, f i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
  omega

set_option maxRecDepth 800000 in
set_option maxHeartbeats 20000000 in
theorem wok1 : ∀ m ∈ Finset.Icc 3 22,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  decide

set_option maxRecDepth 800000 in
set_option maxHeartbeats 20000000 in
theorem wok2 : ∀ m ∈ Finset.Icc 23 42,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  decide

set_option maxRecDepth 800000 in
set_option maxHeartbeats 20000000 in
theorem wok3 : ∀ m ∈ Finset.Icc 43 62,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  decide

set_option maxRecDepth 800000 in
set_option maxHeartbeats 20000000 in
theorem wok4 : ∀ m ∈ Finset.Icc 63 82,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  decide

set_option maxRecDepth 800000 in
set_option maxHeartbeats 20000000 in
theorem wok5 : ∀ m ∈ Finset.Icc 83 102,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  decide

set_option maxRecDepth 800000 in
set_option maxHeartbeats 20000000 in
theorem wok6 : ∀ m ∈ Finset.Icc 103 122,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  decide

set_option maxRecDepth 800000 in
set_option maxHeartbeats 20000000 in
theorem wok7 : ∀ m ∈ Finset.Icc 123 142,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  decide

set_option maxRecDepth 800000 in
set_option maxHeartbeats 20000000 in
theorem wok8 : ∀ m ∈ Finset.Icc 143 162,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  decide

set_option maxRecDepth 800000 in
set_option maxHeartbeats 20000000 in
theorem wok9 : ∀ m ∈ Finset.Icc 163 182,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  decide

set_option maxRecDepth 800000 in
set_option maxHeartbeats 20000000 in
theorem wok10 : ∀ m ∈ Finset.Icc 183 200,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  decide

theorem wok_all : ∀ m ∈ Finset.Icc 3 200,
    (w m).1 ∈ Finset.Icc 1 (m / 3) ∧
      (w m).2 ∈ Finset.Icc (w m).1 ((m - (w m).1) / 2) ∧
      Nat.Prime (2 * (w m).1 + 1) ∧
      Nat.Prime (2 * (w m).1 ^ 3 + 1) ∧
      Nat.Prime (2 * (w m).2 + 1) ∧
      Nat.Prime (2 * (w m).2 ^ 3 + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) + 1) ∧
      Nat.Prime (2 * (m - (w m).1 - (w m).2) ^ 3 + 1) := by
  intro m hm
  have hlo : 3 ≤ m := (Finset.mem_Icc.mp hm).1
  have hhi : m ≤ 200 := (Finset.mem_Icc.mp hm).2
  first
    | exact wok1 m ⟨by omega, by omega⟩
    | exact wok2 m ⟨by omega, by omega⟩
    | exact wok3 m ⟨by omega, by omega⟩
    | exact wok4 m ⟨by omega, by omega⟩
    | exact wok5 m ⟨by omega, by omega⟩
    | exact wok6 m ⟨by omega, by omega⟩
    | exact wok7 m ⟨by omega, by omega⟩
    | exact wok8 m ⟨by omega, by omega⟩
    | exact wok9 m ⟨by omega, by omega⟩
    | exact wok10 m ⟨by omega, by omega⟩

end OMA.A230507

open Finset Nat OMA.A230507

theorem OMA.solution : OMA.R_OeisA230507_conjecture_1_R2.H1 := by
  intro n h2 h200
  obtain ⟨hx, hy, p1, p2, p3, p4, p5, p6⟩ :=
    wok_all n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hone : 1 ≤ (if Nat.Prime (2 * (w n).1 + 1) ∧ Nat.Prime (2 * (w n).1 ^ 3 + 1) ∧
        Nat.Prime (2 * (w n).2 + 1) ∧ Nat.Prime (2 * (w n).2 ^ 3 + 1) ∧
        Nat.Prime (2 * (n - (w n).1 - (w n).2) + 1) ∧
        Nat.Prime (2 * (n - (w n).1 - (w n).2) ^ 3 + 1) then 1 else 0) := by
    rw [if_pos ⟨p1, p2, p3, p4, p5, p6⟩]
  have hinner : 0 < ∑ y ∈ Finset.Icc (w n).1 ((n - (w n).1) / 2),
      (if Nat.Prime (2 * (w n).1 + 1) ∧ Nat.Prime (2 * (w n).1 ^ 3 + 1) ∧
          Nat.Prime (2 * y + 1) ∧ Nat.Prime (2 * y ^ 3 + 1) ∧
          Nat.Prime (2 * (n - (w n).1 - y) + 1) ∧
          Nat.Prime (2 * (n - (w n).1 - y) ^ 3 + 1) then 1 else 0) :=
    sum_pos (w n).2 hy hone
  have houter : 0 < ∑ x ∈ Finset.Icc 1 (n / 3),
      ∑ y ∈ Finset.Icc x ((n - x) / 2),
        (if Nat.Prime (2 * x + 1) ∧ Nat.Prime (2 * x ^ 3 + 1) ∧
            Nat.Prime (2 * y + 1) ∧ Nat.Prime (2 * y ^ 3 + 1) ∧
            Nat.Prime (2 * (n - x - y) + 1) ∧
            Nat.Prime (2 * (n - x - y) ^ 3 + 1) then 1 else 0) :=
    sum_pos (w n).1 hx hinner
  have hsum : OeisA230507.a n = ∑ x ∈ Finset.Icc 1 (n / 3),
      ∑ y ∈ Finset.Icc x ((n - x) / 2),
        (if Nat.Prime (2 * x + 1) ∧ Nat.Prime (2 * x ^ 3 + 1) ∧
            Nat.Prime (2 * y + 1) ∧ Nat.Prime (2 * y ^ 3 + 1) ∧
            Nat.Prime (2 * (n - x - y) + 1) ∧
            Nat.Prime (2 * (n - x - y) ^ 3 + 1) then 1 else 0) := rfl
  rw [hsum]
  exact houter
