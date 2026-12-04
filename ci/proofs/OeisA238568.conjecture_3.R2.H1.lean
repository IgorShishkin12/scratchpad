import OMAReductions.R_OeisA238568_conjecture_3_R2
import Mathlib

/-!
Step `OeisA238568.conjecture_3.R2.H1`: every `6 < n <= 100` has `0 < k < n` with `n^2 + primeCounting (k*n) - 1` prime; the table `kw` supplies `k`.

A direct finite verification. The range is split into one goal per value by `interval_cases` and
each goal is evaluated by `decide`, so no external lemma is needed beyond the definitions.
-/

namespace OMA.A238568c3

/-- Witness index `k` for each `n` of the certified range. -/
def kw : Nat -> Nat
  | 7 => 5
  | 8 => 1
  | 9 => 3
  | 10 => 1
  | 11 => 3
  | 12 => 6
  | 13 => 10
  | 14 => 4
  | 15 => 4
  | 16 => 5
  | 17 => 4
  | 18 => 5
  | 19 => 12
  | 20 => 4
  | 21 => 4
  | 22 => 1
  | 23 => 3
  | 24 => 4
  | 25 => 6
  | 26 => 12
  | 27 => 16
  | 28 => 7
  | 29 => 3
  | 30 => 4
  | 31 => 1
  | 32 => 11
  | 33 => 16
  | 34 => 3
  | 35 => 7
  | 36 => 9
  | 37 => 7
  | 38 => 7
  | 39 => 6
  | 40 => 2
  | 41 => 1
  | 42 => 15
  | 43 => 2
  | 44 => 1
  | 45 => 6
  | 46 => 1
  | 47 => 12
  | 48 => 13
  | 49 => 8
  | 50 => 13
  | 51 => 7
  | 52 => 4
  | 53 => 14
  | 54 => 11
  | 55 => 8
  | 56 => 8
  | 57 => 24
  | 58 => 4
  | 59 => 8
  | 60 => 6
  | 61 => 9
  | 62 => 15
  | 63 => 11
  | 64 => 24
  | 65 => 17
  | 66 => 1
  | 67 => 1
  | 68 => 5
  | 69 => 2
  | 70 => 2
  | 71 => 3
  | 72 => 7
  | 73 => 17
  | 74 => 16
  | 75 => 2
  | 76 => 23
  | 77 => 9
  | 78 => 8
  | 79 => 2
  | 80 => 1
  | 81 => 9
  | 82 => 2
  | 83 => 1
  | 84 => 3
  | 85 => 1
  | 86 => 5
  | 87 => 1
  | 88 => 18
  | 89 => 9
  | 90 => 1
  | 91 => 18
  | 92 => 3
  | 93 => 3
  | 94 => 14
  | 95 => 11
  | 96 => 1
  | 97 => 1
  | 98 => 19
  | 99 => 20
  | 100 => 3
  | _ => 1

end OMA.A238568c3

open OMA.A238568c3

set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_OeisA238568_conjecture_3_R2.H1 := by
  intro n h6 h100
  interval_cases n
  all_goals refine ⟨kw n, ?_, ?_, ?_⟩ <;> decide
