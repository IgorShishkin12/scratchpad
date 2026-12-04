import OMAReductions.R_OeisA230507_conjecture_1_R2
import Mathlib

/-!
Step `OeisA230507.conjecture_1.R2.H1`: every `2 < n <= 200` is `x + y + z` with `2x+1, 2x^3+1, 2y+1, 2y^3+1, 2z+1, 2z^3+1` all prime.

A direct finite verification. The range is split into one goal per value by `interval_cases` and
each goal is evaluated by `decide`, so no external lemma is needed beyond the definitions.
-/

set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_OeisA230507_conjecture_1_R2.H1 := by
  intro n h2 h200
  interval_cases n
  all_goals
    decide
