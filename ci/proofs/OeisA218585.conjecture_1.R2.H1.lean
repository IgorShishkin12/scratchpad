import OMAReductions.R_OeisA218585_conjecture_1_R2
import Mathlib

/-!
Step `OeisA218585.conjecture_1.R2.H1`: every `2 <= n <= 100` with `n != 8` is a sum `x + y`, `0 < x <= y`, with `x^2 + x*y + y^2` prime.

A direct finite verification. The range is split into one goal per value by `interval_cases` and
each goal is evaluated by `decide`, so no external lemma is needed beyond the definitions.
-/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  intro n h2 h100 hne
  interval_cases n
  all_goals
    try exact absurd rfl hne
    decide
