import OMAReductions.R_OeisA218585_conjecture_1_R2
import Mathlib

/-!
Step `OeisA218585.conjecture_1.R2.H1`: every `2 <= n <= 100` except `n = 8` is `x + y` with `0 < x <= y` and `x^2 + x*y + y^2` prime.

A finite verification. A witness table is checked value by value with `interval_cases`
followed by `decide`, and the main statement is assembled from the resulting facts.
-/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  intro n h2 h100 hne
  interval_cases n
  all_goals
    first
      | exact absurd rfl hne
      | decide
