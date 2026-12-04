import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
Step `OeisA103151.conjecture.R1.H2.R1.H1.R1.H1`: every `4 <= n <= 120` has a Lemoine witness, so in particular the even `n = 2 [MOD 3]` ones with composite `n-1`.

A finite verification. A witness table is checked value by value with `interval_cases`
followed by `decide`, and the main statement is assembled from the resulting facts.
-/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n h4 h120 hm hp he
  interval_cases n
  all_goals decide
