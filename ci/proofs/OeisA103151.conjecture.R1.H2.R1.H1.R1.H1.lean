import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
Step `OeisA103151.conjecture.R1.H2.R1.H1.R1.H1`: every `4 <= n <= 120` has a Lemoine-type witness, hence in particular the even `n = 2 mod 3` ones.

A direct finite verification. The range is split into one goal per value by `interval_cases` and
each goal is evaluated by `decide`, so no external lemma is needed beyond the definitions.
-/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n h4 h120 hm hp he
  interval_cases n
  all_goals
    decide
