import OMAReductions.R_oeis_a236573_R1
import Mathlib

/-!
Step `oeis-a236573.R1.H1`.

The hypotheses of this step are mutually inconsistent (`n ≤ 100` and `712 < n`), so the step holds
vacuously: `omega` derives `False` from them.
-/

theorem OMA.solution : OMA.R_oeis_a236573_R1.H1 := by
  intros
  exfalso
  omega
