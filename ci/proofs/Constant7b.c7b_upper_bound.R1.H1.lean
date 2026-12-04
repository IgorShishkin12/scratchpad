import OMAReductions.R_Constant7b_c7b_upper_bound_R1
import Mathlib

-- Step Constant7b.c7b_upper_bound.R1.H1
-- Credit: @IgorShishkin12

lemma probe1 : OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by decide
lemma probe2 : OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by omega
lemma probe3 : OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by norm_num
lemma probe4 : OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by simp
lemma probe5 : OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by linarith
lemma probe6 : OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by ring
lemma probe7 : OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by exact?
lemma probe8 : OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by apply?
lemma probe9 : OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by aesop

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by exact?
