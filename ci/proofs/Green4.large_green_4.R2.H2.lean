import OMAReductions.R_Green4_large_green_4_R2
import Mathlib

-- Step Green4.large_green_4.R2.H2
-- Credit: @IgorShishkin12

lemma probe1 : OMA.R_Green4_large_green_4_R2.H2 := by decide
lemma probe2 : OMA.R_Green4_large_green_4_R2.H2 := by omega
lemma probe3 : OMA.R_Green4_large_green_4_R2.H2 := by norm_num
lemma probe4 : OMA.R_Green4_large_green_4_R2.H2 := by simp
lemma probe5 : OMA.R_Green4_large_green_4_R2.H2 := by linarith
lemma probe6 : OMA.R_Green4_large_green_4_R2.H2 := by ring
lemma probe7 : OMA.R_Green4_large_green_4_R2.H2 := by exact?
lemma probe8 : OMA.R_Green4_large_green_4_R2.H2 := by apply?
lemma probe9 : OMA.R_Green4_large_green_4_R2.H2 := by aesop

theorem OMA.solution : OMA.R_Green4_large_green_4_R2.H2 := by exact?
