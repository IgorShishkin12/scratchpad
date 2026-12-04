import OMAReductions.R_Green5_green_5_variants_kedlaya_R1
import Mathlib

-- Step Green5.green_5.variants.kedlaya.R1.H1
-- Credit: @IgorShishkin12

lemma probe1 : OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by decide
lemma probe2 : OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by omega
lemma probe3 : OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by norm_num
lemma probe4 : OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by simp
lemma probe5 : OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by linarith
lemma probe6 : OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by ring
lemma probe7 : OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by exact?
lemma probe8 : OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by apply?
lemma probe9 : OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by aesop

theorem OMA.solution : OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by exact?
