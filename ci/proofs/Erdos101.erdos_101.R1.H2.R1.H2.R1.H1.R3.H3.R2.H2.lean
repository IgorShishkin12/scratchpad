import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2
import Mathlib

/-!
Step `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.H2`.

A closed arithmetic side-condition of its reduction, discharged from the
division-with-remainder identities.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H2 := by
  intros
  first
    | ring
    | exact Nat.mul_comm _ _
    | rw [Nat.mul_comm]
