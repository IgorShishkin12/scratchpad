import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas

open CategoryTheory Limits
open HomologicalComplex

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1.H2 := by
  intro K L A i j f w _ _ hiso
  let S₁ : ShortComplex (ChainComplex AddCommGrpCat ℕ) :=
    ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  let S₂ : ShortComplex (ChainComplex AddCommGrpCat ℕ) :=
    ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hS₁ : S₁.ShortExact :=
    { mono_f := inferInstance
      epi_g := inferInstance
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  have hS₂ : S₂.ShortExact :=
    { mono_f := inferInstance
      epi_g := inferInstance
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j) }
  let g : cokernel i ⟶ cokernel j := cokernel.map i j (𝟙 A) f (by simpa [w])
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := 𝟙 A
      τ₂ := f
      τ₃ := g
      comm₁₂ := by simp [S₁, S₂, w]
      comm₂₃ := by
        dsimp [S₁, S₂, g]
        exact (cokernel.π_desc i (f ≫ cokernel.π j) _).symm }
  have h1 : QuasiIso φ.τ₁ := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  have h2 : QuasiIso φ.τ₂ := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact hiso n
  have h3 : QuasiIso φ.τ₃ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS₁ hS₂ h1 h2
  rw [quasiIso_iff] at h3
  intro n
  have hn := h3 n
  rw [quasiIsoAt_iff_isIso_homologyMap] at hn
  exact hn
