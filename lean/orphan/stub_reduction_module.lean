import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1

open AlgebraicTopology CategoryTheory Limits
open scoped ContinuousMap

def H2 : Prop :=
  ∀ {K L A : ChainComplex AddCommGrpCat ℕ} (i : A ⟶ K) (j : A ⟶ L)
    (f : K ⟶ L) (w : CategoryStruct.comp i f = j) [Mono i] [Mono j]
    (hiso : ∀ n, IsIso (HomologicalComplex.homologyMap f n)),
    ∀ n, IsIso (HomologicalComplex.homologyMap
      (cokernel.map i j (𝟙 A) f (by simpa [w])) n)

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1
