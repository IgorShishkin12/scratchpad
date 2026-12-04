import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2_H2_R1
import Mathlib
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Equiv

/-! ===== ported module `Submission.Homology.SingularPair` ===== -/
section Ported_Submission_Homology_SingularPair
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Singular homology of a pair

Integral singular homology of a topological space `X` and of a pair `(X, A)` with `A : Set X`,
built on Mathlib's `singularChainComplexFunctor` and on the relative homology of a pair of
simplicial sets (`SSetPair.homology`): the singular chains of `A` form a subcomplex of those of
`X` through the inclusion, and `Hrel R X A n` is the homology of the cokernel complex.  We
record the long exact sequence of the pair (`les_exact₁/₂/₃`), functoriality (`HrelMap`), and
homotopy invariance (`homologyIso`, `isZero_of_contractible`).

Everything is universe polymorphic (`TopCat.{u}`, coefficients in `ModuleCat.{u} ℤ`, default
coefficient object `Z := ModuleCat.of ℤ (ULift.{u} ℤ)`) because the project's theorems quantify
over `M : Type*`.
-/

open CategoryTheory Limits AlgebraicTopology HomologicalComplex

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

/-- coefficient ring object -/
abbrev Z : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

example : Abelian (ModuleCat.{u} ℤ) := inferInstance
example : HasCoproducts.{u} (ModuleCat.{u} ℤ) := inferInstance
example : CategoryWithHomology (ModuleCat.{u} ℤ) := inferInstance
instance : TopCat.toSSet.{u}.PreservesMonomorphisms := inferInstance

variable (R : ModuleCat.{u} ℤ)

/-- singular chain complex functor with coefficients `R` -/
abbrev Cf : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj R

/-- singular chains -/
abbrev C (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} ℤ) ℕ := (Cf R).obj X

/-- singular homology -/
abbrev H (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj R).obj X

example (X : TopCat.{u}) (n : ℕ) : H R X n = (C R X).homology n := rfl
example (X : TopCat.{u}) : C R X = (TopCat.toSSet.obj X).chainComplex R := rfl

/-- inclusion of a subspace -/
def incl (X : TopCat.{u}) (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance (X : TopCat.{u}) (A : Set X) : Mono (incl X A) :=
  (TopCat.mono_iff_injective _).2 Subtype.val_injective

/-- the singular subcomplex of simplices with image in `A` -/
abbrev singSub (X : TopCat.{u}) (A : Set X) : (TopCat.toSSet.obj X).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (incl X A))

lemma mem_singSub_iff (X : TopCat.{u}) (A : Set X) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ (singSub X A).obj n ↔ Set.range (X.toSSetObjEquiv n σ) ⊆ A := by
  constructor
  · rintro ⟨τ, rfl⟩ _ ⟨x, rfl⟩
    exact ((TopCat.of A).toSSetObjEquiv n τ x).2
  · intro h
    refine ⟨(TopCat.toSSetObjEquiv _ n).symm ⟨fun x => ⟨X.toSSetObjEquiv n σ x, h ⟨x, rfl⟩⟩,
      by fun_prop⟩, ?_⟩
    apply (X.toSSetObjEquiv n).injective
    ext x
    rfl

/-- the pair of simplicial sets `Sing A ↪ Sing X` -/
def pair (X : TopCat.{u}) (A : Set X) : SSetPair.{u} :=
  SSetPair.of (TopCat.toSSet.map (incl X A))

/-- relative singular homology -/
abbrev Hrel (X : TopCat.{u}) (A : Set X) (n : ℕ) : ModuleCat.{u} ℤ :=
  (pair X A).homology R n

example (X : TopCat.{u}) (A : Set X) (n : ℕ) : (pair X A).right.homology R n = H R X n := rfl
example (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    (pair X A).left.homology R n = H R (TopCat.of A) n := rfl

/-- `H_n(A) → H_n(X)` -/
abbrev inclMap (X : TopCat.{u}) (A : Set X) (n : ℕ) : H R (TopCat.of A) n ⟶ H R X n :=
  SSet.homologyMap (pair X A).hom R n

example (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    inclMap R X A n = homologyMap ((Cf R).map (incl X A)) n := rfl

/-- `H_n(X) → H_n(X, A)` -/
abbrev relπ (X : TopCat.{u}) (A : Set X) (n : ℕ) : H R X n ⟶ Hrel R X A n :=
  (pair X A).homologyπ R n

/-- `H_{n+1}(X, A) → H_n(A)` -/
abbrev δ (X : TopCat.{u}) (A : Set X) (n : ℕ) : Hrel R X A (n + 1) ⟶ H R (TopCat.of A) n :=
  (pair X A).homologyδ R (n + 1) n rfl

theorem les_exact₁ (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    (ShortComplex.mk (δ R X A n) (inclMap R X A n)
      ((pair X A).homologyδ_comp R (n + 1) n rfl :)).Exact :=
  (pair X A).homology_exact₁ R (n + 1) n rfl

theorem les_exact₂ (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    (ShortComplex.mk (inclMap R X A n) (relπ R X A n)
      ((pair X A).homologyMap_hom_homologyπ R n :)).Exact :=
  (pair X A).homology_exact₂ R n

theorem les_exact₃ (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    (ShortComplex.mk (relπ R X A (n + 1)) (δ R X A n)
      ((pair X A).comp_homologyδ R (n + 1) n rfl :)).Exact :=
  (pair X A).homology_exact₃ R (n + 1) n rfl

/-- maps of pairs -/
def pairMap {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    pair X A ⟶ pair Y B :=
  SSetPair.homMk (TopCat.toSSet.map (TopCat.ofHom ⟨hf.restrict, by fun_prop⟩))
    (TopCat.toSSet.map f)
    (by
      show TopCat.toSSet.map _ ≫ TopCat.toSSet.map (incl Y B) =
        TopCat.toSSet.map (incl X A) ≫ TopCat.toSSet.map f
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

abbrev HrelMap {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f A B)
    (n : ℕ) : Hrel R X A n ⟶ Hrel R Y B n :=
  SSetPair.homologyMap (pairMap f hf) R n

/-- homotopy equivalence ⇒ chain homotopy equivalence -/
def chainHomotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : HomotopyEquiv (C R (TopCat.of X)) (C R (TopCat.of Y)) where
  hom := (Cf R).map (TopCat.ofHom e.toFun)
  inv := (Cf R).map (TopCat.ofHom e.invFun)
  homotopyHomInvId := by
    rw [← Functor.map_comp]
    exact (TopCat.Homotopy.singularChainComplexFunctorObjMap (X := TopCat.of X) (Y := TopCat.of X)
      (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (g := 𝟙 _)
      (Classical.choice e.left_inv) R).trans (Homotopy.ofEq (by simp))
  homotopyInvHomId := by
    rw [← Functor.map_comp]
    exact (TopCat.Homotopy.singularChainComplexFunctorObjMap (X := TopCat.of Y) (Y := TopCat.of Y)
      (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (g := 𝟙 _)
      (Classical.choice e.right_inv) R).trans (Homotopy.ofEq (by simp))

def homologyIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : H R (TopCat.of X) n ≅ H R (TopCat.of Y) n :=
  haveI : IsIso (homologyMap (chainHomotopyEquiv R e).hom n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  @asIso _ _ _ _ _ this

theorem isZero_of_contractible (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) : IsZero (H R (TopCat.of X) n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  let e' : ContinuousMap.HomotopyEquiv X PUnit.{u + 1} :=
    e.trans (Homeomorph.homeomorphOfUnique Unit PUnit.{u + 1}).toHomotopyEquiv
  have h1 : IsZero (H R (TopCat.of PUnit.{u + 1}) n) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n R (TopCat.of PUnit.{u + 1}) hn
  have h2 : H R (TopCat.of X) n ≅ H R (TopCat.of PUnit.{u + 1}) n := homologyIso R e' n
  exact h1.of_iso h2

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_SingularPair

/-! ===== ported module `Submission.Homology.Bockstein` ===== -/
section Ported_Submission_Homology_Bockstein
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# The Bockstein short exact sequence of coefficients

For `d : ℕ` we consider the short exact sequence of coefficient objects
`0 → ℤ →(·d) ℤ → ℤ/d → 0` in `ModuleCat.{u} ℤ` (with `ℤ` and `ℤ/d` lifted to universe `u`:
`Z = ModuleCat.of ℤ (ULift ℤ)`, `Zd d = ModuleCat.of ℤ (ULift (ZMod d))`).  Applying the
singular chain complex functor of a space `X` degreewise gives the short exact sequence of
chain complexes `0 → C(X;ℤ) →d C(X;ℤ) → C(X;ℤ/d) → 0` (`bocksteinSC`,
`bocksteinSC_shortExact`): degreewise the maps are coproducts of copies of the coefficient
maps, and coproducts are exact in `ModuleCat ℤ` (AB4, which we derive from AB5 through the
forgetful functor to abelian groups because Mathlib's instance only covers `ModuleCat.{u} R`
with `R : Type u`).

The associated homology long exact sequence (`bockstein_exact₁/₂/₃`) has as its first map
multiplication by `d` on `H_k(X;ℤ)` (`homologyMap_bockstein_f`); consequently if
`H_k(X;ℤ/d) = 0` then every class of `H_k(X;ℤ)` is divisible by `d`
(`exists_smul_eq_of_isZero`).
-/

open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

/-! ### Exactness of coproducts in `ModuleCat.{u} ℤ` -/

/-- `ModuleCat.{u} ℤ` satisfies AB5 (Mathlib's instance requires the ring to live in `Type u`). -/
instance ab5_moduleCat_int : AB5 (ModuleCat.{u} ℤ) :=
  ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J (forget₂ _ AddCommGrpCat.{u})⟩

local instance : HasFiniteBiproducts (ModuleCat.{u} ℤ) := Abelian.hasFiniteBiproducts
instance ab4_moduleCat_int : AB4 (ModuleCat.{u} ℤ) := AB4.of_AB5 _

/-- the functor `R ↦ ∐ (fun _ : ι ↦ R)` -/
abbrev sigmaFun (ι : Type u) : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} ℤ := sigmaConst.flip.obj ι

lemma sigmaFun_map (ι : Type u) {R R' : ModuleCat.{u} ℤ} (φ : R ⟶ R') :
    (sigmaFun ι).map φ = Limits.Sigma.map (fun _ : ι => φ) := rfl

/-- `sigmaFun ι` is the composite of the constant functor and `colim` -/
def sigmaFunIso (ι : Type u) :
    (Functor.const (Discrete ι) ⋙ colim : ModuleCat.{u} ℤ ⥤ _) ≅ sigmaFun ι :=
  NatIso.ofComponents (fun _ => HasColimit.isoOfNatIso Discrete.natIsoFunctor) (by
    intro R R' φ
    apply colimit.hom_ext
    rintro ⟨j⟩
    simp)

instance (ι : Type u) : (sigmaFun ι).Additive where
  map_add {_ _ f g} := by
    apply Sigma.hom_ext
    intro i
    simp [Preadditive.comp_add]

instance (ι : Type u) : PreservesFiniteLimits (sigmaFun ι) :=
  preservesFiniteLimits_of_natIso (sigmaFunIso ι)

instance (ι : Type u) : PreservesFiniteColimits (sigmaFun ι) :=
  preservesFiniteColimits_of_natIso (sigmaFunIso ι)

/-! ### The coefficient sequence `0 → ℤ → ℤ → ℤ/d → 0` -/

/-- coefficient object `ℤ/d` -/
abbrev Zd (d : ℕ) : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} (ZMod d))

instance (d : ℕ) [NeZero d] : Finite (Zd.{u} d) := inferInstanceAs (Finite (ULift (ZMod d)))

/-- multiplication by `d` -/
def mulD (d : ℕ) : Z.{u} ⟶ Z.{u} := ModuleCat.ofHom ((d : ℤ) • LinearMap.id)

/-- reduction mod `d` -/
def redD (d : ℕ) : Z.{u} ⟶ Zd.{u} d :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
    (Int.castAddHom (ZMod d)).toIntLinearMap ∘ₗ ULift.moduleEquiv.toLinearMap)

lemma mulD_eq (d : ℕ) : mulD.{u} d = (d : ℤ) • 𝟙 Z.{u} := by
  ext x
  simp [mulD]

lemma mulD_hom_apply (d : ℕ) (x : Z.{u}) : (mulD d).hom x = ULift.up ((d : ℤ) * x.down) := rfl

lemma redD_hom_apply (d : ℕ) (x : Z.{u}) : (redD d).hom x = ULift.up (x.down : ZMod d) := rfl

lemma mulD_comp_redD (d : ℕ) : mulD.{u} d ≫ redD d = 0 := by
  ext x
  simp [mulD, redD]

/-- the short complex `ℤ →d ℤ → ℤ/d` -/
def coefSC (d : ℕ) : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk (mulD d) (redD d) (mulD_comp_redD d)

theorem coefSC_shortExact (d : ℕ) [NeZero d] : (coefSC.{u} d).ShortExact := by
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne d
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have : (d : ℤ) ∣ x.down := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact congrArg ULift.down hx
    obtain ⟨c, hc⟩ := this
    exact ⟨ULift.up c, ULift.ext _ _ (by change (d : ℤ) * c = x.down; rw [hc])⟩
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    have h : (d : ℤ) * x.down = (d : ℤ) * y.down := congrArg ULift.down hxy
    exact ULift.ext _ _ (mul_left_cancel₀ hd h)
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    exact ⟨ULift.up (y.down.cast : ℤ), ULift.ext _ _ (ZMod.intCast_zmod_cast y.down)⟩

/-! ### The Bockstein short exact sequence of singular chains -/

variable (d : ℕ) (X : TopCat.{u})

/-- the singular chain complex of `X` as a functor of the coefficients -/
abbrev chainsOf : ModuleCat.{u} ℤ ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℤ)).flip.obj X

lemma chainsOf_map_f {R R' : ModuleCat.{u} ℤ} (φ : R ⟶ R') (k : ℕ) :
    ((chainsOf X).map φ).f k =
      Limits.Sigma.map (fun _ : (TopCat.toSSet.obj X) _⦋k⦌ => φ) := rfl

/-- the short complex `C(X;ℤ) →d C(X;ℤ) → C(X;ℤ/d)` -/
def bocksteinSC : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).map (mulD d)).app X)
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).map (redD d)).app X)
    (by rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, mulD_comp_redD]; simp)

@[simp] lemma bocksteinSC_X₁ : (bocksteinSC d X).X₁ = C Z X := rfl
@[simp] lemma bocksteinSC_X₂ : (bocksteinSC d X).X₂ = C Z X := rfl
@[simp] lemma bocksteinSC_X₃ : (bocksteinSC d X).X₃ = C (Zd d) X := rfl

@[simp] lemma bocksteinSC_f :
    (bocksteinSC d X).f = ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).map (mulD d)).app X :=
  rfl

@[simp] lemma bocksteinSC_g :
    (bocksteinSC d X).g = ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).map (redD d)).app X :=
  rfl

lemma bocksteinSC_eq : bocksteinSC d X = (coefSC d).map (chainsOf X) := rfl

lemma bocksteinSC_map_eval (k : ℕ) :
    (bocksteinSC d X).map (eval _ _ k) =
      (coefSC d).map (sigmaFun ((TopCat.toSSet.obj X) _⦋k⦌)) := rfl

theorem bocksteinSC_shortExact [NeZero d] : (bocksteinSC d X).ShortExact := by
  rw [shortExact_iff_degreewise_shortExact]
  intro k
  rw [bocksteinSC_map_eval]
  exact (coefSC_shortExact d).map_of_exact _

/-! ### The Bockstein long exact sequence -/

/-- the Bockstein connecting morphism `H_{k+1}(X;ℤ/d) ⟶ H_k(X;ℤ)` -/
def bocksteinδ [NeZero d] (k : ℕ) : H (Zd d) X (k + 1) ⟶ H Z X k :=
  (bocksteinSC_shortExact d X).δ (k + 1) k rfl

theorem bockstein_exact₁ [NeZero d] (k : ℕ) :
    (ShortComplex.mk (bocksteinδ d X k) (homologyMap (bocksteinSC d X).f k)
      ((bocksteinSC_shortExact d X).δ_comp (k + 1) k rfl)).Exact :=
  (bocksteinSC_shortExact d X).homology_exact₁ (k + 1) k rfl

theorem bockstein_exact₂ [NeZero d] (k : ℕ) :
    (ShortComplex.mk (homologyMap (bocksteinSC d X).f k) (homologyMap (bocksteinSC d X).g k)
      (by rw [← homologyMap_comp, (bocksteinSC d X).zero, homologyMap_zero])).Exact :=
  (bocksteinSC_shortExact d X).homology_exact₂ k

theorem bockstein_exact₃ [NeZero d] (k : ℕ) :
    (ShortComplex.mk (homologyMap (bocksteinSC d X).g (k + 1)) (bocksteinδ d X k)
      ((bocksteinSC_shortExact d X).comp_δ (k + 1) k rfl)).Exact :=
  (bocksteinSC_shortExact d X).homology_exact₃ (k + 1) k rfl

/-- the first map of the Bockstein sequence is multiplication by `d` -/
theorem homologyMap_bockstein_f (k : ℕ) :
    homologyMap (bocksteinSC d X).f k = (d : ℤ) • 𝟙 (H Z X k) := by
  show homologyMap (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).map (mulD d)).app X) k = _
  rw [mulD_eq, CategoryTheory.Functor.map_zsmul, NatTrans.app_zsmul,
    CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact ((homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) k).map_zsmul).trans
    (by rw [CategoryTheory.Functor.map_id]; rfl)

/-- if `H_k(X;ℤ/d) = 0`, every integral class is divisible by `d` -/
theorem exists_smul_eq_of_isZero [NeZero d] (k : ℕ) (h : IsZero (H (Zd d) X k)) (g : H Z X k) :
    ∃ g' : H Z X k, (d : ℤ) • g' = g := by
  have hepi : Epi (homologyMap (bocksteinSC d X).f k) :=
    (bockstein_exact₂ d X k).epi_f (h.eq_zero_of_tgt _)
  obtain ⟨g', hg'⟩ := (ModuleCat.epi_iff_surjective _).1 hepi g
  refine ⟨g', ?_⟩
  rw [homologyMap_bockstein_f] at hg'
  rw [← hg']
  rfl

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Bockstein

/-! ===== ported module `Submission.Homology.Naturality` ===== -/
section Ported_Submission_Homology_Naturality
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Naturality, the augmentation and reduced zeroth homology

This module complements `Submission.Homology.SingularPair` with

* functoriality of relative homology (`HrelMap_id`, `HrelMap_comp`) and naturality of the
  three maps of the long exact sequence of a pair (`δ_natural`, `relπ_natural`,
  `inclMap_natural`);
* naturality of the augmentation `ε : H₀(X) → R` (`ε_natural`);
* reduced zeroth homology `Hred₀ R X := kernel (ε R X)` with its functoriality (`Hred₀Map`),
  invariance under homotopy equivalences (`Hred₀Iso`), vanishing for path connected spaces
  (`isZero_Hred₀_of_pathConnected`) and the computation `Hred₀ ≅ R` for a two-point space
  (`Hred₀_two_points`, more generally `Hred₀IsoOfTwoPoints`);
* the pieces of the long exact sequence of a pair with reduced `H₀`
  (`les_red_exact₁/₂/₃`), obtained from general lemmas (`exact_kernelLift₃/₂₃/₁₂`) saying that
  exactness in `ModuleCat ℤ` is inherited by kernels of compatible augmentations.

Convention: maps induced in absolute homology are written `Hmap R f n`, which is
`((singularHomologyFunctor _ n).obj R).map f`; it is definitionally (but not reducibly) equal
to `homologyMap ((Cf R).map f) n` (see `Hmap_eq_homologyMap`).  Statements are phrased with
`Hmap` because `H R X n` only unfolds to `(C R X).homology n` at default transparency, which
makes `rw` fragile on mixed goals; all proofs go through `exact` at that transparency.
-/

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Simplicial

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

/-! ### Maps in absolute homology -/

/-- the map `H_n(X) → H_n(Y)` induced by `f : X ⟶ Y` -/
abbrev Hmap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) : H R X n ⟶ H R Y n :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj R).map f

lemma Hmap_eq_homologyMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    Hmap R f n = homologyMap ((Cf R).map f) n := rfl

@[simp]
lemma Hmap_id (X : TopCat.{u}) (n : ℕ) : Hmap R (𝟙 X) n = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ _


lemma Hmap_comp {X Y W : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ W) (n : ℕ) :
    Hmap R (f ≫ g) n = Hmap R f n ≫ Hmap R g n :=
  CategoryTheory.Functor.map_comp _ _ _

lemma inclMap_eq_Hmap (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    inclMap R X A n = Hmap R (incl X A) n := rfl

lemma homologyIso_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (homologyIso R e n).hom = Hmap R (TopCat.ofHom e.toFun) n := rfl

instance isIso_Hmap_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    IsIso (Hmap R (TopCat.ofHom e.toFun) n) :=
  ⟨(homologyIso R e n).inv, (homologyIso R e n).hom_inv_id, (homologyIso R e n).inv_hom_id⟩

/-! ### Functoriality of relative homology -/

/-- restriction of a map of spaces to subspaces -/
def restr {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨hf.restrict, by fun_prop⟩

@[simp]
lemma restr_apply {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f A B)
    (a : A) : restr f hf a = ⟨f a, hf a.2⟩ := rfl

lemma restr_comp_incl {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) : restr f hf ≫ incl Y B = incl X A ≫ f := rfl

lemma pairMap_left {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) : (pairMap f hf).left = TopCat.toSSet.map (restr f hf) := rfl

lemma pairMap_right {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) : (pairMap f hf).right = TopCat.toSSet.map f := rfl

lemma restr_id (X : TopCat.{u}) (A : Set X) (hf : Set.MapsTo (𝟙 X) A A) :
    restr (𝟙 X) hf = 𝟙 (TopCat.of A) := by
  ext x
  rfl

lemma restr_comp {X Y W : TopCat.{u}} {A : Set X} {B : Set Y} {D : Set W}
    (f : X ⟶ Y) (g : Y ⟶ W) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B D)
    (hfg : Set.MapsTo (f ≫ g) A D) :
    restr (f ≫ g) hfg = restr f hf ≫ restr g hg := by
  ext x
  rfl

lemma pairMap_id (X : TopCat.{u}) (A : Set X) (hf : Set.MapsTo (𝟙 X) A A) :
    pairMap (𝟙 X) hf = 𝟙 (pair X A) := by
  refine MorphismProperty.Comma.Hom.ext' (CommaMorphism.ext ?_ ?_)
  · change TopCat.toSSet.map (restr (𝟙 X) hf) = 𝟙 _
    rw [restr_id, CategoryTheory.Functor.map_id]
  · rfl

lemma pairMap_comp {X Y W : TopCat.{u}} {A : Set X} {B : Set Y} {D : Set W}
    (f : X ⟶ Y) (g : Y ⟶ W) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B D)
    (hfg : Set.MapsTo (f ≫ g) A D) :
    pairMap (f ≫ g) hfg = pairMap f hf ≫ pairMap g hg := by
  refine MorphismProperty.Comma.Hom.ext' (CommaMorphism.ext ?_ ?_)
  · change TopCat.toSSet.map (restr (f ≫ g) hfg) =
      TopCat.toSSet.map (restr f hf) ≫ TopCat.toSSet.map (restr g hg)
    rw [restr_comp f g hf hg hfg, CategoryTheory.Functor.map_comp]
  · change TopCat.toSSet.map (f ≫ g) = TopCat.toSSet.map f ≫ TopCat.toSSet.map g
    rw [CategoryTheory.Functor.map_comp]

theorem HrelMap_id (X : TopCat.{u}) (A : Set X) (hf : Set.MapsTo (𝟙 X) A A) (n : ℕ) :
    HrelMap R (𝟙 X) hf n = 𝟙 _ := by
  rw [HrelMap, pairMap_id, SSetPair.homologyMap_id]

theorem HrelMap_comp {X Y W : TopCat.{u}} {A : Set X} {B : Set Y} {D : Set W}
    (f : X ⟶ Y) (g : Y ⟶ W) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B D)
    (hfg : Set.MapsTo (f ≫ g) A D) (n : ℕ) :
    HrelMap R (f ≫ g) hfg n = HrelMap R f hf n ≫ HrelMap R g hg n := by
  rw [HrelMap, pairMap_comp f g hf hg hfg, SSetPair.homologyMap_comp]

/-! ### Naturality of the long exact sequence of a pair -/

/-- the morphism of short exact sequences of chain complexes induced by a map of pairs -/
def scMap {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    (pair X A).chainComplexShortComplex R ⟶ (pair Y B).chainComplexShortComplex R where
  τ₁ := (Cf R).map (restr f hf)
  τ₂ := (Cf R).map f
  τ₃ := SSetPair.chainComplexMap (pairMap f hf) R
  comm₁₂ := ((SSetPair.chainComplexFunctorLeftToRight _).app R).naturality (pairMap f hf)
  comm₂₃ := ((SSetPair.chainComplexFunctorπ _).app R).naturality (pairMap f hf)

/-- naturality of the connecting morphism `H_{n+1}(X, A) → H_n(A)` -/
theorem δ_natural {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) (n : ℕ) :
    δ R X A n ≫ Hmap R (restr f hf) n = HrelMap R f hf (n + 1) ≫ δ R Y B n :=
  HomologySequence.δ_naturality (scMap R f hf) _ _ (n + 1) n rfl

theorem δ_natural' {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) (n : ℕ) :
    δ R X A n ≫ homologyMap ((Cf R).map (restr f hf)) n = HrelMap R f hf (n + 1) ≫ δ R Y B n :=
  δ_natural R f hf n

lemma chainComplexπ_natural {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) :
    ((SSetPair.chainComplexFunctorRight _).obj R).map (pairMap f hf) ≫
      ((SSetPair.chainComplexFunctorπ _).app R).app (pair Y B) =
    ((SSetPair.chainComplexFunctorπ _).app R).app (pair X A) ≫
      ((SSetPair.chainComplexFunctor _).obj R).map (pairMap f hf) :=
  ((SSetPair.chainComplexFunctorπ _).app R).naturality (pairMap f hf)

/-- naturality of the maps `H_n(X) → H_n(X, A)` -/
theorem relπ_natural {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) (n : ℕ) :
    relπ R X A n ≫ HrelMap R f hf n = Hmap R f n ≫ relπ R Y B n := by
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n) (chainComplexπ_natural R f hf)
  simp only [homologyMap_comp] at h
  exact h.symm

theorem relπ_natural' {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) (n : ℕ) :
    relπ R X A n ≫ HrelMap R f hf n = homologyMap ((Cf R).map f) n ≫ relπ R Y B n :=
  relπ_natural R f hf n

/-- naturality of the maps `H_n(A) → H_n(X)` -/
theorem inclMap_natural {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) (n : ℕ) :
    inclMap R X A n ≫ Hmap R f n = Hmap R (restr f hf) n ≫ inclMap R Y B n := by
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (((SSetPair.chainComplexFunctorLeftToRight _).app R).naturality (pairMap f hf))
  simp only [homologyMap_comp] at h
  exact h.symm

theorem inclMap_natural' {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) (n : ℕ) :
    inclMap R X A n ≫ homologyMap ((Cf R).map f) n =
      homologyMap ((Cf R).map (restr f hf)) n ≫ inclMap R Y B n :=
  inclMap_natural R f hf n

/-! ### The augmentation -/

/-- the augmentation `H₀(X) → R` -/
abbrev ε (X : TopCat.{u}) : H R X 0 ⟶ R := X.singularHomology₀ε R


lemma ι_inv_iCycles (X : SSet.{u}) (x : X _⦋0⦌) :
    X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
  rw [← cancel_mono ((X.chainComplex R).iCycles 0)]
  simp

/-- naturality of the augmentation of simplicial sets -/
lemma homology₀ε_natural {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  rw [SSet.homologyMap, ← cancel_epi ((X.chainComplex R).homologyπ 0), homologyπ_naturality_assoc,
    ← cancel_epi (inv ((X.chainComplex R).iCycles 0))]
  apply SSet.chainComplex_hom_ext
  intro x
  rw [ι_inv_iCycles_assoc, ι_inv_iCycles_assoc, liftCycles_comp_cyclesMap_assoc]
  simp

/-- naturality of the augmentation -/
@[simp]
theorem ε_natural {X Y : TopCat.{u}} (f : X ⟶ Y) : Hmap R f 0 ≫ ε R Y = ε R X :=
  homology₀ε_natural R (TopCat.toSSet.map f)

theorem ε_natural' {X Y : TopCat.{u}} (f : X ⟶ Y) :
    homologyMap ((Cf R).map f) 0 ≫ Y.singularHomology₀ε R = X.singularHomology₀ε R :=
  ε_natural R f

@[simp]
theorem inclMap_ε (X : TopCat.{u}) (A : Set X) : inclMap R X A 0 ≫ ε R X = ε R (TopCat.of A) :=
  ε_natural R (incl X A)

theorem isIso_ε_of_pathConnected (X : TopCat.{u}) [PathConnectedSpace X] : IsIso (ε R X) :=
  inferInstance

theorem isIso_ε_of_contractible (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    IsIso (ε R (TopCat.of X)) :=
  inferInstance

/-! ### Reduced zeroth homology -/

/-- reduced zeroth homology, the kernel of the augmentation -/
abbrev Hred₀ (X : TopCat.{u}) : ModuleCat.{u} ℤ := kernel (ε R X)

/-- the inclusion `H̃₀(X) → H₀(X)` -/
abbrev Hred₀ι (X : TopCat.{u}) : Hred₀ R X ⟶ H R X 0 := kernel.ι (ε R X)

instance (X : TopCat.{u}) : Mono (Hred₀ι R X) := inferInstance

@[simp]
lemma Hred₀ι_ε (X : TopCat.{u}) : Hred₀ι R X ≫ ε R X = 0 := kernel.condition _

/-- the map induced on reduced zeroth homology -/
def Hred₀Map {X Y : TopCat.{u}} (f : X ⟶ Y) : Hred₀ R X ⟶ Hred₀ R Y :=
  kernel.lift _ (Hred₀ι R X ≫ Hmap R f 0) (by rw [Category.assoc, ε_natural, kernel.condition])

@[simp]
lemma Hred₀Map_ι {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Hred₀Map R f ≫ Hred₀ι R Y = Hred₀ι R X ≫ Hmap R f 0 :=
  kernel.lift_ι _ _ _

@[simp]
lemma Hred₀Map_id (X : TopCat.{u}) : Hred₀Map R (𝟙 X) = 𝟙 _ := by
  rw [← cancel_mono (Hred₀ι R X), Hred₀Map_ι, Hmap_id, Category.comp_id, Category.id_comp]


lemma Hred₀Map_comp {X Y W : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ W) :
    Hred₀Map R (f ≫ g) = Hred₀Map R f ≫ Hred₀Map R g := by
  rw [← cancel_mono (Hred₀ι R W), Hred₀Map_ι, Hmap_comp, Category.assoc, Hred₀Map_ι,
    Hred₀Map_ι_assoc]

lemma mono_Hred₀Map_of_mono {X Y : TopCat.{u}} (f : X ⟶ Y) [Mono (Hmap R f 0)] :
    Mono (Hred₀Map R f) :=
  mono_of_mono_fac (Hred₀Map_ι R f)

/-- a map inducing an isomorphism on `H₀` induces an isomorphism on `H̃₀` -/
def Hred₀MapIso {X Y : TopCat.{u}} (f : X ⟶ Y) [IsIso (Hmap R f 0)] : Hred₀ R X ≅ Hred₀ R Y :=
  kernel.mapIso (ε R X) (ε R Y) (asIso (Hmap R f 0)) (Iso.refl R)
    (by rw [Iso.refl_hom, Category.comp_id, asIso_hom, ε_natural])

lemma Hred₀MapIso_hom {X Y : TopCat.{u}} (f : X ⟶ Y) [IsIso (Hmap R f 0)] :
    (Hred₀MapIso R f).hom = Hred₀Map R f := rfl

instance isIso_Hred₀Map {X Y : TopCat.{u}} (f : X ⟶ Y) [IsIso (Hmap R f 0)] :
    IsIso (Hred₀Map R f) :=
  ⟨(Hred₀MapIso R f).inv, (Hred₀MapIso R f).hom_inv_id, (Hred₀MapIso R f).inv_hom_id⟩

/-- homotopy invariance of reduced zeroth homology -/
def Hred₀Iso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : Hred₀ R (TopCat.of X) ≅ Hred₀ R (TopCat.of Y) :=
  Hred₀MapIso R (TopCat.ofHom e.toFun)

lemma Hred₀Iso_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    (Hred₀Iso R e).hom = Hred₀Map R (TopCat.ofHom e.toFun) := rfl

/-- reduced zeroth homology is invariant under homeomorphisms -/
def Hred₀IsoOfHomeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Hred₀ R (TopCat.of X) ≅ Hred₀ R (TopCat.of Y) :=
  Hred₀Iso R e.toHomotopyEquiv

theorem isZero_Hred₀_of_pathConnected (X : TopCat.{u}) [PathConnectedSpace X] :
    IsZero (Hred₀ R X) :=
  (isZero_zero _).of_iso (kernel.ofMono (ε R X))

theorem isZero_Hred₀_of_contractible (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    IsZero (Hred₀ R (TopCat.of X)) :=
  isZero_Hred₀_of_pathConnected R (TopCat.of X)

/-! ### Reduced zeroth homology of a two-point space -/

section two

open scoped Classical

variable {ι : Type u} (a b : ι)

/-- projection onto the `c`-th summand -/
def prj (c : ι) : ∐ (fun _ : ι ↦ R) ⟶ R := Sigma.desc (fun i ↦ if i = c then 𝟙 R else 0)

@[simp]
lemma ι_prj_self (c : ι) : Sigma.ι (fun _ : ι ↦ R) c ≫ prj R c = 𝟙 R := by
  simp [prj]


lemma ι_prj_ne {i c : ι} (h : i ≠ c) : Sigma.ι (fun _ : ι ↦ R) i ≫ prj R c = 0 := by
  simp [prj, h]

lemma sub_comp_sigmaDesc_id :
    (Sigma.ι (fun _ : ι ↦ R) a - Sigma.ι (fun _ : ι ↦ R) b) ≫ Sigma.desc (fun _ : ι ↦ 𝟙 R) = 0 := by
  simp [Preadditive.sub_comp]

variable (hab : a ≠ b) (hcov : ∀ i, i = a ∨ i = b)
include hab hcov

lemma prj_total : prj R a ≫ Sigma.ι (fun _ : ι ↦ R) a + prj R b ≫ Sigma.ι (fun _ : ι ↦ R) b =
    𝟙 _ := by
  ext i
  rcases hcov i with rfl | rfl
  · simp [Preadditive.comp_add, ι_prj_ne_assoc R hab]
  · simp [Preadditive.comp_add, ι_prj_ne_assoc R hab.symm]

lemma sigmaDesc_id_eq : Sigma.desc (fun _ : ι ↦ 𝟙 R) = prj R a + prj R b := by
  ext i
  rcases hcov i with rfl | rfl
  · simp [Preadditive.comp_add, ι_prj_ne R hab]
  · simp [Preadditive.comp_add, ι_prj_ne R hab.symm]

/-- `R → R ⊕ R`, `r ↦ (r, -r)` is a kernel of the codiagonal -/
def isLimitKernelForkTwo :
    IsLimit (KernelFork.ofι _ (sub_comp_sigmaDesc_id R a b)) :=
  KernelFork.IsLimit.ofι _ _ (fun g _ ↦ g ≫ prj R a)
    (fun g hg ↦ by
      have h1 : g ≫ prj R a + g ≫ prj R b = 0 := by
        rw [← Preadditive.comp_add, ← sigmaDesc_id_eq R a b hab hcov, hg]
      have h2 : g ≫ prj R b = -(g ≫ prj R a) := by
        rw [eq_neg_iff_add_eq_zero, add_comm, h1]
      calc (g ≫ prj R a) ≫ (Sigma.ι (fun _ : ι ↦ R) a - Sigma.ι (fun _ : ι ↦ R) b)
          = g ≫ prj R a ≫ Sigma.ι (fun _ : ι ↦ R) a + g ≫ prj R b ≫ Sigma.ι (fun _ : ι ↦ R) b := by
            rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, h2,
              Preadditive.neg_comp, sub_eq_add_neg]
        _ = g := by
            rw [← Preadditive.comp_add, prj_total R a b hab hcov, Category.comp_id])
    (fun g hg m hm ↦ by
      rw [← hm, Category.assoc, Preadditive.sub_comp, ι_prj_self, ι_prj_ne R hab.symm, sub_zero,
        Category.comp_id])

/-- the kernel of the codiagonal `R ⊕ R → R` (indexed by a two-element type) is `R` -/
def kernelSigmaDescTwoIso : kernel (Sigma.desc (fun _ : ι ↦ 𝟙 R)) ≅ R :=
  (kernelIsKernel _).conePointUniqueUpToIso (isLimitKernelForkTwo R a b hab hcov)

end two

/-- `H̃₀(X)` is the kernel of the codiagonal on the free module on the path components -/
def Hred₀IsoKernelSigmaDesc (X : TopCat.{u}) :
    Hred₀ R X ≅ kernel (Sigma.desc (fun _ : ZerothHomotopy X ↦ 𝟙 R)) :=
  kernel.mapIso (ε R X) _ (X.singularHomology₀Iso R) (Iso.refl R)
    (by rw [Iso.refl_hom, Category.comp_id, TopCat.singularHomology₀Iso_sigma_desc_id])

/-- if `X` has exactly two path components, `H̃₀(X) ≅ R` -/
def Hred₀IsoOfTwo (X : TopCat.{u}) (a b : ZerothHomotopy X) (hab : a ≠ b)
    (hcov : ∀ i, i = a ∨ i = b) : Hred₀ R X ≅ R :=
  Hred₀IsoKernelSigmaDesc R X ≪≫ kernelSigmaDescTwoIso R a b hab hcov

lemma _root_.ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace {X : Type u}
    [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    Function.Injective (ZerothHomotopy.mk (X := X)) := by
  intro x y h
  obtain ⟨p⟩ : Joined x y := Quotient.exact h
  exact (isPreconnected_range p.continuous).subsingleton ⟨0, p.source⟩ ⟨1, p.target⟩

/-- for a totally disconnected space, points are path components -/
def _root_.ZerothHomotopy.equivOfTotallyDisconnectedSpace (X : Type u) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] : X ≃ ZerothHomotopy X :=
  Equiv.ofBijective ZerothHomotopy.mk
    ⟨ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace, ZerothHomotopy.mk_surjective⟩

/-- the reduced zeroth homology of a totally disconnected two-point space is `R` -/
def Hred₀IsoOfTwoPoints (X : TopCat.{u}) [TotallyDisconnectedSpace X] (x y : X) (hxy : x ≠ y)
    (hcov : ∀ z, z = x ∨ z = y) : Hred₀ R X ≅ R :=
  Hred₀IsoOfTwo R X (.mk x) (.mk y)
    (fun h ↦ hxy (ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace h))
    (fun i ↦ by
      obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective i
      rcases hcov z with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl)

/-- `H̃₀` of the two-point discrete space is `R` -/
def Hred₀_two_points : Hred₀ R (TopCat.of (ULift.{u} (Fin 2))) ≅ R :=
  Hred₀IsoOfTwoPoints R (TopCat.of (ULift.{u} (Fin 2))) ⟨0⟩ ⟨1⟩ (by simp)
    (fun z ↦ by
      rcases z with ⟨z⟩
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl)

/-! ### Exactness and kernels of augmentations -/

section kernelExact

variable {S : ShortComplex (ModuleCat.{u} ℤ)} (hS : S.Exact)

lemma kernelLift_comp_zero₃ {T : ModuleCat.{u} ℤ} (ε₃ : S.X₃ ⟶ T) (h : S.g ≫ ε₃ = 0) :
    S.f ≫ kernel.lift ε₃ S.g h = 0 := by
  rw [← cancel_mono (kernel.ι ε₃), Category.assoc, kernel.lift_ι, S.zero, zero_comp]

include hS in
/-- exactness is inherited when the third term is replaced by the kernel of an augmentation -/
lemma exact_kernelLift₃ {T : ModuleCat.{u} ℤ} (ε₃ : S.X₃ ⟶ T) (h : S.g ≫ ε₃ = 0) :
    (ShortComplex.mk S.f (kernel.lift ε₃ S.g h) (kernelLift_comp_zero₃ ε₃ h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
  intro x₂ hx₂
  change kernel.lift ε₃ S.g h x₂ = 0 at hx₂
  apply hS
  have := congrArg (kernel.ι ε₃) hx₂
  rwa [← ModuleCat.comp_apply, kernel.lift_ι, map_zero] at this

section
variable {T₂ T₃ : ModuleCat.{u} ℤ} (ε₂ : S.X₂ ⟶ T₂) (ε₃ : S.X₃ ⟶ T₃) (t : T₂ ⟶ T₃) [Mono t]
  (h : S.g ≫ ε₃ = ε₂ ≫ t)
include h

lemma f_comp_eq_zero_of_mono : S.f ≫ ε₂ = 0 := by
  rw [← cancel_mono t, Category.assoc, ← h, ← Category.assoc, S.zero, zero_comp, zero_comp]

omit [Mono t] in
lemma ι_comp_g_comp_eq_zero : (kernel.ι ε₂ ≫ S.g) ≫ ε₃ = 0 := by
  rw [Category.assoc, h, kernel.condition_assoc, zero_comp]

lemma kernelLift_comp_zero₂₃ :
    kernel.lift ε₂ S.f (f_comp_eq_zero_of_mono ε₂ ε₃ t h) ≫
      kernel.lift ε₃ (kernel.ι ε₂ ≫ S.g) (ι_comp_g_comp_eq_zero ε₂ ε₃ t h) = 0 := by
  rw [← cancel_mono (kernel.ι ε₃), Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, S.zero,
    zero_comp]

include hS in
/-- exactness is inherited by the kernels of compatible augmentations of the second and third
terms, provided the comparison map of the augmentation targets is a monomorphism -/
lemma exact_kernelLift₂₃ :
    (ShortComplex.mk _ _ (kernelLift_comp_zero₂₃ ε₂ ε₃ t h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
  intro x₂ hx₂
  change kernel.lift ε₃ (kernel.ι ε₂ ≫ S.g) _ x₂ = 0 at hx₂
  have h1 : S.g (kernel.ι ε₂ x₂) = 0 := by
    have := congrArg (kernel.ι ε₃) hx₂
    rwa [← ModuleCat.comp_apply, kernel.lift_ι, map_zero, ModuleCat.comp_apply] at this
  obtain ⟨x₁, hx₁⟩ := hS _ h1
  refine ⟨x₁, ?_⟩
  apply (ModuleCat.mono_iff_injective (kernel.ι ε₂)).1 inferInstance
  change (kernel.lift ε₂ S.f _ ≫ kernel.ι ε₂) x₁ = kernel.ι ε₂ x₂
  rw [kernel.lift_ι]
  exact hx₁

end

section
variable {T₁ T₂ : ModuleCat.{u} ℤ} (ε₁ : S.X₁ ⟶ T₁) (ε₂ : S.X₂ ⟶ T₂) (t : T₁ ⟶ T₂) [Mono t]
  (h : S.f ≫ ε₂ = ε₁ ≫ t)
include h

omit [Mono t] in
lemma ι_comp_f_comp_eq_zero : (kernel.ι ε₁ ≫ S.f) ≫ ε₂ = 0 := by
  rw [Category.assoc, h, kernel.condition_assoc, zero_comp]

omit [Mono t] in
lemma kernelLift_comp_zero₁₂ :
    kernel.lift ε₂ (kernel.ι ε₁ ≫ S.f) (ι_comp_f_comp_eq_zero ε₁ ε₂ t h) ≫
      (kernel.ι ε₂ ≫ S.g) = 0 := by
  rw [kernel.lift_ι_assoc, Category.assoc, S.zero, comp_zero]

include hS in
/-- exactness is inherited by the kernels of compatible augmentations of the first and second
terms, provided the comparison map of the augmentation targets is a monomorphism -/
lemma exact_kernelLift₁₂ :
    (ShortComplex.mk _ _ (kernelLift_comp_zero₁₂ ε₁ ε₂ t h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
  intro x₂ hx₂
  change (kernel.ι ε₂ ≫ S.g) x₂ = 0 at hx₂
  rw [ModuleCat.comp_apply] at hx₂
  obtain ⟨x₁, hx₁⟩ := hS _ hx₂
  have hx₁' : ε₁ x₁ = 0 := by
    apply (ModuleCat.mono_iff_injective t).1 inferInstance
    rw [map_zero]
    calc t (ε₁ x₁) = (S.f ≫ ε₂) x₁ := by rw [h, ModuleCat.comp_apply]
      _ = ε₂ (kernel.ι ε₂ x₂) := by rw [ModuleCat.comp_apply, hx₁]
      _ = (kernel.ι ε₂ ≫ ε₂) x₂ := by rw [ModuleCat.comp_apply]
      _ = 0 := by rw [kernel.condition]; simp
  let y := (ModuleCat.kernelIsoKer ε₁).inv ⟨x₁, LinearMap.mem_ker.2 hx₁'⟩
  have hy : kernel.ι ε₁ y = x₁ := by
    change ((ModuleCat.kernelIsoKer ε₁).inv ≫ kernel.ι ε₁) ⟨x₁, _⟩ = x₁
    rw [ModuleCat.kernelIsoKer_inv_kernel_ι]
    rfl
  refine ⟨y, ?_⟩
  apply (ModuleCat.mono_iff_injective (kernel.ι ε₂)).1 inferInstance
  change (kernel.lift ε₂ (kernel.ι ε₁ ≫ S.f) _ ≫ kernel.ι ε₂) y = kernel.ι ε₂ x₂
  rw [kernel.lift_ι, ModuleCat.comp_apply, hy, hx₁]

end

end kernelExact

/-! ### The long exact sequence of a pair with reduced `H₀` -/

variable (X : TopCat.{u}) (A : Set X)

@[simp]
theorem δ_comp_ε : δ R X A 0 ≫ ε R (TopCat.of A) = 0 := by
  have h : δ R X A 0 ≫ inclMap R X A 0 = 0 := (pair X A).homologyδ_comp R 1 0 rfl
  rw [← inclMap_ε, ← Category.assoc, h, zero_comp]

/-- the connecting morphism `H₁(X, A) → H̃₀(A)` -/
def δred : Hrel R X A 1 ⟶ Hred₀ R (TopCat.of A) :=
  kernel.lift _ (δ R X A 0) (δ_comp_ε R X A)

@[simp]
lemma δred_ι : δred R X A ≫ Hred₀ι R (TopCat.of A) = δ R X A 0 :=
  kernel.lift_ι _ _ _

@[simp]
lemma δred_comp_Hred₀Map : δred R X A ≫ Hred₀Map R (incl X A) = 0 := by
  rw [← cancel_mono (Hred₀ι R X), Category.assoc, Hred₀Map_ι, δred_ι_assoc, zero_comp]
  exact (pair X A).homologyδ_comp R 1 0 rfl

@[simp]
lemma Hred₀Map_comp_relπ : Hred₀Map R (incl X A) ≫ (Hred₀ι R X ≫ relπ R X A 0) = 0 := by
  rw [Hred₀Map_ι_assoc]
  have h : Hmap R (incl X A) 0 ≫ relπ R X A 0 = 0 := (pair X A).homologyMap_hom_homologyπ R 0
  rw [h, comp_zero]

@[simp]
lemma relπ_comp_δred : relπ R X A 1 ≫ δred R X A = 0 := by
  rw [← cancel_mono (Hred₀ι R (TopCat.of A)), Category.assoc, δred_ι, zero_comp]
  exact (pair X A).comp_homologyδ R 1 0 rfl

/-- `H₁(X, A) → H̃₀(A) → H̃₀(X)` is exact -/
theorem les_red_exact₁ :
    (ShortComplex.mk (δred R X A) (Hred₀Map R (incl X A)) (δred_comp_Hred₀Map R X A)).Exact :=
  exact_kernelLift₂₃ (les_exact₁ R X A 0) (ε R (TopCat.of A)) (ε R X) (𝟙 R)
    (by rw [Category.comp_id]; exact inclMap_ε R X A)

/-- `H̃₀(A) → H̃₀(X) → H₀(X, A)` is exact -/
theorem les_red_exact₂ :
    (ShortComplex.mk (Hred₀Map R (incl X A)) (Hred₀ι R X ≫ relπ R X A 0)
      (Hred₀Map_comp_relπ R X A)).Exact :=
  exact_kernelLift₁₂ (les_exact₂ R X A 0) (ε R (TopCat.of A)) (ε R X) (𝟙 R)
    (by rw [Category.comp_id]; exact inclMap_ε R X A)

/-- `H₁(X) → H₁(X, A) → H̃₀(A)` is exact -/
theorem les_red_exact₃ :
    (ShortComplex.mk (relπ R X A 1) (δred R X A) (relπ_comp_δred R X A)).Exact :=
  exact_kernelLift₃ (les_exact₃ R X A 0) (ε R (TopCat.of A)) (δ_comp_ε R X A)

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Naturality

/-! ===== ported module `Submission.Homology.SingularSubcomplex` ===== -/
section Ported_Submission_Homology_SingularSubcomplex
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# The lattice of singular subcomplexes

For a topological space `X` and a subset `A : Set X`, `singSub X A` (defined in
`Submission.Homology.SingularPair`) is the subcomplex of the singular simplicial set of `X`
consisting of the singular simplices with image in `A`.  This file records the lattice
behaviour of `singSub` (monotonicity, intersections, the whole space), introduces the
subcomplex `small X U := ⨆ i, singSub X (U i)` of "`U`-small" simplices for a family
`U : ι → Set X`, and provides the comparison isomorphisms between the abstract pair
`(singSub X A).pair` and the concrete pair `pair X A` (together with the induced isomorphism
on relative homology), so that results proved for subcomplexes transfer to pairs of spaces.
-/

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Simplicial

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (X : TopCat.{u})

/-! ### Lattice facts for `singSub` -/

lemma singSub_le_iff {A : Set X} {S : (TopCat.toSSet.obj X).Subcomplex} :
    singSub X A ≤ S ↔ ∀ (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n),
      Set.range (X.toSSetObjEquiv n σ) ⊆ A → σ ∈ S.obj n := by
  constructor
  · intro h n σ hσ
    exact h n ((mem_singSub_iff X A σ).2 hσ)
  · intro h n σ hσ
    exact h n σ ((mem_singSub_iff X A σ).1 hσ)

lemma le_singSub_iff {A : Set X} {S : (TopCat.toSSet.obj X).Subcomplex} :
    S ≤ singSub X A ↔ ∀ (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n),
      σ ∈ S.obj n → Set.range (X.toSSetObjEquiv n σ) ⊆ A := by
  constructor
  · intro h n σ hσ
    exact (mem_singSub_iff X A σ).1 (h n hσ)
  · intro h n σ hσ
    exact (mem_singSub_iff X A σ).2 (h n σ hσ)

lemma singSub_mono {A B : Set X} (h : A ⊆ B) : singSub X A ≤ singSub X B := by
  intro n σ hσ
  rw [mem_singSub_iff] at hσ ⊢
  exact hσ.trans h

lemma singSub_inf (A B : Set X) : singSub X (A ∩ B) = singSub X A ⊓ singSub X B := by
  ext n σ
  rw [Subfunctor.min_obj, Set.mem_inter_iff, mem_singSub_iff, mem_singSub_iff, mem_singSub_iff,
    Set.subset_inter_iff]

lemma singSub_univ : singSub X Set.univ = ⊤ := by
  ext n σ
  rw [mem_singSub_iff]
  simp

lemma singSub_eq_top_iff (A : Set X) : singSub X A = ⊤ ↔ A = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro x
    have hx : (X.toSSetObjEquiv (Opposite.op ⦋0⦌)).symm (ContinuousMap.const _ x) ∈
        (singSub X A).obj (Opposite.op ⦋0⦌) := by
      rw [h]; trivial
    rw [mem_singSub_iff] at hx
    exact hx ⟨Convexity.StdSimplex.single 0, by simp⟩
  · rintro rfl
    exact singSub_univ X

lemma singSub_iInf {ι : Sort*} [Nonempty ι] (A : ι → Set X) :
    singSub X (⋂ i, A i) = ⨅ i, singSub X (A i) := by
  ext n σ
  rw [mem_singSub_iff, Subfunctor.iInf_obj, Set.mem_iInter, Set.subset_iInter_iff]
  simp only [mem_singSub_iff]

lemma singSub_empty [Nonempty X] : singSub X ∅ = ⊥ := by
  ext n σ
  rw [mem_singSub_iff]
  simp only [Set.subset_empty_iff, Set.range_eq_empty_iff, Subfunctor.bot_obj,
    Set.mem_empty_iff_false, iff_false]
  intro h
  exact h.false (Convexity.StdSimplex.single 0)

lemma singSub_sup_le (A B : Set X) : singSub X A ⊔ singSub X B ≤ singSub X (A ∪ B) :=
  sup_le (singSub_mono X Set.subset_union_left) (singSub_mono X Set.subset_union_right)

/-! ### Small simplices with respect to a family of subsets -/

/-- The subcomplex of `U`-small simplices: singular simplices whose image is contained in
some member of the family `U`. -/
def small {ι : Type*} (U : ι → Set X) : (TopCat.toSSet.obj X).Subcomplex :=
  ⨆ i, singSub X (U i)

variable {X}

lemma small_obj {ι : Type*} (U : ι → Set X) (n : SimplexCategoryᵒᵖ) :
    (small X U).obj n = ⋃ i, (singSub X (U i)).obj n := by
  simp [small]

lemma mem_small_iff {ι : Type*} (U : ι → Set X) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ (small X U).obj n ↔ ∃ i, Set.range (X.toSSetObjEquiv n σ) ⊆ U i := by
  rw [small_obj, Set.mem_iUnion]
  simp only [mem_singSub_iff]

lemma singSub_le_small {ι : Type*} (U : ι → Set X) (i : ι) : singSub X (U i) ≤ small X U :=
  le_iSup (fun i ↦ singSub X (U i)) i

lemma small_le_iff {ι : Type*} (U : ι → Set X) (S : (TopCat.toSSet.obj X).Subcomplex) :
    small X U ≤ S ↔ ∀ i, singSub X (U i) ≤ S :=
  iSup_le_iff

lemma small_le_top {ι : Type*} (U : ι → Set X) : small X U ≤ ⊤ := le_top

lemma small_le_singSub_iUnion {ι : Type*} (U : ι → Set X) :
    small X U ≤ singSub X (⋃ i, U i) :=
  (small_le_iff U _).2 fun i ↦ singSub_mono X (Set.subset_iUnion U i)

lemma small_mono {ι : Type*} {U V : ι → Set X} (h : ∀ i, U i ⊆ V i) :
    small X U ≤ small X V :=
  iSup_mono fun i ↦ singSub_mono X (h i)

lemma small_mono_of_forall_exists {ι κ : Type*} {U : ι → Set X} {V : κ → Set X}
    (h : ∀ i, ∃ j, U i ⊆ V j) : small X U ≤ small X V := by
  rw [small_le_iff]
  intro i
  obtain ⟨j, hj⟩ := h i
  exact (singSub_mono X hj).trans (singSub_le_small V j)

lemma small_eq_top_of_mem {ι : Type*} (U : ι → Set X) {i : ι} (hi : U i = Set.univ) :
    small X U = ⊤ :=
  top_le_iff.1 ((singSub_univ X).symm.le.trans (hi ▸ singSub_le_small U i))

lemma small_bool (U : Bool → Set X) :
    small X U = singSub X (U true) ⊔ singSub X (U false) := by
  simp [small, iSup_bool_eq]

lemma small_fin_two (U V : Set X) :
    small X ![U, V] = singSub X U ⊔ singSub X V := by
  refine le_antisymm (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩)) ?_
  exact sup_le (le_iSup (fun i ↦ singSub X (![U, V] i)) 0)
    (le_iSup (fun i ↦ singSub X (![U, V] i)) 1)

lemma small_pair (U V : Set X) :
    small X (fun b : Bool ↦ bif b then U else V) = singSub X U ⊔ singSub X V := by
  simp [small_bool]

/-! ### The inclusion of the small chains -/

variable (X) in
/-- The inclusion of the simplicial set of `U`-small simplices into `Sing X`. -/
abbrev smallι {ι : Type*} (U : ι → Set X) : ((small X U : (TopCat.toSSet.obj X).Subcomplex) :
    SSet.{u}) ⟶ TopCat.toSSet.obj X :=
  (small X U).ι

lemma smallι_app_apply {ι : Type*} (U : ι → Set X) (n : SimplexCategoryᵒᵖ)
    (σ : ((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).obj n) :
    (smallι X U).app n σ = σ.1 := rfl

lemma mem_of_small {ι : Type*} (U : ι → Set X) (n : SimplexCategoryᵒᵖ)
    (σ : ((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).obj n) :
    ∃ i, Set.range (X.toSSetObjEquiv n σ.1) ⊆ U i :=
  (mem_small_iff U σ.1).1 σ.2

variable (R : ModuleCat.{u} ℤ)

variable (X) in
/-- The chain map induced by the inclusion of the `U`-small simplices. -/
abbrev smallChainMap {ι : Type*} (U : ι → Set X) :
    ((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).chainComplex R ⟶ C R X :=
  SSet.chainComplexMap (small X U).ι R

lemma ι_smallChainMap_f {ι : Type*} (U : ι → Set X) {n : ℕ}
    (σ : ((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}) _⦋n⦌) :
    ((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).ιChainComplex σ ≫
      (smallChainMap X R U).f n = (TopCat.toSSet.obj X).ιChainComplex σ.1 :=
  SSet.ι_chainComplexMap_f _ _ (small X U).ι R σ

instance {ι : Type*} (U : ι → Set X) (n : ℕ) : Mono ((smallChainMap X R U).f n) :=
  inferInstanceAs (Mono ((SSet.chainComplexMap (small X U).pair.hom R).f n))

instance {ι : Type*} (U : ι → Set X) : Mono (smallChainMap X R U) :=
  inferInstanceAs (Mono (SSet.chainComplexMap (small X U).pair.hom R))

/-- The chain map induced by an inclusion of subcomplexes. -/
abbrev subChainMap {S₁ S₂ : (TopCat.toSSet.obj X).Subcomplex} (h : S₁ ≤ S₂) :
    (S₁ : SSet.{u}).chainComplex R ⟶ (S₂ : SSet.{u}).chainComplex R :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) R

lemma ι_subChainMap_f {S₁ S₂ : (TopCat.toSSet.obj X).Subcomplex} (h : S₁ ≤ S₂) {n : ℕ}
    (σ : (S₁ : SSet.{u}) _⦋n⦌) :
    (S₁ : SSet.{u}).ιChainComplex σ ≫ (subChainMap R h).f n =
      (S₂ : SSet.{u}).ιChainComplex ⟨σ.1, h _ σ.2⟩ := by
  simp [SSet.ι_chainComplexMap_f]

lemma subChainMap_comp_chainComplexMap_ι {S₁ S₂ : (TopCat.toSSet.obj X).Subcomplex}
    (h : S₁ ≤ S₂) :
    subChainMap R h ≫ SSet.chainComplexMap S₂.ι R = SSet.chainComplexMap S₁.ι R := by
  rw [← Functor.map_comp, SSet.Subcomplex.homOfLE_ι]

/-! ### The Mayer–Vietoris square of subcomplexes -/

/-- The bicartesian square of subcomplexes attached to two subsets `U`, `V` of `X`. -/
theorem coverSq (U V : Set X) :
    SSet.Subcomplex.BicartSq (singSub X (U ∩ V)) (singSub X U) (singSub X V)
      (singSub X U ⊔ singSub X V) :=
  ⟨rfl, (singSub_inf X U V).symm⟩

theorem coverSq_isPushout (U V : Set X) :
    IsPushout (SSet.Subcomplex.homOfLE (coverSq U V).le₁₂)
      (SSet.Subcomplex.homOfLE (coverSq U V).le₁₃)
      (SSet.Subcomplex.homOfLE (coverSq U V).le₂₄)
      (SSet.Subcomplex.homOfLE (coverSq U V).le₃₄) :=
  (coverSq U V).isPushout

/-! ### Comparison with the concrete pair -/

variable (X) in
/-- The subcomplex `singSub X A` is isomorphic (as a simplicial set) to `Sing A`. -/
def singSubIso (A : Set X) :
    ((singSub X A : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}) ≅
      TopCat.toSSet.obj (TopCat.of A) :=
  (asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (incl X A)))).symm

@[simp]
lemma singSubIso_inv_ι (A : Set X) :
    (singSubIso X A).inv ≫ (singSub X A).ι = TopCat.toSSet.map (incl X A) := by
  simp [singSubIso]

@[simp]
lemma singSubIso_hom_map_incl (A : Set X) :
    (singSubIso X A).hom ≫ TopCat.toSSet.map (incl X A) = (singSub X A).ι := by
  rw [← singSubIso_inv_ι, Iso.hom_inv_id_assoc]

lemma singSubIso_inv_app_val (A : Set X) (n : SimplexCategoryᵒᵖ)
    (τ : (TopCat.toSSet.obj (TopCat.of A)).obj n) :
    ((singSubIso X A).inv.app n τ).1 = (TopCat.toSSet.map (incl X A)).app n τ := by
  simp [singSubIso]

lemma singSubIso_hom_app (A : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : ((singSub X A : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).obj n) :
    (TopCat.toSSet.map (incl X A)).app n ((singSubIso X A).hom.app n σ) = σ.1 := by
  exact congr_arg (fun f ↦ f.app n σ) (singSubIso_hom_map_incl (X := X) A)

variable (X) in
/-- The pair `(singSub X A).pair` is isomorphic to `pair X A` in `SSetPair`. -/
def singSubPairIso (A : Set X) : (singSub X A).pair ≅ pair X A :=
  MorphismProperty.Arrow.isoMk (singSubIso X A) (Iso.refl _) (by
    show (singSubIso X A).hom ≫ TopCat.toSSet.map (incl X A) = (singSub X A).ι ≫ 𝟙 _
    rw [Category.comp_id]
    exact singSubIso_hom_map_incl A)

@[simp]
lemma singSubPairIso_hom_left (A : Set X) :
    (singSubPairIso X A).hom.left = (singSubIso X A).hom := rfl

@[simp]
lemma singSubPairIso_hom_right (A : Set X) :
    (singSubPairIso X A).hom.right = 𝟙 _ := rfl

@[simp]
lemma singSubPairIso_inv_left (A : Set X) :
    (singSubPairIso X A).inv.left = (singSubIso X A).inv := rfl

@[simp]
lemma singSubPairIso_inv_right (A : Set X) :
    (singSubPairIso X A).inv.right = 𝟙 _ := rfl

variable (X) in
/-- The relative chain complex of the abstract pair `(singSub X A).pair` is isomorphic to the
relative chain complex of the concrete pair `pair X A`. -/
def singSubChainComplexIso (A : Set X) :
    (singSub X A).pair.chainComplex R ≅ (pair X A).chainComplex R :=
  ((SSetPair.chainComplexFunctor.{u} (ModuleCat.{u} ℤ)).obj R).mapIso (singSubPairIso X A)

variable (X) in
/-- Relative homology of `(X, A)` computed from the subcomplex `singSub X A`. -/
def HrelIso (A : Set X) (n : ℕ) : (singSub X A).pair.homology R n ≅ Hrel R X A n :=
  (SSetPair.homologyFunctor.{u} R n).mapIso (singSubPairIso X A)

lemma HrelIso_hom (A : Set X) (n : ℕ) :
    (HrelIso X R A n).hom = SSetPair.homologyMap (singSubPairIso X A).hom R n := rfl

/-- Naturality of the projection `C(Y) ⟶ C(Y, X)` with respect to morphisms of pairs. -/
lemma chainComplexMap_chainComplexπ {P P' : SSetPair.{u}} (f : P ⟶ P') :
    SSet.chainComplexMap f.right R ≫ P'.chainComplexπ R =
      P.chainComplexπ R ≫ SSetPair.chainComplexMap f R :=
  ((SSetPair.chainComplexFunctorπ.{u} (ModuleCat.{u} ℤ)).app R).naturality f

lemma homologyMap_homologyπ {P P' : SSetPair.{u}} (f : P ⟶ P') (n : ℕ) :
    SSet.homologyMap f.right R n ≫ P'.homologyπ R n =
      P.homologyπ R n ≫ SSetPair.homologyMap f R n := by
  simp only [SSet.homologyMap, SSetPair.homologyπ, SSetPair.homologyMap, ← homologyMap_comp,
    chainComplexMap_chainComplexπ]

lemma homologyπ_HrelIso_hom (A : Set X) (n : ℕ) :
    (singSub X A).pair.homologyπ R n ≫ (HrelIso X R A n).hom = relπ R X A n := by
  rw [HrelIso_hom, ← homologyMap_homologyπ, singSubPairIso_hom_right]
  exact (SSet.homologyMap_id _ R n).symm ▸ Category.id_comp _

/-! ### Singular simplices in the range of an embedding -/

section embedding

variable {Y : TopCat.{u}} (f : Y ⟶ X)

lemma mem_range_toSSet_map_iff (hf : Topology.IsEmbedding f) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ (SSet.Subcomplex.range (TopCat.toSSet.map f)).obj n ↔
      Set.range (X.toSSetObjEquiv n σ) ⊆ Set.range f := by
  constructor
  · rintro ⟨τ, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨Y.toSSetObjEquiv n τ x, rfl⟩
  · intro h
    have : ∀ z, ∃ y, f y = X.toSSetObjEquiv n σ z := fun z ↦ h ⟨z, rfl⟩
    choose g hg using this
    have hg' : ⇑f ∘ g = X.toSSetObjEquiv n σ := funext hg
    have hc : Continuous g := hf.continuous_iff.2 (hg' ▸ (X.toSSetObjEquiv n σ).continuous)
    refine ⟨(Y.toSSetObjEquiv n).symm ⟨g, hc⟩, ?_⟩
    apply (X.toSSetObjEquiv n).injective
    ext z
    exact hg z

lemma range_toSSet_map_eq_singSub (hf : Topology.IsEmbedding f) :
    SSet.Subcomplex.range (TopCat.toSSet.map f) = singSub X (Set.range f) := by
  ext n σ
  rw [mem_range_toSSet_map_iff f hf, mem_singSub_iff]

end embedding

/-! ### Subspaces of subspaces -/

section restrict

/-- The inclusion `A ⊆ B` of subspaces, as a morphism in `TopCat`. -/
def inclOfLE {A B : Set X} (h : A ⊆ B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

@[simp]
lemma inclOfLE_incl {A B : Set X} (h : A ⊆ B) : inclOfLE h ≫ incl X B = incl X A := rfl

lemma inclOfLE_inclOfLE {A B D : Set X} (h : A ⊆ B) (h' : B ⊆ D) :
    inclOfLE h ≫ inclOfLE h' = inclOfLE (h.trans h') := rfl

lemma inclOfLE_refl (A : Set X) : inclOfLE (le_refl A) = 𝟙 _ := rfl

instance {A B : Set X} (h : A ⊆ B) : Mono (inclOfLE h) := mono_of_mono_fac (inclOfLE_incl h)

lemma isEmbedding_incl (A : Set X) : Topology.IsEmbedding (incl X A) :=
  Topology.IsEmbedding.subtypeVal

lemma range_incl (A : Set X) : Set.range (incl X A) = A := Subtype.range_val

/-- The inclusion of the subspace `Subtype.val ⁻¹' B` of the subspace `A` into `X`. -/
abbrev inclRestrict (A B : Set X) : TopCat.of (Subtype.val ⁻¹' B : Set (TopCat.of A)) ⟶ X :=
  incl (TopCat.of A) (Subtype.val ⁻¹' B) ≫ incl X A

lemma isEmbedding_inclRestrict (A B : Set X) : Topology.IsEmbedding (inclRestrict A B) :=
  (isEmbedding_incl A).comp (isEmbedding_incl (X := TopCat.of A) _)

lemma range_inclRestrict (A B : Set X) : Set.range (inclRestrict A B) = A ∩ B := by
  show Set.range (Subtype.val ∘ Subtype.val) = A ∩ B
  rw [Set.range_comp, Subtype.range_val, Subtype.image_preimage_coe]

lemma singSub_inter_le_left (A B : Set X) : singSub X (A ∩ B) ≤ singSub X A :=
  singSub_mono X Set.inter_subset_left

lemma singSub_inter_le_right (A B : Set X) : singSub X (A ∩ B) ≤ singSub X B :=
  singSub_mono X Set.inter_subset_right

lemma singSub_inter_eq_range (A B : Set X) :
    singSub X (A ∩ B) = SSet.Subcomplex.range (TopCat.toSSet.map (inclRestrict A B)) := by
  rw [range_toSSet_map_eq_singSub _ (isEmbedding_inclRestrict A B), range_inclRestrict]

/-- `Sing (Subtype.val ⁻¹' B)` (a subspace of the subspace `A`) is isomorphic to the
subcomplex `singSub X (A ∩ B)`. -/
def restrictIso (A B : Set X) :
    TopCat.toSSet.obj (TopCat.of (Subtype.val ⁻¹' B : Set (TopCat.of A))) ≅
      ((singSub X (A ∩ B) : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}) :=
  asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (inclRestrict A B))) ≪≫
    SSet.Subcomplex.eqToIso (singSub_inter_eq_range A B).symm

@[simp]
lemma restrictIso_hom_ι (A B : Set X) :
    (restrictIso A B).hom ≫ (singSub X (A ∩ B)).ι = TopCat.toSSet.map (inclRestrict A B) := by
  simp only [restrictIso, Iso.trans_hom, asIso_hom, SSet.Subcomplex.eqToIso_hom, Category.assoc,
    SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]

/-- The pair `(A, Subtype.val ⁻¹' B)` of spaces is isomorphic in `SSetPair` to the pair of
subcomplexes `singSub X (A ∩ B) ≤ singSub X A`. -/
def restrictPairIso (A B : Set X) :
    pair (TopCat.of A) (Subtype.val ⁻¹' B) ≅
      SSetPair.of (SSet.Subcomplex.homOfLE (singSub_inter_le_left A B)) :=
  MorphismProperty.Arrow.isoMk (restrictIso A B) (singSubIso X A).symm (by
    show (restrictIso A B).hom ≫ SSet.Subcomplex.homOfLE (singSub_inter_le_left A B) =
      TopCat.toSSet.map (incl (TopCat.of A) (Subtype.val ⁻¹' B)) ≫ (singSubIso X A).inv
    rw [← cancel_mono (singSub X A).ι, Category.assoc, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, restrictIso_hom_ι, singSubIso_inv_ι, ← Functor.map_comp])

/-- Relative homology of the pair `(A, Subtype.val ⁻¹' B)` computed from the subcomplexes
`singSub X (A ∩ B) ≤ singSub X A`. -/
def HrelRestrictIso (A B : Set X) (n : ℕ) :
    Hrel R (TopCat.of A) (Subtype.val ⁻¹' B) n ≅
      (SSetPair.of (SSet.Subcomplex.homOfLE (singSub_inter_le_left A B))).homology R n :=
  (SSetPair.homologyFunctor.{u} R n).mapIso (restrictPairIso A B)

end restrict

/-! ### Naturality of `singSubIso` -/


lemma singSubIso_hom_map_inclOfLE {A B : Set X} (h : A ⊆ B) :
    (singSubIso X A).hom ≫ TopCat.toSSet.map (inclOfLE h) =
      SSet.Subcomplex.homOfLE (singSub_mono X h) ≫ (singSubIso X B).hom := by
  rw [← cancel_mono (TopCat.toSSet.map (incl X B)), Category.assoc, ← Functor.map_comp,
    inclOfLE_incl, singSubIso_hom_map_incl, Category.assoc, singSubIso_hom_map_incl,
    SSet.Subcomplex.homOfLE_ι]

variable (X) in
/-- Homology of the subspace `A` computed from the subcomplex `singSub X A`. -/
def HIso (A : Set X) (n : ℕ) :
    ((singSub X A : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).homology R n ≅
      H R (TopCat.of A) n :=
  (SSet.homologyFunctor.{u} R n).mapIso (singSubIso X A)

lemma HIso_hom (A : Set X) (n : ℕ) :
    (HIso X R A n).hom = SSet.homologyMap (singSubIso X A).hom R n := rfl

lemma HIso_hom_inclMap (A : Set X) (n : ℕ) :
    (HIso X R A n).hom ≫ inclMap R X A n = SSet.homologyMap (singSub X A).ι R n :=
  (SSet.homologyMap_comp _ _ _ (singSubIso X A).hom (TopCat.toSSet.map (incl X A)) R n).symm.trans
    (congr_arg (fun f ↦ SSet.homologyMap f R n) (singSubIso_hom_map_incl A))

lemma HIso_hom_map_inclOfLE {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    (HIso X R A n).hom ≫ homologyMap ((Cf R).map (inclOfLE h)) n =
      SSet.homologyMap (SSet.Subcomplex.homOfLE (singSub_mono X h)) R n ≫ (HIso X R B n).hom :=
  (SSet.homologyMap_comp _ _ _ (singSubIso X A).hom (TopCat.toSSet.map (inclOfLE h)) R n).symm.trans
    ((congr_arg (fun f ↦ SSet.homologyMap f R n) (singSubIso_hom_map_inclOfLE h)).trans
      (SSet.homologyMap_comp _ _ _ _ _ R n))

lemma map_mem_small {ι : Type*} (U : ι → Set X) {m n : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    {σ : (TopCat.toSSet.obj X).obj n} (hσ : σ ∈ (small X U).obj n) :
    (TopCat.toSSet.obj X).map f σ ∈ (small X U).obj m :=
  (small X U).map f hσ

lemma map_mem_singSub (A : Set X) {m n : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    {σ : (TopCat.toSSet.obj X).obj n} (hσ : σ ∈ (singSub X A).obj n) :
    (TopCat.toSSet.obj X).map f σ ∈ (singSub X A).obj m :=
  (singSub X A).map f hσ

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_SingularSubcomplex

/-! ===== ported module `Submission.Homology.MayerVietoris.MVShortExact` ===== -/
section Ported_Submission_Homology_MayerVietoris_MVShortExact
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# The Mayer–Vietoris short exact sequence for subcomplexes

For a simplicial set `K` and two subcomplexes `A B : K.Subcomplex`, the square

```
A ⊓ B ⟶ A
  |       |
  v       v
  B   ⟶ A ⊔ B
```

is bicartesian in the lattice of subcomplexes, hence a pushout of simplicial sets
(`SSet.Subcomplex.BicartSq.isPushout`).  Applying the simplicial chain complex functor with
coefficients `R : ModuleCat ℤ` gives, degreewise, a pushout of coproducts of copies of `R`
(`sigmaConst.obj R` preserves colimits), hence a pushout of chain complexes
(`isPushout`), and therefore the short exact sequence of chain complexes

`0 ⟶ C(A ⊓ B) ⟶ C(A) ⊞ C(B) ⟶ C(A ⊔ B) ⟶ 0`

(`mvShortComplex`, `mvShortComplex_shortExact`), with the sign convention of
`CommSq.shortComplex`: the first map is `biprod.lift ι₁ (-ι₂)` and the second is
`biprod.desc j₁ j₂`.

From it we extract the Mayer–Vietoris long exact sequence in homology, both in its raw form
(`mvδ`, `mv_exact₁`, `mv_exact₂`, `mv_exact₃`, with middle term `(C(A) ⊞ C(B)).homology n`)
and in the packaged form with middle term `H_n(A) ⊞ H_n(B)` (`mvLift`, `mvDesc`,
`mv_exact₁'`, `mv_exact₂'`, `mv_exact₃'`).

Finally, the pushout square gives excision at the chain level: the inclusion `B ↪ A ⊔ B`
induces an isomorphism `C(B)/C(A ⊓ B) ≅ C(A ⊔ B)/C(A)` of relative chain complexes
(`cokerIso`), i.e. the morphism of pairs `excisionPairMap : (B, A ⊓ B) ⟶ (A ⊔ B, A)` induces
isomorphisms in relative homology (`isIso_homologyMap_excisionPairMap`).

Everything is universe polymorphic (`SSet.{u}`, `ModuleCat.{u} ℤ`).
-/

open CategoryTheory Limits Simplicial Opposite HomologicalComplex

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

/-! ### Cokernels of parallel legs of a pushout square agree -/

section CokerIso

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {X₁ X₂ X₃ X₄ : C} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
  {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- In a pushout square `t, l, r, b`, the bottom map `b` induces an isomorphism from the
cokernel of `l` to the cokernel of `r`. -/
def pushoutCokernelIso (h : IsPushout t l r b)
    {cl : CokernelCofork l} (hl : IsColimit cl)
    {cr : CokernelCofork r} (hr : IsColimit cr) :
    cl.pt ≅ cr.pt where
  hom := Cofork.IsColimit.desc hl (b ≫ cr.π) (by
    rw [← Category.assoc, ← h.w, Category.assoc, cr.condition, comp_zero, zero_comp])
  inv := Cofork.IsColimit.desc hr (h.desc 0 cl.π (by simp [cl.condition]))
    (by simp [zero_comp])
  hom_inv_id := by
    apply Cofork.IsColimit.hom_ext hl
    simp
  inv_hom_id := by
    apply Cofork.IsColimit.hom_ext hr
    apply h.hom_ext
    · simp
    · simp

@[simp]
lemma π_pushoutCokernelIso_hom (h : IsPushout t l r b)
    {cl : CokernelCofork l} (hl : IsColimit cl)
    {cr : CokernelCofork r} (hr : IsColimit cr) :
    cl.π ≫ (pushoutCokernelIso h hl hr).hom = b ≫ cr.π := by
  simp [pushoutCokernelIso]

@[simp]
lemma π_pushoutCokernelIso_inv (h : IsPushout t l r b)
    {cl : CokernelCofork l} (hl : IsColimit cl)
    {cr : CokernelCofork r} (hr : IsColimit cr) :
    b ≫ cr.π ≫ (pushoutCokernelIso h hl hr).inv = cl.π := by
  simp [pushoutCokernelIso]

end CokerIso

/-! ### The pushout square of chain complexes -/

variable {K : SSet.{u}} (A B : K.Subcomplex) (R : ModuleCat.{u} ℤ)

lemma bicartSq : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) where
  sup_eq := rfl
  inf_eq := rfl

lemma isPushout_sset :
    IsPushout (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) :=
  (bicartSq A B).isPushout

/-- `C(A ⊓ B) ⟶ C(A)` -/
abbrev ι₁ :
    ((A ⊓ B : K.Subcomplex) : SSet.{u}).chainComplex R ⟶ (A : SSet.{u}).chainComplex R :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) R

/-- `C(A ⊓ B) ⟶ C(B)` -/
abbrev ι₂ :
    ((A ⊓ B : K.Subcomplex) : SSet.{u}).chainComplex R ⟶ (B : SSet.{u}).chainComplex R :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) R

/-- `C(A) ⟶ C(A ⊔ B)` -/
abbrev j₁ :
    (A : SSet.{u}).chainComplex R ⟶ ((A ⊔ B : K.Subcomplex) : SSet.{u}).chainComplex R :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) R

/-- `C(B) ⟶ C(A ⊔ B)` -/
abbrev j₂ :
    (B : SSet.{u}).chainComplex R ⟶ ((A ⊔ B : K.Subcomplex) : SSet.{u}).chainComplex R :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) R

/-- degreewise, the square of chains is a pushout (image of the pushout of `n`-simplices
under `sigmaConst.obj R`) -/
lemma isPushout_X (n : ℕ) :
    IsPushout ((ι₁ A B R).f n) ((ι₂ A B R).f n) ((j₁ A B R).f n) ((j₂ A B R).f n) :=
  ((isPushout_sset A B).map ((evaluation _ _).obj (op ⦋n⦌))).map (sigmaConst.obj R)

lemma ι₁_j₁ : ι₁ A B R ≫ j₁ A B R = ι₂ A B R ≫ j₂ A B R := by
  simp only [ι₁, j₁, ι₂, j₂, ← Functor.map_comp]
  rfl

/-- the square of chain complexes is a pushout -/
lemma isPushout : IsPushout (ι₁ A B R) (ι₂ A B R) (j₁ A B R) (j₂ A B R) where
  w := ι₁_j₁ A B R
  isColimit' := ⟨isColimitOfEval _ _ (fun n ↦
    (PushoutCocone.isColimitMapCoconeEquiv _ _).2 (isPushout_X A B R n).isColimit)⟩

instance : Mono (ι₁ A B R) :=
  inferInstanceAs (Mono (SSet.chainComplexMap
    (SSetPair.of (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))).hom R))

instance : Mono (ι₂ A B R) :=
  inferInstanceAs (Mono (SSet.chainComplexMap
    (SSetPair.of (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))).hom R))

instance : Mono (j₁ A B R) :=
  inferInstanceAs (Mono (SSet.chainComplexMap
    (SSetPair.of (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))).hom R))

instance : Mono (j₂ A B R) :=
  inferInstanceAs (Mono (SSet.chainComplexMap
    (SSetPair.of (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B))).hom R))

/-! ### The Mayer–Vietoris short exact sequence -/

@[simp]
lemma lift_desc :
    biprod.lift (ι₁ A B R) (-(ι₂ A B R)) ≫ biprod.desc (j₁ A B R) (j₂ A B R) = 0 := by
  simp [ι₁_j₁]

/-- the Mayer–Vietoris short complex `C(A ⊓ B) ⟶ C(A) ⊞ C(B) ⟶ C(A ⊔ B)` -/
def mvShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (biprod.lift (ι₁ A B R) (-(ι₂ A B R)))
    (biprod.desc (j₁ A B R) (j₂ A B R)) (lift_desc A B R)

lemma mvShortComplex_eq : mvShortComplex A B R = (isPushout A B R).shortComplex := rfl

@[simp] lemma mvShortComplex_X₁ :
    (mvShortComplex A B R).X₁ = ((A ⊓ B : K.Subcomplex) : SSet.{u}).chainComplex R := rfl

@[simp] lemma mvShortComplex_X₂ :
    (mvShortComplex A B R).X₂ =
      ((A : SSet.{u}).chainComplex R ⊞ (B : SSet.{u}).chainComplex R) := rfl

@[simp] lemma mvShortComplex_X₃ :
    (mvShortComplex A B R).X₃ = ((A ⊔ B : K.Subcomplex) : SSet.{u}).chainComplex R := rfl

@[simp] lemma mvShortComplex_f :
    (mvShortComplex A B R).f = biprod.lift (ι₁ A B R) (-(ι₂ A B R)) := rfl

@[simp] lemma mvShortComplex_g :
    (mvShortComplex A B R).g = biprod.desc (j₁ A B R) (j₂ A B R) := rfl

/-- the Mayer–Vietoris short complex is short exact -/
theorem mvShortComplex_shortExact : (mvShortComplex A B R).ShortExact where
  exact := (isPushout A B R).exact_shortComplex
  mono_f := by
    dsimp [mvShortComplex]
    exact mono_of_mono_fac (biprod.lift_fst _ _)
  epi_g := (isPushout A B R).epi_shortComplex_g

/-! ### The long exact sequence, raw form -/

/-- the Mayer–Vietoris connecting morphism `H_{n+1}(A ⊔ B) ⟶ H_n(A ⊓ B)` -/
def mvδ (n : ℕ) :
    ((A ⊔ B : K.Subcomplex) : SSet.{u}).homology R (n + 1) ⟶
      ((A ⊓ B : K.Subcomplex) : SSet.{u}).homology R n :=
  (mvShortComplex_shortExact A B R).δ (n + 1) n rfl

@[simp]
lemma mvδ_comp (n : ℕ) :
    mvδ A B R n ≫ homologyMap (biprod.lift (ι₁ A B R) (-(ι₂ A B R))) n = 0 :=
  (mvShortComplex_shortExact A B R).δ_comp (n + 1) n rfl

@[simp]
lemma comp_mvδ (n : ℕ) :
    homologyMap (biprod.desc (j₁ A B R) (j₂ A B R)) (n + 1) ≫ mvδ A B R n = 0 :=
  (mvShortComplex_shortExact A B R).comp_δ (n + 1) n rfl

lemma homologyMap_lift_desc (n : ℕ) :
    homologyMap (biprod.lift (ι₁ A B R) (-(ι₂ A B R))) n ≫
      homologyMap (biprod.desc (j₁ A B R) (j₂ A B R)) n = 0 := by
  rw [← homologyMap_comp, lift_desc, homologyMap_zero]

/-- `H_{n+1}(A ⊔ B) ⟶ H_n(A ⊓ B) ⟶ H_n(C(A) ⊞ C(B))` is exact -/
theorem mv_exact₁ (n : ℕ) :
    (ShortComplex.mk (mvδ A B R n) (homologyMap (biprod.lift (ι₁ A B R) (-(ι₂ A B R))) n)
      (mvδ_comp A B R n)).Exact :=
  (mvShortComplex_shortExact A B R).homology_exact₁ (n + 1) n rfl

/-- `H_n(A ⊓ B) ⟶ H_n(C(A) ⊞ C(B)) ⟶ H_n(A ⊔ B)` is exact -/
theorem mv_exact₂ (n : ℕ) :
    (ShortComplex.mk (homologyMap (biprod.lift (ι₁ A B R) (-(ι₂ A B R))) n)
      (homologyMap (biprod.desc (j₁ A B R) (j₂ A B R)) n)
      (homologyMap_lift_desc A B R n)).Exact :=
  (mvShortComplex_shortExact A B R).homology_exact₂ n

/-- `H_{n+1}(C(A) ⊞ C(B)) ⟶ H_{n+1}(A ⊔ B) ⟶ H_n(A ⊓ B)` is exact -/
theorem mv_exact₃ (n : ℕ) :
    (ShortComplex.mk (homologyMap (biprod.desc (j₁ A B R) (j₂ A B R)) (n + 1)) (mvδ A B R n)
      (comp_mvδ A B R n)).Exact :=
  (mvShortComplex_shortExact A B R).homology_exact₃ (n + 1) n rfl

/-! ### The long exact sequence with `H_n(A) ⊞ H_n(B)` -/

/-- homology of a biproduct of chain complexes is the biproduct of the homologies -/
def homologyBiprodIso (n : ℕ) :
    ((A : SSet.{u}).chainComplex R ⊞ (B : SSet.{u}).chainComplex R).homology n ≅
      ((A : SSet.{u}).homology R n ⊞ (B : SSet.{u}).homology R n) where
  hom := biprod.lift (homologyMap biprod.fst n) (homologyMap biprod.snd n)
  inv := biprod.desc (homologyMap biprod.inl n) (homologyMap biprod.inr n)
  hom_inv_id := by
    rw [biprod.lift_desc, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add,
      biprod.total, homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← homologyMap_comp]

/-- `H_n(A ⊓ B) ⟶ H_n(A) ⊞ H_n(B)`, `x ↦ (x, -x)` -/
def mvLift (n : ℕ) :
    ((A ⊓ B : K.Subcomplex) : SSet.{u}).homology R n ⟶
      ((A : SSet.{u}).homology R n ⊞ (B : SSet.{u}).homology R n) :=
  biprod.lift (SSet.homologyMap (SSet.Subcomplex.homOfLE inf_le_left) R n)
    (-(SSet.homologyMap (SSet.Subcomplex.homOfLE inf_le_right) R n))

/-- `H_n(A) ⊞ H_n(B) ⟶ H_n(A ⊔ B)`, `(x, y) ↦ x + y` -/
def mvDesc (n : ℕ) :
    ((A : SSet.{u}).homology R n ⊞ (B : SSet.{u}).homology R n) ⟶
      ((A ⊔ B : K.Subcomplex) : SSet.{u}).homology R n :=
  biprod.desc (SSet.homologyMap (SSet.Subcomplex.homOfLE le_sup_left) R n)
    (SSet.homologyMap (SSet.Subcomplex.homOfLE le_sup_right) R n)

@[simp]
lemma mvLift_fst (n : ℕ) :
    mvLift A B R n ≫ biprod.fst =
      SSet.homologyMap (SSet.Subcomplex.homOfLE inf_le_left) R n :=
  biprod.lift_fst _ _

@[simp]
lemma mvLift_snd (n : ℕ) :
    mvLift A B R n ≫ biprod.snd =
      -SSet.homologyMap (SSet.Subcomplex.homOfLE inf_le_right) R n :=
  biprod.lift_snd _ _

@[simp]
lemma inl_mvDesc (n : ℕ) :
    biprod.inl ≫ mvDesc A B R n =
      SSet.homologyMap (SSet.Subcomplex.homOfLE le_sup_left) R n :=
  biprod.inl_desc _ _

@[simp]
lemma inr_mvDesc (n : ℕ) :
    biprod.inr ≫ mvDesc A B R n =
      SSet.homologyMap (SSet.Subcomplex.homOfLE le_sup_right) R n :=
  biprod.inr_desc _ _

lemma homologyMap_lift_homologyBiprodIso_hom (n : ℕ) :
    homologyMap (biprod.lift (ι₁ A B R) (-(ι₂ A B R))) n ≫ (homologyBiprodIso A B R n).hom =
      mvLift A B R n := by
  dsimp only [homologyBiprodIso, mvLift]
  apply biprod.hom_ext
  · simp [← homologyMap_comp]
  · simp [← homologyMap_comp, homologyMap_neg]

lemma homologyBiprodIso_inv_homologyMap_desc (n : ℕ) :
    (homologyBiprodIso A B R n).inv ≫ homologyMap (biprod.desc (j₁ A B R) (j₂ A B R)) n =
      mvDesc A B R n := by
  dsimp only [homologyBiprodIso, mvDesc]
  apply biprod.hom_ext'
  · simp [← homologyMap_comp]
  · simp [← homologyMap_comp]

@[simp]
lemma mvδ_mvLift (n : ℕ) : mvδ A B R n ≫ mvLift A B R n = 0 := by
  rw [← homologyMap_lift_homologyBiprodIso_hom, mvδ_comp_assoc, zero_comp]

@[simp]
lemma mvLift_mvDesc (n : ℕ) : mvLift A B R n ≫ mvDesc A B R n = 0 := by
  rw [← homologyMap_lift_homologyBiprodIso_hom, ← homologyBiprodIso_inv_homologyMap_desc,
    Category.assoc, Iso.hom_inv_id_assoc, homologyMap_lift_desc]

@[simp]
lemma mvDesc_mvδ (n : ℕ) : mvDesc A B R (n + 1) ≫ mvδ A B R n = 0 := by
  rw [← homologyBiprodIso_inv_homologyMap_desc, Category.assoc, comp_mvδ, comp_zero]

/-- `H_{n+1}(A ⊔ B) ⟶ H_n(A ⊓ B) ⟶ H_n(A) ⊞ H_n(B)` is exact -/
theorem mv_exact₁' (n : ℕ) :
    (ShortComplex.mk (mvδ A B R n) (mvLift A B R n) (mvδ_mvLift A B R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (mv_exact₁ A B R n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (homologyBiprodIso A B R n)
    (by simp) (by simp [homologyMap_lift_homologyBiprodIso_hom])

/-- `H_n(A ⊓ B) ⟶ H_n(A) ⊞ H_n(B) ⟶ H_n(A ⊔ B)` is exact -/
theorem mv_exact₂' (n : ℕ) :
    (ShortComplex.mk (mvLift A B R n) (mvDesc A B R n) (mvLift_mvDesc A B R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (mv_exact₂ A B R n)
  exact ShortComplex.isoMk (Iso.refl _) (homologyBiprodIso A B R n) (Iso.refl _)
    (by simp [homologyMap_lift_homologyBiprodIso_hom])
    (by simp [← homologyBiprodIso_inv_homologyMap_desc])

/-- `H_{n+1}(A) ⊞ H_{n+1}(B) ⟶ H_{n+1}(A ⊔ B) ⟶ H_n(A ⊓ B)` is exact -/
theorem mv_exact₃' (n : ℕ) :
    (ShortComplex.mk (mvDesc A B R (n + 1)) (mvδ A B R n) (mvDesc_mvδ A B R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (mv_exact₃ A B R n)
  exact ShortComplex.isoMk (homologyBiprodIso A B R (n + 1)) (Iso.refl _) (Iso.refl _)
    (by simp [← homologyBiprodIso_inv_homologyMap_desc]) (by simp)

/-! ### Excision at the chain level: `C(B)/C(A ⊓ B) ≅ C(A ⊔ B)/C(A)` -/

/-- the pair `A ↪ A ⊔ B` -/
abbrev pairSup : SSetPair.{u} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))

/-- the pair `A ⊓ B ↪ B` -/
abbrev pairInf : SSetPair.{u} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))

/-- `C(B)/C(A ⊓ B) ≅ C(A ⊔ B)/C(A)`, induced by the inclusion `B ↪ A ⊔ B` -/
def cokerIso : (pairInf A B).chainComplex R ≅ (pairSup A B).chainComplex R :=
  pushoutCokernelIso (isPushout A B R) ((pairInf A B).isColimitCokernelCoforkChainComplex R)
    ((pairSup A B).isColimitCokernelCoforkChainComplex R)

@[simp]
lemma chainComplexπ_cokerIso_hom :
    (pairInf A B).chainComplexπ R ≫ (cokerIso A B R).hom =
      j₂ A B R ≫ (pairSup A B).chainComplexπ R :=
  π_pushoutCokernelIso_hom (isPushout A B R) _ _

/-- `H_n(B, A ⊓ B) ≅ H_n(A ⊔ B, A)` -/
def homologyCokerIso (n : ℕ) : (pairInf A B).homology R n ≅ (pairSup A B).homology R n :=
  homologyMapIso (cokerIso A B R) n

/-- naturality of `chainComplexπ` in the pair -/

lemma chainComplexMap_right_chainComplexπ {P P' : SSetPair.{u}} (φ : P ⟶ P') :
    SSet.chainComplexMap φ.right R ≫ P'.chainComplexπ R =
      P.chainComplexπ R ≫ SSetPair.chainComplexMap φ R :=
  ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℤ)).app R).naturality φ

/-- naturality of `homologyπ` in the pair -/

lemma homologyMap_right_homologyπ {P P' : SSetPair.{u}} (φ : P ⟶ P') (n : ℕ) :
    SSet.homologyMap φ.right R n ≫ P'.homologyπ R n =
      P.homologyπ R n ≫ SSetPair.homologyMap φ R n := by
  simp only [SSetPair.homologyπ, SSetPair.homologyMap, SSet.homologyMap, ← homologyMap_comp,
    chainComplexMap_right_chainComplexπ]

/-- the morphism of pairs `(B, A ⊓ B) ⟶ (A ⊔ B, A)` -/
def excisionPairMap : pairInf A B ⟶ pairSup A B :=
  SSetPair.homMk (SSet.Subcomplex.homOfLE inf_le_left) (SSet.Subcomplex.homOfLE le_sup_right)
    rfl

lemma excisionPairMap_right :
    (excisionPairMap A B).right = SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B) := rfl

lemma excisionPairMap_left :
    (excisionPairMap A B).left = SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A) := rfl

lemma chainComplexMap_excisionPairMap :
    SSetPair.chainComplexMap (excisionPairMap A B) R = (cokerIso A B R).hom := by
  apply Cofork.IsColimit.hom_ext ((pairInf A B).isColimitCokernelCoforkChainComplex R)
  dsimp only [SSetPair.cokernelCoforkChainComplex]
  rw [Cofork.π_ofπ, ← chainComplexMap_right_chainComplexπ, chainComplexπ_cokerIso_hom]
  rfl

instance isIso_chainComplexMap_excisionPairMap :
    IsIso (SSetPair.chainComplexMap (excisionPairMap A B) R) := by
  rw [chainComplexMap_excisionPairMap]
  infer_instance

lemma homologyMap_excisionPairMap (n : ℕ) :
    SSetPair.homologyMap (excisionPairMap A B) R n = (homologyCokerIso A B R n).hom := by
  simp only [SSetPair.homologyMap, chainComplexMap_excisionPairMap, homologyCokerIso,
    homologyMapIso_hom]

/-- excision at the level of subcomplexes: the morphism of pairs `(B, A ⊓ B) ⟶ (A ⊔ B, A)`
induces an isomorphism `H_n(B, A ⊓ B) ≅ H_n(A ⊔ B, A)` -/
instance isIso_homologyMap_excisionPairMap (n : ℕ) :
    IsIso (SSetPair.homologyMap (excisionPairMap A B) R n) := by
  rw [homologyMap_excisionPairMap]
  infer_instance


lemma homologyπ_homologyCokerIso_hom (n : ℕ) :
    (pairInf A B).homologyπ R n ≫ (homologyCokerIso A B R n).hom =
      SSet.homologyMap (excisionPairMap A B).right R n ≫ (pairSup A B).homologyπ R n := by
  rw [← homologyMap_excisionPairMap, homologyMap_right_homologyπ]

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_MayerVietoris_MVShortExact

/-! ===== ported module `Submission.Homology.Subdivision.AffineChains` ===== -/
section Ported_Submission_Homology_Subdivision_AffineChains
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Affine chains on the standard simplex

Affine simplices `Δ m → Δ n` (`affineSimplex`), their faces and cones, barycenters, the
`ℤ`-module of affine chains `AffChain k n` with its boundary `bd`, cone operator `coneL`,
pushforward `push`, and the additive map `toChain` sending an affine chain to a singular chain of
`σ ∘ (affine simplex)` for a singular simplex `σ : C(Δ m, X)`.  We also prove the metric facts
on weights needed for the diameter bound of barycentric subdivision.
-/

open CategoryTheory Limits AlgebraicTopology Convexity
open scoped Simplicial

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

/-- the standard topological `n`-simplex -/
abbrev Δ (n : ℕ) : Type := StdSimplex ℝ (Fin (n + 1))

/-- weights, as a point of `Fin (n+1) → ℝ` (sup metric) -/
abbrev wt {n : ℕ} (t : Δ n) : Fin (n + 1) → ℝ := t.weights

lemma weights_iConvexComb' {I J : Type*} (w : StdSimplex ℝ I) (f : I → StdSimplex ℝ J) :
    (iConvexComb w f).weights = w.weights.sum (fun i r => r • (f i).weights) := by
  simp [iConvexComb, StdSimplex.weights_sConvexComb, Finsupp.sum_mapDomain_index, add_smul]

lemma weights_affineMapMk_apply {m n : ℕ} (v : Fin (m + 1) → Δ n) (t : Δ m)
    (j : Fin (n + 1)) :
    (StdSimplex.affineMapMk v t).weights j = ∑ i, t.weights i * (v i).weights j := by
  rw [StdSimplex.affineMapMk_apply, weights_iConvexComb',
    Finsupp.sum_fintype _ _ (by simp)]
  simp

lemma continuous_affineMapMk {m n : ℕ} (v : Fin (m + 1) → Δ n) :
    Continuous (StdSimplex.affineMapMk (R := ℝ) v) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
  refine continuous_pi fun j => ?_
  simp only [Function.comp_def, weights_affineMapMk_apply]
  fun_prop

/-- the affine simplex with vertices `v` -/
def affineSimplex {m n : ℕ} (v : Fin (m + 1) → Δ n) : C(Δ m, Δ n) :=
  ⟨StdSimplex.affineMapMk v, continuous_affineMapMk v⟩

@[simp] lemma affineSimplex_apply {m n : ℕ} (v : Fin (m + 1) → Δ n) (t : Δ m) :
    affineSimplex v t = StdSimplex.affineMapMk v t := rfl

@[simp] lemma affineSimplex_single_apply {m n : ℕ} (v : Fin (m + 1) → Δ n) (i : Fin (m + 1)) :
    affineSimplex v (.single i) = v i := by simp

lemma affineSimplex_single {n : ℕ} :
    affineSimplex (fun i : Fin (n + 1) => (StdSimplex.single i : Δ n)) = .id _ := by
  ext t : 1
  simp [StdSimplex.affineMapMk_apply]

lemma affineSimplex_comp_map {k m n : ℕ} (v : Fin (m + 1) → Δ n)
    (f : Fin (k + 1) → Fin (m + 1)) :
    (affineSimplex v).comp ⟨StdSimplex.map f, StdSimplex.continuous_map ℝ f⟩ =
      affineSimplex (v ∘ f) := by
  ext t : 1
  simp [StdSimplex.affineMapMk_apply, iConvexComb_map, Function.comp_def]

lemma affineSimplex_comp_affineSimplex {k m n : ℕ} (v : Fin (m + 1) → Δ n)
    (w : Fin (k + 1) → Δ m) :
    (affineSimplex v).comp (affineSimplex w) = affineSimplex (affineSimplex v ∘ w) := by
  ext t : 1
  change (StdSimplex.affineMapMk v).comp (StdSimplex.affineMapMk w) t = _
  rw [StdSimplex.comp_affineMapMk]
  rfl

lemma affineSimplex_single_comp {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    affineSimplex (fun i => (StdSimplex.single (f i) : Δ n)) =
      ⟨StdSimplex.map f, StdSimplex.continuous_map ℝ f⟩ := by
  ext t : 1
  simp only [affineSimplex_apply, ContinuousMap.coe_mk, StdSimplex.affineMapMk_apply]
  rw [← iConvexComb_map t f StdSimplex.single]
  exact StdSimplex.iConvexComb_single _

/-- the singular δ compat -/
lemma toSSetObjEquiv_symm_δ {X : TopCat.{u}} {n : ℕ} (f : C(Δ (n + 1), X)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i ((X.toSSetObjEquiv _).symm f) =
      (X.toSSetObjEquiv _).symm (f.comp (affineSimplex fun j => .single (i.succAbove j))) := by
  rw [affineSimplex_single_comp]
  rfl


-- barycenter
def bary {m n : ℕ} (v : Fin (m + 1) → Δ n) : Δ n :=
  iConvexComb (StdSimplex.barycenter (K := ℝ) (M := Fin (m + 1))) v

lemma affineSimplex_bary {k m n : ℕ} (u : Fin (m + 1) → Δ n) (v : Fin (k + 1) → Δ m) :
    affineSimplex u (bary v) = bary (affineSimplex u ∘ v) := by
  simp only [affineSimplex_apply, bary]
  exact (StdSimplex.affineMapMk u).isAffineMap.map_iConvexComb _ _

lemma bary_const {m n : ℕ} (b : Δ n) : bary (fun _ : Fin (m + 1) => b) = b := by
  simp [bary]

lemma weights_bary {m n : ℕ} (v : Fin (m + 1) → Δ n) (j : Fin (n + 1)) :
    (bary v).weights j = ∑ i, ((m : ℝ) + 1)⁻¹ * (v i).weights j := by
  rw [bary, weights_iConvexComb', Finsupp.sum_fintype _ _ (by simp)]
  simp [StdSimplex.weights_barycenter_apply]



/-- cone vertices -/
abbrev cone {m n : ℕ} (b : Δ n) (v : Fin m → Δ n) : Fin (m + 1) → Δ n := Fin.cons b v

lemma cone_comp_succAbove_zero {m n : ℕ} (b : Δ n) (v : Fin m → Δ n) :
    cone b v ∘ (0 : Fin (m + 1)).succAbove = v := by
  funext j; simp [cone]

lemma cone_comp_succAbove_succ {m n : ℕ} (b : Δ n) (v : Fin (m + 1) → Δ n) (i : Fin (m + 1)) :
    cone b v ∘ i.succ.succAbove = cone b (v ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [cone]
  · simp [cone, Fin.succ_succAbove_succ]

lemma cone_fin_zero {n : ℕ} (b : Δ n) (v : Fin 0 → Δ n) : cone b v = fun _ => b := by
  funext j
  obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  rfl

lemma comp_cone {m n n' : ℕ} (u : Δ n → Δ n') (b : Δ n) (v : Fin m → Δ n) :
    u ∘ cone b v = cone (u b) (u ∘ v) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [cone]

/-- affine `k`-chains in `Δ n` -/
abbrev AffChain (k n : ℕ) : Type := (Fin (k + 1) → Δ n) →₀ ℤ

namespace AffChain

/-- pushforward along a map of simplices -/
def push {n n' : ℕ} (u : Δ n → Δ n') (k : ℕ) : AffChain k n →ₗ[ℤ] AffChain k n' :=
  Finsupp.lmapDomain ℤ ℤ (fun w => u ∘ w)

/-- the cone operator -/
def coneL {n : ℕ} (b : Δ n) (k : ℕ) : AffChain k n →ₗ[ℤ] AffChain (k + 1) n :=
  Finsupp.lmapDomain ℤ ℤ (cone b)

/-- the `i`-th face -/
def face {n : ℕ} (k : ℕ) (i : Fin (k + 2)) : AffChain (k + 1) n →ₗ[ℤ] AffChain k n :=
  Finsupp.lmapDomain ℤ ℤ (fun w => w ∘ i.succAbove)

/-- the boundary -/
def bd {n : ℕ} (k : ℕ) : AffChain (k + 1) n →ₗ[ℤ] AffChain k n :=
  ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • face k i

/-- the augmentation -/
def eps {n : ℕ} : AffChain 0 n →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => 1)

@[simp] lemma push_single {n n' : ℕ} (u : Δ n → Δ n') {k : ℕ} (w : Fin (k + 1) → Δ n)
    (z : ℤ) :
    push u k (Finsupp.single w z) = Finsupp.single (u ∘ w) z := by
  simp [push]

@[simp] lemma coneL_single {n : ℕ} (b : Δ n) {k : ℕ} (w : Fin (k + 1) → Δ n) (z : ℤ) :
    coneL b k (Finsupp.single w z) = Finsupp.single (cone b w) z := by
  simp [coneL]

@[simp] lemma face_single {n : ℕ} {k : ℕ} (i : Fin (k + 2)) (w : Fin (k + 2) → Δ n)
    (z : ℤ) :
    face k i (Finsupp.single w z) = Finsupp.single (w ∘ i.succAbove) z := by
  simp [face]

lemma bd_single {n : ℕ} {k : ℕ} (w : Fin (k + 2) → Δ n) (z : ℤ) :
    bd k (Finsupp.single w z) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (w ∘ i.succAbove) z := by
  simp only [bd, LinearMap.sum_apply, LinearMap.smul_apply, face_single]

@[simp] lemma eps_single {n : ℕ} (w : Fin 1 → Δ n) (z : ℤ) :
    eps (Finsupp.single w z) = z := by
  simp [eps]

lemma push_comp_push {n n' n'' : ℕ} (u : Δ n → Δ n') (u' : Δ n' → Δ n'') (k : ℕ) :
    (push u' k).comp (push u k) = push (u' ∘ u) k := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single, Function.comp_assoc]

lemma push_id {n : ℕ} (k : ℕ) : push (id : Δ n → Δ n) k = LinearMap.id := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single, Function.id_comp,
    LinearMap.id_apply]

lemma push_comp_coneL {n n' : ℕ} (u : Δ n → Δ n') (b : Δ n) (k : ℕ) :
    (push u (k + 1)).comp (coneL b k) = (coneL (u b) k).comp (push u k) := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single, coneL_single, comp_cone]

lemma push_comp_face {n n' : ℕ} (u : Δ n → Δ n') (k : ℕ) (i : Fin (k + 2)) :
    (push u k).comp (face k i) = (face k i).comp (push u (k + 1)) := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single, face_single,
    Function.comp_assoc]

lemma push_comp_bd {n n' : ℕ} (u : Δ n → Δ n') (k : ℕ) :
    (push u k).comp (bd k) = (bd k).comp (push u (k + 1)) := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single, bd_single, map_sum,
    map_zsmul, Function.comp_assoc]

lemma eps_comp_push {n n' : ℕ} (u : Δ n → Δ n') :
    eps.comp (push u 0) = eps := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, push_single, eps_single]

lemma eps_comp_bd {n : ℕ} : eps.comp (bd 0 : AffChain 1 n →ₗ[ℤ] AffChain 0 n) = 0 := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, bd_single, map_sum, map_zsmul,
    eps_single, LinearMap.zero_comp, LinearMap.zero_apply]
  simp

lemma face_comp_coneL_zero {n : ℕ} (b : Δ n) (k : ℕ) :
    (face k 0).comp (coneL b k) = LinearMap.id := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, coneL_single, face_single,
    cone_comp_succAbove_zero, LinearMap.id_apply]

lemma face_comp_coneL_succ {n : ℕ} (b : Δ n) (k : ℕ) (i : Fin (k + 2)) :
    (face (k + 1) i.succ).comp (coneL b (k + 1)) = (coneL b k).comp (face k i) := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, coneL_single, face_single,
    cone_comp_succAbove_succ]

lemma bd_comp_coneL {n : ℕ} (b : Δ n) (k : ℕ) :
    (bd (k + 1)).comp (coneL b (k + 1)) = LinearMap.id - (coneL b k).comp (bd k) := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
    LinearMap.id_apply, coneL_single, bd_single, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, cone_comp_succAbove_zero,
    cone_comp_succAbove_succ, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib]
  abel

lemma bd_coneL_zero {n : ℕ} (b : Δ n) (c : AffChain 0 n) :
    bd 0 (coneL b 0 c) = c - eps c • Finsupp.single (fun _ => b) 1 := by
  have : (bd 0).comp (coneL b 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ => b)).comp (eps (n := n)) := by
    ext w : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      LinearMap.id_apply, coneL_single, bd_single, eps_single]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, cone_comp_succAbove_zero,
      cone_comp_succAbove_succ, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, cone_fin_zero, sub_eq_add_neg]
  have h := LinearMap.congr_fun this c
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Finsupp.lsingle_apply] at h
  rw [h, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- the sign identity for the involution `(i, j) ↦ (i.succAbove j, j.predAbove i)` -/
lemma neg_one_pow_succAbove_predAbove {k : ℕ} (i : Fin (k + 3)) (j : Fin (k + 2)) :
    (-1 : ℤ) ^ ((i.succAbove j : Fin (k + 3)) : ℕ) *
      (-1) ^ ((j.predAbove i : Fin (k + 2)) : ℕ) = -((-1) ^ (i : ℕ) * (-1) ^ (j : ℕ)) := by
  have key : (i.succAbove j : ℕ) + (j.predAbove i : ℕ) + 1 = i + j ∨
      (i.succAbove j : ℕ) + (j.predAbove i : ℕ) = i + j + 1 := by
    simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
      Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
    split_ifs <;> omega
  rw [← pow_add, ← pow_add]
  rcases key with h | h
  · rw [← h, pow_succ]; ring
  · rw [h, pow_succ]; ring

lemma bd_comp_bd {n : ℕ} (k : ℕ) :
    (bd k).comp (bd (k + 1) : AffChain (k + 2) n →ₗ[ℤ] _) = 0 := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_comp,
    LinearMap.zero_apply, bd_single, map_sum, map_zsmul, Finset.smul_sum, smul_smul,
    Function.comp_assoc]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  refine Finset.sum_ninvolution (fun p => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_
    (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩
    have hf : w ∘ (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove =
        w ∘ i.succAbove ∘ j.succAbove := by
      funext l
      simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
    simp only [hf, neg_one_pow_succAbove_predAbove, neg_smul, add_neg_cancel]
  · rintro ⟨i, j⟩ - h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · rintro ⟨i, j⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)

end AffChain


/-! ### Singular chains of affine simplices -/

/-- the singular simplex of a continuous map `Δ k → X` -/
abbrev sing {X : TopCat.{u}} {k : ℕ} (f : C(Δ k, X)) : (TopCat.toSSet.obj X) _⦋k⦌ :=
  (X.toSSetObjEquiv _).symm f

/-- the singular simplex `σ ∘ (affine simplex with vertices `w`)` -/
abbrev affSing {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) {k : ℕ} (w : Fin (k + 1) → Δ m) :
    (TopCat.toSSet.obj X) _⦋k⦌ :=
  sing (σ.comp (affineSimplex w))

lemma δ_sing {X : TopCat.{u}} {k : ℕ} (f : C(Δ (k + 1), X)) (i : Fin (k + 2)) :
    (TopCat.toSSet.obj X).δ i (sing f) =
      sing (f.comp (affineSimplex fun j => .single (i.succAbove j))) :=
  toSSetObjEquiv_symm_δ f i

lemma δ_affSing {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) {k : ℕ} (w : Fin (k + 2) → Δ m)
    (i : Fin (k + 2)) :
    (TopCat.toSSet.obj X).δ i (affSing σ w) = affSing σ (w ∘ i.succAbove) := by
  change (TopCat.toSSet.obj X).δ i (sing (σ.comp (affineSimplex w))) =
    sing (σ.comp (affineSimplex (w ∘ i.succAbove)))
  rw [δ_sing, ContinuousMap.comp_assoc, affineSimplex_comp_affineSimplex]
  congr 3
  funext j
  simp

@[simp] lemma rightComp_apply_eq {V : Type*} [Category V] [Preadditive V] (P : V) {Q S : V}
    (g : Q ⟶ S) (f : P ⟶ Q) : Preadditive.rightComp P g f = f ≫ g := rfl

lemma affSing_comp {X : TopCat.{u}} {m m' : ℕ} (σ : C(Δ m, X)) (v : Fin (m' + 1) → Δ m)
    {k : ℕ} (w : Fin (k + 1) → Δ m') :
    affSing (σ.comp (affineSimplex v)) w = affSing σ (affineSimplex v ∘ w) := by
  show sing ((σ.comp (affineSimplex v)).comp (affineSimplex w)) =
    sing (σ.comp (affineSimplex (affineSimplex v ∘ w)))
  rw [ContinuousMap.comp_assoc, affineSimplex_comp_affineSimplex]

lemma toSSet_map_app_sing {X Y : TopCat.{u}} (f : X ⟶ Y) {k : ℕ} (g : C(Δ k, X)) :
    (TopCat.toSSet.map f).app _ (sing g) = sing (f.hom.comp g) :=
  rfl

variable (R : ModuleCat.{u} ℤ)

/-- the singular chain complex, in the reducible form `(toSSet.obj X).chainComplex R`
(definitionally `C R X`, but only at default transparency) -/
abbrev SC (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (TopCat.toSSet.obj X).chainComplex R

example (X : TopCat.{u}) : SC R X = C R X := rfl

lemma Cf_map_eq {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (Cf R).map f = SSet.chainComplexMap (TopCat.toSSet.map f) R := rfl

/-- the singular chain associated to an affine chain and a singular simplex `σ` -/
def toChain {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) (k : ℕ) :
    AffChain k m →+ (R ⟶ (SC R X).X k) :=
  Finsupp.liftAddHom fun w => zmultiplesHom _ ((TopCat.toSSet.obj X).ιChainComplex (affSing σ w))

@[simp] lemma toChain_single {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) {k : ℕ}
    (w : Fin (k + 1) → Δ m) (z : ℤ) :
    toChain R σ k (Finsupp.single w z) =
      z • (TopCat.toSSet.obj X).ιChainComplex (affSing σ w) := by
  simp [toChain]

lemma toChain_apply {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) {k : ℕ} (c : AffChain k m) :
    toChain R σ k c =
      c.sum fun w z => z • (TopCat.toSSet.obj X).ιChainComplex (affSing σ w) := by
  rw [toChain, Finsupp.liftAddHom_apply]
  rfl

lemma toChain_bd {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) (k : ℕ) (c : AffChain (k + 1) m) :
    toChain R σ k (AffChain.bd k c) = toChain R σ (k + 1) c ≫ (SC R X).d (k + 1) k := by
  suffices (toChain R σ k).comp (AffChain.bd k).toAddMonoidHom =
      (Preadditive.rightComp R ((SC R X).d (k + 1) k)).comp (toChain R σ (k + 1)) from
    DFunLike.congr_fun this c
  ext w : 2
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, LinearMap.toAddMonoidHom_coe,
    AffChain.bd_single, map_sum, map_zsmul, toChain_single, one_smul, rightComp_apply_eq,
    SSet.ιChainComplex_d, δ_affSing]

lemma toChain_push {X : TopCat.{u}} {m m' : ℕ} (σ : C(Δ m, X)) (v : Fin (m' + 1) → Δ m)
    (k : ℕ) (c : AffChain k m') :
    toChain R σ k (AffChain.push (affineSimplex v) k c) =
      toChain R (σ.comp (affineSimplex v)) k c := by
  suffices (toChain R σ k).comp (AffChain.push (affineSimplex v) k).toAddMonoidHom =
      toChain R (σ.comp (affineSimplex v)) k from DFunLike.congr_fun this c
  ext w : 2
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, LinearMap.toAddMonoidHom_coe,
    AffChain.push_single, toChain_single, affSing_comp]

lemma toChain_map {X Y : TopCat.{u}} (f : X ⟶ Y) {m : ℕ} (σ : C(Δ m, X)) (k : ℕ)
    (c : AffChain k m) :
    toChain R σ k c ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) R).f k =
      toChain R (f.hom.comp σ) k c := by
  suffices (Preadditive.rightComp R ((SSet.chainComplexMap (TopCat.toSSet.map f) R).f k)).comp
      (toChain R σ k) = toChain R (f.hom.comp σ) k from DFunLike.congr_fun this c
  ext w : 2
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, toChain_single,
    rightComp_apply_eq, SSet.ι_chainComplexMap_f, toSSet_map_app_sing, one_smul]
  rfl

/-- the identity affine simplex -/
abbrev idVerts (m : ℕ) : Fin (m + 1) → Δ m := fun i => StdSimplex.single i

lemma affSing_idVerts {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) :
    affSing σ (idVerts m) = sing σ := by
  simp [affSing, affineSimplex_single]

lemma toChain_single_idVerts {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) :
    toChain R σ m (Finsupp.single (idVerts m) 1) =
      (TopCat.toSSet.obj X).ιChainComplex (sing σ) := by
  simp [affSing_idVerts]

open Classical in
/-- the singular chain of an affine chain, with values in the chains of a subcomplex `A` (zero on
simplices not in `A`) -/
def toChainSub {X : TopCat.{u}} (A : (TopCat.toSSet.obj X).Subcomplex) {m : ℕ} (σ : C(Δ m, X))
    (k : ℕ) : AffChain k m →+ (R ⟶ (A.toSSet.chainComplex R).X k) :=
  Finsupp.liftAddHom fun w => zmultiplesHom _
    (if h : affSing σ w ∈ A.obj _ then A.toSSet.ιChainComplex (⟨affSing σ w, h⟩ : A.obj _)
      else 0)

lemma toChainSub_ι {X : TopCat.{u}} (A : (TopCat.toSSet.obj X).Subcomplex) {m : ℕ}
    (σ : C(Δ m, X)) (k : ℕ) (c : AffChain k m)
    (hc : ∀ w ∈ c.support, affSing σ w ∈ A.obj _) :
    toChainSub R A σ k c ≫ (SSet.chainComplexMap A.ι R).f k = toChain R σ k c := by
  rw [toChain_apply, toChainSub, Finsupp.liftAddHom_apply]
  simp only [zmultiplesHom_apply, Finsupp.sum]
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Preadditive.zsmul_comp, dite_eq_left (hc w hw), SSet.ι_chainComplexMap_f]
  rfl

/-! ### Metric facts on weights -/

lemma wt_affineSimplex {m n : ℕ} (v : Fin (m + 1) → Δ n) (t : Δ m) :
    wt (affineSimplex v t) = ∑ i, t.weights i • wt (v i) := by
  funext j
  simp [weights_affineMapMk_apply, Finset.sum_apply]

lemma wt_affineSimplex_mem_convexHull {m n : ℕ} (v : Fin (m + 1) → Δ n) (t : Δ m) :
    wt (affineSimplex v t) ∈ _root_.convexHull ℝ (Set.range (wt ∘ v)) := by
  rw [wt_affineSimplex]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => t.weights_nonneg i) (by simp)
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

lemma range_wt_comp_affineSimplex_subset {m n : ℕ} (v : Fin (m + 1) → Δ n) :
    Set.range (wt ∘ affineSimplex v) ⊆ _root_.convexHull ℝ (Set.range (wt ∘ v)) := by
  rintro _ ⟨t, rfl⟩
  exact wt_affineSimplex_mem_convexHull v t

lemma isBounded_range_wt (n : ℕ) : Bornology.IsBounded (Set.range (wt (n := n))) :=
  StdSimplex.isBounded_range_toFun_comp_weights _

lemma isBounded_of_subset_range_wt {n : ℕ} {s : Set (Fin (n + 1) → ℝ)}
    (hs : s ⊆ Set.range wt) : Bornology.IsBounded s :=
  (isBounded_range_wt n).subset hs

lemma isBounded_range_wt_comp {n : ℕ} {α : Type*} (v : α → Δ n) :
    Bornology.IsBounded (Set.range (wt ∘ v)) :=
  isBounded_of_subset_range_wt (by rintro _ ⟨i, rfl⟩; exact ⟨v i, rfl⟩)

lemma diam_range_wt_le (n : ℕ) : Metric.diam (Set.range (wt (n := n))) ≤ 1 :=
  StdSimplex.diam_range_toFun_comp_weights_subset_closedBall _

lemma wt_bary {m n : ℕ} (v : Fin (m + 1) → Δ n) :
    wt (bary v) = ∑ i, ((m : ℝ) + 1)⁻¹ • wt (v i) := by
  funext j; simp [weights_bary, Finset.sum_apply]

/-- distance from the barycenter to a vertex -/
lemma dist_wt_bary_le {m n : ℕ} (v : Fin (m + 1) → Δ n) (j : Fin (m + 1)) :
    dist (wt (bary v)) (wt (v j)) ≤ (m / (m + 1 : ℝ)) * Metric.diam (Set.range (wt ∘ v)) := by
  classical
  have hb := isBounded_range_wt_comp v
  rw [dist_eq_norm, wt_bary]
  have : ∑ i, ((m : ℝ) + 1)⁻¹ • wt (v i) - wt (v j) =
      ∑ i, ((m : ℝ) + 1)⁻¹ • (wt (v i) - wt (v j)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), one_smul]
  rw [this]
  calc ‖∑ i, ((m : ℝ) + 1)⁻¹ • (wt (v i) - wt (v j))‖
      ≤ ∑ i, ‖((m : ℝ) + 1)⁻¹ • (wt (v i) - wt (v j))‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.univ.erase j, ((m : ℝ) + 1)⁻¹ * ‖wt (v i) - wt (v j)‖ := by
        rw [← Finset.sum_erase (s := Finset.univ) (a := j)
          (f := fun i => ‖((m : ℝ) + 1)⁻¹ • (wt (v i) - wt (v j))‖) (by simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ by positivity)]
    _ ≤ ∑ i ∈ Finset.univ.erase j,
          ((m : ℝ) + 1)⁻¹ * Metric.diam (Set.range (wt ∘ v)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        gcongr
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hb ⟨i, rfl⟩ ⟨j, rfl⟩
    _ = (m / (m + 1 : ℝ)) * Metric.diam (Set.range (wt ∘ v)) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-- the map on weights induced by an injective map of indices is `1`-Lipschitz -/
lemma dist_wt_map_le {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (hf : Function.Injective f)
    (s t : Δ m) :
    dist (wt (StdSimplex.map f s)) (wt (StdSimplex.map f t)) ≤ dist (wt s) (wt t) := by
  rw [dist_pi_le_iff dist_nonneg]
  intro b
  by_cases hb : b ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hb
    simp only [wt, StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hf]
    exact dist_le_pi_dist _ _ a
  · simp only [wt, StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range _ _ hb]
    simp

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Subdivision_AffineChains

/-! ===== ported module `Submission.Homology.Subdivision.Subdivision` ===== -/
section Ported_Submission_Homology_Subdivision_Subdivision
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Barycentric subdivision

The barycentric subdivision `Sd` and Hatcher's chain homotopy `T` on affine chains of the standard
simplex, with the identities `∂ Sd = Sd ∂` and `∂ T + T ∂ = 1 - Sd` (Hatcher, proof of
Proposition 2.21), their naturality under affine maps, and the induced natural chain map
`S R X : SC R X ⟶ SC R X` on singular chains together with the chain homotopy
`homotopyIdS : Homotopy (𝟙 _) (S R X)`.
-/

open CategoryTheory Limits AlgebraicTopology Convexity

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

open scoped Simplicial in
/-- the `k`-simplices of the singular simplicial set of `X` -/
abbrev Sing (X : TopCat.{u}) (k : ℕ) : Type u := (TopCat.toSSet.obj X) _⦋k⦌

lemma bary_fin_one {n : ℕ} (w : Fin 1 → Δ n) : (fun _ : Fin 1 => bary w) = w := by
  have hw : w = fun _ => w 0 := by
    funext j
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    rfl
  rw [hw, bary_const]

namespace AffChain

/-! ### Subdivision and the homotopy on affine chains -/

/-- barycentric subdivision of affine chains -/
def Sd {n : ℕ} : (k : ℕ) → AffChain k n →ₗ[ℤ] AffChain k n
  | 0 => LinearMap.id
  | k + 1 => Finsupp.linearCombination ℤ
      (fun w => coneL (bary w) k (Sd k (bd k (Finsupp.single w 1))))

/-- Hatcher's chain homotopy between the identity and barycentric subdivision -/
def T {n : ℕ} : (k : ℕ) → AffChain k n →ₗ[ℤ] AffChain (k + 1) n
  | 0 => Finsupp.linearCombination ℤ fun w => coneL (bary w) 0 (Finsupp.single w 1)
  | k + 1 => Finsupp.linearCombination ℤ
      (fun w => coneL (bary w) (k + 1) (Finsupp.single w 1 - T k (bd k (Finsupp.single w 1))))

@[simp] lemma Sd_zero {n : ℕ} :
    (Sd 0 : AffChain 0 n →ₗ[ℤ] AffChain 0 n) = LinearMap.id := rfl

lemma Sd_succ_single {n : ℕ} {k : ℕ} (w : Fin (k + 2) → Δ n) (z : ℤ) :
    Sd (k + 1) (Finsupp.single w z) =
      z • coneL (bary w) k (Sd k (bd k (Finsupp.single w 1))) := by
  simp [Sd, Finsupp.linearCombination_single]

lemma T_zero_single {n : ℕ} (w : Fin 1 → Δ n) (z : ℤ) :
    T 0 (Finsupp.single w z) = z • coneL (bary w) 0 (Finsupp.single w 1) := by
  simp [T, Finsupp.linearCombination_single]

lemma T_succ_single {n : ℕ} {k : ℕ} (w : Fin (k + 2) → Δ n) (z : ℤ) :
    T (k + 1) (Finsupp.single w z) =
      z • coneL (bary w) (k + 1) (Finsupp.single w 1 - T k (bd k (Finsupp.single w 1))) := by
  simp [T, Finsupp.linearCombination_single]

/-- `∂ ∘ Sd = Sd ∘ ∂` -/
theorem bd_comp_Sd {n : ℕ} : ∀ k, (bd k).comp (Sd (k + 1) : AffChain (k + 1) n →ₗ[ℤ] _) =
    (Sd k).comp (bd k)
  | 0 => by
    ext w : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Sd_succ_single, one_smul, Sd_zero,
      LinearMap.id_apply, bd_coneL_zero]
    have := LinearMap.congr_fun (eps_comp_bd (n := n)) (Finsupp.single w 1)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
    rw [this, zero_smul, sub_zero]
  | k + 1 => by
    ext w : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Sd_succ_single, one_smul]
    rw [← LinearMap.comp_apply (bd (k + 1)) (coneL _ _), bd_comp_coneL, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply,
      ← LinearMap.comp_apply (bd k) (Sd (k + 1)), bd_comp_Sd k, LinearMap.comp_apply,
      ← LinearMap.comp_apply (bd k) (bd (k + 1)), bd_comp_bd, LinearMap.zero_apply, map_zero,
      map_zero, sub_zero]

lemma bd_Sd_succ {n : ℕ} (k : ℕ) (c : AffChain (k + 1) n) :
    bd k (Sd (k + 1) c) = Sd k (bd k c) :=
  LinearMap.congr_fun (bd_comp_Sd k) c

/-- `∂ ∘ T = 0` in degree `0` -/
theorem bd_comp_T_zero {n : ℕ} : (bd 0).comp (T 0 : AffChain 0 n →ₗ[ℤ] _) = 0 := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, T_zero_single, one_smul, bd_coneL_zero,
    eps_single, bary_fin_one, LinearMap.zero_comp, LinearMap.zero_apply, sub_self]

theorem bd_comp_T_succ_of {n : ℕ} (k : ℕ)
    (h : ∀ y : AffChain (k + 1) n, bd k (T k (bd k y)) = bd k y - Sd k (bd k y)) :
    (bd (k + 1)).comp (T (k + 1) : AffChain (k + 1) n →ₗ[ℤ] _) + (T k).comp (bd k) =
      LinearMap.id - Sd (k + 1) := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, T_succ_single, one_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, Sd_succ_single]
  rw [← LinearMap.comp_apply (bd (k + 1)) (coneL _ _), bd_comp_coneL, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, map_sub, h, sub_sub_cancel]
  abel

/-- `∂ ∘ T + T ∘ ∂ = 1 - Sd` in positive degrees -/
theorem bd_comp_T_succ {n : ℕ} : ∀ k,
    (bd (k + 1)).comp (T (k + 1) : AffChain (k + 1) n →ₗ[ℤ] _) + (T k).comp (bd k) =
      LinearMap.id - Sd (k + 1)
  | 0 => bd_comp_T_succ_of 0 fun y => by
      have := LinearMap.congr_fun (bd_comp_T_zero (n := n)) (bd 0 y)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
      rw [this, Sd_zero, LinearMap.id_apply, sub_self]
  | k + 1 => bd_comp_T_succ_of (k + 1) fun y => by
      have := LinearMap.congr_fun (bd_comp_T_succ k) (bd (k + 1) y)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at this
      rw [← LinearMap.comp_apply (bd k) (bd (k + 1)), bd_comp_bd, LinearMap.zero_apply,
        map_zero, add_zero] at this
      exact this

lemma bd_T_zero {n : ℕ} (c : AffChain 0 n) : bd (n := n) 0 (T 0 c) = 0 :=
  LinearMap.congr_fun bd_comp_T_zero c

lemma bd_T_succ_add_T_bd {n : ℕ} (k : ℕ) (c : AffChain (k + 1) n) :
    bd (k + 1) (T (k + 1) c) + T k (bd k c) = c - Sd (k + 1) c :=
  LinearMap.congr_fun (bd_comp_T_succ k) c

/-! ### Naturality under affine maps -/

lemma push_affineSimplex_comp_idVerts {m n : ℕ} (u : Fin (m + 1) → Δ n) :
    affineSimplex u ∘ idVerts m = u := by
  funext i; simp

/-- `Sd` commutes with pushforward along affine maps -/
theorem push_comp_Sd {n n' : ℕ} (u : Fin (n + 1) → Δ n') : ∀ k,
    (push (affineSimplex u) k).comp (Sd k) = (Sd k).comp (push (affineSimplex u) k)
  | 0 => by simp
  | k + 1 => by
    ext w : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Sd_succ_single, one_smul, push_single]
    rw [← LinearMap.comp_apply (push _ _) (coneL _ _), push_comp_coneL, LinearMap.comp_apply,
      ← LinearMap.comp_apply (push _ _) (Sd k), push_comp_Sd u k, LinearMap.comp_apply,
      ← LinearMap.comp_apply (push _ _) (bd k), push_comp_bd, LinearMap.comp_apply, push_single,
      affineSimplex_bary]

/-- `T` commutes with pushforward along affine maps -/
theorem push_comp_T {n n' : ℕ} (u : Fin (n + 1) → Δ n') : ∀ k,
    (push (affineSimplex u) (k + 1)).comp (T k) = (T k).comp (push (affineSimplex u) k)
  | 0 => by
    ext w : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, T_zero_single, one_smul, push_single]
    rw [← LinearMap.comp_apply (push _ _) (coneL _ _), push_comp_coneL, LinearMap.comp_apply,
      push_single, affineSimplex_bary]
  | k + 1 => by
    ext w : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, T_succ_single, one_smul, push_single]
    rw [← LinearMap.comp_apply (push _ _) (coneL _ _), push_comp_coneL, LinearMap.comp_apply,
      map_sub, push_single, ← LinearMap.comp_apply (push _ _) (T k), push_comp_T u k,
      LinearMap.comp_apply, ← LinearMap.comp_apply (push _ _) (bd k), push_comp_bd,
      LinearMap.comp_apply, push_single, affineSimplex_bary]

lemma push_Sd {n n' : ℕ} (u : Fin (n + 1) → Δ n') (k : ℕ) (c : AffChain k n) :
    push (affineSimplex u) k (Sd k c) = Sd k (push (affineSimplex u) k c) :=
  LinearMap.congr_fun (push_comp_Sd u k) c

lemma push_T {n n' : ℕ} (u : Fin (n + 1) → Δ n') (k : ℕ) (c : AffChain k n) :
    push (affineSimplex u) (k + 1) (T k c) = T k (push (affineSimplex u) k c) :=
  LinearMap.congr_fun (push_comp_T u k) c

/-- iterated subdivision -/
def SdPow {n : ℕ} (k : ℕ) : ℕ → AffChain k n →ₗ[ℤ] AffChain k n
  | 0 => LinearMap.id
  | j + 1 => (Sd k).comp (SdPow k j)

@[simp] lemma SdPow_zero {n : ℕ} (k : ℕ) :
    (SdPow k 0 : AffChain k n →ₗ[ℤ] _) = LinearMap.id := rfl

lemma SdPow_succ {n : ℕ} (k j : ℕ) :
    (SdPow k (j + 1) : AffChain k n →ₗ[ℤ] _) = (Sd k).comp (SdPow k j) := rfl

lemma SdPow_succ' {n : ℕ} (k j : ℕ) :
    (SdPow k (j + 1) : AffChain k n →ₗ[ℤ] _) = (SdPow k j).comp (Sd k) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [SdPow_succ, ih, ← LinearMap.comp_assoc, ← SdPow_succ, ih]

lemma bd_SdPow_succ {n : ℕ} (k j : ℕ) (c : AffChain (k + 1) n) :
    bd k (SdPow (k + 1) j c) = SdPow k j (bd k c) := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => rw [SdPow_succ, LinearMap.comp_apply, bd_Sd_succ, ih, SdPow_succ,
      LinearMap.comp_apply]

lemma push_SdPow {n n' : ℕ} (u : Fin (n + 1) → Δ n') (k j : ℕ) (c : AffChain k n) :
    push (affineSimplex u) k (SdPow k j c) = SdPow k j (push (affineSimplex u) k c) := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => rw [SdPow_succ, LinearMap.comp_apply, push_Sd, ih, SdPow_succ,
      LinearMap.comp_apply]

end AffChain

/-! ### The natural chain map `S` on singular chains -/

variable (R : ModuleCat.{u} ℤ)

open AffChain

lemma toSSetObjEquiv_affSing {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) {k : ℕ}
    (w : Fin (k + 1) → Δ m) :
    X.toSSetObjEquiv _ (affSing σ w) = σ.comp (affineSimplex w) :=
  Equiv.apply_symm_apply _ _

lemma sing_toSSetObjEquiv {X : TopCat.{u}} {k : ℕ} (τ : Sing X k) :
    sing (X.toSSetObjEquiv _ τ) = τ :=
  Equiv.symm_apply_apply _ _

lemma toSSetObjEquiv_toSSet_map_app {X Y : TopCat.{u}} (f : X ⟶ Y) {k : ℕ}
    (τ : Sing X k) :
    Y.toSSetObjEquiv _ ((TopCat.toSSet.map f).app _ τ) = f.hom.comp (X.toSSetObjEquiv _ τ) :=
  rfl

/-- a chain map `SC R X ⟶ SC R X` determined by a natural family of affine chains
`c k : AffChain k k` ("universal chains") -/
def ofUniversal (X : TopCat.{u}) (c : ∀ k, AffChain k k) (k : ℕ) :
    (SC R X).X k ⟶ (SC R X).X k :=
  Sigma.desc fun τ => toChain R (X.toSSetObjEquiv _ τ) k (c k)


lemma ι_ofUniversal (X : TopCat.{u}) (c : ∀ k, AffChain k k) (k : ℕ)
    (τ : Sing X k) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ ofUniversal R X c k =
      toChain R (X.toSSetObjEquiv _ τ) k (c k) :=
  Sigma.ι_comp_desc _ _

/-- the subdivision map in degree `k` -/
def SdMap (X : TopCat.{u}) (k : ℕ) : (SC R X).X k ⟶ (SC R X).X k :=
  ofUniversal R X (fun k => Sd k (Finsupp.single (idVerts k) 1)) k


lemma ι_SdMap (X : TopCat.{u}) (k : ℕ) (τ : Sing X k) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ SdMap R X k =
      toChain R (X.toSSetObjEquiv _ τ) k (Sd k (Finsupp.single (idVerts k) 1)) :=
  ι_ofUniversal R X _ k τ

lemma toChain_SdMap {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) (k : ℕ) (c : AffChain k m) :
    toChain R σ k c ≫ SdMap R X k = toChain R σ k (Sd k c) := by
  suffices (Preadditive.rightComp R (SdMap R X k)).comp (toChain R σ k) =
      (toChain R σ k).comp (Sd k).toAddMonoidHom from DFunLike.congr_fun this c
  ext w : 2
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, toChain_single, one_smul,
    rightComp_apply_eq, ι_SdMap, toSSetObjEquiv_affSing]
  rw [← toChain_push, push_Sd, push_single, push_affineSimplex_comp_idVerts]
  rfl

/-- the homotopy map in degree `k` -/
def TMap (X : TopCat.{u}) (k : ℕ) : (SC R X).X k ⟶ (SC R X).X (k + 1) :=
  Sigma.desc fun τ =>
    toChain R (X.toSSetObjEquiv _ τ) (k + 1) (T k (Finsupp.single (idVerts k) 1))


lemma ι_TMap (X : TopCat.{u}) (k : ℕ) (τ : Sing X k) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ TMap R X k =
      toChain R (X.toSSetObjEquiv _ τ) (k + 1) (T k (Finsupp.single (idVerts k) 1)) :=
  Sigma.ι_comp_desc _ _

lemma toChain_TMap {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) (k : ℕ) (c : AffChain k m) :
    toChain R σ k c ≫ TMap R X k = toChain R σ (k + 1) (T k c) := by
  suffices (Preadditive.rightComp R (TMap R X k)).comp (toChain R σ k) =
      (toChain R σ (k + 1)).comp (T k).toAddMonoidHom from DFunLike.congr_fun this c
  ext w : 2
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, toChain_single, one_smul,
    rightComp_apply_eq, ι_TMap, toSSetObjEquiv_affSing]
  rw [← toChain_push, push_T, push_single, push_affineSimplex_comp_idVerts]
  rfl

/-- the generator `ι τ` as the image of the identity affine chain -/
lemma ι_eq_toChain {X : TopCat.{u}} {k : ℕ} (τ : Sing X k) :
    (TopCat.toSSet.obj X).ιChainComplex τ =
      toChain R (X.toSSetObjEquiv _ τ) k (Finsupp.single (idVerts k) 1) := by
  rw [toChain_single_idVerts, sing_toSSetObjEquiv]

/-- barycentric subdivision as a chain map -/
def S (X : TopCat.{u}) : SC R X ⟶ SC R X where
  f k := SdMap R X k
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine SSet.chainComplex_hom_ext fun τ => ?_
    rw [ι_SdMap_assoc, ← toChain_bd, bd_Sd_succ, ι_eq_toChain R τ, ← Category.assoc,
      ← toChain_bd, toChain_SdMap]

@[simp] lemma S_f (X : TopCat.{u}) (k : ℕ) : (S R X).f k = SdMap R X k := rfl

lemma ι_S_f (X : TopCat.{u}) (k : ℕ) (τ : Sing X k) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ (S R X).f k =
      toChain R (X.toSSetObjEquiv _ τ) k (Sd k (Finsupp.single (idVerts k) 1)) :=
  ι_SdMap R X k τ

lemma toChain_S_f {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) (k : ℕ) (c : AffChain k m) :
    toChain R σ k c ≫ (S R X).f k = toChain R σ k (Sd k c) :=
  toChain_SdMap R σ k c

/-- naturality of `S` -/
theorem S_natural {X Y : TopCat.{u}} (f : X ⟶ Y) :
    SSet.chainComplexMap (TopCat.toSSet.map f) R ≫ S R Y =
      S R X ≫ SSet.chainComplexMap (TopCat.toSSet.map f) R := by
  refine HomologicalComplex.hom_ext _ _ fun k => SSet.chainComplex_hom_ext fun τ => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
    S_f, S_f, ι_SdMap, ι_SdMap_assoc, toChain_map, toSSetObjEquiv_toSSet_map_app]

/-- naturality of `T` -/
theorem TMap_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (k : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) R).f k ≫ TMap R Y k =
      TMap R X k ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) R).f (k + 1) := by
  refine SSet.chainComplex_hom_ext fun τ => ?_
  rw [SSet.ι_chainComplexMap_f_assoc, ι_TMap, ι_TMap_assoc, toChain_map,
    toSSetObjEquiv_toSSet_map_app]

/-- the chain homotopy `𝟙 ≃ S` with components `TMap` -/
def homotopyIdS (X : TopCat.{u}) : Homotopy (𝟙 (SC R X)) (S R X) where
  hom i j := if h : i + 1 = j then TMap R X i ≫ ((SC R X).XIsoOfEq h).hom else 0
  zero i j hij := by
    have : ¬ i + 1 = j := hij
    simp [this]
  comm i := by
    rcases i with _ | i
    · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id,
        zero_add, HomologicalComplex.id_f, S_f]
      refine SSet.chainComplex_hom_ext fun τ => ?_
      rw [Category.comp_id, Preadditive.comp_add, ι_TMap_assoc, ← toChain_bd, bd_T_zero,
        map_zero, zero_add, ι_SdMap, Sd_zero, LinearMap.id_apply, ι_eq_toChain]
    · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id,
        HomologicalComplex.id_f, S_f]
      refine SSet.chainComplex_hom_ext fun τ => ?_
      rw [Category.comp_id, Preadditive.comp_add, Preadditive.comp_add, ι_TMap_assoc,
        ← toChain_bd, ι_SdMap, ι_eq_toChain R τ, ← Category.assoc, ← toChain_bd,
        toChain_TMap, ← map_add, ← map_add, add_comm (T _ _), bd_T_succ_add_T_bd,
        sub_add_cancel]

/-- the chain homotopy `S ≃ 𝟙` -/
def homotopySId (X : TopCat.{u}) : Homotopy (S R X) (𝟙 (SC R X)) :=
  (homotopyIdS R X).symm

/-! ### Iterates of `S` -/

/-- the `j`-th iterate of `S` -/
def SPow (X : TopCat.{u}) : ℕ → (SC R X ⟶ SC R X)
  | 0 => 𝟙 _
  | j + 1 => SPow X j ≫ S R X

@[simp] lemma SPow_zero (X : TopCat.{u}) : SPow R X 0 = 𝟙 _ := rfl

lemma SPow_succ (X : TopCat.{u}) (j : ℕ) : SPow R X (j + 1) = SPow R X j ≫ S R X := rfl

lemma toChain_SPow_f {X : TopCat.{u}} {m : ℕ} (σ : C(Δ m, X)) (k j : ℕ) (c : AffChain k m) :
    toChain R σ k c ≫ (SPow R X j).f k = toChain R σ k (SdPow k j c) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih => rw [SPow_succ, HomologicalComplex.comp_f, ← Category.assoc, ih, S_f,
      toChain_SdMap, SdPow_succ, LinearMap.comp_apply]


lemma ι_SPow_f (X : TopCat.{u}) (k j : ℕ) (τ : Sing X k) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ (SPow R X j).f k =
      toChain R (X.toSSetObjEquiv _ τ) k (SdPow k j (Finsupp.single (idVerts k) 1)) := by
  rw [ι_eq_toChain R τ, toChain_SPow_f]

lemma SPow_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (j : ℕ) :
    SSet.chainComplexMap (TopCat.toSSet.map f) R ≫ SPow R Y j =
      SPow R X j ≫ SSet.chainComplexMap (TopCat.toSSet.map f) R := by
  induction j with
  | zero => simp
  | succ j ih => rw [SPow_succ, SPow_succ, ← Category.assoc, ih, Category.assoc, S_natural,
      Category.assoc]

/-! ### Subcomplexes -/

/-- if all simplices of an affine chain `c` are sent into a subcomplex `A`, the singular chain
`toChain R σ k c` comes from `A` -/
lemma toChain_eq_toChainSub {X : TopCat.{u}} (A : (TopCat.toSSet.obj X).Subcomplex) {m : ℕ}
    (σ : C(Δ m, X)) (k : ℕ) (c : AffChain k m)
    (hc : ∀ w ∈ c.support, affSing σ w ∈ A.obj _) :
    toChain R σ k c = toChainSub R A σ k c ≫ (SSet.chainComplexMap A.ι R).f k :=
  (toChainSub_ι R A σ k c hc).symm

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Subdivision_Subdivision

/-! ===== ported module `Submission.Homology.Subdivision.DiameterBound` ===== -/
section Ported_Submission_Homology_Subdivision_DiameterBound
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# The diameter bound for barycentric subdivision and small simplices

Simplices of the `j`-th barycentric subdivision of an affine `m`-simplex have (weight-)diameter
at most `(m/(m+1))^j` times the diameter of the simplex, and all simplices produced by `Sd` and
`T` lie in the convex hull of the original simplex.  Together with the Lebesgue number lemma on
the compact standard simplex this gives: for an open cover (by interiors) `U` of `X`, every
singular simplex `σ` is `k`-small (`IsSmall U σ k`) for some `k`, and then all simplices of
`S^j σ` and `T S^j σ` (`j ≥ k`) have image in some `U i`.
-/

open CategoryTheory Limits AlgebraicTopology Convexity

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

/-! ### Supports -/

namespace AffChain

lemma mem_support_of_linearMap {α β : Type*} (f : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ))
    (c : α →₀ ℤ) {y : β} (hy : y ∈ (f c).support) :
    ∃ x ∈ c.support, y ∈ (f (Finsupp.single x 1)).support := by
  classical
  have : f c = c.sum fun x z => z • f (Finsupp.single x 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [this] at hy
  obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hy)
  exact ⟨x, hx, Finsupp.support_smul hy⟩

lemma eq_of_mem_support_single {α : Type*} {x y : α} (z : ℤ)
    (hy : y ∈ (Finsupp.single x z).support) : y = x := by
  classical
  have := Finsupp.support_single_subset hy
  simpa using this

lemma mem_support_coneL {n k : ℕ} (b : Δ n) (c : AffChain k n) {w' : Fin (k + 2) → Δ n}
    (hw' : w' ∈ (coneL b k c).support) : ∃ w ∈ c.support, w' = cone b w := by
  classical
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw')
  exact ⟨w, hw, rfl⟩

lemma mem_support_bd_single {n k : ℕ} (w : Fin (k + 2) → Δ n) {w' : Fin (k + 1) → Δ n}
    (hw' : w' ∈ (bd k (Finsupp.single w 1)).support) :
    ∃ i : Fin (k + 2), w' = w ∘ i.succAbove := by
  classical
  rw [bd_single] at hw'
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw')
  exact ⟨i, eq_of_mem_support_single _ (Finsupp.support_smul hi)⟩

/-! ### Convex hulls -/

/-- the convex hull (in weight coordinates) of the vertices `v` -/
abbrev hull {m n : ℕ} (v : Fin (m + 1) → Δ n) : Set (Fin (n + 1) → ℝ) :=
  _root_.convexHull ℝ (Set.range (wt ∘ v))

lemma range_subset_hull {m n : ℕ} (v : Fin (m + 1) → Δ n) : Set.range (wt ∘ v) ⊆ hull v :=
  subset_convexHull ℝ _

lemma hull_mono_of_subset {m m' n : ℕ} {v : Fin (m + 1) → Δ n} {v' : Fin (m' + 1) → Δ n}
    (h : Set.range (wt ∘ v') ⊆ hull v) : hull v' ⊆ hull v :=
  convexHull_min h (convex_convexHull ℝ _)

lemma range_comp_succAbove_subset_hull {m n : ℕ} (v : Fin (m + 2) → Δ n) (i : Fin (m + 2)) :
    Set.range (wt ∘ (v ∘ i.succAbove)) ⊆ hull v := by
  rintro _ ⟨j, rfl⟩
  exact subset_convexHull ℝ _ ⟨i.succAbove j, rfl⟩

lemma wt_bary_mem_hull {m n : ℕ} (v : Fin (m + 1) → Δ n) : wt (bary v) ∈ hull v := by
  rw [wt_bary]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => by positivity)
    (by simp [Finset.sum_const, Finset.card_univ]; field_simp)
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

lemma range_cone_subset {m n : ℕ} (b : Δ n) (v : Fin m → Δ n) {S : Set (Fin (n + 1) → ℝ)}
    (hb : wt b ∈ S) (hv : Set.range (wt ∘ v) ⊆ S) : Set.range (wt ∘ cone b v) ⊆ S := by
  rintro _ ⟨j, rfl⟩
  refine Fin.cases hb (fun j => hv ⟨j, rfl⟩) j

/-- all simplices of `Sd [w]` lie in the convex hull of `w` -/
theorem range_subset_hull_of_mem_support_Sd {n : ℕ} : ∀ (k : ℕ) (w : Fin (k + 1) → Δ n)
    (w' : Fin (k + 1) → Δ n), w' ∈ (Sd k (Finsupp.single w 1)).support →
    Set.range (wt ∘ w') ⊆ hull w
  | 0, w, w', hw' => by
    rw [Sd_zero, LinearMap.id_apply] at hw'
    rw [eq_of_mem_support_single _ hw']
    exact range_subset_hull w
  | k + 1, w, w', hw' => by
    rw [Sd_succ_single, one_smul] at hw'
    obtain ⟨w'', hw'', rfl⟩ := mem_support_coneL _ _ hw'
    obtain ⟨w₁, hw₁, hw''⟩ := mem_support_of_linearMap (Sd k) _ hw''
    obtain ⟨i, rfl⟩ := mem_support_bd_single w hw₁
    exact range_cone_subset _ _ (wt_bary_mem_hull w)
      ((range_subset_hull_of_mem_support_Sd k _ _ hw'').trans
        (hull_mono_of_subset (range_comp_succAbove_subset_hull w i)))

/-- all simplices of `T [w]` lie in the convex hull of `w` -/
theorem range_subset_hull_of_mem_support_T {n : ℕ} : ∀ (k : ℕ) (w : Fin (k + 1) → Δ n)
    (w' : Fin (k + 2) → Δ n), w' ∈ (T k (Finsupp.single w 1)).support →
    Set.range (wt ∘ w') ⊆ hull w
  | 0, w, w', hw' => by
    rw [T_zero_single, one_smul] at hw'
    obtain ⟨w'', hw'', rfl⟩ := mem_support_coneL _ _ hw'
    rw [eq_of_mem_support_single _ hw'']
    exact range_cone_subset _ _ (wt_bary_mem_hull w) (range_subset_hull w)
  | k + 1, w, w', hw' => by
    classical
    rw [T_succ_single, one_smul] at hw'
    obtain ⟨w'', hw'', rfl⟩ := mem_support_coneL _ _ hw'
    refine range_cone_subset _ _ (wt_bary_mem_hull w) ?_
    rcases Finset.mem_union.mp (Finsupp.support_sub hw'') with h | h
    · rw [eq_of_mem_support_single _ h]
      exact range_subset_hull w
    · obtain ⟨w₁, hw₁, h⟩ := mem_support_of_linearMap (T k) _ h
      obtain ⟨i, rfl⟩ := mem_support_bd_single w hw₁
      exact (range_subset_hull_of_mem_support_T k _ _ h).trans
        (hull_mono_of_subset (range_comp_succAbove_subset_hull w i))

theorem range_subset_hull_of_mem_support_SdPow {n : ℕ} (k : ℕ) (w : Fin (k + 1) → Δ n) :
    ∀ (j : ℕ) (w' : Fin (k + 1) → Δ n), w' ∈ (SdPow k j (Finsupp.single w 1)).support →
    Set.range (wt ∘ w') ⊆ hull w
  | 0, w', hw' => by
    rw [SdPow_zero, LinearMap.id_apply] at hw'
    rw [eq_of_mem_support_single _ hw']
    exact range_subset_hull w
  | j + 1, w', hw' => by
    rw [SdPow_succ, LinearMap.comp_apply] at hw'
    obtain ⟨w₁, hw₁, hw'⟩ := mem_support_of_linearMap (Sd k) _ hw'
    exact (range_subset_hull_of_mem_support_Sd k _ _ hw').trans
      (hull_mono_of_subset (range_subset_hull_of_mem_support_SdPow k w j _ hw₁))

/-! ### The diameter bound -/

lemma diam_range_le_of_range_subset_hull {m m' n : ℕ} {v : Fin (m + 1) → Δ n}
    {v' : Fin (m' + 1) → Δ n} (h : Set.range (wt ∘ v') ⊆ hull v) :
    Metric.diam (Set.range (wt ∘ v')) ≤ Metric.diam (Set.range (wt ∘ v)) := by
  rw [← convexHull_diam (Set.range (wt ∘ v))]
  exact Metric.diam_mono h (isBounded_convexHull.mpr (isBounded_range_wt_comp v))

lemma diam_range_fin_one {n : ℕ} (v : Fin 1 → Δ n) :
    Metric.diam (Set.range (wt ∘ v)) = 0 := by
  refine Metric.diam_subsingleton ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  obtain rfl : i = j := Fin.ext (by omega)
  rfl

lemma div_succ_le_div_succ {a b : ℕ} (h : a ≤ b) : (a / (a + 1) : ℝ) ≤ b / (b + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  nlinarith

lemma div_succ_nonneg (a : ℕ) : (0 : ℝ) ≤ a / (a + 1) := by positivity

lemma div_succ_lt_one (a : ℕ) : (a / (a + 1) : ℝ) < 1 := by
  rw [div_lt_one (by positivity)]
  linarith

/-- distance from the barycenter to a point of the hull -/
lemma dist_wt_bary_le_of_mem_hull {m n : ℕ} (v : Fin (m + 1) → Δ n) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hull v) :
    dist (wt (bary v)) x ≤ (m / (m + 1 : ℝ)) * Metric.diam (Set.range (wt ∘ v)) := by
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := convexHull_exists_dist_ge hx (wt (bary v))
  rw [dist_comm]
  exact hj.trans (by rw [dist_comm]; exact dist_wt_bary_le v j)

/-- the diameter bound for one subdivision -/
theorem diam_le_of_mem_support_Sd {n : ℕ} : ∀ (k : ℕ) (w : Fin (k + 1) → Δ n)
    (w' : Fin (k + 1) → Δ n), w' ∈ (Sd k (Finsupp.single w 1)).support →
    Metric.diam (Set.range (wt ∘ w')) ≤ (k / (k + 1 : ℝ)) * Metric.diam (Set.range (wt ∘ w))
  | 0, w, w', _ => by
    rw [diam_range_fin_one]
    positivity
  | k + 1, w, w', hw' => by
    have hb := isBounded_range_wt_comp w
    have hw₀ := hw'
    rw [Sd_succ_single, one_smul] at hw₀
    obtain ⟨w'', hw₂, rfl⟩ := mem_support_coneL _ _ hw₀
    obtain ⟨w₁, hw₁, hw₃⟩ := mem_support_of_linearMap (Sd k) _ hw₂
    obtain ⟨i, rfl⟩ := mem_support_bd_single w hw₁
    have hsub : Set.range (wt ∘ w'') ⊆ hull w :=
      (range_subset_hull_of_mem_support_Sd k _ _ hw₃).trans
        (hull_mono_of_subset (range_comp_succAbove_subset_hull w i))
    -- the inductive bound on `w''`
    have h1 : Metric.diam (Set.range (wt ∘ w'')) ≤
        ((k + 1 : ℕ) / ((k + 1 : ℕ) + 1 : ℝ)) * Metric.diam (Set.range (wt ∘ w)) := by
      refine (diam_le_of_mem_support_Sd k _ _ hw₃).trans ?_
      refine mul_le_mul (div_succ_le_div_succ (Nat.le_succ k)) ?_ Metric.diam_nonneg
        (div_succ_nonneg _)
      exact diam_range_le_of_range_subset_hull (range_comp_succAbove_subset_hull w i)
    -- the bound on distances to the barycenter
    have h2 : ∀ x ∈ Set.range (wt ∘ w''), dist (wt (bary w)) x ≤
        ((k + 1 : ℕ) / ((k + 1 : ℕ) + 1 : ℝ)) * Metric.diam (Set.range (wt ∘ w)) :=
      fun x hx => dist_wt_bary_le_of_mem_hull w (hsub hx)
    have hC : 0 ≤
        ((k + 1 : ℕ) / ((k + 1 : ℕ) + 1 : ℝ)) * Metric.diam (Set.range (wt ∘ w)) :=
      mul_nonneg (div_succ_nonneg _) Metric.diam_nonneg
    refine Metric.diam_le_of_forall_dist_le hC ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · simp only [Function.comp_apply, cone, Fin.cons_zero, dist_self]; exact hC
    · simpa [cone] using h2 _ ⟨b, rfl⟩
    · rw [dist_comm]; simpa [cone] using h2 _ ⟨a, rfl⟩
    · simp only [Function.comp_apply, cone, Fin.cons_succ]
      exact (Metric.dist_le_diam_of_mem (isBounded_range_wt_comp w'') ⟨a, rfl⟩
        ⟨b, rfl⟩).trans h1

/-- the diameter bound for iterated subdivision -/
theorem diam_le_of_mem_support_SdPow {n : ℕ} (k : ℕ) (w : Fin (k + 1) → Δ n) :
    ∀ (j : ℕ) (w' : Fin (k + 1) → Δ n), w' ∈ (SdPow k j (Finsupp.single w 1)).support →
    Metric.diam (Set.range (wt ∘ w')) ≤
      (k / (k + 1 : ℝ)) ^ j * Metric.diam (Set.range (wt ∘ w))
  | 0, w', hw' => by
    rw [SdPow_zero, LinearMap.id_apply] at hw'
    rw [eq_of_mem_support_single _ hw', pow_zero, one_mul]
  | j + 1, w', hw' => by
    rw [SdPow_succ, LinearMap.comp_apply] at hw'
    obtain ⟨w₁, hw₁, hw'⟩ := mem_support_of_linearMap (Sd k) _ hw'
    refine (diam_le_of_mem_support_Sd k _ _ hw').trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (diam_le_of_mem_support_SdPow k w j _ hw₁) (div_succ_nonneg _)

lemma diam_range_wt_comp_le_one {m n : ℕ} (v : Fin (m + 1) → Δ n) :
    Metric.diam (Set.range (wt ∘ v)) ≤ 1 :=
  (Metric.diam_mono (by rintro _ ⟨i, rfl⟩; exact ⟨v i, rfl⟩) (isBounded_range_wt n)).trans
    (diam_range_wt_le n)

/-- simplices of the `j`-th subdivision of the identity simplex have diameter `≤ (k/(k+1))^j` -/
theorem diam_le_of_mem_support_SdPow_idVerts (k j : ℕ) (w' : Fin (k + 1) → Δ k)
    (hw' : w' ∈ (SdPow k j (Finsupp.single (idVerts k) 1)).support) :
    Metric.diam (Set.range (wt ∘ w')) ≤ (k / (k + 1 : ℝ)) ^ j := by
  refine (diam_le_of_mem_support_SdPow k _ j w' hw').trans ?_
  calc (k / (k + 1 : ℝ)) ^ j * Metric.diam (Set.range (wt ∘ idVerts k))
      ≤ (k / (k + 1 : ℝ)) ^ j * 1 :=
        mul_le_mul_of_nonneg_left (diam_range_wt_comp_le_one _) (by positivity)
    _ = (k / (k + 1 : ℝ)) ^ j := mul_one _

end AffChain

/-! ### Small simplices -/

open AffChain

lemma continuous_wt (n : ℕ) : Continuous (wt (n := n)) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous

lemma isCompact_range_wt (n : ℕ) : IsCompact (Set.range (wt (n := n))) :=
  isCompact_range (continuous_wt n)

/-- the image of a subset `s` of `Δ m` under an affine simplex `w` lies in the hull of `w` -/
lemma image_affineSimplex_subset_hull {m n : ℕ} (w : Fin (m + 1) → Δ n) :
    wt '' Set.range (affineSimplex w) ⊆ hull w := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact wt_affineSimplex_mem_convexHull w t

lemma diam_image_range_affineSimplex_le {m n : ℕ} (w : Fin (m + 1) → Δ n) :
    Metric.diam (wt '' Set.range (affineSimplex w)) ≤ Metric.diam (Set.range (wt ∘ w)) := by
  rw [← convexHull_diam (Set.range (wt ∘ w))]
  exact Metric.diam_mono (image_affineSimplex_subset_hull w)
    (isBounded_convexHull.mpr (isBounded_range_wt_comp w))

variable {X : TopCat.{u}} {ι : Type*} (U : ι → Set X)

/-- `σ` is `k`-small for the cover `U`: every subset of `Δ m` of weight-diameter at most
`(m/(m+1))^k` is mapped by `σ` into some `U i` -/
def IsSmall {m : ℕ} (σ : C(Δ m, X)) (k : ℕ) : Prop :=
  ∀ s : Set (Δ m), Metric.diam (wt '' s) ≤ (m / (m + 1 : ℝ)) ^ k → ∃ i, σ '' s ⊆ U i

variable {U}

lemma IsSmall.mono {m : ℕ} {σ : C(Δ m, X)} {k k' : ℕ} (h : IsSmall U σ k) (hk : k ≤ k') :
    IsSmall U σ k' := fun s hs =>
  h s (hs.trans (pow_le_pow_of_le_one (div_succ_nonneg m) (div_succ_lt_one m).le hk))

/-- faces (and more generally injective index maps) of small simplices are small -/
lemma IsSmall.comp_map {m m' : ℕ} {σ : C(Δ m, X)} {k : ℕ} (h : IsSmall U σ k)
    (f : Fin (m' + 1) → Fin (m + 1)) (hf : Function.Injective f) (hm : m' ≤ m) :
    IsSmall U (σ.comp ⟨StdSimplex.map f, StdSimplex.continuous_map ℝ f⟩) k := by
  intro s hs
  have hb : Bornology.IsBounded (wt '' s) :=
    isBounded_of_subset_range_wt (by rintro _ ⟨t, -, rfl⟩; exact ⟨t, rfl⟩)
  obtain ⟨i, hi⟩ := h (StdSimplex.map f '' s) (by
    refine (Metric.diam_le_of_forall_dist_le (by positivity) ?_).trans
      (hs.trans (pow_le_pow_left₀ (div_succ_nonneg m') (div_succ_le_div_succ hm) k))
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb', rfl⟩, rfl⟩
    exact (dist_wt_map_le f hf a b).trans
      (Metric.dist_le_diam_of_mem hb ⟨a, ha, rfl⟩ ⟨b, hb', rfl⟩))
  refine ⟨i, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hi ⟨StdSimplex.map f t, ⟨t, ht, rfl⟩, rfl⟩

/-- faces of small singular simplices are small -/
lemma IsSmall.δ {m : ℕ} {τ : Sing X (m + 1)} {k : ℕ} (h : IsSmall U (X.toSSetObjEquiv _ τ) k)
    (i : Fin (m + 2)) :
    IsSmall U (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i τ)) k :=
  h.comp_map i.succAbove Fin.succAbove_right_injective (Nat.le_succ m)

/-- the Lebesgue number argument: every singular simplex is small for some `k` -/
theorem exists_isSmall (hU : ⋃ i, interior (U i) = Set.univ) {m : ℕ} (σ : C(Δ m, X)) :
    ∃ k, IsSmall U σ k := by
  -- the open cover of `Δ m` by the preimages of the interiors, written through the embedding `wt`
  have hV : ∀ i, ∃ W : Set (Fin (m + 1) → ℝ),
      IsOpen W ∧ wt ⁻¹' W = σ ⁻¹' interior (U i) :=
    fun i => (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).isInducing.isOpen_iff.mp
      (isOpen_interior.preimage σ.continuous)
  choose W hWo hW using hV
  have hcov : Set.range (wt (n := m)) ⊆ ⋃ i, W i := by
    rintro _ ⟨t, rfl⟩
    have : σ t ∈ ⋃ i, interior (U i) := hU ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
    exact Set.mem_iUnion.mpr ⟨i, by rw [← Set.mem_preimage, hW]; exact hi⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_range_wt m) hWo hcov
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (div_succ_lt_one m)
  refine ⟨k, fun s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · -- the cover is nonempty since `Δ m` is
    have : (StdSimplex.single 0 : Δ m) ∈ ⋃ i, σ ⁻¹' interior (U i) := by
      have := hU ▸ Set.mem_univ (σ (StdSimplex.single 0))
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    obtain ⟨i, -⟩ := Set.mem_iUnion.mp this
    exact ⟨i, by simp⟩
  obtain ⟨i, hi⟩ := hball (wt t₀) ⟨t₀, rfl⟩
  refine ⟨i, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hb : Bornology.IsBounded (wt '' s) :=
    isBounded_of_subset_range_wt (by rintro _ ⟨t, -, rfl⟩; exact ⟨t, rfl⟩)
  have : wt t ∈ Metric.ball (wt t₀) δ := by
    rw [Metric.mem_ball]
    exact (Metric.dist_le_diam_of_mem hb ⟨t, ht, rfl⟩ ⟨t₀, ht₀, rfl⟩).trans_lt
      (hs.trans_lt hk)
  have := hi this
  rw [← Set.mem_preimage, hW] at this
  exact interior_subset this

/-- for a `k`-small `σ`, every affine simplex `w` of `Δ m` of small diameter is sent into
some `U i` -/
lemma IsSmall.affSing_mem {m : ℕ} {σ : C(Δ m, X)} {k : ℕ} (h : IsSmall U σ k) {k' : ℕ}
    {w : Fin (k' + 1) → Δ m}
    (hw : Metric.diam (Set.range (wt ∘ w)) ≤ (m / (m + 1 : ℝ)) ^ k) :
    ∃ i, affSing σ w ∈ (singSub X (U i)).obj _ := by
  obtain ⟨i, hi⟩ :=
    h (Set.range (affineSimplex w)) ((diam_image_range_affineSimplex_le w).trans hw)
  refine ⟨i, (mem_singSub_iff X (U i) _).mpr ?_⟩
  rw [toSSetObjEquiv_affSing]
  rintro _ ⟨t, rfl⟩
  exact hi ⟨affineSimplex w t, ⟨t, rfl⟩, rfl⟩

/-- simplices of `S^j σ` are in the cover for `j ≥ k` -/
theorem IsSmall.SdPow_mem {m : ℕ} {σ : C(Δ m, X)} {k : ℕ} (h : IsSmall U σ k) {j : ℕ}
    (hj : k ≤ j) (w : Fin (m + 1) → Δ m)
    (hw : w ∈ (SdPow m j (Finsupp.single (idVerts m) 1)).support) :
    ∃ i, affSing σ w ∈ (singSub X (U i)).obj _ :=
  h.affSing_mem ((diam_le_of_mem_support_SdPow_idVerts m j w hw).trans
    (pow_le_pow_of_le_one (div_succ_nonneg m) (div_succ_lt_one m).le hj))

/-- simplices of `T S^j σ` are in the cover for `j ≥ k` -/
theorem IsSmall.T_SdPow_mem {m : ℕ} {σ : C(Δ m, X)} {k : ℕ} (h : IsSmall U σ k) {j : ℕ}
    (hj : k ≤ j) (w : Fin (m + 2) → Δ m)
    (hw : w ∈ (T m (SdPow m j (Finsupp.single (idVerts m) 1))).support) :
    ∃ i, affSing σ w ∈ (singSub X (U i)).obj _ := by
  obtain ⟨w₁, hw₁, hw⟩ := mem_support_of_linearMap (T m) _ hw
  refine h.affSing_mem ?_
  refine (diam_range_le_of_range_subset_hull (range_subset_hull_of_mem_support_T m w₁ w hw)).trans
    ((diam_le_of_mem_support_SdPow_idVerts m j w₁ hw₁).trans
      (pow_le_pow_of_le_one (div_succ_nonneg m) (div_succ_lt_one m).le hj))

variable (R : ModuleCat.{u} ℤ)

/-- for `j ≥ k` and a `k`-small `σ`, `S^j` of the generator `σ` comes from the chains of any
subcomplex `A` containing all `singSub X (U i)` -/
theorem IsSmall.ι_SPow_f_eq {m : ℕ} {σ : C(Δ m, X)} {k : ℕ} (h : IsSmall U σ k) {j : ℕ}
    (hj : k ≤ j) (A : (TopCat.toSSet.obj X).Subcomplex) (hA : ∀ i, singSub X (U i) ≤ A) :
    (TopCat.toSSet.obj X).ιChainComplex (sing σ) ≫ (SPow R X j).f m =
      toChainSub R A σ m (SdPow m j (Finsupp.single (idVerts m) 1)) ≫
        (SSet.chainComplexMap A.ι R).f m := by
  rw [ι_SPow_f, Equiv.apply_symm_apply, toChain_eq_toChainSub R A]
  intro w hw
  obtain ⟨i, hi⟩ := h.SdPow_mem hj w hw
  exact hA i _ hi

/-- for `j ≥ k` and a `k`-small `σ`, `T S^j` of the generator `σ` comes from the chains of any
subcomplex `A` containing all `singSub X (U i)` -/
theorem IsSmall.ι_SPow_f_TMap_eq {m : ℕ} {σ : C(Δ m, X)} {k : ℕ} (h : IsSmall U σ k)
    {j : ℕ} (hj : k ≤ j) (A : (TopCat.toSSet.obj X).Subcomplex)
    (hA : ∀ i, singSub X (U i) ≤ A) :
    (TopCat.toSSet.obj X).ιChainComplex (sing σ) ≫ (SPow R X j).f m ≫ TMap R X m =
      toChainSub R A σ (m + 1) (T m (SdPow m j (Finsupp.single (idVerts m) 1))) ≫
        (SSet.chainComplexMap A.ι R).f (m + 1) := by
  rw [ι_SPow_f_assoc, Equiv.apply_symm_apply, toChain_TMap, toChain_eq_toChainSub R A]
  intro w hw
  obtain ⟨i, hi⟩ := h.T_SdPow_mem hj w hw
  exact hA i _ hi

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Subdivision_DiameterBound

/-! ===== ported module `Submission.Homology.Subdivision.SmallSimplices` ===== -/
section Ported_Submission_Homology_Subdivision_SmallSimplices
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Small simplices (Hatcher, Proposition 2.21)

For a family `U : ι → Set X` whose interiors cover `X`, the inclusion of the subcomplex of
`U`-small singular chains `C^U(X) := ((small X U : SSet).chainComplex R)` into the singular
chains `C(X)` is a chain homotopy equivalence, hence a quasi-isomorphism.

Following Hatcher (proof of Prop. 2.21), we use the barycentric subdivision `S` with its chain
homotopy `T` (`𝟙 ≃ S`, from `Submission.Homology.Subdivision.Subdivision`), the iterated homotopies
`D k = ∑_{i < k} S^i T` between `S^k` and `𝟙` (`Dk`), the minimal subdivision index
`mIdx σ` (the least `k` with `σ` `k`-small, from the Lebesgue number argument in
`Submission.Homology.Subdivision.DiameterBound`), the homotopy `D σ := D_{m(σ)} σ` (`Dmap`), and Hatcher's
chain map `ρ := 𝟙 - ∂D - D∂` (`ρbig`), which takes values in the small chains (`ρ`).  Then
`ι ≫ ρ = 𝟙` (`smallChainMap_comp_ρ`) and `ρ ≫ ι ≃ 𝟙` via `D` (`homotopyρ`), giving the
homotopy equivalence `smallHomotopyEquiv` and the quasi-isomorphism `quasiIso_smallChainMap`.
-/

open CategoryTheory Limits AlgebraicTopology Convexity
open scoped Simplicial

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

open AffChain

variable (R : ModuleCat.{u} ℤ) (X : TopCat.{u})

/-! ### The identities `∂T + T∂ = 1 - S` in degreewise form -/

lemma TMap_d_zero : TMap R X 0 ≫ (SC R X).d 1 0 + (S R X).f 0 = 𝟙 _ := by
  have h := (homotopyIdS R X).comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at h
  simp only [homotopyIdS, dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Category.comp_id, zero_add, HomologicalComplex.id_f] at h
  exact h.symm

lemma d_TMap_add_TMap_d (j : ℕ) :
    (SC R X).d (j + 1) j ≫ TMap R X j + TMap R X (j + 1) ≫ (SC R X).d (j + 2) (j + 1) +
      (S R X).f (j + 1) = 𝟙 _ := by
  have h := (homotopyIdS R X).comm (j + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
  simp only [homotopyIdS, dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Category.comp_id, HomologicalComplex.id_f] at h
  exact h.symm

/-! ### The iterated homotopies `D k = ∑_{i < k} T S^i` -/

/-- the homotopy `D k` between `S^k` and the identity, in degree `j` -/
def Dk (k j : ℕ) : (SC R X).X j ⟶ (SC R X).X (j + 1) :=
  ∑ i ∈ Finset.range k, (SPow R X i).f j ≫ TMap R X j

@[simp] lemma Dk_zero (j : ℕ) : Dk R X 0 j = 0 := by simp [Dk]

lemma Dk_succ (k j : ℕ) : Dk R X (k + 1) j = Dk R X k j + (SPow R X k).f j ≫ TMap R X j := by
  simp [Dk, Finset.sum_range_succ]

lemma Dk_sub_Dk {k k' : ℕ} (h : k' ≤ k) (j : ℕ) :
    Dk R X k j - Dk R X k' j = ∑ i ∈ Finset.Ico k' k, (SPow R X i).f j ≫ TMap R X j := by
  rw [sub_eq_iff_eq_add', Dk, Dk, Finset.sum_range_add_sum_Ico _ h]

lemma Dk_d_zero (k : ℕ) : Dk R X k 0 ≫ (SC R X).d 1 0 + (SPow R X k).f 0 = 𝟙 _ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Dk_succ, Preadditive.add_comp, SPow_succ, HomologicalComplex.comp_f, Category.assoc,
      add_assoc, ← Preadditive.comp_add, TMap_d_zero, Category.comp_id, ih]

lemma d_Dk_add_Dk_d (k j : ℕ) :
    (SC R X).d (j + 1) j ≫ Dk R X k j + Dk R X k (j + 1) ≫ (SC R X).d (j + 2) (j + 1) +
      (SPow R X k).f (j + 1) = 𝟙 _ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Dk_succ, Dk_succ, Preadditive.add_comp, Preadditive.comp_add, SPow_succ,
      HomologicalComplex.comp_f, Category.assoc,
      ← (SPow R X k).comm_assoc (j + 1) j]
    have key : (SPow R X k).f (j + 1) ≫ ((SC R X).d (j + 1) j ≫ TMap R X j +
        TMap R X (j + 1) ≫ (SC R X).d (j + 2) (j + 1) + (S R X).f (j + 1)) =
        (SPow R X k).f (j + 1) := by
      rw [d_TMap_add_TMap_d, Category.comp_id]
    simp only [Preadditive.comp_add] at key
    calc _ = ((SC R X).d (j + 1) j ≫ Dk R X k j +
          Dk R X k (j + 1) ≫ (SC R X).d (j + 2) (j + 1) +
          (SPow R X k).f (j + 1)) - (SPow R X k).f (j + 1) +
          ((SPow R X k).f (j + 1) ≫ (SC R X).d (j + 1) j ≫ TMap R X j +
            (SPow R X k).f (j + 1) ≫ TMap R X (j + 1) ≫ (SC R X).d (j + 2) (j + 1) +
            (SPow R X k).f (j + 1) ≫ (S R X).f (j + 1)) := by abel
      _ = 𝟙 _ := by rw [ih, key, sub_add_cancel]


/-! ### The minimal subdivision index of a singular simplex -/

section cover

variable {X} {ι : Type*} (U : ι → Set X)

/-- the inclusion of the `U`-small chains, with codomain in the reducible form `SC R X` -/
abbrev smallInc :
    ((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).chainComplex R ⟶ SC R X :=
  SSet.chainComplexMap (small X U).ι R

instance (n : ℕ) : Mono ((smallInc R U).f n) :=
  inferInstanceAs (Mono ((SSet.chainComplexMap (small X U).pair.hom R).f n))


lemma ι_smallInc_f {n : ℕ}
    (σ : ((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}) _⦋n⦌) :
    ((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).ιChainComplex σ ≫
      (smallInc R U).f n = (TopCat.toSSet.obj X).ιChainComplex σ.1 :=
  SSet.ι_chainComplexMap_f _ _ (small X U).ι R σ

variable (hU : ⋃ i, interior (U i) = Set.univ)

open Classical in
/-- the least `k` such that the singular simplex `τ` is `k`-small for the cover `U` -/
def mIdx {m : ℕ} (τ : Sing X m) : ℕ :=
  Nat.find (exists_isSmall hU (X.toSSetObjEquiv _ τ))

lemma isSmall_mIdx {m : ℕ} (τ : Sing X m) :
    IsSmall U (X.toSSetObjEquiv _ τ) (mIdx U hU τ) := by
  classical exact Nat.find_spec (exists_isSmall hU (X.toSSetObjEquiv _ τ))

lemma mIdx_le {m : ℕ} (τ : Sing X m) {k : ℕ} (h : IsSmall U (X.toSSetObjEquiv _ τ) k) :
    mIdx U hU τ ≤ k := by
  classical exact Nat.find_min' (exists_isSmall hU (X.toSSetObjEquiv _ τ)) h

lemma mIdx_δ_le {m : ℕ} (τ : Sing X (m + 1)) (i : Fin (m + 2)) :
    mIdx U hU ((TopCat.toSSet.obj X).δ i τ) ≤ mIdx U hU τ :=
  mIdx_le U hU _ ((isSmall_mIdx U hU τ).δ i)

lemma isSmall_zero_of_mem_small {m : ℕ} {τ : Sing X m} (hτ : τ ∈ (small X U).obj _) :
    IsSmall U (X.toSSetObjEquiv _ τ) 0 := by
  obtain ⟨i, hi⟩ := (mem_small_iff U τ).1 hτ
  intro s _
  exact ⟨i, (Set.image_subset_range _ _).trans hi⟩

lemma mIdx_eq_zero_of_mem_small {m : ℕ} {τ : Sing X m} (hτ : τ ∈ (small X U).obj _) :
    mIdx U hU τ = 0 :=
  Nat.le_zero.1 (mIdx_le U hU τ (isSmall_zero_of_mem_small U hτ))

lemma δ_mem_small {m : ℕ} {τ : Sing X (m + 1)} (hτ : τ ∈ (small X U).obj _)
    (i : Fin (m + 2)) :
    (TopCat.toSSet.obj X).δ i τ ∈ (small X U).obj _ :=
  (small X U).map _ hτ

/-! ### Hatcher's homotopy `D` with variable iterate -/

/-- the homotopy `D σ := D_{m(σ)} σ` in degree `j` -/
def Dmap (j : ℕ) : (SC R X).X j ⟶ (SC R X).X (j + 1) :=
  Sigma.desc fun τ => (TopCat.toSSet.obj X).ιChainComplex τ ≫ Dk R X (mIdx U hU τ) j


lemma ι_Dmap {j : ℕ} (τ : Sing X j) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ Dmap R U hU j =
      (TopCat.toSSet.obj X).ιChainComplex τ ≫ Dk R X (mIdx U hU τ) j :=
  Sigma.ι_comp_desc _ _

lemma ι_d_Dmap {j : ℕ} (τ : Sing X (j + 1)) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ (SC R X).d (j + 1) j ≫ Dmap R U hU j =
      ∑ i : Fin (j + 2), (-1) ^ (i : ℕ) • ((TopCat.toSSet.obj X).ιChainComplex
        ((TopCat.toSSet.obj X).δ i τ) ≫
          Dk R X (mIdx U hU ((TopCat.toSSet.obj X).δ i τ)) j) := by
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_Dmap]

/-- the family of maps underlying the null-homotopic chain map `∂D + D∂` -/
def Dhom (i j : ℕ) : (SC R X).X i ⟶ (SC R X).X j :=
  if h : i + 1 = j then Dmap R U hU i ≫ ((SC R X).XIsoOfEq h).hom else 0

lemma Dhom_succ (i : ℕ) : Dhom R U hU i (i + 1) = Dmap R U hU i := by
  simp [Dhom]

/-- the chain map `∂D + D∂` -/
abbrev Nmap : SC R X ⟶ SC R X := Homotopy.nullHomotopicMap (Dhom R U hU)

lemma Nmap_f_zero : (Nmap R U hU).f 0 = Dmap R U hU 0 ≫ (SC R X).d 1 0 := by
  change dNext 0 (Dhom R U hU) + prevD 0 (Dhom R U hU) = _
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, Dhom_succ, zero_add]

lemma Nmap_f_succ (j : ℕ) : (Nmap R U hU).f (j + 1) =
    (SC R X).d (j + 1) j ≫ Dmap R U hU j +
      Dmap R U hU (j + 1) ≫ (SC R X).d (j + 2) (j + 1) := by
  change dNext (j + 1) (Dhom R U hU) + prevD (j + 1) (Dhom R U hU) = _
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, Dhom_succ, Dhom_succ]

/-- the chain map `ρ` viewed as a map `C(X) ⟶ C(X)`: `1 - ∂D - D∂` -/
abbrev ρbig : SC R X ⟶ SC R X := 𝟙 _ - Nmap R U hU

lemma ι_ρbig_zero (τ : Sing X 0) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ (ρbig R U hU).f 0 =
      (TopCat.toSSet.obj X).ιChainComplex τ ≫ (SPow R X (mIdx U hU τ)).f 0 := by
  have hD : Dk R X (mIdx U hU τ) 0 ≫ (SC R X).d 1 0 =
      𝟙 _ - (SPow R X (mIdx U hU τ)).f 0 := by
    rw [← Dk_d_zero R X (mIdx U hU τ)]; abel
  rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, Nmap_f_zero, Preadditive.comp_sub,
    Category.comp_id, ι_Dmap_assoc, hD, Preadditive.comp_sub, Category.comp_id, sub_sub_cancel]

lemma ι_ρbig_succ {j : ℕ} (τ : Sing X (j + 1)) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ (ρbig R U hU).f (j + 1) =
      (TopCat.toSSet.obj X).ιChainComplex τ ≫ (SPow R X (mIdx U hU τ)).f (j + 1) +
      ∑ i : Fin (j + 2), (-1) ^ (i : ℕ) • ((TopCat.toSSet.obj X).ιChainComplex
        ((TopCat.toSSet.obj X).δ i τ) ≫
          (Dk R X (mIdx U hU τ) j - Dk R X (mIdx U hU ((TopCat.toSSet.obj X).δ i τ)) j)) := by
  have hD : Dk R X (mIdx U hU τ) (j + 1) ≫ (SC R X).d (j + 2) (j + 1) =
      𝟙 _ - (SC R X).d (j + 1) j ≫ Dk R X (mIdx U hU τ) j -
        (SPow R X (mIdx U hU τ)).f (j + 1) := by
    rw [← d_Dk_add_Dk_d R X (mIdx U hU τ) j]; abel
  have h2 : (TopCat.toSSet.obj X).ιChainComplex τ ≫ Dmap R U hU (j + 1) ≫
      (SC R X).d (j + 2) (j + 1) =
      (TopCat.toSSet.obj X).ιChainComplex τ -
        ∑ i : Fin (j + 2), (-1) ^ (i : ℕ) • ((TopCat.toSSet.obj X).ιChainComplex
          ((TopCat.toSSet.obj X).δ i τ) ≫ Dk R X (mIdx U hU τ) j) -
        (TopCat.toSSet.obj X).ιChainComplex τ ≫ (SPow R X (mIdx U hU τ)).f (j + 1) := by
    rw [ι_Dmap_assoc, hD, Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp]
  rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, Nmap_f_succ, Preadditive.comp_sub,
    Category.comp_id, Preadditive.comp_add, ι_d_Dmap, h2]
  simp only [Preadditive.comp_sub, smul_sub, Finset.sum_sub_distrib]
  abel

lemma ι_ρbig_of_mem_small {j : ℕ} {τ : Sing X j} (hτ : τ ∈ (small X U).obj _) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ (ρbig R U hU).f j =
      (TopCat.toSSet.obj X).ιChainComplex τ := by
  cases j with
  | zero =>
    rw [ι_ρbig_zero, mIdx_eq_zero_of_mem_small U hU hτ, SPow_zero, HomologicalComplex.id_f,
      Category.comp_id]
  | succ j =>
    rw [ι_ρbig_succ, mIdx_eq_zero_of_mem_small U hU hτ, SPow_zero, HomologicalComplex.id_f,
      Category.comp_id]
    simp only [mIdx_eq_zero_of_mem_small U hU (δ_mem_small U hτ _), sub_self, Limits.comp_zero,
      smul_zero, Finset.sum_const_zero, add_zero]

/-! ### Factorisation through the small chains -/

/-- the morphisms `R ⟶ C_j(X)` that come from the `U`-small chains -/
def smallRange (j : ℕ) : AddSubgroup (R ⟶ (SC R X).X j) :=
  (Preadditive.rightComp R ((smallInc R U).f j)).range

lemma mem_smallRange_iff {j : ℕ} (f : R ⟶ (SC R X).X j) :
    f ∈ smallRange R U j ↔
      ∃ c : R ⟶
        (((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).chainComplex R).X j,
        c ≫ (smallInc R U).f j = f :=
  AddMonoidHom.mem_range

lemma ι_SPow_mem_smallRange {m : ℕ} (τ : Sing X m) {k : ℕ}
    (h : IsSmall U (X.toSSetObjEquiv _ τ) k) {j : ℕ} (hj : k ≤ j) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ (SPow R X j).f m ∈ smallRange R U m := by
  rw [mem_smallRange_iff, ← sing_toSSetObjEquiv τ,
    h.ι_SPow_f_eq R hj (small X U) (singSub_le_small U)]
  exact ⟨_, rfl⟩

lemma ι_SPow_TMap_mem_smallRange {m : ℕ} (τ : Sing X m) {k : ℕ}
    (h : IsSmall U (X.toSSetObjEquiv _ τ) k) {j : ℕ} (hj : k ≤ j) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ (SPow R X j).f m ≫ TMap R X m ∈
      smallRange R U (m + 1) := by
  rw [mem_smallRange_iff, ← sing_toSSetObjEquiv τ,
    h.ι_SPow_f_TMap_eq R hj (small X U) (singSub_le_small U)]
  exact ⟨_, rfl⟩

lemma ι_ρbig_mem_smallRange {j : ℕ} (τ : Sing X j) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ (ρbig R U hU).f j ∈ smallRange R U j := by
  cases j with
  | zero =>
    rw [ι_ρbig_zero]
    exact ι_SPow_mem_smallRange R U τ (isSmall_mIdx U hU τ) le_rfl
  | succ j =>
    rw [ι_ρbig_succ]
    refine add_mem (ι_SPow_mem_smallRange R U τ (isSmall_mIdx U hU τ) le_rfl)
      (sum_mem fun i _ => zsmul_mem ?_ _)
    rw [Dk_sub_Dk R X (mIdx_δ_le U hU τ i), Preadditive.comp_sum]
    refine sum_mem fun i' hi' => ?_
    exact ι_SPow_TMap_mem_smallRange R U _ (isSmall_mIdx U hU _) (Finset.mem_Ico.1 hi').1

/-! ### The chain map `ρ` -/

/-- the components of Hatcher's `ρ : C(X) ⟶ C^U(X)` -/
def ρf (j : ℕ) :
    (SC R X).X j ⟶
      (((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).chainComplex R).X j :=
  Sigma.desc fun τ => ((mem_smallRange_iff R U _).1 (ι_ρbig_mem_smallRange R U hU τ)).choose

lemma ι_ρf_comp {j : ℕ} (τ : Sing X j) :
    (TopCat.toSSet.obj X).ιChainComplex τ ≫ ρf R U hU j ≫ (smallInc R U).f j =
      (TopCat.toSSet.obj X).ιChainComplex τ ≫ (ρbig R U hU).f j := by
  rw [← Category.assoc]
  erw [Sigma.ι_comp_desc]
  exact ((mem_smallRange_iff R U _).1 (ι_ρbig_mem_smallRange R U hU τ)).choose_spec

lemma ρf_comp_smallChainMap_f (j : ℕ) :
    ρf R U hU j ≫ (smallInc R U).f j = (ρbig R U hU).f j :=
  SSet.chainComplex_hom_ext fun τ => ι_ρf_comp R U hU τ

/-- Hatcher's chain map `ρ : C(X) ⟶ C^U(X)`, a chain-homotopy inverse of the inclusion -/
def ρ : SC R X ⟶ ((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).chainComplex R where
  f j := ρf R U hU j
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [← cancel_mono ((smallInc R U).f j), Category.assoc, Category.assoc,
      ← (smallInc R U).comm (j + 1) j, ← Category.assoc, ρf_comp_smallChainMap_f,
      ρf_comp_smallChainMap_f, (ρbig R U hU).comm]

@[simp] lemma ρ_f (j : ℕ) : (ρ R U hU).f j = ρf R U hU j := rfl

theorem ρ_comp_smallChainMap : ρ R U hU ≫ smallInc R U = ρbig R U hU :=
  HomologicalComplex.hom_ext _ _ fun j => ρf_comp_smallChainMap_f R U hU j

theorem smallChainMap_comp_ρ : smallInc R U ≫ ρ R U hU = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [← cancel_mono ((smallInc R U).f j), Category.assoc, Category.assoc, ρ_f,
    ρf_comp_smallChainMap_f, Category.comp_id, ι_smallInc_f_assoc,
    ι_ρbig_of_mem_small R U hU σ.2, ι_smallInc_f]

/-- the chain homotopy `ρ ≫ ι ≃ 𝟙` with components `-D` -/
def homotopyρ : Homotopy (ρ R U hU ≫ smallInc R U) (𝟙 (SC R X)) where
  hom := -Dhom R U hU
  zero i j hij := by
    have : ¬ i + 1 = j := hij
    simp [Dhom, this]
  comm i := by
    rw [ρ_comp_smallChainMap, map_neg, map_neg, HomologicalComplex.sub_f_apply,
      HomologicalComplex.id_f]
    change 𝟙 _ - (dNext i (Dhom R U hU) + prevD i (Dhom R U hU)) = _
    abel

/-- the inclusion of the `U`-small chains is a chain homotopy equivalence (Hatcher, Prop. 2.21) -/
def smallHomotopyEquiv :
    HomotopyEquiv (((small X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).chainComplex R)
      (SC R X) where
  hom := smallInc R U
  inv := ρ R U hU
  homotopyHomInvId := Homotopy.ofEq (smallChainMap_comp_ρ R U hU)
  homotopyInvHomId := homotopyρ R U hU

@[simp] lemma smallHomotopyEquiv_hom : (smallHomotopyEquiv R U hU).hom = smallInc R U := rfl

include hU in
/-- **Hatcher, Proposition 2.21**: for a family `U` whose interiors cover `X`, the inclusion of
the `U`-small singular chains is a quasi-isomorphism. -/
theorem quasiIso_smallChainMap : QuasiIso (SSet.chainComplexMap (small X U).ι R) :=
  (smallHomotopyEquiv R U hU).quasiIso_hom

include hU in
/-- the same statement for `smallChainMap X R U` (codomain written as `C R X`) -/
theorem quasiIso_smallChainMap' : QuasiIso (smallChainMap X R U) :=
  quasiIso_smallChainMap R U hU

include hU in
theorem quasiIsoAt_smallChainMap (n : ℕ) :
    QuasiIsoAt (SSet.chainComplexMap (small X U).ι R) n :=
  (smallHomotopyEquiv R U hU).quasiIsoAt_hom n

include hU in
theorem isIso_homologyMap_smallChainMap (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap (small X U).ι R) n) :=
  (quasiIsoAt_iff_isIso_homologyMap _ n).1 (quasiIsoAt_smallChainMap R U hU n)

include hU in
theorem isIso_homologyMap_small (n : ℕ) :
    IsIso (SSet.homologyMap (small X U).ι R n) :=
  isIso_homologyMap_smallChainMap R U hU n

end cover

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Subdivision_SmallSimplices

/-! ===== ported module `Submission.Homology.MayerVietoris.MayerVietoris` ===== -/
section Ported_Submission_Homology_MayerVietoris_MayerVietoris
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# The Mayer–Vietoris sequence for an open cover

For a topological space `X` and two open subsets `U`, `V` with `U ∪ V = X`, singular homology
fits into the long exact Mayer–Vietoris sequence

`… ⟶ H_n(U ∩ V) ⟶ H_n(U) ⊞ H_n(V) ⟶ H_n(X) ⟶ H_{n-1}(U ∩ V) ⟶ …`

where the first map is `x ↦ (i_* x, -j_* x)` (`mvOpenLift`), the second is `(a, b) ↦ a + b`
(`mvOpenDesc`) and the connecting morphism is `mvOpenδ`.

The sequence is obtained from the abstract Mayer–Vietoris short exact sequence of the
subcomplexes `singSub X U`, `singSub X V` of the singular simplicial set of `X`
(`Submission.Homology.MayerVietoris.MVShortExact`), whose terms are identified with the homology of
`U ∩ V`, `U`, `V` and `X` through:

* `singSub X (U ∩ V) = singSub X U ⊓ singSub X V` and the comparison isomorphisms `HIso`
  (`Submission.Homology.SingularSubcomplex`), giving `infIso`;
* the small-simplices theorem (`Submission.Homology.Subdivision.SmallSimplices`, Hatcher 2.21): since the
  interiors of `U` and `V` cover `X`, the inclusion of the subcomplex
  `singSub X U ⊔ singSub X V = small X ![U, V]` induces an isomorphism in homology, giving
  `supIso`.

The three exactness statements are `mayerVietoris_exact₁/₂/₃`; the packaged corollary
`mvOpenδIso` gives `H_{n+1}(X) ≅ H_n(U ∩ V)` when the homology of `U` and `V` vanishes in
degrees `n` and `n + 1` (e.g. for contractible `U`, `V` and `n ≥ 1`).

Everything is universe polymorphic (`TopCat.{u}`, coefficients `R : ModuleCat.{u} ℤ`).
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ) (X : TopCat.{u}) (U V : Set X)

/-! ### The cover `{U, V}` as a `Bool`-indexed family -/

/-- The two-element family `true ↦ U`, `false ↦ V`. -/
abbrev coverFam : Bool → Set X := fun b ↦ bif b then U else V

lemma small_coverFam : small X (coverFam X U V) = singSub X U ⊔ singSub X V :=
  small_pair U V

variable {X U V} in
lemma iUnion_interior_coverFam (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ⋃ b, interior (coverFam X U V b) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ U ∪ V := hUV ▸ Set.mem_univ x
  rw [Set.mem_iUnion]
  rcases hx with hx | hx
  · exact ⟨true, by simpa [coverFam, hU.interior_eq] using hx⟩
  · exact ⟨false, by simpa [coverFam, hV.interior_eq] using hx⟩

/-! ### Identification of the terms -/

variable {X U V} in
/-- For an open cover, the inclusion of the subcomplex `singSub X U ⊔ singSub X V` induces an
isomorphism in homology (small simplices, Hatcher 2.21). -/
theorem isIso_homologyMap_sup_ι (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) : IsIso (SSet.homologyMap (singSub X U ⊔ singSub X V).ι R n) := by
  rw [← small_coverFam]
  exact isIso_homologyMap_small R _ (iUnion_interior_coverFam hU hV hUV) n

variable {X U V} in
/-- `H_n(singSub X U ⊔ singSub X V) ≅ H_n(X)` for an open cover. -/
def supIso (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    ((singSub X U ⊔ singSub X V : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).homology R n ≅
      H R X n :=
  @asIso _ _ _ _ _ (isIso_homologyMap_sup_ι R hU hV hUV n)

variable {X U V} in
lemma supIso_hom (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    (supIso R hU hV hUV n).hom = SSet.homologyMap (singSub X U ⊔ singSub X V).ι R n := rfl

/-- `H_n(singSub X U ⊓ singSub X V) ≅ H_n(U ∩ V)`. -/
def infIso (n : ℕ) :
    ((singSub X U ⊓ singSub X V : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).homology R n ≅
      H R (TopCat.of (U ∩ V : Set X)) n :=
  (SSet.homologyFunctor.{u} R n).mapIso (SSet.Subcomplex.eqToIso (singSub_inf X U V).symm) ≪≫
    HIso X R (U ∩ V) n

lemma infIso_hom (n : ℕ) :
    (infIso R X U V n).hom =
      SSet.homologyMap (SSet.Subcomplex.homOfLE (singSub_inf X U V).symm.le) R n ≫
        (HIso X R (U ∩ V) n).hom := rfl

/-! ### The maps of the Mayer–Vietoris sequence -/

/-- `H_n(U ∩ V) ⟶ H_n(U) ⊞ H_n(V)`, `x ↦ (i_* x, -j_* x)`. -/
def mvOpenLift (n : ℕ) :
    H R (TopCat.of (U ∩ V : Set X)) n ⟶ H R (TopCat.of U) n ⊞ H R (TopCat.of V) n :=
  biprod.lift (homologyMap ((Cf R).map (inclOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) n)
    (-(homologyMap ((Cf R).map (inclOfLE (Set.inter_subset_right : U ∩ V ⊆ V))) n))

/-- `H_n(U) ⊞ H_n(V) ⟶ H_n(X)`, `(a, b) ↦ a + b`. -/
def mvOpenDesc (n : ℕ) : H R (TopCat.of U) n ⊞ H R (TopCat.of V) n ⟶ H R X n :=
  biprod.desc (inclMap R X U n) (inclMap R X V n)

@[simp]
lemma mvOpenLift_fst (n : ℕ) :
    mvOpenLift R X U V n ≫ biprod.fst =
      homologyMap ((Cf R).map (inclOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) n :=
  biprod.lift_fst _ _

@[simp]
lemma mvOpenLift_snd (n : ℕ) :
    mvOpenLift R X U V n ≫ biprod.snd =
      -homologyMap ((Cf R).map (inclOfLE (Set.inter_subset_right : U ∩ V ⊆ V))) n :=
  biprod.lift_snd _ _

@[simp]
lemma inl_mvOpenDesc (n : ℕ) : biprod.inl ≫ mvOpenDesc R X U V n = inclMap R X U n :=
  biprod.inl_desc _ _

@[simp]
lemma inr_mvOpenDesc (n : ℕ) : biprod.inr ≫ mvOpenDesc R X U V n = inclMap R X V n :=
  biprod.inr_desc _ _

variable {X U V} in
/-- The Mayer–Vietoris connecting morphism `H_{n+1}(X) ⟶ H_n(U ∩ V)`. -/
def mvOpenδ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    H R X (n + 1) ⟶ H R (TopCat.of (U ∩ V : Set X)) n :=
  (supIso R hU hV hUV (n + 1)).inv ≫ mvδ (singSub X U) (singSub X V) R n ≫
    (infIso R X U V n).hom

/-! ### Compatibility with the abstract sequence -/

/-- the isomorphism `H_n(singSub X U) ⊞ H_n(singSub X V) ≅ H_n(U) ⊞ H_n(V)` -/
abbrev biprodHIso (n : ℕ) :
    (((singSub X U : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).homology R n ⊞
      ((singSub X V : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).homology R n) ≅
      (H R (TopCat.of U) n ⊞ H R (TopCat.of V) n) :=
  biprod.mapIso (HIso X R U n) (HIso X R V n)

lemma infIso_hom_mvOpenLift (n : ℕ) :
    (infIso R X U V n).hom ≫ mvOpenLift R X U V n =
      mvLift (singSub X U) (singSub X V) R n ≫ (biprodHIso R X U V n).hom := by
  have h1 : (HIso X R (U ∩ V) n).hom ≫ (mvOpenLift R X U V n ≫ biprod.fst) =
      SSet.homologyMap (SSet.Subcomplex.homOfLE
        (singSub_mono X (Set.inter_subset_left : U ∩ V ⊆ U))) R n ≫ (HIso X R U n).hom := by
    rw [mvOpenLift_fst]
    exact HIso_hom_map_inclOfLE R _ n
  have h2 : (HIso X R (U ∩ V) n).hom ≫ (mvOpenLift R X U V n ≫ biprod.snd) =
      -(SSet.homologyMap (SSet.Subcomplex.homOfLE
        (singSub_mono X (Set.inter_subset_right : U ∩ V ⊆ V))) R n ≫ (HIso X R V n).hom) := by
    rw [mvOpenLift_snd]
    exact (Preadditive.comp_neg _ _).trans (congrArg Neg.neg (HIso_hom_map_inclOfLE R _ n))
  apply biprod.hom_ext
  · rw [Category.assoc, infIso_hom, Category.assoc, h1, biprod.mapIso_hom, Category.assoc,
      biprod.map_fst, reassoc_of% (mvLift_fst (singSub X U) (singSub X V) R n),
      ← Category.assoc, ← SSet.homologyMap_comp]
    rfl
  · rw [Category.assoc, infIso_hom, Category.assoc, h2, biprod.mapIso_hom, Category.assoc,
      biprod.map_snd, reassoc_of% (mvLift_snd (singSub X U) (singSub X V) R n),
      Preadditive.neg_comp, Preadditive.comp_neg, ← Category.assoc, ← SSet.homologyMap_comp]
    rfl

lemma biprodHIso_hom_mvOpenDesc (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    (biprodHIso R X U V n).hom ≫ mvOpenDesc R X U V n =
      mvDesc (singSub X U) (singSub X V) R n ≫ (supIso R hU hV hUV n).hom := by
  apply biprod.hom_ext'
  · rw [biprod.mapIso_hom, biprod.inl_map_assoc, inl_mvOpenDesc, HIso_hom_inclMap,
      ← Category.assoc, inl_mvDesc, supIso_hom]
    erw [← SSet.homologyMap_comp]
    rw [SSet.Subcomplex.homOfLE_ι]
  · rw [biprod.mapIso_hom, biprod.inr_map_assoc, inr_mvOpenDesc, HIso_hom_inclMap,
      ← Category.assoc, inr_mvDesc, supIso_hom]
    erw [← SSet.homologyMap_comp]
    rw [SSet.Subcomplex.homOfLE_ι]

variable {X U V} in
lemma supIso_hom_mvOpenδ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    (supIso R hU hV hUV (n + 1)).hom ≫ mvOpenδ R hU hV hUV n =
      mvδ (singSub X U) (singSub X V) R n ≫ (infIso R X U V n).hom := by
  rw [mvOpenδ, Iso.hom_inv_id_assoc]

/-! ### The Mayer–Vietoris long exact sequence -/

variable {X U V}

@[simp]
lemma mvOpenδ_mvOpenLift (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    mvOpenδ R hU hV hUV n ≫ mvOpenLift R X U V n = 0 := by
  rw [mvOpenδ, Category.assoc, Category.assoc, infIso_hom_mvOpenLift, mvδ_mvLift_assoc,
    zero_comp, comp_zero]

@[simp]
lemma mvOpenLift_mvOpenDesc (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    mvOpenLift R X U V n ≫ mvOpenDesc R X U V n = 0 := by
  rw [← cancel_epi (infIso R X U V n).hom, ← Category.assoc, infIso_hom_mvOpenLift,
    Category.assoc, biprodHIso_hom_mvOpenDesc R X U V hU hV hUV, mvLift_mvDesc_assoc,
    zero_comp, comp_zero]

@[simp]
lemma mvOpenDesc_mvOpenδ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    mvOpenDesc R X U V (n + 1) ≫ mvOpenδ R hU hV hUV n = 0 := by
  rw [← cancel_epi (biprodHIso R X U V (n + 1)).hom, ← Category.assoc,
    biprodHIso_hom_mvOpenDesc R X U V hU hV hUV, Category.assoc, supIso_hom_mvOpenδ,
    mvDesc_mvδ_assoc, zero_comp, comp_zero]

/-- **Mayer–Vietoris**, exactness at `H_n(U ∩ V)`:
`H_{n+1}(X) ⟶ H_n(U ∩ V) ⟶ H_n(U) ⊞ H_n(V)` is exact. -/
theorem mayerVietoris_exact₁ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    (ShortComplex.mk (mvOpenδ R hU hV hUV n) (mvOpenLift R X U V n)
      (mvOpenδ_mvOpenLift R hU hV hUV n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (mv_exact₁' (singSub X U) (singSub X V) R n)
  exact ShortComplex.isoMk (supIso R hU hV hUV (n + 1)) (infIso R X U V n)
    (biprodHIso R X U V n) (supIso_hom_mvOpenδ R hU hV hUV n) (infIso_hom_mvOpenLift R X U V n)

/-- **Mayer–Vietoris**, exactness at `H_n(U) ⊞ H_n(V)`:
`H_n(U ∩ V) ⟶ H_n(U) ⊞ H_n(V) ⟶ H_n(X)` is exact. -/
theorem mayerVietoris_exact₂ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    (ShortComplex.mk (mvOpenLift R X U V n) (mvOpenDesc R X U V n)
      (mvOpenLift_mvOpenDesc R hU hV hUV n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (mv_exact₂' (singSub X U) (singSub X V) R n)
  exact ShortComplex.isoMk (infIso R X U V n) (biprodHIso R X U V n) (supIso R hU hV hUV n)
    (infIso_hom_mvOpenLift R X U V n) (biprodHIso_hom_mvOpenDesc R X U V hU hV hUV n)

/-- **Mayer–Vietoris**, exactness at `H_{n+1}(X)`:
`H_{n+1}(U) ⊞ H_{n+1}(V) ⟶ H_{n+1}(X) ⟶ H_n(U ∩ V)` is exact. -/
theorem mayerVietoris_exact₃ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    (ShortComplex.mk (mvOpenDesc R X U V (n + 1)) (mvOpenδ R hU hV hUV n)
      (mvOpenDesc_mvOpenδ R hU hV hUV n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (mv_exact₃' (singSub X U) (singSub X V) R n)
  exact ShortComplex.isoMk (biprodHIso R X U V (n + 1)) (supIso R hU hV hUV (n + 1))
    (infIso R X U V n) (biprodHIso_hom_mvOpenDesc R X U V hU hV hUV (n + 1))
    (supIso_hom_mvOpenδ R hU hV hUV n)

/-! ### Consequences when the homology of `U` and `V` vanishes -/

lemma mvOpenDesc_eq_zero_of_isZero (n : ℕ) (hU' : IsZero (H R (TopCat.of U) n))
    (hV' : IsZero (H R (TopCat.of V) n)) : mvOpenDesc R X U V n = 0 :=
  IsZero.eq_zero_of_src ((biprod_isZero_iff _ _).2 ⟨hU', hV'⟩) _

lemma mvOpenLift_eq_zero_of_isZero (n : ℕ) (hU' : IsZero (H R (TopCat.of U) n))
    (hV' : IsZero (H R (TopCat.of V) n)) : mvOpenLift R X U V n = 0 :=
  IsZero.eq_zero_of_tgt ((biprod_isZero_iff _ _).2 ⟨hU', hV'⟩) _

/-- If `H_{n+1}(U) = H_{n+1}(V) = 0`, the connecting morphism `H_{n+1}(X) ⟶ H_n(U ∩ V)` is
a monomorphism. -/
theorem mono_mvOpenδ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (hU' : IsZero (H R (TopCat.of U) (n + 1))) (hV' : IsZero (H R (TopCat.of V) (n + 1))) :
    Mono (mvOpenδ R hU hV hUV n) :=
  (mayerVietoris_exact₃ R hU hV hUV n).mono_g (mvOpenDesc_eq_zero_of_isZero R (n + 1) hU' hV')

/-- If `H_n(U) = H_n(V) = 0`, the connecting morphism `H_{n+1}(X) ⟶ H_n(U ∩ V)` is an
epimorphism. -/
theorem epi_mvOpenδ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (hU' : IsZero (H R (TopCat.of U) n)) (hV' : IsZero (H R (TopCat.of V) n)) :
    Epi (mvOpenδ R hU hV hUV n) :=
  (mayerVietoris_exact₁ R hU hV hUV n).epi_f (mvOpenLift_eq_zero_of_isZero R n hU' hV')

/-- If `H_{n+1}(U) = H_{n+1}(V) = 0`, the connecting morphism `H_{n+1}(X) ⟶ H_n(U ∩ V)` is a
kernel of `H_n(U ∩ V) ⟶ H_n(U) ⊞ H_n(V)` (useful for the `n = 0` case, where the right-hand
term does not vanish). -/
def mvOpenδIsKernel (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (hU' : IsZero (H R (TopCat.of U) (n + 1))) (hV' : IsZero (H R (TopCat.of V) (n + 1))) :
    IsLimit (KernelFork.ofι (mvOpenδ R hU hV hUV n) (mvOpenδ_mvOpenLift R hU hV hUV n)) :=
  haveI := mono_mvOpenδ R hU hV hUV n hU' hV'
  (mayerVietoris_exact₁ R hU hV hUV n).fIsKernel

/-- If `H_k(U) = H_k(V) = 0` for `k ∈ {n, n + 1}`, the connecting morphism
`H_{n+1}(X) ⟶ H_n(U ∩ V)` is an isomorphism. -/
theorem isIso_mvOpenδ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (hU₁ : IsZero (H R (TopCat.of U) (n + 1))) (hV₁ : IsZero (H R (TopCat.of V) (n + 1)))
    (hU₀ : IsZero (H R (TopCat.of U) n)) (hV₀ : IsZero (H R (TopCat.of V) n)) :
    IsIso (mvOpenδ R hU hV hUV n) :=
  haveI := mono_mvOpenδ R hU hV hUV n hU₁ hV₁
  haveI := epi_mvOpenδ R hU hV hUV n hU₀ hV₀
  isIso_of_mono_of_epi _

/-- `H_{n+1}(X) ≅ H_n(U ∩ V)` when `H_k(U) = H_k(V) = 0` for `k ∈ {n, n + 1}`. -/
def mvOpenδIso (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (hU₁ : IsZero (H R (TopCat.of U) (n + 1))) (hV₁ : IsZero (H R (TopCat.of V) (n + 1)))
    (hU₀ : IsZero (H R (TopCat.of U) n)) (hV₀ : IsZero (H R (TopCat.of V) n)) :
    H R X (n + 1) ≅ H R (TopCat.of (U ∩ V : Set X)) n :=
  @asIso _ _ _ _ _ (isIso_mvOpenδ R hU hV hUV n hU₁ hV₁ hU₀ hV₀)

/-- The plan's packaged form: `H_{n+1}(X) ≅ H_n(U ∩ V)` when the homology of `U` and `V`
vanishes in degrees `n` and `n + 1`. -/
def mv_iso_of_isZero (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (h : ∀ k, k = n ∨ k = n + 1 →
      IsZero (H R (TopCat.of U) k) ∧ IsZero (H R (TopCat.of V) k)) :
    H R X (n + 1) ≅ H R (TopCat.of (U ∩ V : Set X)) n :=
  mvOpenδIso R hU hV hUV n (h (n + 1) (Or.inr rfl)).1 (h (n + 1) (Or.inr rfl)).2
    (h n (Or.inl rfl)).1 (h n (Or.inl rfl)).2

/-- For contractible `U`, `V` and `n ≥ 1`: `H_{n+1}(X) ≅ H_n(U ∩ V)`. -/
def mvOpenδIso_of_contractible (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V] (n : ℕ) (hn : n ≠ 0) :
    H R X (n + 1) ≅ H R (TopCat.of (U ∩ V : Set X)) n :=
  mvOpenδIso R hU hV hUV n (isZero_of_contractible R U (n + 1) n.succ_ne_zero)
    (isZero_of_contractible R V (n + 1) n.succ_ne_zero)
    (isZero_of_contractible R U n hn) (isZero_of_contractible R V n hn)

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_MayerVietoris_MayerVietoris

/-! ===== ported module `Submission.Topology.Spheres.SphereSimplyConnected` ===== -/
section Ported_Submission_Topology_Spheres_SphereSimplyConnected
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Spheres of dimension at least two are simply connected

We prove that the unit sphere `Sᵏ ⊆ ℝᵏ⁺¹` is simply connected for `k ≥ 2`
(`PoincareHighDim.simplyConnectedSpace_sphere_of_two_le`).

## Proof outline

Let `S` be the unit sphere of a real inner product space `E` and let `γ` be a loop in `S`.

1. (`exists_subdivision`) By uniform continuity of `γ`, there is `n ≥ 1` such that on each piece
   `[i/n, (i+1)/n]` the loop stays in the open hemisphere `{y | ⟪y, γ(i/n)⟫ > 0}`.
2. (`polygon`, `exists_homotopic_piecewise_geodesic`) Let `L` be the polygonal path in `E`
   through the sample points `γ(i/n)`, traversed at uniform speed. On the `i`-th piece both
   `γ` and `L` lie in the `i`-th open hemisphere, so the straight-line homotopy between them never
   passes through `0`; composing it with the radial projection `v ↦ ‖v‖⁻¹ • v` yields a homotopy
   in `S`, relative to the endpoints, from `γ` to the "piecewise geodesic" loop
   `δ = radialProj ∘ L`.
3. (`exists_sphere_notMem_span_pair`) The loop `δ` takes values in the finite union of the planes
   `span {γ(i/n), γ((i+1)/n)}`. If `dim E ≥ 3` these are proper closed subspaces, hence a finite
   union of them has empty interior and misses some point `q` of `S`.
4. (`isSimplyConnected_sphere_compl_singleton`) `S ∖ {q}` is homeomorphic to `ℝᵏ` via stereographic
   projection, hence contractible, hence simply connected; so `δ` is null-homotopic in `S ∖ {q}`,
   and therefore in `S`.

Together with path-connectedness of the sphere (`isPathConnected_sphere`) this gives simple
connectivity via `simply_connected_iff_loops_nullhomotopic`.
-/

namespace PoincareHighDim

open Metric Module Set unitInterval

noncomputable section

/-! ### Clamping to the unit interval -/

/-- The clamp of a real number to `[0, 1]`. -/
def clamp01 (r : ℝ) : ℝ := max 0 (min r 1)

@[simp]
theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clamp01_of_nonpos {r : ℝ} (h : r ≤ 0) : clamp01 r = 0 := by
  unfold clamp01
  rw [max_eq_left]
  exact (min_le_left _ _).trans h

theorem clamp01_of_one_le {r : ℝ} (h : 1 ≤ r) : clamp01 r = 1 := by
  unfold clamp01
  rw [min_eq_right h, max_eq_right zero_le_one]

theorem clamp01_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : clamp01 r = r := by
  unfold clamp01
  rw [min_eq_left h1, max_eq_right h0]

/-! ### Elementary real-number facts -/

/-- A convex combination of two positive numbers is positive. -/
theorem convex_pos {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 < (1 - θ) * a + θ * b := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simpa
  · have h2 : 0 < (1 - θ) * a := mul_pos (by linarith) ha
    have h3 : 0 ≤ θ * b := mul_nonneg h0 hb.le
    linarith

/-- Each `s ∈ [0, 1]` lies in one of the `n` pieces `[i/n, (i+1)/n]`, `i < n`. -/
theorem exists_piece {n : ℕ} (hn : 0 < n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ i < n, (i : ℝ) / n ≤ s ∧ s ≤ (i + 1) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · refine ⟨n - 1, Nat.sub_lt hn one_pos, ?_, ?_⟩
    · rw [div_le_one hn']
      exact_mod_cast Nat.sub_le n 1
    · rw [le_div_iff₀ hn', one_mul]
      have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        rw [← Nat.cast_succ]
        congr 1
        omega
      linarith
  · refine ⟨⌊n * s⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt (by positivity)]
      nlinarith
    · rw [div_le_iff₀ hn', mul_comm]
      exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ hn', mul_comm]
      exact (Nat.lt_floor_add_one _).le

/-! ### Radial projection and inner products -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two unit vectors at distance less than `1` have positive inner product. -/
theorem inner_pos_of_norm_sub_lt_one {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ‖u - v‖ < 1) : 0 < inner ℝ u v := by
  have h1 := norm_sub_sq_real u v
  rw [hu, hv] at h1
  have h2 : ‖u - v‖ ^ 2 < 1 := by nlinarith [norm_nonneg (u - v)]
  linarith

/-- The radial projection `v ↦ ‖v‖⁻¹ • v` of `E ∖ {0}` onto the unit sphere. -/
def radialProj (v : E) : E := ‖v‖⁻¹ • v

theorem norm_radialProj {v : E} (hv : v ≠ 0) : ‖radialProj v‖ = 1 := by
  simpa [radialProj] using norm_smul_inv_norm (𝕜 := ℝ) hv

theorem radialProj_mem_sphere {v : E} (hv : v ≠ 0) : radialProj v ∈ sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_radialProj hv)

theorem radialProj_of_norm_eq_one {v : E} (hv : ‖v‖ = 1) : radialProj v = v := by
  simp [radialProj, hv]

theorem continuous_radialProj_comp {X : Type*} [TopologicalSpace X] {f : X → E}
    (hf : Continuous f) (h : ∀ x, f x ≠ 0) : Continuous fun x => radialProj (f x) :=
  ((continuous_norm.comp hf).inv₀ fun x => norm_ne_zero_iff.mpr (h x)).smul hf

theorem radialProj_mem_span {W : Submodule ℝ E} {v : E} (h : v ∈ W) : radialProj v ∈ W :=
  W.smul_mem _ h

theorem mem_span_of_radialProj_mem {W : Submodule ℝ E} {v : E} (hv : v ≠ 0)
    (h : radialProj v ∈ W) : v ∈ W := by
  have := W.smul_mem ‖v‖ h
  rwa [radialProj, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul] at this

/-! ### Polygonal paths -/

/-- The polygonal path through `p 0, p 1, …, p n`, traversed at uniform speed: on the piece
`[i/n, (i+1)/n]` it is the affine segment from `p i` to `p (i+1)`. -/
def polygon (p : ℕ → E) (n : ℕ) (s : ℝ) : E :=
  p 0 + ∑ j ∈ Finset.range n, clamp01 (n * s - j) • (p (j + 1) - p j)

@[simp]
theorem continuous_polygon (p : ℕ → E) (n : ℕ) : Continuous (polygon p n) := by
  unfold polygon
  refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_clamp01.comp (by fun_prop)).smul continuous_const

theorem polygon_zero (p : ℕ → E) (n : ℕ) : polygon p n 0 = p 0 := by
  unfold polygon
  rw [Finset.sum_eq_zero, add_zero]
  intro j _
  rw [clamp01_of_nonpos (by simp), zero_smul]

theorem polygon_one (p : ℕ → E) (n : ℕ) : polygon p n 1 = p n := by
  unfold polygon
  have h : ∀ j ∈ Finset.range n, clamp01 (n * 1 - j) • (p (j + 1) - p j) = p (j + 1) - p j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    rw [clamp01_of_one_le (by linarith), one_smul]
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub]
  abel

/-- On the `i`-th piece, the polygonal path is the affine segment from `p i` to `p (i+1)`. -/
theorem polygon_eq_of_mem (p : ℕ → E) {n i : ℕ} (hi : i < n) {s : ℝ} (hs : (i : ℝ) / n ≤ s)
    (hs' : s ≤ (i + 1) / n) :
    polygon p n s = p i + (n * s - i) • (p (i + 1) - p i) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
  have hs1 : (i : ℝ) ≤ n * s := by rwa [div_le_iff₀ hn', mul_comm] at hs
  have hs2 : n * s ≤ (i : ℝ) + 1 := by rwa [le_div_iff₀ hn', mul_comm] at hs'
  unfold polygon
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hi), Finset.sum_range_succ]
  have h1 : ∀ j ∈ Finset.range i, clamp01 (n * s - j) • (p (j + 1) - p j) = p (j + 1) - p j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hj
    rw [clamp01_of_one_le (by linarith), one_smul]
  have h2 : ∀ j ∈ Finset.Ico (i + 1) n, clamp01 (n * s - j) • (p (j + 1) - p j) = 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hj.1
    rw [clamp01_of_nonpos (by linarith), zero_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_range_sub,
    Finset.sum_const_zero, add_zero, clamp01_of_mem (by linarith) (by linarith)]
  abel

theorem polygon_mem_span (p : ℕ → E) {n i : ℕ} (hi : i < n) {s : ℝ} (hs : (i : ℝ) / n ≤ s)
    (hs' : s ≤ (i + 1) / n) :
    polygon p n s ∈ Submodule.span ℝ {p i, p (i + 1)} := by
  rw [polygon_eq_of_mem p hi hs hs', Submodule.mem_span_pair]
  refine ⟨1 - (n * s - i), n * s - i, ?_⟩
  rw [sub_smul, one_smul, smul_sub]
  abel

theorem inner_polygon_pos (p : ℕ → E) {n i : ℕ} (hi : i < n) {s : ℝ} (hs : (i : ℝ) / n ≤ s)
    (hs' : s ≤ (i + 1) / n) {v : E} (h1 : 0 < inner ℝ (p i) v) (h2 : 0 < inner ℝ (p (i + 1)) v) :
    0 < inner ℝ (polygon p n s) v := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
  have hs1 : (i : ℝ) ≤ n * s := by rwa [div_le_iff₀ hn', mul_comm] at hs
  have hs2 : n * s ≤ (i : ℝ) + 1 := by rwa [le_div_iff₀ hn', mul_comm] at hs'
  rw [polygon_eq_of_mem p hi hs hs', inner_add_left, real_inner_smul_left, inner_sub_left]
  have key := convex_pos h1 h2 (by linarith : 0 ≤ n * s - i) (by linarith : n * s - i ≤ 1)
  have : inner ℝ (p i) v + (n * s - i) * (inner ℝ (p (i + 1)) v - inner ℝ (p i) v)
      = (1 - (n * s - i)) * inner ℝ (p i) v + (n * s - i) * inner ℝ (p (i + 1)) v := by ring
  rw [this]
  exact key

/-! ### Subdividing a loop in the sphere -/

/-- A loop in the unit sphere admits a uniform subdivision such that on each piece
`[i/n, (i+1)/n]` it stays in the open hemisphere centered at the sample point `γ (i/n)`. -/
theorem exists_subdivision {x : sphere (0 : E) 1} (γ : Path x x) :
    ∃ n : ℕ, 0 < n ∧ ∀ i < n, ∀ s : I, (i : ℝ) / n ≤ s → (s : ℝ) ≤ (i + 1) / n →
      0 < inner ℝ (γ s : E) (γ.extend ((i : ℝ) / n) : E) := by
  have hc : Continuous fun s : I => (γ s : E) := continuous_subtype_val.comp γ.continuous
  have hu := CompactSpace.uniformContinuous_of_continuous hc
  rw [Metric.uniformContinuous_iff] at hu
  obtain ⟨ε, hε, hεu⟩ := hu 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨m + 1, Nat.succ_pos m, fun i hi s hs hs' => ?_⟩
  have hn' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hin : (i : ℝ) / ((m + 1 : ℕ) : ℝ) ∈ I := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rw [div_le_one hn']
    exact_mod_cast hi.le
  rw [Path.extend_extends' γ ⟨_, hin⟩]
  apply inner_pos_of_norm_sub_lt_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)
  have key := @hεu s ⟨_, hin⟩ ?_
  · rwa [dist_eq_norm] at key
  · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : (s : ℝ) - (i : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      have : ((i : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) - (i : ℝ) / ((m + 1 : ℕ) : ℝ)
          = 1 / ((m : ℝ) + 1) := by
        rw [← sub_div, add_sub_cancel_left, Nat.cast_succ]
      linarith
    constructor <;> linarith

/-! ### Replacing a loop by a piecewise geodesic loop -/

/-- Every loop in the unit sphere is homotopic (relative to the base point) to a "piecewise
geodesic" loop `δ`, whose values lie in finitely many planes `span {p i, p (i+1)}`. -/
theorem exists_homotopic_piecewise_geodesic {x : sphere (0 : E) 1} (γ : Path x x) :
    ∃ (n : ℕ) (p : ℕ → E) (δ : Path x x), γ.Homotopic δ ∧
      ∀ s : I, ∃ i < n, (δ s : E) ∈ Submodule.span ℝ {p i, p (i + 1)} := by
  obtain ⟨n, hn, hsub⟩ := exists_subdivision γ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set p : ℕ → E := fun j => (γ.extend ((j : ℝ) / n) : E) with hp
  have hp_norm : ∀ j, ‖p j‖ = 1 := fun j => norm_eq_of_mem_sphere _
  have hp0 : p 0 = x := by simp [hp]
  have hpn : p n = x := by simp [hp, div_self hn'.ne']
  -- the straight-line interpolation between `γ` and the polygonal path never vanishes
  have hpos : ∀ (t : I) (s : I),
      ∃ i < n, 0 < inner ℝ ((1 - (t : ℝ)) • (γ s : E) + (t : ℝ) • polygon p n s) (p i) := by
    intro t s
    obtain ⟨i, hi, hs, hs'⟩ := exists_piece hn s.2.1 s.2.2
    refine ⟨i, hi, ?_⟩
    have h1 : 0 < inner ℝ (γ s : E) (p i) := hsub i hi s hs hs'
    have h2 : 0 < inner ℝ (polygon p n s) (p i) := by
      apply inner_polygon_pos p hi hs hs'
      · rw [real_inner_self_eq_norm_sq, hp_norm]
        norm_num
      · have hmem : ((i : ℝ) + 1) / n ∈ I := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_one hn']
          exact_mod_cast hi
        have h3 := hsub i hi ⟨_, hmem⟩
          (div_le_div_of_nonneg_right (by linarith) hn'.le) le_rfl
        convert h3 using 2
        simp only [hp, Nat.cast_add, Nat.cast_one]
        exact congrArg Subtype.val (Path.extend_extends' γ ⟨_, hmem⟩)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact convex_pos h1 h2 t.2.1 t.2.2
  set w : I × I → E := fun ts => (1 - (ts.1 : ℝ)) • (γ ts.2 : E) + (ts.1 : ℝ) • polygon p n ts.2
    with hw_def
  have hw : ∀ ts, w ts ≠ 0 := fun ts h => by
    obtain ⟨i, -, hi⟩ := hpos ts.1 ts.2
    rw [show (1 - (ts.1 : ℝ)) • (γ ts.2 : E) + (ts.1 : ℝ) • polygon p n ts.2 = w ts from rfl, h,
      inner_zero_left] at hi
    exact lt_irrefl _ hi
  have hwc : Continuous w := by
    apply Continuous.add
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))
    · exact (continuous_subtype_val.comp continuous_fst).smul
        ((continuous_polygon p n).comp (continuous_subtype_val.comp continuous_snd))
  have hw0 : ∀ s : I, w (0, s) = (γ s : E) := fun s => by simp [hw_def]
  have hw1 : ∀ s : I, w (1, s) = polygon p n s := fun s => by simp [hw_def]
  have hwt0 : ∀ t : I, w (t, 0) = (x : E) := fun t => by
    simp only [hw_def, Set.Icc.coe_zero, polygon_zero, hp0, Path.source]
    rw [← add_smul, sub_add_cancel, one_smul]
  have hwt1 : ∀ t : I, w (t, 1) = (x : E) := fun t => by
    simp only [hw_def, Set.Icc.coe_one, polygon_one, hpn, Path.target]
    rw [← add_smul, sub_add_cancel, one_smul]
  -- the homotopy in the sphere
  set H : I × I → E := fun ts => radialProj (w ts) with hH_def
  have hH1 : ∀ ts, ‖H ts‖ = 1 := fun ts => norm_radialProj (hw ts)
  have hHc : Continuous H := continuous_radialProj_comp hwc hw
  have hHx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hHt0 : ∀ t : I, H (t, 0) = (x : E) := fun t => by
    change radialProj (w (t, 0)) = (x : E)
    rw [hwt0, radialProj_of_norm_eq_one hHx]
  have hHt1 : ∀ t : I, H (t, 1) = (x : E) := fun t => by
    change radialProj (w (t, 1)) = (x : E)
    rw [hwt1, radialProj_of_norm_eq_one hHx]
  have hH0 : ∀ s : I, H (0, s) = (γ s : E) := fun s => by
    change radialProj (w (0, s)) = (γ s : E)
    rw [hw0, radialProj_of_norm_eq_one (norm_eq_of_mem_sphere (γ s))]
  let δ : Path x x :=
    { toFun := fun s => ⟨H (1, s), mem_sphere_zero_iff_norm.2 (hH1 _)⟩
      continuous_toFun := (hHc.comp (continuous_const.prodMk continuous_id)).subtype_mk _
      source' := Subtype.ext (hHt0 1)
      target' := Subtype.ext (hHt1 1) }
  refine ⟨n, p, δ, ⟨?_⟩, ?_⟩
  · exact
      { toFun := fun ts => ⟨H ts, mem_sphere_zero_iff_norm.2 (hH1 ts)⟩
        continuous_toFun := hHc.subtype_mk _
        map_zero_left := fun s => Subtype.ext (hH0 s)
        map_one_left := fun s => rfl
        prop' := fun t s hs => by
          rcases hs with rfl | rfl
          · exact Subtype.ext ((hHt0 t).trans (congrArg Subtype.val γ.source.symm))
          · exact Subtype.ext ((hHt1 t).trans (congrArg Subtype.val γ.target.symm)) }
  · intro s
    obtain ⟨i, hi, hs, hs'⟩ := exists_piece hn s.2.1 s.2.2
    refine ⟨i, hi, ?_⟩
    change radialProj (w (1, s)) ∈ _
    rw [hw1]
    exact radialProj_mem_span (polygon_mem_span p hi hs hs')

end InnerProduct

/-! ### A finite union of planes misses a point of the sphere -/

section Avoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In dimension at least `3`, the span of two vectors is a proper subspace. -/
theorem span_pair_ne_top (h3 : 3 ≤ finrank ℝ E) (a b : E) : Submodule.span ℝ {a, b} ≠ ⊤ := by
  intro htop
  have h1 : finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 := by
    classical
    refine (finrank_span_le_card ({a, b} : Set E)).trans ?_
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact Finset.card_le_two
  rw [htop, finrank_top] at h1
  omega

variable [FiniteDimensional ℝ E]

/-- A finite union of planes in a space of dimension at least `3` has empty interior. -/
theorem interior_biUnion_span_pair_eq_empty (h3 : 3 ≤ finrank ℝ E) (p : ℕ → E) (n : ℕ) :
    interior (⋃ i ∈ Finset.range n, (Submodule.span ℝ {p i, p (i + 1)} : Set E)) = ∅ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert,
      interior_union_isClosed_of_interior_empty (Submodule.closed_of_finiteDimensional _) ih]
    by_contra h
    exact span_pair_ne_top h3 (p n) (p (n + 1))
      ((Submodule.span ℝ _).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.2 h))

/-- A finite union of planes in a space of dimension at least `3` misses some vector. -/
theorem exists_notMem_span_pair (h3 : 3 ≤ finrank ℝ E) (p : ℕ → E) (n : ℕ) :
    ∃ q : E, ∀ i < n, q ∉ Submodule.span ℝ {p i, p (i + 1)} := by
  by_contra hcon
  push Not at hcon
  have huniv : (⋃ i ∈ Finset.range n, (Submodule.span ℝ {p i, p (i + 1)} : Set E)) = univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨i, hi, hq⟩ := hcon q
    exact Set.mem_biUnion (Finset.mem_range.2 hi) hq
  have h := interior_biUnion_span_pair_eq_empty h3 p n
  rw [huniv, interior_univ] at h
  exact (Set.nonempty_iff_ne_empty.1 ⟨0, Set.mem_univ 0⟩) h

/-- A finite union of planes in a space of dimension at least `3` misses some point of the unit
sphere. -/
theorem exists_sphere_notMem_span_pair (h3 : 3 ≤ finrank ℝ E) (p : ℕ → E) (n : ℕ) :
    ∃ q : sphere (0 : E) 1, ∀ i < n, (q : E) ∉ Submodule.span ℝ {p i, p (i + 1)} := by
  obtain ⟨q₀, hq₀⟩ := exists_notMem_span_pair h3 p (n + 1)
  have hne : q₀ ≠ 0 := fun h => hq₀ 0 (Nat.succ_pos n) (h ▸ Submodule.zero_mem _)
  refine ⟨⟨radialProj q₀, radialProj_mem_sphere hne⟩, fun i hi h => ?_⟩
  exact hq₀ i (Nat.lt_succ_of_lt hi) (mem_span_of_radialProj_mem hne h)

end Avoid

/-! ### The sphere minus a point is simply connected -/

/-- The unit sphere of `ℝᵏ⁺¹` minus a point is homeomorphic to `ℝᵏ` (stereographic projection). -/
def sphereComplSingletonHomeomorph {k : ℕ}
    (q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ≃ₜ EuclideanSpace ℝ (Fin k) :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  ((Homeomorph.setCongr (stereographic'_source q).symm).trans
    (stereographic' k q).toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target q)).trans (Homeomorph.Set.univ _))

/-- The unit sphere of `ℝᵏ⁺¹` minus a point is contractible. -/
theorem contractibleSpace_sphere_compl_singleton {k : ℕ}
    (q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ContractibleSpace ({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) :=
  (sphereComplSingletonHomeomorph q).contractibleSpace

/-- The unit sphere of `ℝᵏ⁺¹` minus a point is simply connected. -/
theorem isSimplyConnected_sphere_compl_singleton {k : ℕ}
    (q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    IsSimplyConnected ({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) := by
  have := contractibleSpace_sphere_compl_singleton q
  exact SimplyConnectedSpace.ofContractible _

/-! ### Main theorem -/

/-- The unit sphere `Sᵏ ⊆ ℝᵏ⁺¹` is simply connected for `k ≥ 2`. -/
theorem simplyConnectedSpace_sphere_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨?_, fun x γ => ?_⟩
  · rw [← isPathConnected_iff_pathConnectedSpace]
    refine isPathConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < k + 1)
  · obtain ⟨n, p, δ, hγδ, hδ⟩ := exists_homotopic_piecewise_geodesic γ
    have h3 : 3 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by
      rw [finrank_euclideanSpace_fin]
      omega
    obtain ⟨q, hq⟩ := exists_sphere_notMem_span_pair h3 p n
    have hδq : ∀ s, δ s ∈ ({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) := by
      intro s hs
      obtain ⟨i, hi, hmem⟩ := hδ s
      rw [Set.mem_singleton_iff] at hs
      rw [hs] at hmem
      exact hq i hi hmem
    obtain ⟨F, -⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
      (isSimplyConnected_sphere_compl_singleton q)).2 x δ hδq
    exact hγδ.trans ⟨F⟩

end

end PoincareHighDim
end Ported_Submission_Topology_Spheres_SphereSimplyConnected

/-! ===== ported module `Submission.Homology.Spheres.SphereTopology` ===== -/
section Ported_Submission_Homology_Spheres_SphereTopology
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Topology of spheres for the Mayer–Vietoris computation

For `Sph n := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1` we record: the poles `N`, `S`,
the open cover by their complements, contractibility of each complement (stereographic
projection, from `Submission.Topology.Spheres.SphereSimplyConnected`), a homotopy equivalence between the
intersection of the two complements and the equator `Sph n` (radial projection of the first
`n + 1` coordinates, homotopy inverse the inclusion of the equator), path connectedness of
`Sph (n+1)`, and the identification of `Sph 0` with the two-point discrete space.
-/

open Metric Module Set unitInterval
open scoped ContinuousMap

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

/-- the unit sphere in `ℝ^(n+1)` (the project's model of `Sⁿ`) -/
abbrev Sph (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

namespace Sphere

/-! ### Poles and the open cover -/

/-- the north pole `(0, …, 0, 1)` -/
def N (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

/-- the south pole `(0, …, 0, -1)` -/
def S (n : ℕ) : Sph n :=
  ⟨-EuclideanSpace.single (Fin.last n) 1, by simp⟩

@[simp] lemma N_val (n : ℕ) : (N n).1 = EuclideanSpace.single (Fin.last n) 1 := rfl
@[simp] lemma S_val (n : ℕ) : (S n).1 = -EuclideanSpace.single (Fin.last n) 1 := rfl

lemma N_ne_S (n : ℕ) : N n ≠ S n := by
  intro h
  have := congrArg (fun x : Sph n => x.1 (Fin.last n)) h
  simp at this
  norm_num at this

lemma isOpen_compl_singleton {n : ℕ} (x : Sph n) : IsOpen ({x}ᶜ : Set (Sph n)) :=
  _root_.isOpen_compl_singleton

lemma cover (n : ℕ) : ({N n}ᶜ : Set (Sph n)) ∪ {S n}ᶜ = univ := by
  ext x
  simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
  by_contra h
  simp only [not_or, not_not] at h
  exact N_ne_S n (h.1.symm.trans h.2)

instance contractibleSpace_compl_N (n : ℕ) : ContractibleSpace ({N n}ᶜ : Set (Sph n)) :=
  contractibleSpace_sphere_compl_singleton _

instance contractibleSpace_compl_S (n : ℕ) : ContractibleSpace ({S n}ᶜ : Set (Sph n)) :=
  contractibleSpace_sphere_compl_singleton _

/-! ### Coordinates -/

/-- a vector whose first `n` coordinates vanish is a multiple of the last basis vector -/
lemma eq_smul_single_last {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (h : ∀ j : Fin n, x (Fin.castSucc j) = 0) :
    x = x (Fin.last n) • EuclideanSpace.single (Fin.last n) 1 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [h j, Fin.castSucc_ne_last]

lemma norm_eq_abs_last {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (h : ∀ j : Fin n, x (Fin.castSucc j) = 0) : ‖x‖ = |x (Fin.last n)| := by
  conv_lhs => rw [eq_smul_single_last x h]
  simp [norm_smul]

/-- a point of the sphere whose first `n` coordinates vanish is a pole -/
lemma eq_N_or_eq_S {n : ℕ} (x : Sph n) (h : ∀ j : Fin n, x.1 (Fin.castSucc j) = 0) :
    x = N n ∨ x = S n := by
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  rw [norm_eq_abs_last x.1 h] at hx
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h1 | h1
  · left
    apply Subtype.ext
    rw [eq_smul_single_last x.1 h, h1, one_smul]
    rfl
  · right
    apply Subtype.ext
    rw [eq_smul_single_last x.1 h, h1, neg_one_smul]
    rfl

/-! ### The projection to the equatorial plane and the inclusion of the equator -/

/-- projection forgetting the last coordinate -/
def proj (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 fun j => x (Fin.castSucc j)
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

@[simp] lemma proj_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) (j : Fin (n + 1)) :
    proj n x j = x (Fin.castSucc j) := rfl

lemma continuous_proj (n : ℕ) : Continuous (proj n) :=
  (proj n).continuous_of_finiteDimensional

/-- inclusion of the equatorial plane, appending a zero last coordinate -/
def incl (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toFun y := WithLp.toLp 2 (Fin.snoc (fun j => y j) 0)
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_castSucc, Fin.snoc_last]

@[simp] lemma incl_apply_castSucc {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) :
    incl n y (Fin.castSucc j) = y j := by
  simp [incl, Fin.snoc_castSucc]

@[simp] lemma incl_apply_last {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    incl n y (Fin.last (n + 1)) = 0 := by
  simp [incl, Fin.snoc_last]

lemma continuous_incl (n : ℕ) : Continuous (incl n) :=
  (incl n).continuous_of_finiteDimensional

@[simp] lemma proj_incl {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    proj n (incl n y) = y := by
  ext j
  simp

lemma norm_incl {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) : ‖incl n y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp

lemma proj_eq_zero_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) :
    proj n x = 0 ↔ ∀ j : Fin (n + 1), x (Fin.castSucc j) = 0 := by
  constructor
  · intro h j
    rw [← proj_apply, h]
    rfl
  · intro h
    ext j
    simp [h j]

lemma proj_N (n : ℕ) : proj n (N (n + 1)).1 = 0 := by
  rw [proj_eq_zero_iff]
  intro j
  simp [Fin.castSucc_ne_last]

lemma proj_S (n : ℕ) : proj n (S (n + 1)).1 = 0 := by
  have h := proj_N n
  rw [N_val] at h
  rw [S_val, map_neg, h, neg_zero]

/-- a point of `Sph (n+1)` is off the poles iff its equatorial projection is nonzero -/
lemma proj_ne_zero_iff {n : ℕ} (x : Sph (n + 1)) :
    proj n x.1 ≠ 0 ↔ x ≠ N (n + 1) ∧ x ≠ S (n + 1) := by
  constructor
  · intro h
    refine ⟨fun hx => h ?_, fun hx => h ?_⟩
    · rw [hx]; exact proj_N n
    · rw [hx]; exact proj_S n
  · rintro ⟨h1, h2⟩ h
    rcases eq_N_or_eq_S x ((proj_eq_zero_iff _).1 h) with h' | h'
    · exact h1 h'
    · exact h2 h'

/-! ### The equator -/

/-- the complement of the two poles -/
abbrev equator (n : ℕ) : Set (Sph (n + 1)) := {N (n + 1)}ᶜ ∩ {S (n + 1)}ᶜ

lemma mem_equator_iff {n : ℕ} (x : Sph (n + 1)) :
    x ∈ equator n ↔ proj n x.1 ≠ 0 := by
  rw [proj_ne_zero_iff]
  simp [equator]

lemma proj_ne_zero {n : ℕ} (x : equator n) : proj n x.1.1 ≠ 0 :=
  (mem_equator_iff x.1).1 x.2

/-- radial projection of a vector with nonzero equatorial part lands in the equator -/
lemma radialProj_mem_equator {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 2))}
    (hv : proj n v ≠ 0) :
    (⟨radialProj v, radialProj_mem_sphere (fun h => hv (by rw [h, map_zero]))⟩ :
      Sph (n + 1)) ∈ equator n := by
  rw [mem_equator_iff]
  show proj n (‖v‖⁻¹ • v) ≠ 0
  rw [map_smul]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 fun h => hv (by rw [h, map_zero]))) hv

/-- the map from the complement of the poles to the equator -/
def toEquator {n : ℕ} (x : equator n) : Sph n :=
  ⟨radialProj (proj n x.1.1), radialProj_mem_sphere (proj_ne_zero x)⟩

lemma continuous_toEquator (n : ℕ) : Continuous (toEquator (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_radialProj_comp
    ((continuous_proj n).comp (continuous_subtype_val.comp continuous_subtype_val))
    fun x => proj_ne_zero x

/-- the inclusion of the equator -/
def ofEquator {n : ℕ} (y : Sph n) : equator n :=
  ⟨⟨incl n y.1, by
      rw [mem_sphere_zero_iff_norm, norm_incl]
      exact mem_sphere_zero_iff_norm.1 y.2⟩, by
    rw [mem_equator_iff]
    show proj n (incl n y.1) ≠ 0
    rw [proj_incl]
    intro h
    have := mem_sphere_zero_iff_norm.1 y.2
    rw [h, norm_zero] at this
    exact zero_ne_one this⟩

lemma continuous_ofEquator (n : ℕ) : Continuous (ofEquator (n := n)) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact (continuous_incl n).comp continuous_subtype_val

lemma toEquator_ofEquator {n : ℕ} (y : Sph n) : toEquator (ofEquator y) = y := by
  apply Subtype.ext
  show radialProj (proj n (incl n y.1)) = y.1
  rw [proj_incl]
  exact radialProj_of_norm_eq_one (mem_sphere_zero_iff_norm.1 y.2)

/-- the straight line from `x` to the inclusion of its equatorial projection -/
def line {n : ℕ} (t : ℝ) (x : equator n) : EuclideanSpace ℝ (Fin (n + 2)) :=
  (1 - t) • x.1.1 + t • incl n (radialProj (proj n x.1.1))

lemma proj_line {n : ℕ} (t : ℝ) (x : equator n) :
    proj n (line t x) = ((1 - t) + t * ‖proj n x.1.1‖⁻¹) • proj n x.1.1 := by
  simp only [line, map_add, map_smul, proj_incl, radialProj, smul_smul, add_smul]

lemma proj_line_ne_zero {n : ℕ} (t : I) (x : equator n) : proj n (line (t : ℝ) x) ≠ 0 := by
  rw [proj_line]
  refine smul_ne_zero ?_ (proj_ne_zero x)
  have hpos : 0 < ‖proj n x.1.1‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (proj_ne_zero x))
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  refine ne_of_gt ?_
  rcases eq_or_lt_of_le ht1 with h | h
  · rw [h]; simpa using hpos
  · have := mul_nonneg ht0 hpos.le
    linarith

lemma continuous_line (n : ℕ) : Continuous fun p : I × equator n => line (p.1 : ℝ) p.2 := by
  have h1 : Continuous fun p : I × equator n => p.2.1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous fun p : I × equator n => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub h2).smul h1).add
    (h2.smul ((continuous_incl n).comp (continuous_radialProj_comp ((continuous_proj n).comp h1)
      fun p => proj_ne_zero p.2)))

/-- the deformation of the complement of the poles onto the equator -/
def equatorHomotopy (n : ℕ) :
    ContinuousMap.Homotopy (ContinuousMap.id (equator n))
      ((⟨ofEquator, continuous_ofEquator n⟩ : C(Sph n, equator n)).comp
        ⟨toEquator, continuous_toEquator n⟩) where
  toFun p := ⟨_, radialProj_mem_equator (proj_line_ne_zero p.1 p.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_radialProj_comp (continuous_line n)
      fun p h => proj_line_ne_zero p.1 p.2 (by rw [h, map_zero])
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    show radialProj (line (0 : ℝ) x) = x.1.1
    simp only [line, sub_zero, one_smul, zero_smul, add_zero]
    exact radialProj_of_norm_eq_one (mem_sphere_zero_iff_norm.1 x.1.2)
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    show radialProj (line (1 : ℝ) x) = incl n (radialProj (proj n x.1.1))
    simp only [line, sub_self, zero_smul, one_smul, zero_add]
    apply radialProj_of_norm_eq_one
    rw [norm_incl]
    exact norm_radialProj (proj_ne_zero x)

/-- the complement of the poles in `Sph (n+1)` is homotopy equivalent to the equator `Sph n` -/
def equatorHomotopyEquiv (n : ℕ) :
    ↥(({N (n + 1)}ᶜ : Set (Sph (n + 1))) ∩ {S (n + 1)}ᶜ) ≃ₕ Sph n where
  toFun := ⟨toEquator, continuous_toEquator n⟩
  invFun := ⟨ofEquator, continuous_ofEquator n⟩
  left_inv := ⟨(equatorHomotopy n).symm⟩
  right_inv := by
    have : (⟨toEquator, continuous_toEquator n⟩ : C(equator n, Sph n)).comp
        ⟨ofEquator, continuous_ofEquator n⟩ = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => toEquator_ofEquator y
    rw [this]

@[simp] lemma equatorHomotopyEquiv_apply {n : ℕ} (x : equator n) :
    equatorHomotopyEquiv n x = toEquator x := rfl

@[simp] lemma equatorHomotopyEquiv_symm_apply {n : ℕ} (y : Sph n) :
    (equatorHomotopyEquiv n).symm y = ofEquator y := rfl

/-! ### Path connectedness -/

instance pathConnectedSpace_succ (n : ℕ) : PathConnectedSpace (Sph (n + 1)) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  refine isPathConnected_sphere ?_ 0 zero_le_one
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < n + 2)

theorem pathConnectedSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) : PathConnectedSpace (Sph n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  infer_instance

/-! ### The zero sphere -/

lemma eq_N_or_eq_S_zero (x : Sph 0) : x = N 0 ∨ x = S 0 :=
  eq_N_or_eq_S x (fun j => j.elim0)

@[simp] lemma N_zero_apply : (N 0).1 0 = 1 := by
  simp [Fin.last_zero]

@[simp] lemma S_zero_apply : (S 0).1 0 = -1 := by
  simp [Fin.last_zero]

/-- `Sph 0` is the two-point space `{1, -1}` -/
def sphere0Equiv : Sph 0 ≃ Fin 2 where
  toFun x := if 0 < x.1 0 then 0 else 1
  invFun i := if i = 0 then N 0 else S 0
  left_inv x := by
    rcases eq_N_or_eq_S_zero x with rfl | rfl <;> simp
  right_inv i := by
    fin_cases i <;> simp

instance : Finite (Sph 0) := Finite.of_equiv _ sphere0Equiv.symm

instance : DiscreteTopology (Sph 0) := inferInstance

instance : TotallyDisconnectedSpace (Sph 0) := inferInstance

/-- `Sph 0` is homeomorphic to the discrete two-point space -/
def sphere0 : Sph 0 ≃ₜ Fin 2 := sphere0Equiv.toHomeomorphOfDiscrete

/-- `Sph 0` is homeomorphic to the discrete two-point space, in any universe -/
def sphere0ULift : Sph 0 ≃ₜ ULift.{u} (Fin 2) := sphere0.trans Homeomorph.ulift.symm

end Sphere

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Spheres_SphereTopology

/-! ===== ported module `Submission.Homology.Spheres.SphereHomology` ===== -/
section Ported_Submission_Homology_Spheres_SphereHomology
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# The singular homology of spheres

We compute the singular homology of the spheres `Sph n = Metric.sphere (0 : ℝ^(n+1)) 1` by
Mayer–Vietoris induction, using reduced `H₀`.

## Contents

* `mvOpenδredIso`: the degree-one Mayer–Vietoris isomorphism with reduced `H₀`:
  for an open cover `X = U ∪ V` by contractible subsets, `H₁(X) ≅ H̃₀(U ∩ V)`.
* The sphere `Sⁿ` is placed in universe `u` as `SphU n := TopCat.of (ULift.{u} (Sph n))`, so
  that all statements are universe polymorphic (`R : ModuleCat.{u} ℤ`).  The cover by the
  complements of the poles, their contractibility and the homotopy equivalence of the
  intersection with `Sⁿ⁻¹` (`Submission.Homology.Spheres.SphereTopology`) are transported to `ULift`.
* `H_succ_iso : H_{k+2}(Sⁿ⁺¹) ≅ H_{k+1}(Sⁿ)`, `H1_succ_iso : H₁(Sⁿ⁺¹) ≅ H̃₀(Sⁿ)`.
* The main results `isZero_H_sphere` (`H_k(Sⁿ) = 0` for `k ∉ {0, n}`), `H_sphere_self_iso`
  (`H_n(Sⁿ) ≅ R` for `n ≥ 1`), `H0_sphere_succ_iso` (`H₀(Sⁿ) ≅ R` for `n ≥ 1`),
  `isZero_Hred₀_sphere_succ` (`H̃₀(Sⁿ) = 0` for `n ≥ 1`), `Hred₀_sphere_zero`
  (`H̃₀(S⁰) ≅ R`), `H0_sphere_zero` (`H₀(S⁰) ≅ R ⊞ R`, from the general splitting
  `H0IsoHred₀Biprod : H₀(X) ≅ H̃₀(X) ⊞ R` for nonempty `X`), `isZero_H_sphere_zero`
  (`H_k(S⁰) = 0` for `k ≠ 0`), packaged in `homology_sphere`.
* Versions for the project's sphere type `Sph n` itself (universe `0`) and for any space
  `M : Type u` homotopy equivalent to `Sph n` (`homologyIsoSphere`).
-/

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open scoped ContinuousMap

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

/-! ### Mayer–Vietoris in degree one with reduced `H₀` -/

section MVone

variable {X : TopCat.{u}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- `x ↦ (x, -x)` -/
abbrev antiDiag : R ⟶ R ⊞ R := biprod.lift (𝟙 R) (-𝟙 R)

instance mono_antiDiag : Mono (antiDiag R) :=
  mono_of_mono_fac (biprod.lift_fst (𝟙 R) (-𝟙 R))

/-- compatibility of the first Mayer–Vietoris map with the augmentations -/
lemma mvOpenLift_comp_biprodMap_ε :
    mvOpenLift R X U V 0 ≫ biprod.map (ε R (TopCat.of U)) (ε R (TopCat.of V)) =
      ε R (TopCat.of (U ∩ V : Set X)) ≫ antiDiag R := by
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.map_fst, ← Category.assoc, mvOpenLift_fst, Category.assoc,
      biprod.lift_fst, Category.comp_id]
    exact ε_natural' R _
  · rw [Category.assoc, biprod.map_snd, ← Category.assoc, mvOpenLift_snd, Category.assoc,
      biprod.lift_snd, Preadditive.comp_neg, Category.comp_id]
    exact (Preadditive.neg_comp _ _).trans (congrArg Neg.neg (ε_natural' R _))

@[simp]
lemma mvOpenδ_comp_ε :
    mvOpenδ R hU hV hUV 0 ≫ ε R (TopCat.of (U ∩ V : Set X)) = 0 := by
  have h1 : ε R (TopCat.of (U ∩ V : Set X)) =
      (ε R (TopCat.of (U ∩ V : Set X)) ≫ antiDiag R) ≫ biprod.fst := by
    rw [Category.assoc, biprod.lift_fst, Category.comp_id]
  rw [h1, ← mvOpenLift_comp_biprodMap_ε, ← Category.assoc, ← Category.assoc,
    mvOpenδ_mvOpenLift, zero_comp, zero_comp]

/-- the Mayer–Vietoris connecting morphism `H₁(X) ⟶ H̃₀(U ∩ V)` -/
def mvOpenδred : H R X 1 ⟶ Hred₀ R (TopCat.of (U ∩ V : Set X)) :=
  kernel.lift _ (mvOpenδ R hU hV hUV 0) (mvOpenδ_comp_ε R hU hV hUV)

@[simp]
lemma mvOpenδred_ι :
    mvOpenδred R hU hV hUV ≫ Hred₀ι R (TopCat.of (U ∩ V : Set X)) = mvOpenδ R hU hV hUV 0 :=
  kernel.lift_ι _ _ _

/-- if `H₁(U) = H₁(V) = 0`, then `H₁(X) ⟶ H̃₀(U ∩ V)` is a monomorphism -/
theorem mono_mvOpenδred (hU' : IsZero (H R (TopCat.of U) 1)) (hV' : IsZero (H R (TopCat.of V) 1)) :
    Mono (mvOpenδred R hU hV hUV) :=
  haveI := mono_mvOpenδ R hU hV hUV 0 hU' hV'
  mono_of_mono_fac (mvOpenδred_ι R hU hV hUV)

/-- if the augmentations of `U` and `V` are isomorphisms (e.g. `U`, `V` path connected), then
`H₁(X) ⟶ H̃₀(U ∩ V)` is an epimorphism -/
theorem epi_mvOpenδred [IsIso (ε R (TopCat.of U))] [IsIso (ε R (TopCat.of V))] :
    Epi (mvOpenδred R hU hV hUV) := by
  have hex := exact_kernelLift₂₃ (mayerVietoris_exact₁ R hU hV hUV 0)
    (ε R (TopCat.of (U ∩ V : Set X))) (biprod.map (ε R (TopCat.of U)) (ε R (TopCat.of V)))
    (antiDiag R) (mvOpenLift_comp_biprodMap_ε R)
  have hz : IsZero (kernel (biprod.map (ε R (TopCat.of U)) (ε R (TopCat.of V)))) := by
    have : IsIso (biprod.map (ε R (TopCat.of U)) (ε R (TopCat.of V))) :=
      inferInstanceAs
        (IsIso (biprod.mapIso (asIso (ε R (TopCat.of U))) (asIso (ε R (TopCat.of V)))).hom)
    exact (isZero_zero _).of_iso (kernel.ofMono _)
  exact hex.epi_f (hz.eq_zero_of_tgt _)

/-- for an open cover by contractible subsets, `H₁(X) ⟶ H̃₀(U ∩ V)` is an isomorphism -/
theorem isIso_mvOpenδred [ContractibleSpace U] [ContractibleSpace V] :
    IsIso (mvOpenδred R hU hV hUV) :=
  haveI := mono_mvOpenδred R hU hV hUV (isZero_of_contractible R U 1 one_ne_zero)
    (isZero_of_contractible R V 1 one_ne_zero)
  haveI := epi_mvOpenδred R hU hV hUV
  isIso_of_mono_of_epi _

/-- **Mayer–Vietoris in degree one**: for an open cover `X = U ∪ V` by contractible subsets,
`H₁(X) ≅ H̃₀(U ∩ V)`. -/
def mvOpenδredIso [ContractibleSpace U] [ContractibleSpace V] :
    H R X 1 ≅ Hred₀ R (TopCat.of (U ∩ V : Set X)) :=
  @asIso _ _ _ _ _ (isIso_mvOpenδred R hU hV hUV)

end MVone

/-! ### `H₀(X) ≅ H̃₀(X) ⊞ R` for nonempty `X` -/

section split

variable (X : TopCat.{u})

/-- the short complex `H̃₀(X) ⟶ H₀(X) ⟶ R` -/
abbrev εShortComplex : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk (Hred₀ι R X) (ε R X) (Hred₀ι_ε R X)

lemma εShortComplex_exact : (εShortComplex R X).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (ε R X))

variable [Nonempty X]

/-- the map from a point to `X` -/
def ptMap : TopCat.of PUnit.{u + 1} ⟶ X :=
  TopCat.ofHom ⟨fun _ => Classical.arbitrary X, continuous_const⟩

instance isIso_ε_pt : IsIso (ε R (TopCat.of PUnit.{u + 1})) :=
  isIso_ε_of_contractible R PUnit.{u + 1}

/-- a section of the augmentation `ε : H₀(X) ⟶ R` -/
def εSection : R ⟶ H R X 0 := inv (ε R (TopCat.of PUnit.{u + 1})) ≫ Hmap R (ptMap X) 0

@[simp]
lemma εSection_ε : εSection R X ≫ ε R X = 𝟙 R := by
  rw [εSection, Category.assoc, ε_natural, IsIso.inv_hom_id]

/-- the augmentation sequence splits -/
def εSplitting : (εShortComplex R X).Splitting :=
  ShortComplex.Splitting.ofExactOfSection _ (εShortComplex_exact R X) (εSection R X)
    (εSection_ε R X) (inferInstance : Mono (Hred₀ι R X))

/-- for nonempty `X`, `H₀(X) ≅ H̃₀(X) ⊞ R` -/
def H0IsoHred₀Biprod : H R X 0 ≅ Hred₀ R X ⊞ R :=
  (εSplitting R X).isoBinaryBiproduct

lemma H0IsoHred₀Biprod_hom_snd : (H0IsoHred₀Biprod R X).hom ≫ biprod.snd = ε R X :=
  biprod.lift_snd _ _

lemma inl_H0IsoHred₀Biprod_inv : biprod.inl ≫ (H0IsoHred₀Biprod R X).inv = Hred₀ι R X :=
  biprod.inl_desc _ _

end split

/-! ### Spheres in universe `u` -/

namespace Sphere

/-- the sphere `Sⁿ` lifted to universe `u`, as an object of `TopCat.{u}` -/
abbrev SphU (n : ℕ) : TopCat.{u} := TopCat.of (ULift.{u} (Sph n))

/-- a subset of `Y` and its preimage in `ULift Y` are homeomorphic -/
def uliftSetHomeomorph {Y : Type} [TopologicalSpace Y] (A : Set Y) :
    ↥(ULift.down ⁻¹' A : Set (ULift.{u} Y)) ≃ₜ ↥A :=
  Homeomorph.ulift.sets rfl

/-- the complement of the north pole, in `ULift (Sph n)` -/
abbrev NU (n : ℕ) : Set (ULift.{u} (Sph n)) := ULift.down ⁻¹' {N n}ᶜ

/-- the complement of the south pole, in `ULift (Sph n)` -/
abbrev SU (n : ℕ) : Set (ULift.{u} (Sph n)) := ULift.down ⁻¹' {S n}ᶜ

lemma isOpen_NU (n : ℕ) : IsOpen (NU.{u} n) :=
  (isOpen_compl_singleton (N n)).preimage continuous_uliftDown

lemma isOpen_SU (n : ℕ) : IsOpen (SU.{u} n) :=
  (isOpen_compl_singleton (S n)).preimage continuous_uliftDown

lemma coverU (n : ℕ) : NU.{u} n ∪ SU.{u} n = Set.univ := by
  rw [← Set.preimage_union, cover, Set.preimage_univ]

instance contractibleSpace_NU (n : ℕ) : ContractibleSpace (NU.{u} n) :=
  (uliftSetHomeomorph _).contractibleSpace

instance contractibleSpace_SU (n : ℕ) : ContractibleSpace (SU.{u} n) :=
  (uliftSetHomeomorph _).contractibleSpace

/-- the complement of the poles in `ULift (Sph (n+1))` is homotopy equivalent to
`ULift (Sph n)` -/
def equatorU (n : ℕ) : ↥(NU.{u} (n + 1) ∩ SU.{u} (n + 1)) ≃ₕ ULift.{u} (Sph n) :=
  (uliftSetHomeomorph (({N (n + 1)}ᶜ : Set (Sph (n + 1))) ∩ {S (n + 1)}ᶜ)).toHomotopyEquiv.trans
    ((equatorHomotopyEquiv n).trans Homeomorph.ulift.symm.toHomotopyEquiv)

instance pathConnectedSpace_ulift_succ (n : ℕ) : PathConnectedSpace (ULift.{u} (Sph (n + 1))) :=
  Homeomorph.ulift.symm.pathConnectedSpace

instance totallyDisconnectedSpace_ulift_zero : TotallyDisconnectedSpace (ULift.{u} (Sph 0)) :=
  inferInstance

/-! ### The zero sphere -/

theorem isZero_H_sphere_zero (k : ℕ) (hk : k ≠ 0) : IsZero (H R (SphU.{u} 0) k) :=
  isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ k R (SphU.{u} 0) hk

/-- `H̃₀(S⁰) ≅ R` -/
def Hred₀_sphere_zero : Hred₀ R (SphU.{u} 0) ≅ R :=
  Hred₀IsoOfTwoPoints R (SphU.{u} 0) ⟨N 0⟩ ⟨S 0⟩
    (fun h => N_ne_S 0 (congrArg ULift.down h))
    (fun z => by
      rcases eq_N_or_eq_S_zero z.down with h | h
      · exact Or.inl (ULift.ext _ _ h)
      · exact Or.inr (ULift.ext _ _ h))

instance nonempty_ulift_sphere (n : ℕ) : Nonempty (ULift.{u} (Sph n)) := ⟨⟨N n⟩⟩

/-- `H₀(S⁰) ≅ R ⊞ R` -/
def H0_sphere_zero : H R (SphU.{u} 0) 0 ≅ R ⊞ R :=
  H0IsoHred₀Biprod R (SphU.{u} 0) ≪≫ biprod.mapIso (Hred₀_sphere_zero R) (Iso.refl R)

/-! ### The inductive step -/

/-- `H_{k+2}(Sⁿ⁺¹) ≅ H_{k+1}(Sⁿ)` -/
def H_succ_iso (n k : ℕ) : H R (SphU.{u} (n + 1)) (k + 2) ≅ H R (SphU.{u} n) (k + 1) :=
  mvOpenδIso_of_contractible R (isOpen_NU (n + 1)) (isOpen_SU (n + 1)) (coverU (n + 1))
    (k + 1) k.succ_ne_zero ≪≫ homologyIso R (equatorU n) (k + 1)

/-- `H₁(Sⁿ⁺¹) ≅ H̃₀(Sⁿ)` -/
def H1_succ_iso (n : ℕ) : H R (SphU.{u} (n + 1)) 1 ≅ Hred₀ R (SphU.{u} n) :=
  mvOpenδredIso R (isOpen_NU (n + 1)) (isOpen_SU (n + 1)) (coverU (n + 1)) ≪≫
    Hred₀Iso R (equatorU n)

theorem isZero_Hred₀_sphere_succ (n : ℕ) : IsZero (Hred₀ R (SphU.{u} (n + 1))) :=
  isZero_Hred₀_of_pathConnected R (SphU.{u} (n + 1))

instance isIso_ε_sphere_succ (n : ℕ) : IsIso (ε R (SphU.{u} (n + 1))) :=
  isIso_ε_of_pathConnected R (SphU.{u} (n + 1))

/-- `H₀(Sⁿ⁺¹) ≅ R` -/
def H0_sphere_succ_iso (n : ℕ) : H R (SphU.{u} (n + 1)) 0 ≅ R :=
  asIso (ε R (SphU.{u} (n + 1)))

/-! ### The induction -/

theorem homology_sphere_aux (n : ℕ) :
    (∀ k, k ≠ n → k ≠ 0 → IsZero (H R (SphU.{u} n) k)) ∧
      (n ≠ 0 → Nonempty (H R (SphU.{u} n) n ≅ R)) := by
  induction n with
  | zero => exact ⟨fun k _ hk => isZero_H_sphere_zero R k hk, fun h => absurd rfl h⟩
  | succ n ih =>
    refine ⟨fun k hk hk0 => ?_, fun _ => ?_⟩
    · obtain _ | _ | k := k
      · exact absurd rfl hk0
      · have hn : n ≠ 0 := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have e := H1_succ_iso R (m + 1)
        exact (isZero_Hred₀_sphere_succ R m).of_iso e
      · have e := H_succ_iso R n k
        exact (ih.1 (k + 1) (by omega) (by omega)).of_iso e
    · obtain _ | n := n
      · exact ⟨H1_succ_iso R 0 ≪≫ Hred₀_sphere_zero R⟩
      · obtain ⟨e⟩ := ih.2 n.succ_ne_zero
        exact ⟨H_succ_iso R (n + 1) n ≪≫ e⟩

/-- `H_k(Sⁿ) = 0` for `k ∉ {0, n}` -/
theorem isZero_H_sphere (n k : ℕ) (hk : k ≠ n) (hk0 : k ≠ 0) : IsZero (H R (SphU.{u} n) k) :=
  (homology_sphere_aux R n).1 k hk hk0

/-- `H_n(Sⁿ) ≅ R` for `n ≥ 1` -/
def H_sphere_self_iso (n : ℕ) (hn : n ≠ 0) : H R (SphU.{u} n) n ≅ R :=
  Classical.choice ((homology_sphere_aux R n).2 hn)

/-- `H₀(Sⁿ) ≅ R` for `n ≥ 1` -/
def H0_sphere_iso (n : ℕ) (hn : n ≠ 0) : H R (SphU.{u} n) 0 ≅ R :=
  match n, hn with
  | m + 1, _ => H0_sphere_succ_iso R m

theorem isZero_Hred₀_sphere (n : ℕ) (hn : n ≠ 0) : IsZero (Hred₀ R (SphU.{u} n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact isZero_Hred₀_sphere_succ R m

/-- **The homology of spheres.** For `Sⁿ = Metric.sphere (0 : ℝ^(n+1)) 1` (lifted to universe
`u`) and any coefficient object `R`:
`H_n(Sⁿ) ≅ R` for `n ≥ 1`, `H_k(Sⁿ) = 0` for `k ∉ {0, n}`, `H₀(Sⁿ) ≅ R` for `n ≥ 1`,
`H̃₀(S⁰) ≅ R`, `H₀(S⁰) ≅ R ⊞ R` and `H̃₀(Sⁿ) = 0` for `n ≥ 1`. -/
theorem homology_sphere (n k : ℕ) :
    (k = n → n ≠ 0 → Nonempty (H R (SphU.{u} n) k ≅ R)) ∧
      (k ≠ n → k ≠ 0 → IsZero (H R (SphU.{u} n) k)) ∧
      (n ≠ 0 → Nonempty (H R (SphU.{u} n) 0 ≅ R)) ∧
      (n = 0 → Nonempty (Hred₀ R (SphU.{u} 0) ≅ R)) ∧
      (n = 0 → Nonempty (H R (SphU.{u} 0) 0 ≅ R ⊞ R)) ∧
      (n ≠ 0 → IsZero (Hred₀ R (SphU.{u} n))) :=
  ⟨fun hk hn => by subst hk; exact ⟨H_sphere_self_iso R k hn⟩, isZero_H_sphere R n k,
    fun hn => ⟨H0_sphere_iso R n hn⟩, fun _ => ⟨Hred₀_sphere_zero R⟩, fun _ => ⟨H0_sphere_zero R⟩,
    isZero_Hred₀_sphere R n⟩

/-! ### Spaces homotopy equivalent to a sphere -/

/-- a space `M : Type u` homotopy equivalent to `Sⁿ` has the homology of `SphU n` -/
def homologyIsoSphere {M : Type u} [TopologicalSpace M] {n : ℕ} (e : M ≃ₕ Sph n) (k : ℕ) :
    H R (TopCat.of M) k ≅ H R (SphU.{u} n) k :=
  homologyIso R (e.trans Homeomorph.ulift.symm.toHomotopyEquiv) k

/-- reduced version of `homologyIsoSphere` -/
def Hred₀IsoSphere {M : Type u} [TopologicalSpace M] {n : ℕ} (e : M ≃ₕ Sph n) :
    Hred₀ R (TopCat.of M) ≅ Hred₀ R (SphU.{u} n) :=
  Hred₀Iso R (e.trans Homeomorph.ulift.symm.toHomotopyEquiv)

theorem isZero_H_of_homotopyEquiv_sphere {M : Type u} [TopologicalSpace M] {n : ℕ}
    (e : M ≃ₕ Sph n) (k : ℕ) (hk : k ≠ n) (hk0 : k ≠ 0) : IsZero (H R (TopCat.of M) k) :=
  (isZero_H_sphere R n k hk hk0).of_iso (homologyIsoSphere R e k)

/-- `H_n(M) ≅ R` for `M ≃ₕ Sⁿ`, `n ≥ 1` -/
def H_self_iso_of_homotopyEquiv_sphere {M : Type u} [TopologicalSpace M] {n : ℕ}
    (e : M ≃ₕ Sph n) (hn : n ≠ 0) : H R (TopCat.of M) n ≅ R :=
  homologyIsoSphere R e n ≪≫ H_sphere_self_iso R n hn

/-- `H₀(M) ≅ R` for `M ≃ₕ Sⁿ`, `n ≥ 1` -/
def H0_iso_of_homotopyEquiv_sphere {M : Type u} [TopologicalSpace M] {n : ℕ}
    (e : M ≃ₕ Sph n) (hn : n ≠ 0) : H R (TopCat.of M) 0 ≅ R :=
  homologyIsoSphere R e 0 ≪≫ H0_sphere_iso R n hn

theorem isZero_Hred₀_of_homotopyEquiv_sphere {M : Type u} [TopologicalSpace M] {n : ℕ}
    (e : M ≃ₕ Sph n) (hn : n ≠ 0) : IsZero (Hred₀ R (TopCat.of M)) :=
  (isZero_Hred₀_sphere R n hn).of_iso (Hred₀IsoSphere R e)

/-- `H̃₀(M) ≅ R` for `M ≃ₕ S⁰` -/
def Hred₀_iso_of_homotopyEquiv_sphere_zero {M : Type u} [TopologicalSpace M]
    (e : M ≃ₕ Sph 0) : Hred₀ R (TopCat.of M) ≅ R :=
  Hred₀IsoSphere R e ≪≫ Hred₀_sphere_zero R

/-- `H₀(M) ≅ R ⊞ R` for `M ≃ₕ S⁰` -/
def H0_iso_of_homotopyEquiv_sphere_zero {M : Type u} [TopologicalSpace M]
    (e : M ≃ₕ Sph 0) : H R (TopCat.of M) 0 ≅ R ⊞ R :=
  homologyIsoSphere R e 0 ≪≫ H0_sphere_zero R

/-! ### The project's sphere type itself (universe `0`) -/

section univZero

variable (R₀ : ModuleCat.{0} ℤ)

/-- `H_k(Sph n) ≅ H_k(SphU n)` in universe `0` -/
def HSphIso (n k : ℕ) : H R₀ (TopCat.of (Sph n)) k ≅ H R₀ (SphU.{0} n) k :=
  homologyIsoSphere R₀ (ContinuousMap.HomotopyEquiv.refl (Sph n)) k

theorem isZero_H_Sph (n k : ℕ) (hk : k ≠ n) (hk0 : k ≠ 0) :
    IsZero (H R₀ (TopCat.of (Sph n)) k) :=
  isZero_H_of_homotopyEquiv_sphere R₀ (ContinuousMap.HomotopyEquiv.refl (Sph n)) k hk hk0

/-- `H_n(Sph n) ≅ R` for `n ≥ 1` -/
def H_Sph_self_iso (n : ℕ) (hn : n ≠ 0) : H R₀ (TopCat.of (Sph n)) n ≅ R₀ :=
  H_self_iso_of_homotopyEquiv_sphere R₀ (ContinuousMap.HomotopyEquiv.refl (Sph n)) hn

/-- `H₀(Sph n) ≅ R` for `n ≥ 1` -/
def H0_Sph_iso (n : ℕ) (hn : n ≠ 0) : H R₀ (TopCat.of (Sph n)) 0 ≅ R₀ :=
  H0_iso_of_homotopyEquiv_sphere R₀ (ContinuousMap.HomotopyEquiv.refl (Sph n)) hn

theorem isZero_Hred₀_Sph (n : ℕ) (hn : n ≠ 0) : IsZero (Hred₀ R₀ (TopCat.of (Sph n))) :=
  isZero_Hred₀_of_homotopyEquiv_sphere R₀ (ContinuousMap.HomotopyEquiv.refl (Sph n)) hn

/-- `H̃₀(Sph 0) ≅ R` -/
def Hred₀_Sph_zero : Hred₀ R₀ (TopCat.of (Sph 0)) ≅ R₀ :=
  Hred₀_iso_of_homotopyEquiv_sphere_zero R₀ (ContinuousMap.HomotopyEquiv.refl (Sph 0))

/-- `H₀(Sph 0) ≅ R ⊞ R` -/
def H0_Sph_zero : H R₀ (TopCat.of (Sph 0)) 0 ≅ R₀ ⊞ R₀ :=
  H0_iso_of_homotopyEquiv_sphere_zero R₀ (ContinuousMap.HomotopyEquiv.refl (Sph 0))

/-- `H_n(Sⁿ; ℤ) ≅ ℤ` for `n ≥ 1`, with the default integral coefficients -/
def H_Sph_self_iso_Z (n : ℕ) (hn : n ≠ 0) : H Z (TopCat.of (Sph n)) n ≅ Z :=
  H_Sph_self_iso Z n hn

end univZero

end Sphere

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Spheres_SphereHomology

/-! ===== ported module `Submission.Morse.Defs` ===== -/
section Ported_Submission_Morse_Defs
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Morse-theoretic vocabulary in strip form

We follow the *strip convention*: instead of a cobordism triad `(W; V₀, V₁)` we work with a
smooth function `f : M → ℝ` on a boundaryless manifold `M` and two regular values `a < b`;
the cobordism is the strip `f ⁻¹' (Set.Icc a b)`, its ends are the level sets `f ⁻¹' {a}` and
`f ⁻¹' {b}`, and "`W` is a product cobordism" means that some diffeomorphism of `M` carries the
sublevel set `f ⁻¹' (Set.Iic a)` onto `f ⁻¹' (Set.Iic b)`.  This is exactly the convention of
the sorry-free Morse theory in the `DifferentialGeometry` dependency
(`DifferentialGeometry.Topology.Morse`), whose definitions `IsCriticalPointAt`,
`chartHessianAt` and `IsNondegenerateCriticalPointAt` we mirror here at arbitrary universe
levels (the dependency fixes `Type`).

* `IsCriticalPt I f x` : `mfderiv I 𝓘(ℝ, ℝ) f x = 0`.
* `hessianAt I f p` : the Hessian quadratic form of `f` at `p` computed in the chart
  `extChartAt I p`; at a critical point it is independent of the chart.
* `IsNondegenerateCriticalPt`, `morseIndex` : nondegeneracy and the Morse index (number of
  negative eigenvalues).
* `MorseStrip I f a b` : `f` is a Morse function on the strip between the regular values `a < b`.
* `ModifiedWithin f a b g` : `g` agrees with `f` outside the open strip and maps the open strip
  into `Set.Ioo a b`, so that `f` and `g` have the same sublevel sets at `a` and `b`.
* `IsSelfIndexing I f a b` : critical values are ordered by index (Milnor, *Lectures on the
  h-cobordism theorem*, Definition 4.9 in a slightly weaker form).
* `IsHomotopyEquivInclusion A B` : the inclusion `A ↪ B` is a homotopy equivalence.
-/

namespace PoincareHighDim

open scoped Manifold ContDiff ContinuousMap
open Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `x` is a critical point of `f`. Definitionally the same as
`DifferentialGeometry.Topology.Morse.IsCriticalPointAt`. -/
def IsCriticalPt (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) : Prop :=
  mfderiv I 𝓘(ℝ, ℝ) f x = 0

/-- The bilinear second derivative of `g : E → ℝ` at `y`. -/
def chartHessianBilinAt (g : E → ℝ) (y : E) : LinearMap.BilinForm ℝ E where
  toFun := fun x => (fderiv ℝ (fderiv ℝ g) y x).toLinearMap
  map_add' := by
    intro x y
    ext z
    simp
  map_smul' := by
    intro a x
    ext z
    simp

/-- The Hessian quadratic form of `g : E → ℝ` at `y`. -/
def chartHessianAt (g : E → ℝ) (y : E) : QuadraticForm ℝ E :=
  (chartHessianBilinAt g y).toQuadraticMap

/-- The Hessian of `f : M → ℝ` at `p`, computed in the preferred chart `extChartAt I p`. -/
def hessianAt (I : ModelWithCorners ℝ E H) (f : M → ℝ) (p : M) : QuadraticForm ℝ E :=
  chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)

/-- `p` is a nondegenerate critical point of `f`: the derivative vanishes and the Hessian in the
preferred chart is a nondegenerate quadratic form. Definitionally the same as
`DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt`. -/
def IsNondegenerateCriticalPt (I : ModelWithCorners ℝ E H) (f : M → ℝ) (p : M) : Prop :=
  IsCriticalPt I f p ∧ (QuadraticMap.associated (R := ℝ) (hessianAt I f p)).SeparatingLeft

/-- The Morse index of `f` at `p`: the number of negative eigenvalues of the Hessian in the
preferred chart. -/
def morseIndex (I : ModelWithCorners ℝ E H) (f : M → ℝ) (p : M) : ℕ :=
  sigNeg (hessianAt I f p)

/-- `f` is a Morse function on the strip between the regular values `a < b`: it is smooth, the
strip is compact, `a` and `b` are regular values, and every critical point inside the open strip
is nondegenerate. -/
structure MorseStrip (I : ModelWithCorners ℝ E H) (f : M → ℝ) (a b : ℝ) : Prop where
  smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  lt : a < b
  compact : IsCompact (f ⁻¹' Icc a b)
  regular : ∀ x, f x = a ∨ f x = b → ¬ IsCriticalPt I f x
  nondegenerate : ∀ x, f x ∈ Ioo a b → IsCriticalPt I f x → IsNondegenerateCriticalPt I f x

/-- `g` is a modification of `f` supported in the open strip `f ⁻¹' (Set.Ioo a b)`: it agrees
with `f` off the open strip and maps the open strip into `Set.Ioo a b`. Consequently `f` and `g`
have the same strip, the same level sets at `a` and `b`, and the same sublevel sets at `a` and
`b` (see `ModifiedWithin.preimage_Icc` and friends). -/
structure ModifiedWithin (f : M → ℝ) (a b : ℝ) (g : M → ℝ) : Prop where
  eqOn : EqOn g f (f ⁻¹' Ioo a b)ᶜ
  mapsTo : MapsTo g (f ⁻¹' Ioo a b) (Ioo a b)

/-- A Morse function on a strip is *self-indexing* if critical points of smaller index have
smaller critical values. (Milnor's normalisation `f p = index p` is a further rescaling.) -/
def IsSelfIndexing (I : ModelWithCorners ℝ E H) (f : M → ℝ) (a b : ℝ) : Prop :=
  ∀ p q, f p ∈ Ioo a b → f q ∈ Ioo a b → IsCriticalPt I f p → IsCriticalPt I f q →
    morseIndex I f p < morseIndex I f q → f p < f q

/-- The inclusion of `A` into `B` is a homotopy equivalence. -/
def IsHomotopyEquivInclusion {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ e : A ≃ₕ B, ∀ x : A, (e x : X) = x

namespace ModifiedWithin

variable {f g : M → ℝ} {a b : ℝ}

-- The lemmas below are pure set theory and do not use the topology of `M`.
omit [TopologicalSpace M]

theorem refl (f : M → ℝ) (a b : ℝ) : ModifiedWithin f a b f :=
  ⟨fun _ _ => rfl, fun _ hx => hx⟩

theorem preimage_Ioo (h : ModifiedWithin f a b g) : g ⁻¹' Ioo a b = f ⁻¹' Ioo a b := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · exact ⟨fun _ => hx, fun _ => h.mapsTo hx⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem preimage_Icc (h : ModifiedWithin f a b g) : g ⁻¹' Icc a b = f ⁻¹' Icc a b := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · have hg := h.mapsTo hx
    exact ⟨fun _ => Ioo_subset_Icc_self hx, fun _ => Ioo_subset_Icc_self hg⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem preimage_singleton_left (h : ModifiedWithin f a b g) : g ⁻¹' {a} = f ⁻¹' {a} := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · have hg := h.mapsTo hx
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h' => (hg.1.ne' h').elim, fun h' => (hx.1.ne' h').elim⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem preimage_singleton_right (h : ModifiedWithin f a b g) : g ⁻¹' {b} = f ⁻¹' {b} := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · have hg := h.mapsTo hx
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h' => (hg.2.ne h').elim, fun h' => (hx.2.ne h').elim⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem preimage_Iic_left (h : ModifiedWithin f a b g) : g ⁻¹' Iic a = f ⁻¹' Iic a := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · have hg := h.mapsTo hx
    simp only [mem_preimage, mem_Iic]
    exact ⟨fun h' => absurd h' (not_le.mpr hg.1), fun h' => absurd h' (not_le.mpr hx.1)⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem preimage_Iic_right (h : ModifiedWithin f a b g) : g ⁻¹' Iic b = f ⁻¹' Iic b := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · have hg := h.mapsTo hx
    simp only [mem_preimage, mem_Iic]
    exact ⟨fun _ => hx.2.le, fun _ => hg.2.le⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem trans {k : M → ℝ} (h₁ : ModifiedWithin f a b g) (h₂ : ModifiedWithin g a b k) :
    ModifiedWithin f a b k := by
  refine ⟨fun x hx => ?_, fun x hx => h₂.mapsTo (h₁.mapsTo hx)⟩
  have hx' : x ∈ (g ⁻¹' Ioo a b)ᶜ := by
    rw [h₁.preimage_Ioo]
    exact hx
  exact (h₂.eqOn hx').trans (h₁.eqOn hx)

end ModifiedWithin

/-- The inclusion of a set into itself is a homotopy equivalence. -/
theorem isHomotopyEquivInclusion_refl {X : Type*} [TopologicalSpace X] (A : Set X) :
    IsHomotopyEquivInclusion A A :=
  ⟨ContinuousMap.HomotopyEquiv.refl A, fun _ => rfl⟩

theorem IsHomotopyEquivInclusion.subset {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : IsHomotopyEquivInclusion A B) : A ⊆ B := by
  obtain ⟨e, he⟩ := h
  intro x hx
  have hmem : ((e ⟨x, hx⟩ : B) : X) ∈ B := (e ⟨x, hx⟩).2
  rwa [he ⟨x, hx⟩] at hmem

end

end PoincareHighDim
end Ported_Submission_Morse_Defs

/-! ===== ported module `Submission.Homology.Relative.PairVanishing` ===== -/
section Ported_Submission_Homology_Relative_PairVanishing
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Vanishing of the relative homology of a pair

The h-cobordism theorem (Milnor, *Lectures on the h-cobordism theorem*, Theorems 7.8 and 9.1)
takes as hypothesis the vanishing of the relative integral homology `H_*(W, V₀; ℤ)` of the
cobordism relative to its lower end.  We package this hypothesis as

* `RelHomologyVanishes X A` : `H_n(X, A; ℤ) = 0` for every `n`, where `A : Set X` and the
  homology is the singular homology of the pair of `Submission.Homology.SingularPair` with
  the coefficient object `SingularPair.Z` (the integers, lifted to the universe of `X`);

and we prove the one implication needed to keep the earlier, homotopy-theoretic form of the
theorem available:

* `IsHomotopyEquivInclusion.relHomologyVanishes` : if the inclusion `A ↪ B` is a homotopy
  equivalence then `H_*(B, A; ℤ) = 0`, where `A` is regarded as the subset
  `Subtype.val ⁻¹' A` of the subtype `B`.  The proof is the standard long exact sequence
  argument: the inclusion induces isomorphisms in absolute homology, so the maps
  `H_n(B) → H_n(B, A)` and `H_{n+1}(B, A) → H_n(A)` are both zero, and `H_{n+1}(B, A)` sits
  between them in the exact sequence; in degree `0` the map `H_0(B) → H_0(B, A)` is
  surjective and zero.

The converse (Whitehead's theorem, under simple connectivity) is not needed by the project.
-/

open CategoryTheory Limits
open scoped ContinuousMap

noncomputable section

universe u

namespace PoincareHighDim

open SingularPair

/-- `H_n(X, A; ℤ) = 0` for every `n`: the relative singular homology of the pair `(X, A)` with
integer coefficients vanishes in all degrees. -/
def RelHomologyVanishes (X : Type u) [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ n, IsZero (Hrel Z (TopCat.of X) A n)

/-- Transport of `RelHomologyVanishes` along equalities of the ambient subset and the subset,
in the form used for strips `(W, V₀)` of a smooth function. -/
theorem RelHomologyVanishes.congr {X : Type u} [TopologicalSpace X] {B B' A A' : Set X}
    (hB : B = B') (hA : A = A') (h : RelHomologyVanishes B (Subtype.val ⁻¹' A)) :
    RelHomologyVanishes B' (Subtype.val ⁻¹' A') := by
  subst hB hA
  exact h

/-- For `A ⊆ B`, the subset `Subtype.val ⁻¹' A` of the subtype `B` is homeomorphic to `A`. -/
def homeomorphPreimageVal {X : Type u} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) :
    (Subtype.val ⁻¹' A : Set B) ≃ₜ A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hAB y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- If the inclusion `A ↪ B` is a homotopy equivalence then `H_*(B, A; ℤ) = 0`. -/
theorem IsHomotopyEquivInclusion.relHomologyVanishes {X : Type u} [TopologicalSpace X]
    {A B : Set X} (h : IsHomotopyEquivInclusion A B) :
    RelHomologyVanishes B (Subtype.val ⁻¹' A) := by
  have hAB : A ⊆ B := h.subset
  obtain ⟨e, he⟩ := h
  -- The inclusion of `Subtype.val ⁻¹' A` into `B` is the homotopy equivalence `e` up to the
  -- homeomorphism `homeomorphPreimageVal hAB`.
  let e' : (Subtype.val ⁻¹' A : Set B) ≃ₕ B := (homeomorphPreimageVal hAB).toHomotopyEquiv.trans e
  have hincl : TopCat.ofHom e'.toFun = incl (TopCat.of B) (Subtype.val ⁻¹' A) := by
    ext x
    exact he _
  have hiso : ∀ n, IsIso (inclMap Z (TopCat.of B) (Subtype.val ⁻¹' A) n) := fun n => by
    rw [inclMap_eq_Hmap, ← hincl]
    exact isIso_Hmap_of_homotopyEquiv Z e' n
  -- `H_n(B) → H_n(B, A)` is zero, since `H_n(A) → H_n(B)` is surjective.
  have hπ : ∀ n, relπ Z (TopCat.of B) (Subtype.val ⁻¹' A) n = 0 := fun n =>
    (les_exact₂ Z _ _ n).epi_f_iff.1 (haveI := hiso n; inferInstance)
  -- `H_{n+1}(B, A) → H_n(A)` is zero, since `H_n(A) → H_n(B)` is injective.
  have hδ : ∀ n, δ Z (TopCat.of B) (Subtype.val ⁻¹' A) n = 0 := fun n =>
    (les_exact₁ Z _ _ n).mono_g_iff.1 (haveI := hiso n; inferInstance)
  intro n
  cases n with
  | zero =>
    -- `H_0(B) → H_0(B, A)` is surjective (Mathlib's `SSetPair.instEpiHomologyπOfNatNat`).
    have : Epi (relπ Z (TopCat.of B) (Subtype.val ⁻¹' A) 0) :=
      inferInstanceAs (Epi ((pair (TopCat.of B) (Subtype.val ⁻¹' A)).homologyπ Z 0))
    exact IsZero.of_epi_eq_zero _ (hπ 0)
  | succ n => exact (les_exact₃ Z _ _ n).isZero_X₂ (hπ (n + 1)) (hδ n)

end PoincareHighDim

end
end Ported_Submission_Homology_Relative_PairVanishing

/-! ===== ported module `Submission.Homology.Relative.DeltaIso` ===== -/
section Ported_Submission_Homology_Relative_DeltaIso
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Connecting isomorphisms, degree zero, and homeomorphism invariance of relative homology

Three groups of small results about the singular homology of pairs of
`Submission.Homology.SingularPair`, used throughout the local-homology computations:

* connecting morphisms that are isomorphisms: if `H_{i+2}(X) = H_{i+1}(X) = 0` then
  `δ : H_{i+2}(X, A) → H_{i+1}(A)` is an isomorphism (`isIso_δ_of_isZero`), and if
  `H_1(X) = H̃_0(X) = 0` then `δred : H_1(X, A) → H̃_0(A)` is an isomorphism
  (`isIso_δred_of_isZero`); naturality of `δred` (`δred_natural`);
* degree zero: `H_0(X, A) = 0` as soon as `H_0(A) → H_0(X)` is surjective
  (`isZero_Hrel_zero_of_epi`), which holds when `X` is path connected and `A` nonempty
  (`epi_inclMap_zero_of_pathConnected`);
* bookkeeping for `HrelMap` (`HrelMap_congr`, `HrelMap_eq_of_eq`, `HrelMap_comp_id`,
  `HrelIsoOfEq`) and homeomorphism invariance of relative homology: a homeomorphism
  `f : X ≃ₜ Y` with `f '' A = B` induces `H_k(X, A) ≅ H_k(Y, B)`
  (`HrelIsoOfHomeomorphImage`, `HrelIsoOfHomeomorph`, `HrelIsoOfHomeomorphIff`), naturally in
  the subset (`HrelIsoOfHomeomorphImage_natural`), and
  the nested-subtype identification `HrelIsoOfSubtypeSubtype`.
-/

open CategoryTheory Limits

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

/-! ### Connecting morphisms that are isomorphisms -/

/-- if `H_{i+2}(X) = H_{i+1}(X) = 0` then `δ : H_{i+2}(X, A) → H_{i+1}(A)` is an isomorphism -/
theorem isIso_δ_of_isZero (X : TopCat.{u}) (A : Set X) (i : ℕ)
    (h₁ : IsZero (H R X (i + 2))) (h₂ : IsZero (H R X (i + 1))) :
    IsIso (δ R X A (i + 1)) := by
  have hmono : Mono (δ R X A (i + 1)) :=
    (les_exact₃ R X A (i + 1)).mono_g_iff.2 (h₁.eq_zero_of_src _)
  have hepi : Epi (δ R X A (i + 1)) :=
    (les_exact₁ R X A (i + 1)).epi_f_iff.2 (h₂.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _

/-- if `H_1(X) = H̃_0(X) = 0` then `δred : H_1(X, A) → H̃_0(A)` is an isomorphism -/
theorem isIso_δred_of_isZero (X : TopCat.{u}) (A : Set X)
    (h₁ : IsZero (H R X 1)) (h₂ : IsZero (Hred₀ R X)) : IsIso (δred R X A) := by
  have hmono : Mono (δred R X A) :=
    (les_red_exact₃ R X A).mono_g_iff.2 (h₁.eq_zero_of_src _)
  have hepi : Epi (δred R X A) :=
    (les_red_exact₁ R X A).epi_f_iff.2 (h₂.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _

/-- the connecting isomorphism `H_{i+2}(X, A) ≅ H_{i+1}(A)` when `H_{i+2}(X) = H_{i+1}(X) = 0` -/
def δIsoOfIsZero (X : TopCat.{u}) (A : Set X) (i : ℕ)
    (h₁ : IsZero (H R X (i + 2))) (h₂ : IsZero (H R X (i + 1))) :
    Hrel R X A (i + 2) ≅ H R (TopCat.of A) (i + 1) :=
  have := isIso_δ_of_isZero R X A i h₁ h₂
  asIso (δ R X A (i + 1))

lemma δIsoOfIsZero_hom (X : TopCat.{u}) (A : Set X) (i : ℕ)
    (h₁ : IsZero (H R X (i + 2))) (h₂ : IsZero (H R X (i + 1))) :
    (δIsoOfIsZero R X A i h₁ h₂).hom = δ R X A (i + 1) := rfl

/-- the reduced connecting isomorphism `H_1(X, A) ≅ H̃_0(A)` when `H_1(X) = H̃_0(X) = 0` -/
def δredIsoOfIsZero (X : TopCat.{u}) (A : Set X)
    (h₁ : IsZero (H R X 1)) (h₂ : IsZero (Hred₀ R X)) :
    Hrel R X A 1 ≅ Hred₀ R (TopCat.of A) :=
  have := isIso_δred_of_isZero R X A h₁ h₂
  asIso (δred R X A)

lemma δredIsoOfIsZero_hom (X : TopCat.{u}) (A : Set X)
    (h₁ : IsZero (H R X 1)) (h₂ : IsZero (Hred₀ R X)) :
    (δredIsoOfIsZero R X A h₁ h₂).hom = δred R X A := rfl

/-- naturality of the reduced connecting morphism `H_1(X, A) → H̃_0(A)` -/
theorem δred_natural {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) :
    δred R X A ≫ Hred₀Map R (restr f hf) = HrelMap R f hf 1 ≫ δred R Y B := by
  rw [← cancel_mono (Hred₀ι R (TopCat.of B)), Category.assoc, Category.assoc, Hred₀Map_ι,
    δred_ι, δred_ι_assoc]
  exact δ_natural R f hf 0

/-! ### Degree zero -/

/-- `H_0(X, A) = 0` when `H_0(A) → H_0(X)` is surjective -/
theorem isZero_Hrel_zero_of_epi (X : TopCat.{u}) (A : Set X) (h : Epi (inclMap R X A 0)) :
    IsZero (Hrel R X A 0) := by
  have hπ : relπ R X A 0 = 0 := (les_exact₂ R X A 0).epi_f_iff.1 h
  have : Epi (relπ R X A 0) := inferInstanceAs (Epi ((pair X A).homologyπ R 0))
  exact IsZero.of_epi_eq_zero _ hπ

/-- `H_0(A) → H_0(X)` is surjective when `X` is path connected and `A` is nonempty -/
theorem epi_inclMap_zero_of_pathConnected (X : TopCat.{u}) (A : Set X) [PathConnectedSpace X]
    [Nonempty A] : Epi (inclMap R X A 0) := by
  have hε : IsIso (ε R X) := isIso_ε_of_pathConnected R X
  have hA : Nonempty (TopCat.of A) := inferInstanceAs (Nonempty A)
  have h : inclMap R X A 0 = ε R (TopCat.of A) ≫ inv (ε R X) := by
    rw [← inclMap_ε, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [h]
  have : Epi (ε R (TopCat.of A)) :=
    IsSplitEpi.epi _ (hf := ⟨⟨⟨εSection R (TopCat.of A), εSection_ε R (TopCat.of A)⟩⟩⟩)
  infer_instance

theorem isZero_Hrel_zero_of_pathConnected (X : TopCat.{u}) (A : Set X) [PathConnectedSpace X]
    [Nonempty A] : IsZero (Hrel R X A 0) :=
  isZero_Hrel_zero_of_epi R X A (epi_inclMap_zero_of_pathConnected R X A)

/-! ### Bookkeeping for `HrelMap` -/

/-- the `MapsTo` proof in `HrelMap` is irrelevant -/
lemma HrelMap_congr {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf hf' : Set.MapsTo f A B) (n : ℕ) : HrelMap R f hf n = HrelMap R f hf' n := rfl

lemma HrelMap_eq_of_eq {X Y : TopCat.{u}} {A : Set X} {B : Set Y} {f g : X ⟶ Y} (h : f = g)
    (hf : Set.MapsTo f A B) (n : ℕ) : HrelMap R f hf n = HrelMap R g (h ▸ hf) n := by
  subst h; rfl

lemma mapsTo_id_of_subset {X : TopCat.{u}} {A A' : Set X} (h : A ⊆ A') :
    Set.MapsTo (𝟙 X) A A' := fun x hx => by simpa using h hx

lemma mapsTo_comp {X Y W : TopCat.{u}} {A : Set X} {B : Set Y} {D : Set W} {f : X ⟶ Y}
    {g : Y ⟶ W} (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B D) : Set.MapsTo (f ≫ g) A D :=
  fun x hx => by simpa using hg (hf hx)

/-- `HrelMap` commutes with enlarging the subsets -/
lemma HrelMap_comp_id {X Y : TopCat.{u}} {A A' : Set X} {B B' : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) (hf' : Set.MapsTo f A' B') (hA : Set.MapsTo (𝟙 X) A A')
    (hB : Set.MapsTo (𝟙 Y) B B') (n : ℕ) :
    HrelMap R f hf n ≫ HrelMap R (𝟙 Y) hB n = HrelMap R (𝟙 X) hA n ≫ HrelMap R f hf' n := by
  rw [← HrelMap_comp R f (𝟙 Y) hf hB (mapsTo_comp hf hB) n,
    ← HrelMap_comp R (𝟙 X) f hA hf' (mapsTo_comp hA hf') n]
  exact HrelMap_eq_of_eq R (by simp) _ n

/-- transport of relative homology along an equality of subsets -/
def HrelIsoOfEq (X : TopCat.{u}) {A A' : Set X} (h : A = A') (n : ℕ) :
    Hrel R X A n ≅ Hrel R X A' n where
  hom := HrelMap R (𝟙 X) (mapsTo_id_of_subset h.le) n
  inv := HrelMap R (𝟙 X) (mapsTo_id_of_subset h.ge) n
  hom_inv_id := by
    subst h
    rw [HrelMap_id, Category.id_comp]
  inv_hom_id := by
    subst h
    rw [HrelMap_id, Category.id_comp]

/-! ### Homeomorphism invariance of relative homology -/

section homeomorph

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y)

/-- the map of `TopCat` underlying a homeomorphism -/
abbrev homeoHom : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom (f : C(X, Y))

lemma homeoHom_eq_toHomotopyEquiv : homeoHom f = TopCat.ofHom f.toHomotopyEquiv.toFun := rfl

@[simp]
lemma homeoHom_apply (x : X) : homeoHom f x = f x := rfl

lemma homeoHom_comp_symm : homeoHom f ≫ homeoHom f.symm = 𝟙 _ := by
  ext x
  simp

lemma symm_comp_homeoHom : homeoHom f.symm ≫ homeoHom f = 𝟙 _ := by
  ext x
  simp

lemma mapsTo_homeoHom {A : Set X} {B : Set Y} (h : f '' A = B) :
    Set.MapsTo (homeoHom f) A B := by
  subst h
  exact Set.mapsTo_image f A

lemma mapsTo_homeoHom_symm {A : Set X} {B : Set Y} (h : f '' A = B) :
    Set.MapsTo (homeoHom f.symm) B A := by
  subst h
  rintro _ ⟨a, ha, rfl⟩
  simpa using ha

/-- a homeomorphism `f : X ≃ₜ Y` with `f '' A = B` induces `H_k(X, A) ≅ H_k(Y, B)` -/
def HrelIsoOfHomeomorphImage {A : Set X} {B : Set Y} (h : f '' A = B) (k : ℕ) :
    Hrel R (TopCat.of X) A k ≅ Hrel R (TopCat.of Y) B k where
  hom := HrelMap R (homeoHom f) (mapsTo_homeoHom f h) k
  inv := HrelMap R (homeoHom f.symm) (mapsTo_homeoHom_symm f h) k
  hom_inv_id := by
    rw [← HrelMap_comp R _ _ _ _
      (mapsTo_comp (mapsTo_homeoHom f h) (mapsTo_homeoHom_symm f h)) k]
    exact (HrelMap_eq_of_eq R (homeoHom_comp_symm f) _ k).trans (HrelMap_id R _ _ _ k)
  inv_hom_id := by
    rw [← HrelMap_comp R _ _ _ _
      (mapsTo_comp (mapsTo_homeoHom_symm f h) (mapsTo_homeoHom f h)) k]
    exact (HrelMap_eq_of_eq R (symm_comp_homeoHom f) _ k).trans (HrelMap_id R _ _ _ k)

lemma HrelIsoOfHomeomorphImage_hom {A : Set X} {B : Set Y} (h : f '' A = B) (k : ℕ) :
    (HrelIsoOfHomeomorphImage R f h k).hom = HrelMap R (homeoHom f) (mapsTo_homeoHom f h) k :=
  rfl

lemma HrelIsoOfHomeomorphImage_inv {A : Set X} {B : Set Y} (h : f '' A = B) (k : ℕ) :
    (HrelIsoOfHomeomorphImage R f h k).inv =
      HrelMap R (homeoHom f.symm) (mapsTo_homeoHom_symm f h) k :=
  rfl

theorem isIso_HrelMap_homeoHom {A : Set X} {B : Set Y} (h : f '' A = B)
    (hf : Set.MapsTo (homeoHom f) A B) (k : ℕ) : IsIso (HrelMap R (homeoHom f) hf k) :=
  ⟨(HrelIsoOfHomeomorphImage R f h k).inv, (HrelIsoOfHomeomorphImage R f h k).hom_inv_id,
    (HrelIsoOfHomeomorphImage R f h k).inv_hom_id⟩

/-- a homeomorphism `f : X ≃ₜ Y` induces `H_k(X, A) ≅ H_k(Y, f '' A)` -/
def HrelIsoOfHomeomorph (A : Set X) (k : ℕ) :
    Hrel R (TopCat.of X) A k ≅ Hrel R (TopCat.of Y) (f '' A) k :=
  HrelIsoOfHomeomorphImage R f rfl k

lemma HrelIsoOfHomeomorph_hom (A : Set X) (k : ℕ) :
    (HrelIsoOfHomeomorph R f A k).hom = HrelMap R (homeoHom f) (Set.mapsTo_image f A) k :=
  rfl

lemma homeomorph_image_eq_of_mem_iff {A : Set X} {B : Set Y} (h : ∀ x, x ∈ A ↔ f x ∈ B) :
    f '' A = B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).1 hx
  · intro hy
    exact ⟨f.symm y, (h _).2 (by simpa using hy), by simp⟩

/-- a homeomorphism `f : X ≃ₜ Y` with `x ∈ A ↔ f x ∈ B` induces `H_k(X, A) ≅ H_k(Y, B)` -/
def HrelIsoOfHomeomorphIff {A : Set X} {B : Set Y} (h : ∀ x, x ∈ A ↔ f x ∈ B) (k : ℕ) :
    Hrel R (TopCat.of X) A k ≅ Hrel R (TopCat.of Y) B k :=
  HrelIsoOfHomeomorphImage R f (homeomorph_image_eq_of_mem_iff f h) k

lemma HrelIsoOfHomeomorphIff_hom {A : Set X} {B : Set Y} (h : ∀ x, x ∈ A ↔ f x ∈ B) (k : ℕ) :
    (HrelIsoOfHomeomorphIff R f h k).hom =
      HrelMap R (homeoHom f) (fun x hx => (h x).1 hx) k :=
  rfl

/-- naturality of `HrelIsoOfHomeomorphImage` in the subset -/
lemma HrelIsoOfHomeomorphImage_natural {A A' : Set X} {B B' : Set Y} (h : f '' A = B)
    (h' : f '' A' = B') (hA : Set.MapsTo (𝟙 (TopCat.of X)) A A')
    (hB : Set.MapsTo (𝟙 (TopCat.of Y)) B B') (k : ℕ) :
    (HrelIsoOfHomeomorphImage R f h k).hom ≫ HrelMap R (𝟙 _) hB k =
      HrelMap R (𝟙 _) hA k ≫ (HrelIsoOfHomeomorphImage R f h' k).hom :=
  HrelMap_comp_id R _ _ _ hA hB k

end homeomorph

/-! ### Nested subtypes -/

section nested

variable {X : Type u} [TopologicalSpace X]

lemma homeomorphPreimageVal_image {B B' : Set X} (h : B ⊆ B') (A : Set X) :
    homeomorphPreimageVal h '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) =
      (Subtype.val ⁻¹' A : Set B) := by
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨⟨⟨y, hy⟩, hy'⟩, hyA, hxy⟩
    cases hxy
    exact hyA
  · intro hxA
    exact ⟨⟨⟨x, h hx⟩, hx⟩, hxA, rfl⟩

/-- for `B ⊆ B'`, the pair `(Subtype.val ⁻¹' B, Subtype.val ⁻¹' (Subtype.val ⁻¹' A))` inside
`B'` has the same relative homology as the pair `(B, Subtype.val ⁻¹' A)` -/
def HrelIsoOfSubtypeSubtype {B B' : Set X} (h : B ⊆ B') (A : Set X) (k : ℕ) :
    Hrel R (TopCat.of (Subtype.val ⁻¹' B : Set B')) (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) k ≅
      Hrel R (TopCat.of B) (Subtype.val ⁻¹' A) k :=
  HrelIsoOfHomeomorphImage R (homeomorphPreimageVal h) (homeomorphPreimageVal_image h A) k

end nested

end PoincareHighDim.SingularPair

end
end Ported_Submission_Homology_Relative_DeltaIso

/-! ===== ported module `Submission.Homology.Local.Radial` ===== -/
section Ported_Submission_Homology_Local_Radial
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Radial homotopy equivalences

Let `E` be a real normed space. For a bounded convex set `C ⊆ E` containing a point `x`, the
inclusion `E ∖ C ↪ E ∖ {x}` is a homotopy equivalence: a homotopy inverse is the radial map
`y ↦ x + ρ • ‖y - x‖⁻¹ • (y - x)` onto the sphere of radius `ρ` about `x`, where `ρ` exceeds the
radius of a closed ball about `x` containing `C`; both composites are straight-line homotopic to
the identity. Similarly `E ∖ {x}` is homotopy equivalent to the unit sphere of `E`.

We record:

* `Radial.lineHomotopy`: the straight-line homotopy between two maps into a subset `A ⊆ E`,
  provided all connecting segments stay in `A`;
* `homotopyEquivComplConvexSingleton`, `exists_homotopyEquiv_compl_convex_singleton`:
  `Cᶜ ≃ₕ {x}ᶜ` for a bounded convex `C ∋ x`, with the forward map the inclusion;
* `homotopyEquivComplSingletonSphere`: `{x}ᶜ ≃ₕ Metric.sphere (0 : E) 1`;
* `EU n := ULift.{u} (EuclideanSpace ℝ (Fin n))` and
  `puncturedEUHomotopyEquivSph : ({x}ᶜ : Set (EU (n+1))) ≃ₕ Sph n`.
-/

open Metric Set unitInterval
open scoped ContinuousMap

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

/-- Euclidean space `ℝⁿ`, lifted to universe `u`. -/
abbrev EU (n : ℕ) : Type u := ULift.{u} (EuclideanSpace ℝ (Fin n))

namespace Radial

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The radial retraction -/

/-- the radial retraction of `E ∖ {x}` onto the sphere of radius `ρ` about `x` -/
def retr (x : E) (ρ : ℝ) (y : E) : E := x + (ρ * ‖y - x‖⁻¹) • (y - x)

lemma retr_sub (x : E) (ρ : ℝ) (y : E) : retr x ρ y - x = (ρ * ‖y - x‖⁻¹) • (y - x) := by
  simp [retr]

lemma norm_retr_sub {x y : E} (hy : y ≠ x) {ρ : ℝ} (hρ : 0 ≤ ρ) : ‖retr x ρ y - x‖ = ρ := by
  have h : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  rw [retr_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc,
    inv_mul_cancel₀ h, mul_one]

lemma retr_ne {x y : E} (hy : y ≠ x) {ρ : ℝ} (hρ : 0 < ρ) : retr x ρ y ≠ x := by
  intro h
  have := norm_retr_sub hy hρ.le
  rw [h, sub_self, norm_zero] at this
  exact hρ.ne this

lemma retr_add_of_norm_eq_one (x : E) {u : E} (hu : ‖u‖ = 1) : retr x 1 (x + u) = x + u := by
  simp [retr, hu]

lemma continuous_retr (x : E) (ρ : ℝ) :
    Continuous fun y : ({x}ᶜ : Set E) => retr x ρ (y : E) := by
  have h1 : Continuous fun y : ({x}ᶜ : Set E) => (y : E) - x :=
    continuous_subtype_val.sub continuous_const
  have h2 : Continuous fun y : ({x}ᶜ : Set E) => ‖(y : E) - x‖⁻¹ :=
    h1.norm.inv₀ fun y => norm_ne_zero_iff.2 (sub_ne_zero.2 (mem_compl_singleton_iff.1 y.2))
  exact continuous_const.add ((continuous_const.mul h2).smul h1)

/-! ### Straight-line homotopies -/

variable {X : Type*} [TopologicalSpace X] {A : Set E}

/-- the straight-line homotopy between two maps into `A ⊆ E`, when all connecting segments
stay in `A` -/
def lineHomotopy (f₀ f₁ : C(X, A))
    (h : ∀ (t : I) (p : X), (f₀ p : E) + (t : ℝ) • ((f₁ p : E) - f₀ p) ∈ A) :
    f₀.Homotopy f₁ where
  toFun tp := ⟨(f₀ tp.2 : E) + (tp.1 : ℝ) • ((f₁ tp.2 : E) - f₀ tp.2), h tp.1 tp.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hf₀ : Continuous fun tp : I × X => (f₀ tp.2 : E) :=
      continuous_subtype_val.comp (f₀.continuous.comp continuous_snd)
    have hf₁ : Continuous fun tp : I × X => (f₁ tp.2 : E) :=
      continuous_subtype_val.comp (f₁.continuous.comp continuous_snd)
    have ht : Continuous fun tp : I × X => (tp.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact hf₀.add (ht.smul (hf₁.sub hf₀))
  map_zero_left p := by ext; simp
  map_one_left p := by ext; simp

/-- the points of the segment from `y` to `retr x ρ y`, relative to `x` -/
lemma line_retr_sub (x : E) (ρ t : ℝ) (y : E) :
    (y + t • (retr x ρ y - y)) - x = ((1 - t) + t * (ρ * ‖y - x‖⁻¹)) • (y - x) := by
  rw [retr]
  module

/-- the segment from `y ≠ x` to `retr x ρ y` avoids `x` -/
lemma line_retr_ne {x y : E} (hy : y ≠ x) {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : y + t • (retr x ρ y - y) ≠ x := by
  intro h
  have h0 := sub_eq_zero.2 h
  rw [line_retr_sub] at h0
  rcases smul_eq_zero.1 h0 with h0 | h0
  · have hv : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    have hpos : 0 < (1 - t) + t * (ρ * ‖y - x‖⁻¹) := by
      rcases eq_or_lt_of_le ht1 with rfl | ht1
      · simp only [sub_self, one_mul, zero_add]
        positivity
      · have : 0 ≤ t * (ρ * ‖y - x‖⁻¹) := by positivity
        linarith
    exact hpos.ne' h0
  · exact hy (sub_eq_zero.1 h0)

/-- the segment from `y ∉ C` to `retr x ρ y` avoids the convex set `C`, when `C` lies in the
closed ball of radius `R < ρ` about `x ∈ C` -/
lemma line_retr_notMem {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C) {R : ℝ}
    (hCR : C ⊆ closedBall x R) {ρ : ℝ} (hρ : R < ρ) {y : E} (hy : y ∉ C) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : y + t • (retr x ρ y - y) ∉ C := by
  intro hmem
  have hyx : y ≠ x := fun h => hy (h ▸ hx)
  have hv : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  have hR0 : 0 ≤ R := by simpa using hCR hx
  have hρ0 : 0 < ρ := hR0.trans_lt hρ
  set s : ℝ := (1 - t) + t * (ρ * ‖y - x‖⁻¹) with hs
  have hs0 : 0 ≤ s := by
    have : 0 ≤ t * (ρ * ‖y - x‖⁻¹) := by positivity
    linarith
  have hpt : y + t • (retr x ρ y - y) = x + s • (y - x) := by
    rw [← line_retr_sub]; abel
  have hR : s * ‖y - x‖ ≤ R := by
    have := hCR hmem
    rw [mem_closedBall, dist_eq_norm, hpt, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs0] at this
    exact this
  have hsv : s * ‖y - x‖ = (1 - t) * ‖y - x‖ + t * ρ := by
    rw [hs]
    field_simp
  have hvρ : ‖y - x‖ < ρ := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon (sub_nonneg.2 ht1)]
  have hs1 : 1 ≤ s := by
    have h1 : 1 < ρ * ‖y - x‖⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_lt_div hv).2 hvρ
    have : 0 ≤ t * (ρ * ‖y - x‖⁻¹ - 1) := mul_nonneg ht0 (sub_nonneg.2 h1.le)
    rw [hs]
    linarith
  have hmem' : x + s⁻¹ • (s • (y - x)) ∈ C :=
    hC.add_smul_mem hx (hpt ▸ hmem) ⟨inv_nonneg.2 hs0, inv_le_one_of_one_le₀ hs1⟩
  rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul, add_sub_cancel] at hmem'
  exact hy hmem'

/-! ### The complement of a bounded convex set -/

section Convex

variable {C : Set E} {x : E}

/-- the inclusion `E ∖ C ↪ E ∖ {x}` for `x ∈ C` -/
def inclCompl (hx : x ∈ C) : C((Cᶜ : Set E), ({x}ᶜ : Set E)) :=
  ⟨fun y => ⟨y, fun h => y.2 (mem_singleton_iff.1 h ▸ hx)⟩, continuous_subtype_val.subtype_mk _⟩

omit [NormedSpace ℝ E] in
@[simp] lemma inclCompl_apply (hx : x ∈ C) (y : (Cᶜ : Set E)) : (inclCompl hx y : E) = y := rfl

/-- the radial retraction `E ∖ {x} → E ∖ C` onto the sphere of radius `ρ` about `x`, when
`C` lies in the closed ball of radius `R < ρ` about `x` -/
def retrCompl (hx : x ∈ C) {R : ℝ} (hCR : C ⊆ closedBall x R) {ρ : ℝ} (hρ : R < ρ) :
    C(({x}ᶜ : Set E), (Cᶜ : Set E)) :=
  ⟨fun y => ⟨retr x ρ y, fun h => by
    have hR0 : 0 ≤ R := by simpa using hCR hx
    have := hCR h
    rw [mem_closedBall, dist_eq_norm,
      norm_retr_sub (mem_compl_singleton_iff.1 y.2) (le_of_lt (lt_of_le_of_lt hR0 hρ))] at this
    exact absurd hρ (not_lt.2 this)⟩,
    (continuous_retr x ρ).subtype_mk _⟩

@[simp] lemma retrCompl_apply (hx : x ∈ C) {R : ℝ} (hCR : C ⊆ closedBall x R) {ρ : ℝ}
    (hρ : R < ρ) (y : ({x}ᶜ : Set E)) : (retrCompl hx hCR hρ y : E) = retr x ρ y := rfl

/-- `E ∖ C ≃ₕ E ∖ {x}` for a convex set `C ∋ x` inside the closed ball of radius `R < ρ`
about `x`; the forward map is the inclusion. -/
def homotopyEquivComplOfSubsetClosedBall (hC : Convex ℝ C) (hx : x ∈ C) {R : ℝ}
    (hCR : C ⊆ closedBall x R) {ρ : ℝ} (hρ : R < ρ) :
    (Cᶜ : Set E) ≃ₕ ({x}ᶜ : Set E) where
  toFun := inclCompl hx
  invFun := retrCompl hx hCR hρ
  left_inv :=
    ⟨(lineHomotopy (ContinuousMap.id _) ((retrCompl hx hCR hρ).comp (inclCompl hx)) fun t y =>
      line_retr_notMem hC hx hCR hρ y.2 t.2.1 t.2.2).symm⟩
  right_inv := by
    have hR0 : 0 ≤ R := by simpa using hCR hx
    exact ⟨(lineHomotopy (ContinuousMap.id _) ((inclCompl hx).comp (retrCompl hx hCR hρ)) fun t y =>
      line_retr_ne (mem_compl_singleton_iff.1 y.2) (hR0.trans_lt hρ) t.2.1 t.2.2).symm⟩

@[simp] lemma homotopyEquivComplOfSubsetClosedBall_toFun_apply (hC : Convex ℝ C) (hx : x ∈ C)
    {R : ℝ} (hCR : C ⊆ closedBall x R) {ρ : ℝ} (hρ : R < ρ) (y : (Cᶜ : Set E)) :
    ((homotopyEquivComplOfSubsetClosedBall hC hx hCR hρ).toFun y : E) = y := rfl

end Convex

end Radial

open Radial

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `E ∖ C ≃ₕ E ∖ {x}` for a bounded convex set `C ∋ x`; the forward map is the inclusion. -/
def homotopyEquivComplConvexSingleton {C : Set E} (hC : Convex ℝ C) (hCb : Bornology.IsBounded C)
    {x : E} (hx : x ∈ C) : (Cᶜ : Set E) ≃ₕ ({x}ᶜ : Set E) :=
  homotopyEquivComplOfSubsetClosedBall hC hx (hCb.subset_closedBall x).choose_spec
    (lt_add_one (hCb.subset_closedBall x).choose)

@[simp] lemma homotopyEquivComplConvexSingleton_toFun_apply {C : Set E} (hC : Convex ℝ C)
    (hCb : Bornology.IsBounded C) {x : E} (hx : x ∈ C) (y : (Cᶜ : Set E)) :
    ((homotopyEquivComplConvexSingleton hC hCb hx).toFun y : E) = y := rfl

/-- The complement of a bounded convex set `C ∋ x` is homotopy equivalent to `E ∖ {x}`, by a
homotopy equivalence whose forward map is the inclusion. -/
theorem exists_homotopyEquiv_compl_convex_singleton {C : Set E} (hC : Convex ℝ C)
    (hCb : Bornology.IsBounded C) {x : E} (hx : x ∈ C) :
    ∃ e : (Cᶜ : Set E) ≃ₕ ({x}ᶜ : Set E), ∀ y, (e.toFun y : E) = y :=
  ⟨homotopyEquivComplConvexSingleton hC hCb hx, fun _ => rfl⟩

/-! ### The punctured space and the sphere -/

namespace Radial

variable (x : E)

/-- the radial projection `E ∖ {x} → S(0, 1)`, `y ↦ ‖y - x‖⁻¹ • (y - x)` -/
def toSphere : C(({x}ᶜ : Set E), sphere (0 : E) 1) :=
  ⟨fun y => ⟨retr x 1 y - x,
    mem_sphere_zero_iff_norm.2 (norm_retr_sub (mem_compl_singleton_iff.1 y.2) zero_le_one)⟩,
    ((continuous_retr x 1).sub continuous_const).subtype_mk _⟩

/-- the translated inclusion `S(0, 1) → E ∖ {x}`, `u ↦ x + u` -/
def ofSphere : C(sphere (0 : E) 1, ({x}ᶜ : Set E)) :=
  ⟨fun u => ⟨x + u, fun h => by
    have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have : (u : E) = 0 := by simpa using (mem_singleton_iff.1 h)
    simp [this] at hu⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

end Radial

/-- `E ∖ {x}` is homotopy equivalent to the unit sphere of `E`, by radial projection. -/
def homotopyEquivComplSingletonSphere (x : E) : ({x}ᶜ : Set E) ≃ₕ sphere (0 : E) 1 where
  toFun := toSphere x
  invFun := ofSphere x
  left_inv :=
    ⟨(lineHomotopy (ContinuousMap.id _) ((ofSphere x).comp (toSphere x)) fun t y => by
      show (y : E) + (t : ℝ) • ((x + (retr x 1 y - x)) - y) ∈ ({x}ᶜ : Set E)
      rw [add_sub_cancel]
      exact line_retr_ne (mem_compl_singleton_iff.1 y.2) one_pos t.2.1 t.2.2).symm⟩
  right_inv := by
    have : (toSphere x).comp (ofSphere x) = ContinuousMap.id _ := by
      ext u
      show retr x 1 (x + u) - x = u
      rw [retr_add_of_norm_eq_one x (mem_sphere_zero_iff_norm.1 u.2), add_sub_cancel_left]
    rw [this]

/-! ### Euclidean space in universe `u` -/

lemma image_ulift_compl_singleton {n : ℕ} (x : EU.{u} n) :
    (Homeomorph.ulift.{u} (X := EuclideanSpace ℝ (Fin n))) '' ({x}ᶜ : Set (EU n)) =
      ({x.down}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩ h
    exact hz (ULift.ext _ _ h)
  · intro h
    exact ⟨⟨y⟩, fun h' => h (congrArg ULift.down h'), rfl⟩

/-- the punctured lifted Euclidean space `ℝⁿ⁺¹ ∖ {x}` is homotopy equivalent to `Sⁿ` -/
def puncturedEUHomotopyEquivSph (n : ℕ) (x : EU.{u} (n + 1)) :
    ({x}ᶜ : Set (EU (n + 1))) ≃ₕ Sph n :=
  ((Homeomorph.ulift.{u}.image ({x}ᶜ : Set (EU (n + 1)))).trans
    (Homeomorph.setCongr (image_ulift_compl_singleton x))).toHomotopyEquiv.trans
    (homotopyEquivComplSingletonSphere x.down)

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Local_Radial

/-! ===== ported module `Submission.Homology.Local.LocalHomology` ===== -/
section Ported_Submission_Homology_Local_LocalHomology
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Local homology of Euclidean space

For `EU n := ULift.{u} (EuclideanSpace ℝ (Fin n))` (defined in `Submission.Homology.Local.Radial`) we
compute the relative homology groups `H_k(EU n, EU n ∖ {x})` and, more generally,
`H_k(EU n, EU n ∖ C)` for a compact convex set `C ∋ x`.

* `isZero_H_EU`, `isZero_Hred₀_EU`: `EU n` is contractible, so `H_k(EU n) = 0` for `k ≠ 0` and
  `H̃₀(EU n) = 0`;
* `compl_mapsTo`: the identity maps `Aᶜ` into `{x}ᶜ` for `x ∈ A`, giving the
  *point restriction*
  `H_k(X, Aᶜ) → H_k(X, {x}ᶜ)`;
* `isIso_ptRes_of_convex`: for a compact convex `C ∋ x` in `EU n`, `n ≥ 1`, the point
  restriction
  `H_k(EU n, Cᶜ) → H_k(EU n, {x}ᶜ)` is an isomorphism in every degree (via the connecting
  isomorphisms of the pairs and the radial homotopy equivalence `Cᶜ ≃ₕ {x}ᶜ`);
* `isZero_Hrel_EU_compl_singleton`, `HrelEUComplSingletonIso`: for `n ≥ 1`,
  `H_k(EU n, {x}ᶜ) = 0` for `k ≠ n` and `H_n(EU n, {x}ᶜ) ≅ R`;
* `isZero_Hrel_compl_convex`: `H_k(EU n, Cᶜ) = 0` for `k > n` and `C` nonempty compact convex.
-/

open CategoryTheory Limits Metric
open scoped ContinuousMap

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

/-! ### Homology of `EU n` -/

/-- `H_k(ℝⁿ) = 0` for `k ≠ 0` -/
theorem isZero_H_EU (n k : ℕ) (hk : k ≠ 0) : IsZero (H R (TopCat.of (EU.{u} n)) k) :=
  isZero_of_contractible R (EU n) k hk

/-- `H̃₀(ℝⁿ) = 0` -/
theorem isZero_Hred₀_EU (n : ℕ) : IsZero (Hred₀ R (TopCat.of (EU.{u} n))) :=
  isZero_Hred₀_of_contractible R (EU n)

/-! ### Point restrictions -/

/-- the identity maps `Aᶜ` into `{x}ᶜ` when `x ∈ A` -/
lemma compl_mapsTo {X : TopCat.{u}} {A : Set X} {x : X} (hx : x ∈ A) :
    Set.MapsTo (𝟙 X) Aᶜ {x}ᶜ :=
  fun y hy (h : y = x) => hy (h ▸ hx)

/-- a morphism between zero objects is an isomorphism -/
lemma isIso_of_isZero_src_tgt {𝒞 : Type*} [Category 𝒞] {X Y : 𝒞} (hX : IsZero X)
    (hY : IsZero Y) (f : X ⟶ Y) : IsIso f :=
  ⟨(hX.iso hY).inv, hX.eq_of_src _ _, hY.eq_of_src _ _⟩

section Convex

variable {n : ℕ} {C : Set (EU.{u} n)} {x : EU.{u} n}

/-- the restriction of the identity to `Cᶜ → {x}ᶜ` is the forward map of the radial homotopy
equivalence `Cᶜ ≃ₕ {x}ᶜ` -/
lemma restr_id_compl_eq (hC : Convex ℝ C) (hCb : Bornology.IsBounded C) (hx : x ∈ C) :
    restr (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx) =
      TopCat.ofHom (homotopyEquivComplConvexSingleton hC hCb hx).toFun := by
  ext y
  rfl

lemma isIso_Hmap_restr_id_compl (hC : Convex ℝ C) (hCb : Bornology.IsBounded C) (hx : x ∈ C)
    (k : ℕ) : IsIso (Hmap R (restr (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx)) k) := by
  rw [restr_id_compl_eq hC hCb hx]
  infer_instance

lemma nonempty_compl_of_isBounded (hn : 1 ≤ n) (hCb : Bornology.IsBounded C) :
    Nonempty (Cᶜ : Set (EU.{u} n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨y, hy⟩ := Set.nonempty_compl.2 fun h =>
    NormedSpace.unbounded_univ ℝ (EU.{u} (m + 1)) (h ▸ hCb)
  exact ⟨⟨y, hy⟩⟩

lemma nonempty_compl_singleton (hn : 1 ≤ n) (x : EU.{u} n) :
    Nonempty (({x}ᶜ : Set (EU.{u} n))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨y, hy⟩ := exists_ne x
  exact ⟨⟨y, Set.mem_compl_singleton_iff.2 hy⟩⟩

/-- **Local homology of a compact convex set.** For a compact convex `C ∋ x` in `ℝⁿ`,
`n ≥ 1`, the point restriction `H_k(ℝⁿ, ℝⁿ ∖ C) → H_k(ℝⁿ, ℝⁿ ∖ {x})` is an
isomorphism. -/
theorem isIso_ptRes_of_convex (hn : 1 ≤ n) (hC : Convex ℝ C) (hCc : IsCompact C) (hx : x ∈ C)
    (k : ℕ) : IsIso (HrelMap R (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx) k) := by
  have hCb := hCc.isBounded
  match k with
  | 0 =>
    have := nonempty_compl_of_isBounded hn hCb
    have := nonempty_compl_singleton hn x
    exact isIso_of_isZero_src_tgt (isZero_Hrel_zero_of_pathConnected R (TopCat.of (EU n)) Cᶜ)
      (isZero_Hrel_zero_of_pathConnected R (TopCat.of (EU n)) {x}ᶜ) _
  | 1 =>
    have hsq := δred_natural R (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx)
    have h₁ : IsIso (δred R (TopCat.of (EU n)) Cᶜ) :=
      isIso_δred_of_isZero R _ _ (isZero_H_EU R n 1 one_ne_zero) (isZero_Hred₀_EU R n)
    have h₂ : IsIso (δred R (TopCat.of (EU n)) {x}ᶜ) :=
      isIso_δred_of_isZero R _ _ (isZero_H_EU R n 1 one_ne_zero) (isZero_Hred₀_EU R n)
    have h₃ : IsIso (Hred₀Map R (restr (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx))) :=
      have := isIso_Hmap_restr_id_compl R hC hCb hx 0
      isIso_Hred₀Map R _
    have : HrelMap R (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx) 1 =
        δred R (TopCat.of (EU n)) Cᶜ ≫
          Hred₀Map R (restr (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx)) ≫
            inv (δred R (TopCat.of (EU n)) {x}ᶜ) := by
      rw [← Category.assoc, hsq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  | i + 2 =>
    have hsq := δ_natural R (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx) (i + 1)
    have h₁ : IsIso (δ R (TopCat.of (EU n)) Cᶜ (i + 1)) :=
      isIso_δ_of_isZero R _ _ i (isZero_H_EU R n (i + 2) (by omega))
        (isZero_H_EU R n (i + 1) (by omega))
    have h₂ : IsIso (δ R (TopCat.of (EU n)) {x}ᶜ (i + 1)) :=
      isIso_δ_of_isZero R _ _ i (isZero_H_EU R n (i + 2) (by omega))
        (isZero_H_EU R n (i + 1) (by omega))
    have h₃ := isIso_Hmap_restr_id_compl R hC hCb hx (i + 1)
    have : HrelMap R (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx) (i + 2) =
        δ R (TopCat.of (EU n)) Cᶜ (i + 1) ≫
          Hmap R (restr (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx)) (i + 1) ≫
            inv (δ R (TopCat.of (EU n)) {x}ᶜ (i + 1)) := by
      rw [← Category.assoc, hsq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance

end Convex

/-! ### The local homology of a point -/

/-- `H_k(ℝⁿ, ℝⁿ ∖ {x}) = 0` for `k ≠ n`, `n ≥ 1` -/
theorem isZero_Hrel_EU_compl_singleton {n : ℕ} (hn : 1 ≤ n) (x : EU.{u} n) {k : ℕ}
    (hk : k ≠ n) : IsZero (Hrel R (TopCat.of (EU n)) {x}ᶜ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e := puncturedEUHomotopyEquivSph m x
  match k, hk with
  | 0, _ =>
    have := nonempty_compl_singleton hn x
    exact isZero_Hrel_zero_of_pathConnected R (TopCat.of (EU (m + 1))) {x}ᶜ
  | 1, hk =>
    exact ((Sphere.isZero_Hred₀_sphere R m (by omega)).of_iso
      (Sphere.Hred₀IsoSphere R e)).of_iso
      (δredIsoOfIsZero R _ _ (isZero_H_EU R (m + 1) 1 one_ne_zero) (isZero_Hred₀_EU R (m + 1)))
  | i + 2, hk =>
    exact ((Sphere.isZero_H_sphere R m (i + 1) (by omega) (by omega)).of_iso
      (Sphere.homologyIsoSphere R e (i + 1))).of_iso
      (δIsoOfIsZero R _ _ i (isZero_H_EU R (m + 1) (i + 2) (by omega))
        (isZero_H_EU R (m + 1) (i + 1) (by omega)))

/-- `H_n(ℝⁿ, ℝⁿ ∖ {x}) ≅ R` for `n ≥ 1` -/
def HrelEUComplSingletonIso {n : ℕ} (hn : 1 ≤ n) (x : EU.{u} n) :
    Hrel R (TopCat.of (EU n)) {x}ᶜ n ≅ R :=
  match n, hn, x with
  | 0, hn, _ => absurd hn (by decide)
  | 1, _, x =>
    δredIsoOfIsZero R _ _ (isZero_H_EU R 1 1 one_ne_zero) (isZero_Hred₀_EU R 1) ≪≫
      Sphere.Hred₀_iso_of_homotopyEquiv_sphere_zero R (puncturedEUHomotopyEquivSph 0 x)
  | j + 2, _, x =>
    δIsoOfIsZero R _ _ j (isZero_H_EU R (j + 2) (j + 2) (by omega))
        (isZero_H_EU R (j + 2) (j + 1) (by omega)) ≪≫
      Sphere.homologyIsoSphere R (puncturedEUHomotopyEquivSph (j + 1) x) (j + 1) ≪≫
        Sphere.H_sphere_self_iso R (j + 1) (by omega)

/-! ### Vanishing above the dimension for compact convex sets -/

/-- the pair `(X, ∅)`: `H_k(X) → H_k(X, ∅)` is an isomorphism -/
private lemma isIso_relπ_empty_aux (X : TopCat.{u}) (k : ℕ) : IsIso (relπ R X ∅ k) := by
  have : (pair X ∅).left.HasDimensionLT 0 := by
    rw [← SSet.notNonempty_iff_hasDimensionLT_zero]
    rintro ⟨σ⟩
    exact ((TopCat.of (∅ : Set X)).toSSetObjEquiv _ σ (Classical.arbitrary _)).2
  have : IsIso ((pair X ∅).chainComplexπ R) := inferInstance
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap ((pair X ∅).chainComplexπ R) k))

/-- `H_k(ℝⁿ, ℝⁿ ∖ C) = 0` for `k > n` and `C` nonempty compact convex -/
theorem isZero_Hrel_compl_convex {n : ℕ} {C : Set (EU.{u} n)} (hC : Convex ℝ C)
    (hCc : IsCompact C) (hne : C.Nonempty) {k : ℕ} (hk : n < k) :
    IsZero (Hrel R (TopCat.of (EU n)) Cᶜ k) := by
  obtain ⟨x, hx⟩ := hne
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hCu : C = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    rw [hCu, Set.compl_univ]
    have := isIso_relπ_empty_aux R (TopCat.of (EU 0)) k
    exact (isZero_H_EU R 0 k (by omega)).of_iso (asIso (relπ R (TopCat.of (EU 0)) ∅ k)).symm
  · have := isIso_ptRes_of_convex R hn hC hCc hx k
    exact (isZero_Hrel_EU_compl_singleton R hn x (by omega)).of_iso
      (asIso (HrelMap R (𝟙 (TopCat.of (EU n))) (compl_mapsTo hx) k))

end PoincareHighDim.SingularPair

end
end Ported_Submission_Homology_Local_LocalHomology

/-! ===== ported module `Submission.Homology.Support` ===== -/
section Ported_Submission_Homology_Support
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Compact support of homology classes; the empty and full pairs

Every singular chain of a space `X` is a finite linear combination of singular simplices,
and the image of a singular simplex is compact.  Consequently every homology class of `X`
comes from a compact subspace: `exists_isCompact_mem_range_inclMap` states that for every
`c : H R X k` there is a compact `K : Set X` with `c ∈ Set.range (inclMap R X K k)`.
This replaces the direct-limit argument of Hatcher's proof of Proposition 3.29.

We also record the identification `Hrel R X ∅ k ≅ H R X k` (`HrelEmptyIso`, whose inverse is
`relπ R X ∅ k`) and the vanishing `IsZero (Hrel R X Set.univ k)` (`isZero_Hrel_univ`).
-/

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Simplicial

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

/-! ### Elements of coproducts in `ModuleCat` -/

/-- Every element of a coproduct in `ModuleCat` is a finite sum of elements of the summands. -/
lemma exists_finset_sum_ι {ι : Type u} (Z : ι → ModuleCat.{u} ℤ)
    (x : (∐ Z : ModuleCat.{u} ℤ)) :
    ∃ (S : Finset ι) (y : ∀ i, Z i), x = ∑ i ∈ S, Sigma.ι Z i (y i) := by
  classical
  set d := (ModuleCat.coprodIsoDirectSum Z).hom x with hd
  refine ⟨d.support, fun i => d i, ?_⟩
  have h1 : x = (ModuleCat.coprodIsoDirectSum Z).inv d := by
    rw [hd, ← ModuleCat.comp_apply]
    simp
  have h2 := DirectSum.sum_support_of d
  rw [h1]
  conv_lhs => rw [← h2]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← DirectSum.lof_eq_of ℤ, ModuleCat.lof_coprodIsoDirectSum_inv_apply]

variable (R : ModuleCat.{u} ℤ) (X : TopCat.{u})

/-! ### The support of a finite set of singular simplices -/

/-- The union of the images of the singular simplices in a finite set `S`. -/
def simplexSupport (k : ℕ) (S : Finset ((TopCat.toSSet.obj X) _⦋k⦌)) : Set X :=
  ⋃ σ ∈ S, Set.range (X.toSSetObjEquiv _ σ)

lemma isCompact_simplexSupport (k : ℕ) (S : Finset ((TopCat.toSSet.obj X) _⦋k⦌)) :
    IsCompact (simplexSupport X k S) :=
  S.isCompact_biUnion fun σ _ => isCompact_range (X.toSSetObjEquiv _ σ).continuous

lemma mem_singSub_simplexSupport {k : ℕ} {S : Finset ((TopCat.toSSet.obj X) _⦋k⦌)}
    {σ : (TopCat.toSSet.obj X) _⦋k⦌} (hσ : σ ∈ S) :
    σ ∈ (singSub X (simplexSupport X k S)).obj _ :=
  (mem_singSub_iff X _ σ).2 (Set.subset_biUnion_of_mem (u := fun σ => Set.range
    (X.toSSetObjEquiv _ σ)) hσ)

/-- The chain map induced by the inclusion of the subcomplex `singSub X K`. -/
abbrev singSubChainMap (K : Set X) :
    ((singSub X K : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}).chainComplex R ⟶ C R X :=
  SSet.chainComplexMap (singSub X K).ι R

instance (K : Set X) (k : ℕ) : Mono ((singSubChainMap R X K).f k) :=
  inferInstanceAs (Mono ((SSet.chainComplexMap (singSub X K).pair.hom R).f k))

instance (K : Set X) : Mono (singSubChainMap R X K) :=
  inferInstanceAs (Mono (SSet.chainComplexMap (singSub X K).pair.hom R))

/-- Every singular chain is supported on a compact subset: it lies in the image of the chains
of `singSub X K` for some compact `K`. -/
theorem exists_isCompact_singSubChainMap_f_eq (k : ℕ) (x : (C R X).X k) :
    ∃ K : Set X, IsCompact K ∧ ∃ w, (singSubChainMap R X K).f k w = x := by
  obtain ⟨S, y, hS⟩ :=
    exists_finset_sum_ι (fun _ : (TopCat.toSSet.obj X) _⦋k⦌ => R) x
  refine ⟨simplexSupport X k S, isCompact_simplexSupport X k S, ?_⟩
  have hmem :
      x ∈ LinearMap.range ((singSubChainMap R X (simplexSupport X k S)).f k).hom := by
    rw [hS]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    refine ⟨SSet.ιChainComplex (R := R) (X := ((singSub X (simplexSupport X k S) :
      (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}))
      ⟨σ, mem_singSub_simplexSupport X hσ⟩ (y σ), ?_⟩
    exact ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f _ _ (singSub X (simplexSupport X k S)).ι R
        ⟨σ, mem_singSub_simplexSupport X hσ⟩) (y σ)
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w, hw⟩

/-- If a cycle `z` of `M` lifts along a degreewise monomorphism `φ : L ⟶ M` at the level of
chains, then its homology class lies in the image of `homologyMap φ`. -/
lemma homologyπ_mem_range_homologyMap {L M : ChainComplex (ModuleCat.{u} ℤ) ℕ} (φ : L ⟶ M)
    [∀ j, Mono (φ.f j)] (k : ℕ) (z : M.cycles k) (w : L.X k)
    (hw : φ.f k w = M.iCycles k z) :
    M.homologyπ k z ∈ Set.range (homologyMap φ k) := by
  have hdw : L.d k ((ComplexShape.down ℕ).next k) w = 0 := by
    apply (ModuleCat.mono_iff_injective (φ.f _)).1 inferInstance
    rw [← ModuleCat.comp_apply, ← φ.comm, ModuleCat.comp_apply, hw, ← ModuleCat.comp_apply,
      iCycles_d, map_zero]
    simp
  have hw' : L.iCycles k (L.cyclesMk w _ rfl hdw) = w := L.i_cyclesMk w _ rfl hdw
  have hcyc : cyclesMap φ k (L.cyclesMk w _ rfl hdw) = z := by
    apply (ModuleCat.mono_iff_injective (M.iCycles k)).1 inferInstance
    rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply, hw', hw]
  refine ⟨L.homologyπ k (L.cyclesMk w _ rfl hdw), ?_⟩
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply, hcyc]

/-- Every singular homology class of `X` comes from a compact subspace `K ⊆ X`. -/
theorem exists_isCompact_mem_range_inclMap (k : ℕ) (c : H R X k) :
    ∃ K : Set X, IsCompact K ∧ c ∈ Set.range (inclMap R X K k) := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((C R X).homologyπ k)).1 inferInstance c
  obtain ⟨K, hK, w, hw⟩ :=
    exists_isCompact_singSubChainMap_f_eq R X k ((C R X).iCycles k z)
  obtain ⟨a, ha⟩ := homologyπ_mem_range_homologyMap (singSubChainMap R X K) k z w hw
  refine ⟨K, hK, (HIso X R K k).hom a, ?_⟩
  rw [← ModuleCat.comp_apply, HIso_hom_inclMap]
  exact ha.trans hz

/-! ### Monotonicity of the range -/

lemma inclMap_inclOfLE {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    homologyMap ((Cf R).map (inclOfLE h)) n ≫ inclMap R X B n = inclMap R X A n := by
  change homologyMap ((Cf R).map (inclOfLE h)) n ≫ homologyMap ((Cf R).map (incl X B)) n =
    homologyMap ((Cf R).map (incl X A)) n
  rw [← homologyMap_comp, ← Functor.map_comp, inclOfLE_incl]

lemma range_inclMap_mono {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    Set.range (inclMap R X A n) ⊆ Set.range (inclMap R X B n) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨homologyMap ((Cf R).map (inclOfLE h)) n a, ?_⟩
  rw [← inclMap_inclOfLE R X h n]
  rfl

/-- Every homology class comes from a compact subspace containing a prescribed compact set. -/
theorem exists_isCompact_superset_mem_range_inclMap (k : ℕ) (c : H R X k) {K₀ : Set X}
    (hK₀ : IsCompact K₀) :
    ∃ K : Set X, IsCompact K ∧ K₀ ⊆ K ∧ c ∈ Set.range (inclMap R X K k) := by
  obtain ⟨K, hK, hc⟩ := exists_isCompact_mem_range_inclMap R X k c
  exact ⟨K₀ ∪ K, hK₀.union hK, Set.subset_union_left,
    range_inclMap_mono R X Set.subset_union_right k hc⟩

/-! ### The empty pair -/

instance hasDimensionLT_zero_pair_empty_left : (pair X ∅).left.HasDimensionLT 0 := by
  rw [← SSet.notNonempty_iff_hasDimensionLT_zero]
  rintro ⟨σ⟩
  exact ((TopCat.of (∅ : Set X)).toSSetObjEquiv _ σ (Classical.arbitrary _)).2

instance isIso_relπ_empty (k : ℕ) : IsIso (relπ R X ∅ k) :=
  inferInstanceAs (IsIso ((pair X ∅).homologyπ R k))

/-- `H_k(X, ∅) ≅ H_k(X)`, the inverse being `relπ R X ∅ k`. -/
def HrelEmptyIso (k : ℕ) : Hrel R X ∅ k ≅ H R X k := (asIso (relπ R X ∅ k)).symm

@[simp]
lemma HrelEmptyIso_inv (k : ℕ) : (HrelEmptyIso R X k).inv = relπ R X ∅ k := rfl

@[simp]
lemma relπ_HrelEmptyIso_hom (k : ℕ) : relπ R X ∅ k ≫ (HrelEmptyIso R X k).hom = 𝟙 _ := by
  rw [← HrelEmptyIso_inv, Iso.inv_hom_id]

@[simp]
lemma HrelEmptyIso_hom_relπ (k : ℕ) : (HrelEmptyIso R X k).hom ≫ relπ R X ∅ k = 𝟙 _ := by
  rw [← HrelEmptyIso_inv, Iso.hom_inv_id]

/-! ### The full pair -/

lemma incl_univ_eq : incl X Set.univ = (TopCat.isoOfHomeo (Homeomorph.Set.univ X)).hom := rfl

instance isIso_incl_univ : IsIso (incl X Set.univ) := by
  rw [incl_univ_eq]
  infer_instance

instance isIso_pair_univ_hom : IsIso (pair X Set.univ).hom :=
  inferInstanceAs (IsIso (TopCat.toSSet.map (incl X Set.univ)))

theorem isZero_Hrel_univ (k : ℕ) : IsZero (Hrel R X Set.univ k) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) k).map_isZero
    (SSetPair.isZero_chainComplex (pair X Set.univ) R)

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Support

/-! ===== ported module `Submission.Homology.Local.LocalGood` ===== -/
section Ported_Submission_Homology_Local_LocalGood
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# The local-homology predicate `LocalGood` (Hatcher, Lemma 3.27(a), uniqueness form)

For a coefficient module `R`, a space `X`, a degree `n` and a subset `A ⊆ X` we say that `A` is
*locally good* (`LocalGood R X n A`) when

* `H_i(X, X ∖ A) = 0` for every `i > n`, and
* a class `α ∈ H_n(X, X ∖ A)` all of whose *point restrictions*
  `H_n(X, X ∖ A) → H_n(X, X ∖ {x})`, `x ∈ A`, vanish is itself zero.

This is exactly the content of Hatcher's Lemma 3.27(a) (vanishing above the dimension and
uniqueness of classes with prescribed point restrictions); the existence half of 3.27 is never
needed.

This file provides

* accessors `LocalGood.isZero`, `LocalGood.eq_zero`, `LocalGood.of_eq`;
* `LocalGood.empty`: the empty set is locally good in every space and degree;
* `LocalGood.of_mono_ptRes`: a set with the vanishing property and one point whose point
  restriction is a monomorphism is locally good;
* `LocalGood.of_iso`, `LocalGood.of_iso_map`: transport of `LocalGood` along a family of
  isomorphisms of relative homology groups compatible with the point restrictions;
* the base cases in `EU n := ULift.{u} (EuclideanSpace ℝ (Fin n))`, `n ≥ 1`:
  `LocalGood.singleton` (points) and `LocalGood.of_convex` (compact convex sets).
-/

open CategoryTheory Limits

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

/-- **Hatcher 3.27(a), uniqueness form.** `A ⊆ X` is *locally good in degree `n`* if
`H_i(X, X ∖ A) = 0` for `i > n` and a class in `H_n(X, X ∖ A)` whose point restrictions to
`H_n(X, X ∖ {x})` vanish for every `x ∈ A` is zero. -/
def LocalGood (X : TopCat.{u}) (n : ℕ) (A : Set X) : Prop :=
  (∀ i, n < i → IsZero (Hrel R X Aᶜ i)) ∧
    ∀ α : Hrel R X Aᶜ n, (∀ x (hx : x ∈ A), HrelMap R (𝟙 X) (compl_mapsTo hx) n α = 0) → α = 0

variable {R}

/-- an element of a zero module is zero -/
lemma eq_zero_of_isZero {M : ModuleCat.{u} ℤ} (h : IsZero M) (m : M) : m = 0 :=
  (ModuleCat.isZero_iff_subsingleton.1 h).elim m 0

namespace LocalGood

variable {X : TopCat.{u}} {n : ℕ} {A : Set X}

/-- vanishing above the dimension -/
theorem isZero (h : LocalGood R X n A) {i : ℕ} (hi : n < i) : IsZero (Hrel R X Aᶜ i) :=
  h.1 i hi

/-- a class with vanishing point restrictions is zero -/
theorem eq_zero (h : LocalGood R X n A) {α : Hrel R X Aᶜ n}
    (hα : ∀ x (hx : x ∈ A), HrelMap R (𝟙 X) (compl_mapsTo hx) n α = 0) : α = 0 :=
  h.2 α hα

theorem of_eq (h : LocalGood R X n A) {A' : Set X} (e : A = A') : LocalGood R X n A' :=
  e ▸ h

/-- the empty set is locally good in every space and every degree -/
theorem empty (X : TopCat.{u}) (n : ℕ) : LocalGood R X n (∅ : Set X) := by
  refine ⟨fun i _ => ?_, fun α _ => eq_zero_of_isZero ?_ α⟩ <;>
  · rw [Set.compl_empty]
    exact isZero_Hrel_univ R X _

/-- if `A` satisfies the vanishing condition and the point restriction at a single point
`x ∈ A` is a monomorphism, then `A` is locally good -/
theorem of_mono_ptRes (hvan : ∀ i, n < i → IsZero (Hrel R X Aᶜ i)) {x : X} (hx : x ∈ A)
    (hmono : Mono (HrelMap R (𝟙 X) (compl_mapsTo hx) n)) : LocalGood R X n A := by
  refine ⟨hvan, fun α hα => ?_⟩
  apply (ModuleCat.mono_iff_injective _).1 hmono
  rw [hα x hx, map_zero]

/-- **Transport along isomorphisms.** If the relative groups of `(X, X ∖ A)` and
`(Y, Y ∖ B)` are isomorphic in every degree, and every point `y ∈ B` is matched by a point
`x ∈ A` together with a map `H_n(X, X ∖ {x}) → H_n(Y, Y ∖ {y})` making the point restrictions
commute, then `LocalGood` for `B` implies `LocalGood` for `A`. -/
theorem of_iso {Y : TopCat.{u}} {B : Set Y} (i : ∀ k, Hrel R X Aᶜ k ≅ Hrel R Y Bᶜ k)
    (hpt : ∀ y (hy : y ∈ B), ∃ x, ∃ hx : x ∈ A, ∃ j : Hrel R X {x}ᶜ n ⟶ Hrel R Y {y}ᶜ n,
      (i n).hom ≫ HrelMap R (𝟙 Y) (compl_mapsTo hy) n =
        HrelMap R (𝟙 X) (compl_mapsTo hx) n ≫ j)
    (hB : LocalGood R Y n B) : LocalGood R X n A := by
  refine ⟨fun k hk => (hB.1 k hk).of_iso (i k), fun α hα => ?_⟩
  have hβ : (i n).hom α = 0 := by
    refine hB.2 _ fun y hy => ?_
    obtain ⟨x, hx, j, hj⟩ := hpt y hy
    rw [← ModuleCat.comp_apply, hj, ModuleCat.comp_apply, hα x hx, map_zero]
  apply (ModuleCat.mono_iff_injective (i n).hom).1 inferInstance
  rw [hβ, map_zero]

/-- `of_iso` for a map of points `f : X → Y` sending `A` onto `B`, with the point maps
given by a family `j` indexed by `x ∈ A` -/
theorem of_iso_map {Y : TopCat.{u}} {B : Set Y} (f : X → Y) (hf : ∀ x ∈ A, f x ∈ B)
    (hsurj : ∀ y ∈ B, ∃ x ∈ A, f x = y) (i : ∀ k, Hrel R X Aᶜ k ≅ Hrel R Y Bᶜ k)
    (j : ∀ x, x ∈ A → (Hrel R X {x}ᶜ n ⟶ Hrel R Y {f x}ᶜ n))
    (hj : ∀ x (hx : x ∈ A), (i n).hom ≫ HrelMap R (𝟙 Y) (compl_mapsTo (hf x hx)) n =
      HrelMap R (𝟙 X) (compl_mapsTo hx) n ≫ j x hx)
    (hB : LocalGood R Y n B) : LocalGood R X n A := by
  refine of_iso i (fun y hy => ?_) hB
  obtain ⟨x, hx, rfl⟩ := hsurj y hy
  exact ⟨x, hx, j x hx, hj x hx⟩

/-- `LocalGood` is invariant under isomorphisms in both directions (bijective point matching) -/
theorem iff_of_iso {Y : TopCat.{u}} {B : Set Y} (i : ∀ k, Hrel R X Aᶜ k ≅ Hrel R Y Bᶜ k)
    (hpt : ∀ y (hy : y ∈ B), ∃ x, ∃ hx : x ∈ A, ∃ j : Hrel R X {x}ᶜ n ≅ Hrel R Y {y}ᶜ n,
      (i n).hom ≫ HrelMap R (𝟙 Y) (compl_mapsTo hy) n =
        HrelMap R (𝟙 X) (compl_mapsTo hx) n ≫ j.hom)
    (hpt' : ∀ x (hx : x ∈ A), ∃ y, ∃ hy : y ∈ B, ∃ j : Hrel R X {x}ᶜ n ≅ Hrel R Y {y}ᶜ n,
      (i n).hom ≫ HrelMap R (𝟙 Y) (compl_mapsTo hy) n =
        HrelMap R (𝟙 X) (compl_mapsTo hx) n ≫ j.hom) :
    LocalGood R X n A ↔ LocalGood R Y n B := by
  constructor
  · refine fun hA => of_iso (fun k => (i k).symm) (fun x hx => ?_) hA
    obtain ⟨y, hy, j, hj⟩ := hpt' x hx
    refine ⟨y, hy, j.inv, ?_⟩
    rw [Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, hj, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · exact fun hB => of_iso i (fun y hy => by
      obtain ⟨x, hx, j, hj⟩ := hpt y hy
      exact ⟨x, hx, j.hom, hj⟩) hB

/-! ### Base cases in Euclidean space -/

/-- **Compact convex sets are locally good.** For `n ≥ 1` and a compact convex
`C ⊆ ℝⁿ`, `H_i(ℝⁿ, ℝⁿ ∖ C) = 0` for `i > n` and point restrictions detect classes in degree
`n`. -/
theorem of_convex {n : ℕ} (hn : 1 ≤ n) {C : Set (EU.{u} n)} (hC : Convex ℝ C)
    (hCc : IsCompact C) : LocalGood R (TopCat.of (EU n)) n C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact empty _ _
  · exact of_mono_ptRes (fun i hi => isZero_Hrel_compl_convex R hC hCc ⟨x, hx⟩ hi) hx
      (have := isIso_ptRes_of_convex R hn hC hCc hx n; inferInstance)

/-- **Points are locally good** in `ℝⁿ`, `n ≥ 1`. -/
theorem singleton {n : ℕ} (hn : 1 ≤ n) (x : EU.{u} n) :
    LocalGood R (TopCat.of (EU n)) n {x} :=
  of_convex hn (convex_singleton x) isCompact_singleton

end LocalGood

end PoincareHighDim.SingularPair

end
end Ported_Submission_Homology_Local_LocalGood

/-! ===== ported module `Submission.Homology.MayerVietoris.RelativeMV` ===== -/
section Ported_Submission_Homology_MayerVietoris_RelativeMV
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# The relative Mayer–Vietoris short exact sequence

For a simplicial set `K` and two subcomplexes `A B : K.Subcomplex`, the relative chain complexes
`C(K, A) := C(K)/C(A)` (`SSet.Subcomplex.pair`, `SSetPair.chainComplex`) fit into a short exact
sequence

`0 ⟶ C(K, A ⊓ B) ⟶ C(K, A) ⊞ C(K, B) ⟶ C(K, A ⊔ B) ⟶ 0`

(`quotMV`, `quotMV_shortExact`), with the sign convention of `mvShortComplex`: the first
map is `biprod.lift q₁ (-q₂)` and the second is `biprod.desc r₁ r₂`, where the `q`'s and `r`'s
are the maps `quotMap` induced by the inclusions of subcomplexes.

The proof is the snake lemma (`CategoryTheory.ShortComplex.SnakeInput`) applied to the
morphism of short exact sequences of chain complexes

```
0 ⟶ C(A ⊓ B) ⟶ C(A) ⊞ C(B) ⟶ C(A ⊔ B) ⟶ 0        (Mayer–Vietoris, `MVShortExact.lean`)
       |            |              |
       v            v              v
0 ⟶   C(K)   ⟶  C(K) ⊞ C(K)  ⟶   C(K)   ⟶ 0        (split sequence, `splitShortComplex`)
```

whose kernel is zero (all vertical maps are mono) and whose cokernel is `quotMV`.

From the short exact sequence we extract the relative Mayer–Vietoris long exact sequence, both
in raw form (`quotMVδ`, `quotMV_exact₁`, `quotMV_exact₂`, `quotMV_exact₃`, middle term
`(C(K, A) ⊞ C(K, B)).homology n`) and in the packaged form with middle term
`H_n(K, A) ⊞ H_n(K, B)` (`quotMVLift`, `quotMVDesc`, `quotMV_exact₁'`, `quotMV_exact₂'`,
`quotMV_exact₃'`).

Everything is universe polymorphic (`SSet.{u}`, `ModuleCat.{u} ℤ`).
-/

open CategoryTheory Limits Simplicial Opposite HomologicalComplex

open scoped ZeroObject

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

/-! ### Cokernel coforks of biproducts -/

section BiprodCofork

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} {f₁ : X₁ ⟶ Y₁} {π₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Y₂} {π₂ : Y₂ ⟶ Z₂}

lemma biprod_map_map_condition (w₁ : f₁ ≫ π₁ = 0) (w₂ : f₂ ≫ π₂ = 0) :
    biprod.map f₁ f₂ ≫ biprod.map π₁ π₂ = 0 := by
  apply biprod.hom_ext' <;> simp [biprod.inl_map_assoc, biprod.inr_map_assoc,
    reassoc_of% w₁, reassoc_of% w₂]

/-- the biproduct of two colimit cokernel coforks is a colimit cokernel cofork -/
def isColimitBiprodCokernelCofork (w₁ : f₁ ≫ π₁ = 0) (w₂ : f₂ ≫ π₂ = 0)
    (h₁ : IsColimit (CokernelCofork.ofπ π₁ w₁)) (h₂ : IsColimit (CokernelCofork.ofπ π₂ w₂)) :
    IsColimit (CokernelCofork.ofπ (biprod.map π₁ π₂) (biprod_map_map_condition w₁ w₂)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} h hh ↦ biprod.desc
      (Cofork.IsColimit.desc h₁ (biprod.inl ≫ h) (by
        rw [zero_comp, ← biprod.inl_map_assoc, hh, comp_zero]))
      (Cofork.IsColimit.desc h₂ (biprod.inr ≫ h) (by
        rw [zero_comp, ← biprod.inr_map_assoc, hh, comp_zero])))
    (fun {W} h hh ↦ by
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, biprod.inl_desc]
        exact Cofork.IsColimit.π_desc' h₁ _ _
      · rw [biprod.inr_map_assoc, biprod.inr_desc]
        exact Cofork.IsColimit.π_desc' h₂ _ _)
    (fun {W} h hh m hm ↦ by
      apply biprod.hom_ext'
      · apply Cofork.IsColimit.hom_ext h₁
        rw [biprod.inl_desc, Cofork.IsColimit.π_desc', ← hm, Cofork.π_ofπ, biprod.inl_map_assoc]
      · apply Cofork.IsColimit.hom_ext h₂
        rw [biprod.inr_desc, Cofork.IsColimit.π_desc', ← hm, Cofork.π_ofπ, biprod.inr_map_assoc])

end BiprodCofork

/-! ### The split short exact sequence `X ⟶ X ⊞ X ⟶ X` -/

section Split

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] (X : C)

@[simp]
lemma split_lift_desc :
    biprod.lift (𝟙 X) (-𝟙 X) ≫ biprod.desc (𝟙 X) (𝟙 X) = 0 := by
  simp

/-- the split short complex `X ⟶ X ⊞ X ⟶ X`, `x ↦ (x, -x)`, `(x, y) ↦ x + y` -/
def splitShortComplex : ShortComplex C :=
  ShortComplex.mk (biprod.lift (𝟙 X) (-𝟙 X)) (biprod.desc (𝟙 X) (𝟙 X)) (split_lift_desc X)

@[simp] lemma splitShortComplex_X₁ : (splitShortComplex X).X₁ = X := rfl
@[simp] lemma splitShortComplex_X₂ : (splitShortComplex X).X₂ = (X ⊞ X) := rfl
@[simp] lemma splitShortComplex_X₃ : (splitShortComplex X).X₃ = X := rfl
@[simp] lemma splitShortComplex_f : (splitShortComplex X).f = biprod.lift (𝟙 X) (-𝟙 X) := rfl
@[simp] lemma splitShortComplex_g : (splitShortComplex X).g = biprod.desc (𝟙 X) (𝟙 X) := rfl

lemma split_id :
    biprod.fst ≫ biprod.lift (𝟙 X) (-𝟙 X) + biprod.desc (𝟙 X) (𝟙 X) ≫ biprod.inr =
      𝟙 (X ⊞ X) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

/-- the split short complex is split -/
def splitShortComplexSplitting : (splitShortComplex X).Splitting where
  r := biprod.fst
  s := biprod.inr
  f_r := biprod.lift_fst _ _
  s_g := biprod.inr_desc _ _
  id := split_id X

lemma splitShortComplex_shortExact [HasZeroObject C] : (splitShortComplex X).ShortExact :=
  (splitShortComplexSplitting X).shortExact

end Split

/-! ### Morphisms of pairs induced by inclusions of subcomplexes -/

variable {K : SSet.{u}} (A B : K.Subcomplex)

/-- the morphism of pairs `(K, A) ⟶ (K, B)` induced by `A ≤ B` -/
def pairOfLE {A B : K.Subcomplex} (h : A ≤ B) : A.pair ⟶ B.pair :=
  (SSet.Subcomplex.toPairFunctor K).map (homOfLE h)

@[simp]
lemma pairOfLE_left {A B : K.Subcomplex} (h : A ≤ B) :
    (pairOfLE h).left = SSet.Subcomplex.homOfLE h := rfl

@[simp]
lemma pairOfLE_right {A B : K.Subcomplex} (h : A ≤ B) : (pairOfLE h).right = 𝟙 K := rfl

lemma pairOfLE_comp {A B C : K.Subcomplex} (h : A ≤ B) (h' : B ≤ C) :
    pairOfLE h ≫ pairOfLE h' = pairOfLE (h.trans h') := by
  rw [pairOfLE, pairOfLE, ← Functor.map_comp]
  rfl

lemma pairOfLE_refl (A : K.Subcomplex) : pairOfLE (le_refl A) = 𝟙 A.pair :=
  (SSet.Subcomplex.toPairFunctor K).map_id A

variable (R : ModuleCat.{u} ℤ)

/-- `C(K, A) ⟶ C(K, B)` induced by `A ≤ B` -/
abbrev quotMap {A B : K.Subcomplex} (h : A ≤ B) :
    A.pair.chainComplex R ⟶ B.pair.chainComplex R :=
  SSetPair.chainComplexMap (pairOfLE h) R

lemma quotMap_comp {A B C : K.Subcomplex} (h : A ≤ B) (h' : B ≤ C) :
    quotMap R h ≫ quotMap R h' = quotMap R (h.trans h') := by
  rw [quotMap, quotMap, quotMap, ← Functor.map_comp, pairOfLE_comp]

lemma quotMap_refl (A : K.Subcomplex) : quotMap R (le_refl A) = 𝟙 _ := by
  rw [quotMap, pairOfLE_refl]
  exact CategoryTheory.Functor.map_id _ _

lemma chainComplexMap_pairOfLE_right {A B : K.Subcomplex} (h : A ≤ B) :
    SSet.chainComplexMap (pairOfLE h).right R = 𝟙 (K.chainComplex R) :=
  CategoryTheory.Functor.map_id _ _

/-- `C(K) ⟶ C(K, A)`, the projection, with source written as `K.chainComplex R` -/
abbrev quotπ (A : K.Subcomplex) : K.chainComplex R ⟶ A.pair.chainComplex R :=
  A.pair.chainComplexπ R

/-- `C(A) ⟶ C(K)`, the inclusion -/
abbrev subι (A : K.Subcomplex) : (A : SSet.{u}).chainComplex R ⟶ K.chainComplex R :=
  SSet.chainComplexMap A.ι R

instance mono_subι (A : K.Subcomplex) : Mono (subι R A) :=
  inferInstanceAs (Mono (SSet.chainComplexMap A.pair.hom R))

@[simp]
lemma subι_quotπ (A : K.Subcomplex) : subι R A ≫ quotπ R A = 0 :=
  A.pair.chainComplex_condition R

@[simp]
lemma quotπ_quotMap {A B : K.Subcomplex} (h : A ≤ B) :
    quotπ R A ≫ quotMap R h = quotπ R B := by
  have := (chainComplexMap_right_chainComplexπ R (pairOfLE h)).symm
  rw [chainComplexMap_pairOfLE_right] at this
  exact this.trans (Category.id_comp _)

/-! ### The relative Mayer–Vietoris short complex -/

/-- `C(K, A ⊓ B) ⟶ C(K, A)` -/
abbrev q₁ : (A ⊓ B).pair.chainComplex R ⟶ A.pair.chainComplex R :=
  quotMap R (inf_le_left : A ⊓ B ≤ A)

/-- `C(K, A ⊓ B) ⟶ C(K, B)` -/
abbrev q₂ : (A ⊓ B).pair.chainComplex R ⟶ B.pair.chainComplex R :=
  quotMap R (inf_le_right : A ⊓ B ≤ B)

/-- `C(K, A) ⟶ C(K, A ⊔ B)` -/
abbrev r₁ : A.pair.chainComplex R ⟶ (A ⊔ B).pair.chainComplex R :=
  quotMap R (le_sup_left : A ≤ A ⊔ B)

/-- `C(K, B) ⟶ C(K, A ⊔ B)` -/
abbrev r₂ : B.pair.chainComplex R ⟶ (A ⊔ B).pair.chainComplex R :=
  quotMap R (le_sup_right : B ≤ A ⊔ B)

lemma q₁_r₁ : q₁ A B R ≫ r₁ A B R = q₂ A B R ≫ r₂ A B R := by
  simp only [q₁, r₁, q₂, r₂, quotMap_comp]

@[simp]
lemma quot_lift_desc :
    biprod.lift (q₁ A B R) (-(q₂ A B R)) ≫ biprod.desc (r₁ A B R) (r₂ A B R) = 0 := by
  simp [q₁_r₁]

/-- the relative Mayer–Vietoris short complex
`C(K, A ⊓ B) ⟶ C(K, A) ⊞ C(K, B) ⟶ C(K, A ⊔ B)` -/
def quotMV : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (biprod.lift (q₁ A B R) (-(q₂ A B R))) (biprod.desc (r₁ A B R) (r₂ A B R))
    (quot_lift_desc A B R)

@[simp] lemma quotMV_X₁ : (quotMV A B R).X₁ = (A ⊓ B).pair.chainComplex R := rfl
@[simp] lemma quotMV_X₂ :
    (quotMV A B R).X₂ = (A.pair.chainComplex R ⊞ B.pair.chainComplex R) := rfl
@[simp] lemma quotMV_X₃ : (quotMV A B R).X₃ = (A ⊔ B).pair.chainComplex R := rfl
@[simp] lemma quotMV_f : (quotMV A B R).f = biprod.lift (q₁ A B R) (-(q₂ A B R)) := rfl
@[simp] lemma quotMV_g : (quotMV A B R).g = biprod.desc (r₁ A B R) (r₂ A B R) := rfl

/-- the morphism from the Mayer–Vietoris sequence of `A, B` into the split sequence of `K` -/
def mvToSplit : mvShortComplex A B R ⟶ splitShortComplex (K.chainComplex R) where
  τ₁ := subι R (A ⊓ B)
  τ₂ := biprod.map (subι R A) (subι R B)
  τ₃ := subι R (A ⊔ B)
  comm₁₂ := by
    dsimp only [mvShortComplex, splitShortComplex]
    apply biprod.hom_ext <;> simp [← Functor.map_comp]
  comm₂₃ := by
    dsimp only [mvShortComplex, splitShortComplex]
    apply biprod.hom_ext' <;> simp [← Functor.map_comp]

/-- the morphism from the split sequence of `K` onto the relative Mayer–Vietoris sequence -/
def splitToQuotMV : splitShortComplex (K.chainComplex R) ⟶ quotMV A B R where
  τ₁ := quotπ R (A ⊓ B)
  τ₂ := biprod.map (quotπ R A) (quotπ R B)
  τ₃ := quotπ R (A ⊔ B)
  comm₁₂ := by
    dsimp only [splitShortComplex, quotMV]
    apply biprod.hom_ext <;> simp
  comm₂₃ := by
    dsimp only [splitShortComplex, quotMV]
    apply biprod.hom_ext' <;> simp

lemma mvToSplit_splitToQuotMV : mvToSplit A B R ≫ splitToQuotMV A B R = 0 := by
  refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
  · exact subι_quotπ R (A ⊓ B)
  · exact biprod_map_map_condition (subι_quotπ R A) (subι_quotπ R B)
  · exact subι_quotπ R (A ⊔ B)

/-- the snake input `0 ⟶ MV(A, B) ⟶ split(K) ⟶ quotMV(A, B)` -/
def quotMVSnakeInput : ShortComplex.SnakeInput (ChainComplex (ModuleCat.{u} ℤ) ℕ) where
  L₀ := ShortComplex.mk (0 : (0 : ChainComplex (ModuleCat.{u} ℤ) ℕ) ⟶ 0) 0 zero_comp
  L₁ := mvShortComplex A B R
  L₂ := splitShortComplex (K.chainComplex R)
  L₃ := quotMV A B R
  v₀₁ := 0
  v₁₂ := mvToSplit A B R
  v₂₃ := splitToQuotMV A B R
  w₀₂ := zero_comp
  w₁₃ := mvToSplit_splitToQuotMV A B R
  h₀ := by
    apply ShortComplex.isLimitOfIsLimitπ
    · refine (KernelFork.isLimitMapConeEquiv _ _).symm
        (KernelFork.IsLimit.ofMonoOfIsZero _ ?_ (isZero_zero _))
      exact mono_subι R (A ⊓ B)
    · refine (KernelFork.isLimitMapConeEquiv _ _).symm
        (KernelFork.IsLimit.ofMonoOfIsZero _ ?_ (isZero_zero _))
      exact biprod.map_mono _ _
    · refine (KernelFork.isLimitMapConeEquiv _ _).symm
        (KernelFork.IsLimit.ofMonoOfIsZero _ ?_ (isZero_zero _))
      exact mono_subι R (A ⊔ B)
  h₃ := by
    apply ShortComplex.isColimitOfIsColimitπ
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm
        ((A ⊓ B).pair.isColimitCokernelCoforkChainComplex R)
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm
        (isColimitBiprodCokernelCofork (subι_quotπ R A) (subι_quotπ R B)
          (A.pair.isColimitCokernelCoforkChainComplex R)
          (B.pair.isColimitCokernelCoforkChainComplex R))
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm
        ((A ⊔ B).pair.isColimitCokernelCoforkChainComplex R)
  L₁_exact := (mvShortComplex_shortExact A B R).exact
  epi_L₁_g := (mvShortComplex_shortExact A B R).epi_g
  L₂_exact := (splitShortComplex_shortExact _).exact
  mono_L₂_f := (splitShortComplex_shortExact _).mono_f

lemma quotMVSnakeInput_L₃ : (quotMVSnakeInput A B R).L₃ = quotMV A B R := rfl

lemma quotMVSnakeInput_δ : (quotMVSnakeInput A B R).δ = 0 :=
  (isZero_zero _).eq_of_src _ _

/-- the relative Mayer–Vietoris short complex is short exact -/
theorem quotMV_shortExact : (quotMV A B R).ShortExact where
  exact := (quotMVSnakeInput A B R).L₃_exact
  mono_f := (quotMVSnakeInput A B R).L₂'_exact.mono_g (quotMVSnakeInput_δ A B R)
  epi_g := by
    have : Epi (quotMVSnakeInput A B R).L₂.g := (splitShortComplex_shortExact _).epi_g
    exact (quotMVSnakeInput A B R).epi_L₃_g

/-! ### The long exact sequence, raw form -/

/-- the relative Mayer–Vietoris connecting morphism `H_{n+1}(K, A ⊔ B) ⟶ H_n(K, A ⊓ B)` -/
def quotMVδ (n : ℕ) :
    (A ⊔ B).pair.homology R (n + 1) ⟶ (A ⊓ B).pair.homology R n :=
  (quotMV_shortExact A B R).δ (n + 1) n rfl

@[simp]
lemma quotMVδ_comp (n : ℕ) :
    quotMVδ A B R n ≫ homologyMap (biprod.lift (q₁ A B R) (-(q₂ A B R))) n = 0 :=
  (quotMV_shortExact A B R).δ_comp (n + 1) n rfl

@[simp]
lemma comp_quotMVδ (n : ℕ) :
    homologyMap (biprod.desc (r₁ A B R) (r₂ A B R)) (n + 1) ≫ quotMVδ A B R n = 0 :=
  (quotMV_shortExact A B R).comp_δ (n + 1) n rfl

lemma homologyMap_quot_lift_desc (n : ℕ) :
    homologyMap (biprod.lift (q₁ A B R) (-(q₂ A B R))) n ≫
      homologyMap (biprod.desc (r₁ A B R) (r₂ A B R)) n = 0 := by
  rw [← homologyMap_comp, quot_lift_desc, homologyMap_zero]

/-- `H_{n+1}(K, A ⊔ B) ⟶ H_n(K, A ⊓ B) ⟶ H_n(C(K, A) ⊞ C(K, B))` is exact -/
theorem quotMV_exact₁ (n : ℕ) :
    (ShortComplex.mk (quotMVδ A B R n) (homologyMap (biprod.lift (q₁ A B R) (-(q₂ A B R))) n)
      (quotMVδ_comp A B R n)).Exact :=
  (quotMV_shortExact A B R).homology_exact₁ (n + 1) n rfl

/-- `H_n(K, A ⊓ B) ⟶ H_n(C(K, A) ⊞ C(K, B)) ⟶ H_n(K, A ⊔ B)` is exact -/
theorem quotMV_exact₂ (n : ℕ) :
    (ShortComplex.mk (homologyMap (biprod.lift (q₁ A B R) (-(q₂ A B R))) n)
      (homologyMap (biprod.desc (r₁ A B R) (r₂ A B R)) n)
      (homologyMap_quot_lift_desc A B R n)).Exact :=
  (quotMV_shortExact A B R).homology_exact₂ n

/-- `H_{n+1}(C(K, A) ⊞ C(K, B)) ⟶ H_{n+1}(K, A ⊔ B) ⟶ H_n(K, A ⊓ B)` is exact -/
theorem quotMV_exact₃ (n : ℕ) :
    (ShortComplex.mk (homologyMap (biprod.desc (r₁ A B R) (r₂ A B R)) (n + 1)) (quotMVδ A B R n)
      (comp_quotMVδ A B R n)).Exact :=
  (quotMV_shortExact A B R).homology_exact₃ (n + 1) n rfl

/-! ### The long exact sequence with `H_n(K, A) ⊞ H_n(K, B)` -/

/-- homology of a biproduct of chain complexes is the biproduct of the homologies -/
def homologyBiprodIsoOf (X Y : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ) :
    (X ⊞ Y).homology n ≅ (X.homology n ⊞ Y.homology n) where
  hom := biprod.lift (homologyMap biprod.fst n) (homologyMap biprod.snd n)
  inv := biprod.desc (homologyMap biprod.inl n) (homologyMap biprod.inr n)
  hom_inv_id := by
    rw [biprod.lift_desc, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add,
      biprod.total, homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← homologyMap_comp]

/-- `H_n(K, A) ⟶ H_n(K, B)` induced by `A ≤ B` -/
abbrev quotHomologyMap {A B : K.Subcomplex} (h : A ≤ B) (n : ℕ) :
    A.pair.homology R n ⟶ B.pair.homology R n :=
  SSetPair.homologyMap (pairOfLE h) R n

lemma quotHomologyMap_comp {A B C : K.Subcomplex} (h : A ≤ B) (h' : B ≤ C) (n : ℕ) :
    quotHomologyMap R h n ≫ quotHomologyMap R h' n = quotHomologyMap R (h.trans h') n := by
  rw [quotHomologyMap, quotHomologyMap, quotHomologyMap, ← SSetPair.homologyMap_comp,
    pairOfLE_comp]

lemma quotHomologyMap_refl (A : K.Subcomplex) (n : ℕ) :
    quotHomologyMap R (le_refl A) n = 𝟙 _ := by
  rw [quotHomologyMap, pairOfLE_refl, SSetPair.homologyMap_id]

@[simp]
lemma homologyπ_quotHomologyMap {A B : K.Subcomplex} (h : A ≤ B) (n : ℕ) :
    A.pair.homologyπ R n ≫ quotHomologyMap R h n = B.pair.homologyπ R n := by
  rw [quotHomologyMap, SSetPair.homologyMap, SSetPair.homologyπ, ← homologyMap_comp]
  exact congrArg (fun φ ↦ homologyMap φ n) (quotπ_quotMap R h)

/-- `H_n(K, A ⊓ B) ⟶ H_n(K, A) ⊞ H_n(K, B)`, `x ↦ (x, -x)` -/
def quotMVLift (n : ℕ) :
    (A ⊓ B).pair.homology R n ⟶ (A.pair.homology R n ⊞ B.pair.homology R n) :=
  biprod.lift (quotHomologyMap R (inf_le_left : A ⊓ B ≤ A) n)
    (-(quotHomologyMap R (inf_le_right : A ⊓ B ≤ B) n))

/-- `H_n(K, A) ⊞ H_n(K, B) ⟶ H_n(K, A ⊔ B)`, `(x, y) ↦ x + y` -/
def quotMVDesc (n : ℕ) :
    (A.pair.homology R n ⊞ B.pair.homology R n) ⟶ (A ⊔ B).pair.homology R n :=
  biprod.desc (quotHomologyMap R (le_sup_left : A ≤ A ⊔ B) n)
    (quotHomologyMap R (le_sup_right : B ≤ A ⊔ B) n)

@[simp]
lemma quotMVLift_fst (n : ℕ) :
    quotMVLift A B R n ≫ biprod.fst = quotHomologyMap R (inf_le_left : A ⊓ B ≤ A) n :=
  biprod.lift_fst _ _

@[simp]
lemma quotMVLift_snd (n : ℕ) :
    quotMVLift A B R n ≫ biprod.snd = -quotHomologyMap R (inf_le_right : A ⊓ B ≤ B) n :=
  biprod.lift_snd _ _

@[simp]
lemma inl_quotMVDesc (n : ℕ) :
    biprod.inl ≫ quotMVDesc A B R n = quotHomologyMap R (le_sup_left : A ≤ A ⊔ B) n :=
  biprod.inl_desc _ _

@[simp]
lemma inr_quotMVDesc (n : ℕ) :
    biprod.inr ≫ quotMVDesc A B R n = quotHomologyMap R (le_sup_right : B ≤ A ⊔ B) n :=
  biprod.inr_desc _ _

lemma homologyMap_quot_lift_homologyBiprodIsoOf_hom (n : ℕ) :
    homologyMap (biprod.lift (q₁ A B R) (-(q₂ A B R))) n ≫
      (homologyBiprodIsoOf _ _ n).hom = quotMVLift A B R n := by
  dsimp only [homologyBiprodIsoOf, quotMVLift]
  apply biprod.hom_ext
  · simp [← homologyMap_comp]
  · simp [← homologyMap_comp, homologyMap_neg]

lemma homologyBiprodIsoOf_inv_homologyMap_quot_desc (n : ℕ) :
    (homologyBiprodIsoOf _ _ n).inv ≫ homologyMap (biprod.desc (r₁ A B R) (r₂ A B R)) n =
      quotMVDesc A B R n := by
  dsimp only [homologyBiprodIsoOf, quotMVDesc]
  apply biprod.hom_ext'
  · simp [← homologyMap_comp]
  · simp [← homologyMap_comp]

@[simp]
lemma quotMVδ_quotMVLift (n : ℕ) : quotMVδ A B R n ≫ quotMVLift A B R n = 0 := by
  rw [← homologyMap_quot_lift_homologyBiprodIsoOf_hom, quotMVδ_comp_assoc, zero_comp]

@[simp]
lemma quotMVLift_quotMVDesc (n : ℕ) : quotMVLift A B R n ≫ quotMVDesc A B R n = 0 := by
  rw [← homologyMap_quot_lift_homologyBiprodIsoOf_hom,
    ← homologyBiprodIsoOf_inv_homologyMap_quot_desc, Category.assoc, Iso.hom_inv_id_assoc,
    homologyMap_quot_lift_desc]

@[simp]
lemma quotMVDesc_quotMVδ (n : ℕ) : quotMVDesc A B R (n + 1) ≫ quotMVδ A B R n = 0 := by
  rw [← homologyBiprodIsoOf_inv_homologyMap_quot_desc, Category.assoc, comp_quotMVδ, comp_zero]

/-- `H_{n+1}(K, A ⊔ B) ⟶ H_n(K, A ⊓ B) ⟶ H_n(K, A) ⊞ H_n(K, B)` is exact -/
theorem quotMV_exact₁' (n : ℕ) :
    (ShortComplex.mk (quotMVδ A B R n) (quotMVLift A B R n)
      (quotMVδ_quotMVLift A B R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (quotMV_exact₁ A B R n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (homologyBiprodIsoOf _ _ n)
    (by simp) (by simp [homologyMap_quot_lift_homologyBiprodIsoOf_hom])

/-- `H_n(K, A ⊓ B) ⟶ H_n(K, A) ⊞ H_n(K, B) ⟶ H_n(K, A ⊔ B)` is exact -/
theorem quotMV_exact₂' (n : ℕ) :
    (ShortComplex.mk (quotMVLift A B R n) (quotMVDesc A B R n)
      (quotMVLift_quotMVDesc A B R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (quotMV_exact₂ A B R n)
  exact ShortComplex.isoMk (Iso.refl _) (homologyBiprodIsoOf _ _ n) (Iso.refl _)
    (by simp [homologyMap_quot_lift_homologyBiprodIsoOf_hom])
    (by simp [← homologyBiprodIsoOf_inv_homologyMap_quot_desc])

/-- `H_{n+1}(K, A) ⊞ H_{n+1}(K, B) ⟶ H_{n+1}(K, A ⊔ B) ⟶ H_n(K, A ⊓ B)` is exact -/
theorem quotMV_exact₃' (n : ℕ) :
    (ShortComplex.mk (quotMVDesc A B R (n + 1)) (quotMVδ A B R n)
      (quotMVDesc_quotMVδ A B R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (quotMV_exact₃ A B R n)
  exact ShortComplex.isoMk (homologyBiprodIsoOf _ _ (n + 1)) (Iso.refl _) (Iso.refl _)
    (by simp [← homologyBiprodIsoOf_inv_homologyMap_quot_desc]) (by simp)

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_MayerVietoris_RelativeMV

/-! ===== ported module `Submission.Homology.Relative.Excision` ===== -/
section Ported_Submission_Homology_Relative_Excision
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Excision

For a topological space `X` and subsets `U`, `V` whose interiors cover `X`, the inclusion of
pairs `(U, U ∩ V) ⟶ (X, V)` induces isomorphisms in relative singular homology
(`excision`, `excisionIso`).  The two classical forms are deduced from it:

* open covers (`excision_open`): `U`, `V` open with `U ∪ V = X`;
* the closed form (`excision_closed`): for `Z ⊆ A` with `closure Z ⊆ interior A`, the pair
  `(X ∖ Z, A ∖ Z) ⟶ (X, A)` induces isomorphisms in relative homology.

Here the subspace `U ∩ V` of `U` is written as `Subtype.val ⁻¹' V : Set (TopCat.of U)`, so that
the map of pairs is `pairMap (incl X U) _ : pair (TopCat.of U) (Subtype.val ⁻¹' V) ⟶ pair X V`
and the statement is `IsIso (HrelMap R (incl X U) _ n)`.

## Proof

The morphism of pairs factors in `SSetPair` as

`(U, U ∩ V) ≅ (singSub U, singSub (U ∩ V)) ≅ (singSub U, singSub V ⊓ singSub U)
  ⟶ (singSub V ⊔ singSub U, singSub V) ⟶ (X, V)`

(`pairMap_incl_factorisation`).  The first two maps are isomorphisms of pairs
(`restrictPairIso` from `Submission.Homology.SingularSubcomplex` and an equality of
subcomplexes), the third is `excisionPairMap`, which induces isomorphisms in relative homology
because the relative chain complexes are both cokernels of parallel legs of a pushout square
(`Submission.Homology.MayerVietoris.MVShortExact`), and the fourth (`supPairMap`) induces isomorphisms in
relative homology by the five lemma (`HomologicalComplex.HomologySequence.quasiIso_τ₃`) applied
to the short exact sequences of the two pairs: on the subspace it is an isomorphism of
simplicial sets, and on the total space it is the inclusion of the `{U, V}`-small chains,
a quasi-isomorphism by the small simplices theorem (`Submission.Homology.Subdivision.SmallSimplices`).

Everything is universe polymorphic (`TopCat.{u}`, coefficients `R : ModuleCat.{u} ℤ`).
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

/-! ### Quasi-isomorphisms of relative chain complexes -/

section PairQuasiIso

variable {P P' : SSetPair.{u}} (φ : P ⟶ P')

/-- The morphism of short exact sequences `0 → C(P.left) → C(P.right) → C(P) → 0` induced
by a morphism of pairs. -/
def pairShortComplexMap : P.chainComplexShortComplex R ⟶ P'.chainComplexShortComplex R :=
  ShortComplex.homMk (SSet.chainComplexMap φ.left R) (SSet.chainComplexMap φ.right R)
    (SSetPair.chainComplexMap φ R)
    (by
      dsimp only [SSetPair.chainComplexShortComplex]
      rw [← Functor.map_comp, ← Functor.map_comp, MorphismProperty.Arrow.w])
    (chainComplexMap_right_chainComplexπ R φ)

@[simp] lemma pairShortComplexMap_τ₁ :
    (pairShortComplexMap R φ).τ₁ = SSet.chainComplexMap φ.left R := rfl

@[simp] lemma pairShortComplexMap_τ₂ :
    (pairShortComplexMap R φ).τ₂ = SSet.chainComplexMap φ.right R := rfl

@[simp] lemma pairShortComplexMap_τ₃ :
    (pairShortComplexMap R φ).τ₃ = SSetPair.chainComplexMap φ R := rfl

/-- If a morphism of pairs induces quasi-isomorphisms on both members of the pairs, it induces
a quasi-isomorphism of relative chain complexes (five lemma). -/
theorem quasiIso_chainComplexMap_of_quasiIso
    (h₁ : QuasiIso (SSet.chainComplexMap φ.left R))
    (h₂ : QuasiIso (SSet.chainComplexMap φ.right R)) :
    QuasiIso (SSetPair.chainComplexMap φ R) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (pairShortComplexMap R φ)
    (P.shortExact_chainComplexShortComplex R) (P'.shortExact_chainComplexShortComplex R) h₁ h₂

theorem isIso_homologyMap_of_quasiIso
    (h₁ : QuasiIso (SSet.chainComplexMap φ.left R))
    (h₂ : QuasiIso (SSet.chainComplexMap φ.right R)) (n : ℕ) :
    IsIso (SSetPair.homologyMap φ R n) :=
  haveI := quasiIso_chainComplexMap_of_quasiIso R φ h₁ h₂
  (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

/-- An isomorphism of pairs induces isomorphisms in relative homology. -/
instance isIso_homologyMap_of_isIso [IsIso φ] (n : ℕ) : IsIso (SSetPair.homologyMap φ R n) :=
  inferInstanceAs (IsIso ((SSetPair.homologyFunctor.{u} R n).map φ))

end PairQuasiIso

/-! ### The factorisation of the inclusion of pairs `(U, U ∩ V) ⟶ (X, V)` -/

variable {X : TopCat.{u}} (U V : Set X)

lemma mapsTo_incl : Set.MapsTo (incl X U) (Subtype.val ⁻¹' V) V := fun _ hx ↦ hx

lemma singSub_inter_eq_inf_swap : singSub X (U ∩ V) = singSub X V ⊓ singSub X U := by
  rw [singSub_inf, inf_comm]

/-- The isomorphism of pairs
`(singSub U, singSub (U ∩ V)) ≅ (singSub U, singSub V ⊓ singSub U)` coming from the equality
`singSub (U ∩ V) = singSub V ⊓ singSub U`. -/
def infPairIso :
    SSetPair.of (SSet.Subcomplex.homOfLE (singSub_inter_le_left U V)) ≅
      pairInf (singSub X V) (singSub X U) :=
  MorphismProperty.Arrow.isoMk (SSet.Subcomplex.eqToIso (singSub_inter_eq_inf_swap U V))
    (Iso.refl _) (by
      rw [Iso.refl_hom]
      rfl)

@[simp] lemma infPairIso_hom_left :
    (infPairIso U V).hom.left =
      SSet.Subcomplex.homOfLE (singSub_inter_eq_inf_swap U V).le := rfl

@[simp] lemma infPairIso_hom_right : (infPairIso U V).hom.right = 𝟙 _ := rfl

/-- The morphism of pairs `(singSub V ⊔ singSub U, singSub V) ⟶ (X, V)`. -/
def supPairMap : pairSup (singSub X V) (singSub X U) ⟶ pair X V :=
  SSetPair.homMk (singSubIso X V).hom (singSub X V ⊔ singSub X U).ι (by
    show (singSubIso X V).hom ≫ TopCat.toSSet.map (incl X V) =
      SSet.Subcomplex.homOfLE (le_sup_left : singSub X V ≤ singSub X V ⊔ singSub X U) ≫
        (singSub X V ⊔ singSub X U).ι
    rw [singSubIso_hom_map_incl, SSet.Subcomplex.homOfLE_ι])

@[simp] lemma supPairMap_left : (supPairMap U V).left = (singSubIso X V).hom := rfl

@[simp] lemma supPairMap_right : (supPairMap U V).right = (singSub X V ⊔ singSub X U).ι := rfl

/-- the restriction `U ∩ V ⟶ V` of the inclusion `incl X U` -/
abbrev inclRestr : TopCat.of (Subtype.val ⁻¹' V : Set (TopCat.of U)) ⟶ TopCat.of V :=
  TopCat.ofHom ⟨(mapsTo_incl U V).restrict, by fun_prop⟩

lemma pairMap_incl_left :
    (pairMap (incl X U) (mapsTo_incl U V)).left = TopCat.toSSet.map (inclRestr U V) := rfl

lemma pairMap_incl_right :
    (pairMap (incl X U) (mapsTo_incl U V)).right = TopCat.toSSet.map (incl X U) := rfl

lemma restrictPairIso_hom_left :
    (restrictPairIso U V).hom.left = (restrictIso U V).hom := rfl

lemma restrictPairIso_hom_right :
    (restrictPairIso U V).hom.right = (singSubIso X U).inv := rfl

lemma inclRestr_incl : inclRestr U V ≫ incl X V = inclRestrict U V := rfl

lemma factorisation_left :
    TopCat.toSSet.map (inclRestr U V) =
      (restrictIso U V).hom ≫
        SSet.Subcomplex.homOfLE (singSub_inter_eq_inf_swap U V).le ≫
        SSet.Subcomplex.homOfLE (inf_le_left : singSub X V ⊓ singSub X U ≤ singSub X V) ≫
        (singSubIso X V).hom := by
  rw [← cancel_mono (TopCat.toSSet.map (incl X V)), ← Functor.map_comp, inclRestr_incl,
    Category.assoc, Category.assoc, Category.assoc, singSubIso_hom_map_incl,
    SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.homOfLE_ι, restrictIso_hom_ι]

lemma factorisation_right :
    TopCat.toSSet.map (incl X U) =
      (singSubIso X U).inv ≫ 𝟙 _ ≫
        SSet.Subcomplex.homOfLE (le_sup_right : singSub X U ≤ singSub X V ⊔ singSub X U) ≫
        (singSub X V ⊔ singSub X U).ι := by
  rw [Category.id_comp, SSet.Subcomplex.homOfLE_ι, singSubIso_inv_ι]

/-- The inclusion of pairs `(U, U ∩ V) ⟶ (X, V)` factors through the pairs of subcomplexes. -/
theorem pairMap_incl_factorisation :
    pairMap (incl X U) (mapsTo_incl U V) =
      (restrictPairIso U V).hom ≫ (infPairIso U V).hom ≫
        excisionPairMap (singSub X V) (singSub X U) ≫ supPairMap U V := by
  apply MorphismProperty.Arrow.Hom.ext
  · simp only [MorphismProperty.Comma.comp_hom, Comma.comp_left]
    exact factorisation_left U V
  · simp only [MorphismProperty.Comma.comp_hom, Comma.comp_right]
    exact factorisation_right U V

/-! ### Excision -/

section excision

variable {U V}

lemma iUnion_interior_coverFam_of_union (h : interior U ∪ interior V = Set.univ) :
    ⋃ b, interior (coverFam X U V b) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ interior U ∪ interior V := h ▸ Set.mem_univ x
  rw [Set.mem_iUnion]
  rcases hx with hx | hx
  · exact ⟨true, hx⟩
  · exact ⟨false, hx⟩

/-- For a cover by interiors, the inclusion of `singSub U ⊔ singSub V` is a
quasi-isomorphism (small simplices). -/
theorem quasiIso_sup_ι (h : interior U ∪ interior V = Set.univ) :
    QuasiIso (SSet.chainComplexMap (singSub X U ⊔ singSub X V).ι R) := by
  rw [← small_coverFam]
  exact quasiIso_smallChainMap R _ (iUnion_interior_coverFam_of_union h)

theorem quasiIso_supPairMap_left :
    QuasiIso (SSet.chainComplexMap (supPairMap U V).left R) :=
  quasiIso_of_isIso
    (((SSet.chainComplexFunctor.{u} (ModuleCat.{u} ℤ)).obj R).map (singSubIso X V).hom)

theorem quasiIso_supPairMap_right (h : interior U ∪ interior V = Set.univ) :
    QuasiIso (SSet.chainComplexMap (supPairMap U V).right R) := by
  rw [supPairMap_right]
  exact quasiIso_sup_ι R (by rwa [Set.union_comm])

theorem isIso_homologyMap_supPairMap (h : interior U ∪ interior V = Set.univ) (n : ℕ) :
    IsIso (SSetPair.homologyMap (supPairMap U V) R n) :=
  isIso_homologyMap_of_quasiIso R _ (quasiIso_supPairMap_left R)
    (quasiIso_supPairMap_right R h) n

/-- **Excision** for subsets whose interiors cover `X`: the inclusion of pairs
`(U, U ∩ V) ⟶ (X, V)` induces isomorphisms in relative homology. -/
theorem excision (h : interior U ∪ interior V = Set.univ) (n : ℕ) :
    IsIso (HrelMap R (incl X U) (mapsTo_incl U V) n) := by
  have := isIso_homologyMap_supPairMap R h n
  rw [HrelMap, pairMap_incl_factorisation, SSetPair.homologyMap_comp,
    SSetPair.homologyMap_comp, SSetPair.homologyMap_comp]
  infer_instance

/-- **Excision**: `H_n(U, U ∩ V) ≅ H_n(X, V)` when the interiors of `U` and `V` cover `X`. -/
def excisionIso (h : interior U ∪ interior V = Set.univ) (n : ℕ) :
    Hrel R (TopCat.of U) (Subtype.val ⁻¹' V) n ≅ Hrel R X V n :=
  @asIso _ _ _ _ _ (excision R h n)

lemma excisionIso_hom (h : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (excisionIso R h n).hom = HrelMap R (incl X U) (mapsTo_incl U V) n := rfl

/-- **Excision** for open covers: for `U`, `V` open with `U ∪ V = X`, the inclusion of pairs
`(U, U ∩ V) ⟶ (X, V)` induces isomorphisms in relative homology. -/
theorem excision_open (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    IsIso (HrelMap R (incl X U) (mapsTo_incl U V) n) :=
  excision R (by rwa [hU.interior_eq, hV.interior_eq]) n

/-- `H_n(U, U ∩ V) ≅ H_n(X, V)` for an open cover `{U, V}` of `X`. -/
def excisionOpenIso (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Hrel R (TopCat.of U) (Subtype.val ⁻¹' V) n ≅ Hrel R X V n :=
  @asIso _ _ _ _ _ (excision_open R hU hV hUV n)

variable (Z A : Set X)

lemma interior_compl_union_interior_of_closure_subset (hZ : closure Z ⊆ interior A) :
    interior Zᶜ ∪ interior A = Set.univ := by
  rw [interior_compl]
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ closure Z
  · exact Or.inr (hZ hx)
  · exact Or.inl hx

/-- **Excision**, closed form: if `closure Z ⊆ interior A`, the inclusion of pairs
`(X ∖ Z, A ∖ Z) ⟶ (X, A)` induces isomorphisms in relative homology. -/
theorem excision_closed (hZ : closure Z ⊆ interior A) (n : ℕ) :
    IsIso (HrelMap R (incl X Zᶜ) (mapsTo_incl Zᶜ A) n) :=
  excision R (interior_compl_union_interior_of_closure_subset Z A hZ) n

/-- `H_n(X ∖ Z, A ∖ Z) ≅ H_n(X, A)` when `closure Z ⊆ interior A`. -/
def excisionClosedIso (hZ : closure Z ⊆ interior A) (n : ℕ) :
    Hrel R (TopCat.of (Zᶜ : Set X)) (Subtype.val ⁻¹' A) n ≅ Hrel R X A n :=
  @asIso _ _ _ _ _ (excision_closed R Z A hZ n)

end excision

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_Relative_Excision

/-! ===== ported module `Submission.Homology.MayerVietoris.RelativeMVOpen` ===== -/
section Ported_Submission_Homology_MayerVietoris_RelativeMVOpen
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# The relative Mayer–Vietoris sequence for two open subsets

For two open subsets `P Q` of a space `X` we identify the relative homology groups
`Hrel R X (P ∪ Q) k`, `Hrel R X (P ∩ Q) k` with the homology of the pairs
`(Sing X, singSub P ⊔ singSub Q)`, `(Sing X, singSub P ⊓ singSub Q)` (`HrelSupIso`, `HrelInfIso`)
and transport the relative Mayer–Vietoris sequence of `RelativeMV.lean` to the exact sequence

`… ⟶ Hrel (X, P ∪ Q) (k+1) ⟶ Hrel (X, P ∩ Q) k ⟶ Hrel (X, P) k ⊞ Hrel (X, Q) k
  ⟶ Hrel (X, P ∪ Q) k ⟶ …`

(`relMVδ`, `relMV_exact₁`, `relMV_exact₂`, `relMV_exact₃`).

The key input is `quasiIso_subChainMap_sup_of_isOpen`: for open `P`, `Q` the inclusion
`singSub P ⊔ singSub Q ⟶ singSub (P ∪ Q)` is a quasi-isomorphism. It is obtained from the
small simplices theorem `quasiIso_sup_ι` applied to the open cover of the subspace `P ∪ Q` by
the preimages of `P` and `Q`, transported along `singSubIso`.

Corollaries: `mono_relMVLift`, `relMV_injective` and `isZero_Hrel_inter_of_isZero`.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ) {X : TopCat.{u}}

/-! ### Transport of the small simplices to a subspace -/

lemma image_sup {K L : SSet.{u}} (A B : K.Subcomplex) (f : K ⟶ L) :
    (A ⊔ B).image f = A.image f ⊔ B.image f :=
  le_antisymm ((SSet.Subcomplex.image_le_iff _ _ _).2 (sup_le
      ((SSet.Subcomplex.image_le_iff _ _ _).1 le_sup_left)
      ((SSet.Subcomplex.image_le_iff _ _ _).1 le_sup_right)))
    (sup_le (SSet.Subcomplex.image_monotone f le_sup_left)
      (SSet.Subcomplex.image_monotone f le_sup_right))

lemma image_singSub_incl {A W : Set X} (h : A ⊆ W) :
    (singSub (TopCat.of W) (Subtype.val ⁻¹' A)).image (TopCat.toSSet.map (incl X W)) =
      singSub X A := by
  rw [singSub, ← SSet.Subcomplex.range_comp, ← Functor.map_comp]
  change SSet.Subcomplex.range (TopCat.toSSet.map (inclRestrict W A)) = _
  rw [← singSub_inter_eq_range, Set.inter_eq_right.2 h]

variable (P Q : Set X)

/-- the subcomplex `singSub P' ⊔ singSub Q'` of the singular set of the subspace `P ∪ Q`,
where `P'`, `Q'` are the preimages of `P`, `Q` -/
abbrev supSub : (TopCat.toSSet.obj (TopCat.of (P ∪ Q : Set X))).Subcomplex :=
  singSub (TopCat.of (P ∪ Q : Set X)) (Subtype.val ⁻¹' P) ⊔
    singSub (TopCat.of (P ∪ Q : Set X)) (Subtype.val ⁻¹' Q)

lemma range_supSub_ι_comp :
    SSet.Subcomplex.range ((supSub P Q).ι ≫ TopCat.toSSet.map (incl X (P ∪ Q))) =
      singSub X P ⊔ singSub X Q := by
  rw [← SSet.Subcomplex.image_eq_range, image_sup,
    image_singSub_incl Set.subset_union_left, image_singSub_incl Set.subset_union_right]

instance mono_supSub_ι_comp : Mono ((supSub P Q).ι ≫ TopCat.toSSet.map (incl X (P ∪ Q))) :=
  mono_comp _ _

/-- the transported isomorphism of simplicial sets -/
def supTransportIso :
    ((supSub P Q : (TopCat.toSSet.obj (TopCat.of (P ∪ Q : Set X))).Subcomplex) : SSet.{u}) ≅
      ((singSub X P ⊔ singSub X Q : (TopCat.toSSet.obj X).Subcomplex) : SSet.{u}) :=
  asIso (SSet.Subcomplex.toRange ((supSub P Q).ι ≫ TopCat.toSSet.map (incl X (P ∪ Q)))) ≪≫
    SSet.Subcomplex.eqToIso (range_supSub_ι_comp P Q)

@[simp]
lemma supTransportIso_hom_ι :
    (supTransportIso P Q).hom ≫ (singSub X P ⊔ singSub X Q).ι =
      (supSub P Q).ι ≫ TopCat.toSSet.map (incl X (P ∪ Q)) := by
  simp only [supTransportIso, Iso.trans_hom, asIso_hom, SSet.Subcomplex.eqToIso_hom,
    Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]

lemma supTransportIso_hom_homOfLE_singSubIso_hom :
    (supTransportIso P Q).hom ≫ SSet.Subcomplex.homOfLE (singSub_sup_le X P Q) ≫
      (singSubIso X (P ∪ Q)).hom = (supSub P Q).ι := by
  rw [← cancel_mono (TopCat.toSSet.map (incl X (P ∪ Q))), Category.assoc, Category.assoc,
    singSubIso_hom_map_incl, SSet.Subcomplex.homOfLE_ι, supTransportIso_hom_ι]

variable {P Q}

lemma interior_preimage_union_eq_univ (hP : IsOpen P) (hQ : IsOpen Q) :
    interior (Subtype.val ⁻¹' P : Set (TopCat.of (P ∪ Q : Set X))) ∪
      interior (Subtype.val ⁻¹' Q : Set (TopCat.of (P ∪ Q : Set X))) = Set.univ := by
  rw [(hP.preimage continuous_subtype_val).interior_eq,
    (hQ.preimage continuous_subtype_val).interior_eq]
  exact Set.eq_univ_of_forall fun y ↦ y.2

/-- for open `P`, `Q`, the inclusion `singSub P ⊔ singSub Q ⟶ singSub (P ∪ Q)` is a
quasi-isomorphism (small simplices transported to the subspace `P ∪ Q`) -/
theorem quasiIso_subChainMap_sup_of_isOpen (hP : IsOpen P) (hQ : IsOpen Q) :
    QuasiIso (subChainMap R (singSub_sup_le X P Q)) := by
  have h1 : QuasiIso (SSet.chainComplexMap (supSub P Q).ι R) :=
    quasiIso_sup_ι R (X := TopCat.of (P ∪ Q : Set X)) (interior_preimage_union_eq_univ hP hQ)
  have h2 : SSet.chainComplexMap (supTransportIso P Q).hom R ≫
      (subChainMap R (singSub_sup_le X P Q) ≫
        SSet.chainComplexMap (singSubIso X (P ∪ Q)).hom R) =
      SSet.chainComplexMap (supSub P Q).ι R := by
    rw [subChainMap, ← Functor.map_comp, ← Functor.map_comp,
      supTransportIso_hom_homOfLE_singSubIso_hom]
  rw [← h2] at h1
  have h3 : QuasiIso (SSet.chainComplexMap (supTransportIso P Q).hom R) :=
    quasiIso_of_isIso
      (((SSet.chainComplexFunctor.{u} (ModuleCat.{u} ℤ)).obj R).map (supTransportIso P Q).hom)
  have h4 : QuasiIso (SSet.chainComplexMap (singSubIso X (P ∪ Q)).hom R) :=
    quasiIso_of_isIso
      (((SSet.chainComplexFunctor.{u} (ModuleCat.{u} ℤ)).obj R).map (singSubIso X (P ∪ Q)).hom)
  rw [quasiIso_iff_comp_left, quasiIso_iff_comp_right] at h1
  exact h1

/-! ### Identification of the relative homology groups -/

variable (P Q)

theorem isIso_quotHomologyMap_sup (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    IsIso (quotHomologyMap R (singSub_sup_le X P Q) k) :=
  isIso_homologyMap_of_quasiIso R (pairOfLE (singSub_sup_le X P Q))
    (by
      rw [pairOfLE_left]
      exact quasiIso_subChainMap_sup_of_isOpen R hP hQ)
    (by
      rw [chainComplexMap_pairOfLE_right]
      exact quasiIso_of_isIso (𝟙 _)) k

variable {P Q} in
/-- `H_k(singSub P ⊔ singSub Q) ≅ H_k(X, P ∪ Q)` for open `P`, `Q` -/
def HrelSupIso (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    (singSub X P ⊔ singSub X Q).pair.homology R k ≅ Hrel R X (P ∪ Q) k :=
  @asIso _ _ _ _ _ (isIso_quotHomologyMap_sup R P Q hP hQ k) ≪≫ HrelIso X R (P ∪ Q) k

variable {P Q} in
lemma HrelSupIso_hom (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    (HrelSupIso R hP hQ k).hom =
      quotHomologyMap R (singSub_sup_le X P Q) k ≫ (HrelIso X R (P ∪ Q) k).hom := rfl

/-- `H_k(singSub P ⊓ singSub Q) ≅ H_k(X, P ∩ Q)` -/
def HrelInfIso (k : ℕ) :
    (singSub X P ⊓ singSub X Q).pair.homology R k ≅ Hrel R X (P ∩ Q) k where
  hom := quotHomologyMap R (singSub_inf X P Q).symm.le k ≫ (HrelIso X R (P ∩ Q) k).hom
  inv := (HrelIso X R (P ∩ Q) k).inv ≫ quotHomologyMap R (singSub_inf X P Q).le k
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, quotHomologyMap_comp, quotHomologyMap_refl]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (quotHomologyMap R _ k), quotHomologyMap_comp,
      quotHomologyMap_refl, Category.id_comp, Iso.inv_hom_id]

lemma HrelInfIso_hom (k : ℕ) :
    (HrelInfIso R P Q k).hom =
      quotHomologyMap R (singSub_inf X P Q).symm.le k ≫ (HrelIso X R (P ∩ Q) k).hom := rfl

/-! ### Naturality of `HrelIso` in the subset -/

variable {P Q}

/-- an inclusion of subsets as a `MapsTo` statement for the identity (the form in which the
`HrelMap`s below are stated; by `HrelMap_congr` the proof is irrelevant) -/
lemma id_mapsTo {A B : Set X} (h : A ⊆ B) : Set.MapsTo (𝟙 X) A B := h

lemma id_comp_mapsTo {A B : Set X} (h : A ⊆ B) : Set.MapsTo (𝟙 X ≫ 𝟙 X) A B := h

lemma restr_id_eq_inclOfLE {A B : Set X} (h : A ⊆ B) :
    restr (𝟙 X) (id_mapsTo h) = inclOfLE h := rfl

lemma singSubPairIso_hom_pairMap_id {A B : Set X} (h : A ⊆ B) :
    (singSubPairIso X A).hom ≫ pairMap (𝟙 X) (id_mapsTo h) =
      pairOfLE (singSub_mono X h) ≫ (singSubPairIso X B).hom := by
  refine MorphismProperty.Comma.Hom.ext' (CommaMorphism.ext ?_ ?_)
  · change (singSubIso X A).hom ≫ TopCat.toSSet.map (restr (𝟙 X) h) =
      SSet.Subcomplex.homOfLE (singSub_mono X h) ≫ (singSubIso X B).hom
    rw [restr_id_eq_inclOfLE]
    exact singSubIso_hom_map_inclOfLE h
  · change 𝟙 _ ≫ TopCat.toSSet.map (𝟙 X) = 𝟙 _ ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id]

/-- `HrelIso` is natural with respect to inclusions of subsets -/
lemma HrelIso_hom_HrelMap_id {A B : Set X} (h : A ⊆ B) (k : ℕ) :
    (HrelIso X R A k).hom ≫ HrelMap R (𝟙 X) (id_mapsTo h) k =
      quotHomologyMap R (singSub_mono X h) k ≫ (HrelIso X R B k).hom := by
  rw [HrelIso_hom, HrelIso_hom]
  change SSetPair.homologyMap _ R k ≫ SSetPair.homologyMap _ R k =
    SSetPair.homologyMap _ R k ≫ SSetPair.homologyMap _ R k
  rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp,
    singSubPairIso_hom_pairMap_id h]

/-! ### The relative Mayer–Vietoris sequence -/

variable (P Q)

/-- `H_k(X, P ∩ Q) ⟶ H_k(X, P) ⊞ H_k(X, Q)`, `x ↦ (x, -x)` -/
abbrev relMVLift (k : ℕ) : Hrel R X (P ∩ Q) k ⟶ Hrel R X P k ⊞ Hrel R X Q k :=
  biprod.lift (HrelMap R (𝟙 X) (id_mapsTo (Set.inter_subset_left : P ∩ Q ⊆ P)) k)
    (-(HrelMap R (𝟙 X) (id_mapsTo (Set.inter_subset_right : P ∩ Q ⊆ Q)) k))

/-- `H_k(X, P) ⊞ H_k(X, Q) ⟶ H_k(X, P ∪ Q)`, `(x, y) ↦ x + y` -/
abbrev relMVDesc (k : ℕ) : Hrel R X P k ⊞ Hrel R X Q k ⟶ Hrel R X (P ∪ Q) k :=
  biprod.desc (HrelMap R (𝟙 X) (id_mapsTo (Set.subset_union_left : P ⊆ P ∪ Q)) k)
    (HrelMap R (𝟙 X) (id_mapsTo (Set.subset_union_right : Q ⊆ P ∪ Q)) k)

/-- the isomorphism `H_k(K, singSub P) ⊞ H_k(K, singSub Q) ≅ H_k(X, P) ⊞ H_k(X, Q)` -/
abbrev biprodHrelIso (k : ℕ) :
    ((singSub X P).pair.homology R k ⊞ (singSub X Q).pair.homology R k) ≅
      (Hrel R X P k ⊞ Hrel R X Q k) :=
  biprod.mapIso (HrelIso X R P k) (HrelIso X R Q k)

variable {P Q}

/-- the relative Mayer–Vietoris connecting morphism `H_{k+1}(X, P ∪ Q) ⟶ H_k(X, P ∩ Q)` -/
def relMVδ (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    Hrel R X (P ∪ Q) (k + 1) ⟶ Hrel R X (P ∩ Q) k :=
  (HrelSupIso R hP hQ (k + 1)).inv ≫ quotMVδ (singSub X P) (singSub X Q) R k ≫
    (HrelInfIso R P Q k).hom

lemma HrelSupIso_hom_relMVδ (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    (HrelSupIso R hP hQ (k + 1)).hom ≫ relMVδ R hP hQ k =
      quotMVδ (singSub X P) (singSub X Q) R k ≫ (HrelInfIso R P Q k).hom := by
  rw [relMVδ, Iso.hom_inv_id_assoc]

variable (P Q) in
lemma HrelInfIso_hom_relMVLift (k : ℕ) :
    (HrelInfIso R P Q k).hom ≫ relMVLift R P Q k =
      quotMVLift (singSub X P) (singSub X Q) R k ≫ (biprodHrelIso R P Q k).hom := by
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.mapIso_hom, biprod.map_fst,
      ← Category.assoc, quotMVLift_fst, HrelInfIso_hom, Category.assoc,
      HrelIso_hom_HrelMap_id R Set.inter_subset_left, ← Category.assoc, quotHomologyMap_comp]
  · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.mapIso_hom, biprod.map_snd,
      ← Category.assoc, quotMVLift_snd, HrelInfIso_hom, Category.assoc, Preadditive.comp_neg,
      HrelIso_hom_HrelMap_id R Set.inter_subset_right, Preadditive.comp_neg,
      Preadditive.neg_comp, ← Category.assoc, quotHomologyMap_comp]

lemma biprodHrelIso_hom_relMVDesc (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    (biprodHrelIso R P Q k).hom ≫ relMVDesc R P Q k =
      quotMVDesc (singSub X P) (singSub X Q) R k ≫ (HrelSupIso R hP hQ k).hom := by
  apply biprod.hom_ext'
  · rw [biprod.mapIso_hom, biprod.inl_map_assoc, biprod.inl_desc, ← Category.assoc,
      inl_quotMVDesc, HrelSupIso_hom, HrelIso_hom_HrelMap_id R Set.subset_union_left,
      ← Category.assoc, quotHomologyMap_comp]
  · rw [biprod.mapIso_hom, biprod.inr_map_assoc, biprod.inr_desc, ← Category.assoc,
      inr_quotMVDesc, HrelSupIso_hom, HrelIso_hom_HrelMap_id R Set.subset_union_right,
      ← Category.assoc, quotHomologyMap_comp]

@[simp]
lemma relMVδ_relMVLift (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    relMVδ R hP hQ k ≫ relMVLift R P Q k = 0 := by
  rw [← cancel_epi (HrelSupIso R hP hQ (k + 1)).hom, ← Category.assoc, HrelSupIso_hom_relMVδ,
    Category.assoc, HrelInfIso_hom_relMVLift, quotMVδ_quotMVLift_assoc, zero_comp, comp_zero]

variable (P Q) in
@[simp]
lemma relMVLift_relMVDesc (k : ℕ) : relMVLift R P Q k ≫ relMVDesc R P Q k = 0 := by
  rw [biprod.lift_desc, Preadditive.neg_comp, ← HrelMap_comp R (𝟙 X) (𝟙 X) _ _
    (id_comp_mapsTo (Set.inter_subset_left.trans Set.subset_union_left)),
    ← HrelMap_comp R (𝟙 X) (𝟙 X) _ _
    (id_comp_mapsTo (Set.inter_subset_right.trans Set.subset_union_right)),
    add_neg_cancel]

@[simp]
lemma relMVDesc_relMVδ (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    relMVDesc R P Q (k + 1) ≫ relMVδ R hP hQ k = 0 := by
  rw [← cancel_epi (biprodHrelIso R P Q (k + 1)).hom, ← Category.assoc,
    biprodHrelIso_hom_relMVDesc R hP hQ (k + 1), Category.assoc, HrelSupIso_hom_relMVδ,
    quotMVDesc_quotMVδ_assoc, zero_comp, comp_zero]

/-- `H_{k+1}(X, P ∪ Q) ⟶ H_k(X, P ∩ Q) ⟶ H_k(X, P) ⊞ H_k(X, Q)` is exact -/
theorem relMV_exact₁ (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    (ShortComplex.mk (relMVδ R hP hQ k) (relMVLift R P Q k)
      (relMVδ_relMVLift R hP hQ k)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (quotMV_exact₁' (singSub X P) (singSub X Q) R k)
  exact ShortComplex.isoMk (HrelSupIso R hP hQ (k + 1)) (HrelInfIso R P Q k)
    (biprodHrelIso R P Q k) (HrelSupIso_hom_relMVδ R hP hQ k) (HrelInfIso_hom_relMVLift R P Q k)

/-- `H_k(X, P ∩ Q) ⟶ H_k(X, P) ⊞ H_k(X, Q) ⟶ H_k(X, P ∪ Q)` is exact -/
theorem relMV_exact₂ (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    (ShortComplex.mk (relMVLift R P Q k) (relMVDesc R P Q k)
      (relMVLift_relMVDesc R P Q k)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (quotMV_exact₂' (singSub X P) (singSub X Q) R k)
  exact ShortComplex.isoMk (HrelInfIso R P Q k) (biprodHrelIso R P Q k)
    (HrelSupIso R hP hQ k) (HrelInfIso_hom_relMVLift R P Q k)
    (biprodHrelIso_hom_relMVDesc R hP hQ k)

/-- `H_{k+1}(X, P) ⊞ H_{k+1}(X, Q) ⟶ H_{k+1}(X, P ∪ Q) ⟶ H_k(X, P ∩ Q)` is exact -/
theorem relMV_exact₃ (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ) :
    (ShortComplex.mk (relMVDesc R P Q (k + 1)) (relMVδ R hP hQ k)
      (relMVDesc_relMVδ R hP hQ k)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (quotMV_exact₃' (singSub X P) (singSub X Q) R k)
  exact ShortComplex.isoMk (biprodHrelIso R P Q (k + 1)) (HrelSupIso R hP hQ (k + 1))
    (HrelInfIso R P Q k) (biprodHrelIso_hom_relMVDesc R hP hQ (k + 1))
    (HrelSupIso_hom_relMVδ R hP hQ k)

/-! ### Corollaries -/

/-- if `H_{k+1}(X, P ∪ Q) = 0`, then `H_k(X, P ∩ Q) ⟶ H_k(X, P) ⊞ H_k(X, Q)` is a
monomorphism -/
theorem mono_relMVLift (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ)
    (h : IsZero (Hrel R X (P ∪ Q) (k + 1))) : Mono (relMVLift R P Q k) :=
  (relMV_exact₁ R hP hQ k).mono_g (h.eq_zero_of_src _)

/-- an element of a biproduct in `ModuleCat` both of whose components vanish is zero -/
lemma biprod_eq_zero_of_fst_snd {M N : ModuleCat.{u} ℤ} (z : ↑(M ⊞ N))
    (h₁ : (biprod.fst : M ⊞ N ⟶ M) z = 0) (h₂ : (biprod.snd : M ⊞ N ⟶ N) z = 0) : z = 0 := by
  have h := congrArg (fun f : M ⊞ N ⟶ M ⊞ N ↦ f z) (biprod.total (X := M) (Y := N))
  simp only [ModuleCat.id_apply] at h
  rw [← h]
  change (biprod.fst ≫ biprod.inl : M ⊞ N ⟶ M ⊞ N) z +
    (biprod.snd ≫ biprod.inr : M ⊞ N ⟶ M ⊞ N) z = 0
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, h₁, h₂, map_zero, map_zero, add_zero]

/-- relative Mayer–Vietoris injectivity: if `H_{k+1}(X, P ∪ Q) = 0`, a class in
`H_k(X, P ∩ Q)` vanishing in both `H_k(X, P)` and `H_k(X, Q)` is zero -/
theorem relMV_injective (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ)
    (h : IsZero (Hrel R X (P ∪ Q) (k + 1))) (a : Hrel R X (P ∩ Q) k)
    (ha : HrelMap R (𝟙 X) (id_mapsTo (Set.inter_subset_left : P ∩ Q ⊆ P)) k a = 0)
    (hb : HrelMap R (𝟙 X) (id_mapsTo (Set.inter_subset_right : P ∩ Q ⊆ Q)) k a = 0) :
    a = 0 := by
  have hmono := mono_relMVLift R hP hQ k h
  apply (ModuleCat.mono_iff_injective (relMVLift R P Q k)).1 hmono
  rw [map_zero]
  apply biprod_eq_zero_of_fst_snd
  · rw [← ModuleCat.comp_apply, biprod.lift_fst, ha]
  · rw [← ModuleCat.comp_apply, biprod.lift_snd]
    change -(HrelMap R (𝟙 X) (id_mapsTo (Set.inter_subset_right : P ∩ Q ⊆ Q)) k a) = 0
    rw [hb, neg_zero]

/-- if `H_{k+1}(X, P ∪ Q)`, `H_k(X, P)` and `H_k(X, Q)` vanish, so does `H_k(X, P ∩ Q)` -/
theorem isZero_Hrel_inter_of_isZero (hP : IsOpen P) (hQ : IsOpen Q) (k : ℕ)
    (h₁ : IsZero (Hrel R X (P ∪ Q) (k + 1))) (h₂ : IsZero (Hrel R X P k))
    (h₃ : IsZero (Hrel R X Q k)) : IsZero (Hrel R X (P ∩ Q) k) := by
  have hP' : HrelMap R (𝟙 X) (id_mapsTo (Set.inter_subset_left : P ∩ Q ⊆ P)) k = 0 :=
    h₂.eq_zero_of_tgt _
  have hQ' : HrelMap R (𝟙 X) (id_mapsTo (Set.inter_subset_right : P ∩ Q ⊆ Q)) k = 0 :=
    h₃.eq_zero_of_tgt _
  have : Subsingleton (Hrel R X (P ∩ Q) k) := by
    refine ⟨fun a b ↦ ?_⟩
    rw [relMV_injective R hP hQ k h₁ a (by rw [hP']; rfl) (by rw [hQ']; rfl),
      relMV_injective R hP hQ k h₁ b (by rw [hP']; rfl) (by rw [hQ']; rfl)]
  exact ModuleCat.isZero_of_subsingleton _

end PoincareHighDim.SingularPair
end Ported_Submission_Homology_MayerVietoris_RelativeMVOpen

/-! ===== ported module `Submission.Homology.Local.LocalGoodUnion` ===== -/
section Ported_Submission_Homology_Local_LocalGoodUnion
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# `LocalGood` for unions (Hatcher 3.27(a), steps 2 and 3)

* `LocalGood.union`: if `A`, `B ⊆ X` are closed and `A`, `B`, `A ∩ B` are locally good in
  degree `n`, so is `A ∪ B`. This is the relative Mayer–Vietoris sequence of the open sets
  `Aᶜ`, `Bᶜ` (`RelativeMVOpen.lean`): the vanishing above the dimension follows from
  `isZero_Hrel_inter_of_isZero`, the uniqueness from `relMV_injective` applied to
  `H_{n+1}(X, (A ∩ B)ᶜ) = 0`.
* `LocalGood.of_finite_convex`: finite unions of compact convex subsets of
  `EU n = ℝⁿ` (`n ≥ 1`) are locally good. Induction on the number of sets over all families
  simultaneously, the intersection of a union with the last set being again a finite union of
  compact convex sets.
-/

open CategoryTheory Limits

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable {R : ModuleCat.{u} ℤ} {X : TopCat.{u}}

/-- two successive `HrelMap`s of the identity compose to the `HrelMap` of the identity -/
lemma HrelMap_id_apply_HrelMap_id_apply {A B C : Set X} (h₁ : Set.MapsTo (𝟙 X) A B)
    (h₂ : Set.MapsTo (𝟙 X) B C) (h₃ : Set.MapsTo (𝟙 X) A C) (k : ℕ) (α : Hrel R X A k) :
    HrelMap R (𝟙 X) h₂ k (HrelMap R (𝟙 X) h₁ k α) = HrelMap R (𝟙 X) h₃ k α := by
  rw [← ModuleCat.comp_apply, ← HrelMap_comp R (𝟙 X) (𝟙 X) h₁ h₂ (mapsTo_comp h₁ h₂) k]
  exact congrArg (fun f : Hrel R X A k ⟶ Hrel R X C k => f α)
    (HrelMap_eq_of_eq R (Category.id_comp (𝟙 X)) _ k)

/-- `HrelMap` of the identity along an equality of subsets is injective -/
lemma HrelMap_id_injective_of_eq {A B : Set X} (e : A = B) (h : Set.MapsTo (𝟙 X) A B)
    (k : ℕ) : Function.Injective (HrelMap R (𝟙 X) h k) := by
  have : HrelMap R (𝟙 X) h k = (HrelIsoOfEq R X e k).hom := rfl
  rw [this]
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

namespace LocalGood

variable {n : ℕ}

/-- **Union step (Hatcher 3.27(a), step 2).** If `A`, `B` are closed and `A`, `B`, `A ∩ B`
are locally good in degree `n`, then so is `A ∪ B`. -/
theorem union {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (gA : LocalGood R X n A)
    (gB : LocalGood R X n B) (gAB : LocalGood R X n (A ∩ B)) : LocalGood R X n (A ∪ B) := by
  have hP : IsOpen Aᶜ := hA.isOpen_compl
  have hQ : IsOpen Bᶜ := hB.isOpen_compl
  have hvan : ∀ i, n < i → IsZero (Hrel R X (Aᶜ ∩ Bᶜ) i) := fun i hi =>
    isZero_Hrel_inter_of_isZero R hP hQ i
      ((gAB.isZero (by omega)).of_iso (HrelIsoOfEq R X (Set.compl_inter A B) (i + 1)).symm)
      (gA.isZero hi) (gB.isZero hi)
  refine ⟨fun i hi => (hvan i hi).of_iso (HrelIsoOfEq R X (Set.compl_union A B) i),
    fun α hα => ?_⟩
  -- transport `α` to `H_n(X, Aᶜ ∩ Bᶜ)`
  have hmt : Set.MapsTo (𝟙 X) (A ∪ B)ᶜ (Aᶜ ∩ Bᶜ) := mapsTo_id_of_subset (Set.compl_union A B).le
  apply HrelMap_id_injective_of_eq (Set.compl_union A B) hmt n
  rw [map_zero]
  refine relMV_injective R hP hQ n
    ((gAB.isZero (Nat.lt_succ_self n)).of_iso
      (HrelIsoOfEq R X (Set.compl_inter A B) (n + 1)).symm)
    _ ?_ ?_
  · rw [HrelMap_id_apply_HrelMap_id_apply hmt _ (mapsTo_id_of_subset (Set.compl_subset_compl.2
      Set.subset_union_left))]
    refine gA.eq_zero fun x hx => ?_
    rw [HrelMap_id_apply_HrelMap_id_apply _ _ (compl_mapsTo (Or.inl hx : x ∈ A ∪ B))]
    exact hα x (Or.inl hx)
  · rw [HrelMap_id_apply_HrelMap_id_apply hmt _ (mapsTo_id_of_subset (Set.compl_subset_compl.2
      Set.subset_union_right))]
    refine gB.eq_zero fun x hx => ?_
    rw [HrelMap_id_apply_HrelMap_id_apply _ _ (compl_mapsTo (Or.inr hx : x ∈ A ∪ B))]
    exact hα x (Or.inr hx)

/-- **Finite unions of compact convex sets are locally good** in `ℝⁿ`, `n ≥ 1`
(Hatcher 3.27(a), step 3). -/
theorem of_finite_convex (hn : 1 ≤ n) (m : ℕ) (C : Fin m → Set (EU.{u} n))
    (hC : ∀ j, Convex ℝ (C j) ∧ IsCompact (C j)) :
    LocalGood R (TopCat.of (EU n)) n (⋃ j, C j) := by
  induction m with
  | zero => exact (empty _ _).of_eq (Set.iUnion_of_empty C).symm
  | succ m ih =>
    refine (union (isClosed_iUnion_of_finite fun j => (hC (Fin.castSucc j)).2.isClosed)
      (hC (Fin.last m)).2.isClosed (ih (C ∘ Fin.castSucc) fun j => hC _)
      (of_convex hn (hC (Fin.last m)).1 (hC (Fin.last m)).2) ?_).of_eq
      (Set.iUnion_fin_add_one_eq_iUnion_castSucc C).symm
    refine (ih (fun j => C (Fin.castSucc j) ∩ C (Fin.last m)) fun j =>
      ⟨(hC _).1.inter (hC _).1, (hC _).2.inter_right (hC _).2.isClosed⟩).of_eq ?_
    exact (Set.iUnion_inter (C (Fin.last m)) (C ∘ Fin.castSucc)).symm

end LocalGood

end PoincareHighDim.SingularPair

end
end Ported_Submission_Homology_Local_LocalGoodUnion

/-! ===== ported module `Submission.Homology.Local.CompactEuclidean` ===== -/
section Ported_Submission_Homology_Local_CompactEuclidean
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# `LocalGood` for compact subsets of Euclidean space (Hatcher 3.27(a), step 4)

For `n ≥ 1` and an arbitrary compact `A ⊆ EU n = ℝⁿ`, `A` is locally good in degree `n`
(`LocalGood.of_isCompact_EU`): `H_i(ℝⁿ, ℝⁿ ∖ A) = 0` for `i > n`, and a class in
`H_n(ℝⁿ, ℝⁿ ∖ A)` whose point restrictions vanish is zero.

The argument replaces Hatcher's cubes by closed balls. Given `α ∈ H_{j+1}(ℝⁿ, ℝⁿ ∖ A)`, the
boundary `δα ∈ H_j(ℝⁿ ∖ A)` is supported on a compact `K_z ⊆ ℝⁿ ∖ A`
(`exists_isCompact_subset_forall_mem_range`, from `Support.lean`). The disjoint compacts `A`,
`K_z` have disjoint closed `r`-thickenings; a finite `r`-net `F ⊆ A` gives a finite union of
closed balls `K = ⋃ a ∈ F, closedBall a r ⊇ A` disjoint from `K_z`. Since `ℝⁿ` is acyclic, `δα`
lifts to `H_j(ℝⁿ ∖ K)` and then, by exactness, to a class `β ∈ H_{j+1}(ℝⁿ, ℝⁿ ∖ K)` restricting
to `α` (`exists_finset_closedBall_HrelMap_eq`). Finite unions of closed balls are locally good
(`LocalGood.of_finset_convex`, the `Finset`-indexed form of `LocalGood.of_finite_convex`), which
gives both the vanishing above the dimension and, using that the point restriction of a closed
ball at its centre is an isomorphism, the uniqueness statement.
-/

open CategoryTheory Limits Metric

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

/-- a module all of whose elements vanish is a zero object -/
lemma isZero_of_forall_eq_zero {M : ModuleCat.{u} ℤ} (h : ∀ m : M, m = 0) : IsZero M :=
  ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => (h a).trans (h b).symm⟩

/-! ### Compact support of the homology of a subspace -/

section support

variable {X : TopCat.{u}} {A B : Set X}

/-- the inclusion of a subset `K` of the subspace `A` into a subspace `B ⊇ Subtype.val '' K` -/
def inclSubSub (K : Set (TopCat.of A)) (hKB : Subtype.val '' K ⊆ B) :
    TopCat.of K ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun x => ⟨x.1.1, hKB ⟨x.1, x.2, rfl⟩⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

lemma inclSubSub_inclOfLE (K : Set (TopCat.of A)) (hKB : Subtype.val '' K ⊆ B) (hB : B ⊆ A) :
    inclSubSub K hKB ≫ inclOfLE hB = incl (TopCat.of A) K := rfl

/-- Every homology class of a subspace `A ⊆ X` is supported on a compact `K ⊆ A`: it comes from
`H_k(B)` for every `B` with `K ⊆ B ⊆ A`. -/
theorem exists_isCompact_subset_forall_mem_range (X : TopCat.{u}) (A : Set X) (k : ℕ)
    (c : H R (TopCat.of A) k) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ A ∧ ∀ (B : Set X) (hB : B ⊆ A), K ⊆ B →
      c ∈ Set.range (Hmap R (inclOfLE hB) k) := by
  obtain ⟨K', hK', w, hw⟩ := exists_isCompact_mem_range_inclMap R (TopCat.of A) k c
  refine ⟨Subtype.val '' K', hK'.image continuous_subtype_val, Subtype.coe_image_subset A K',
    fun B hB hKB => ⟨Hmap R (inclSubSub K' hKB) k w, ?_⟩⟩
  rw [← ModuleCat.comp_apply, ← Hmap_comp, inclSubSub_inclOfLE]
  exact hw

end support

/-! ### Finite unions of closed balls -/

variable {n : ℕ}

/-- **Finite unions of compact convex sets are locally good**, `Finset`-indexed form of
`LocalGood.of_finite_convex`. -/
theorem LocalGood.of_finset_convex (hn : 1 ≤ n) {ι : Type*} (F : Finset ι)
    (C : ι → Set (EU.{u} n)) (hC : ∀ a ∈ F, Convex ℝ (C a) ∧ IsCompact (C a)) :
    LocalGood R (TopCat.of (EU n)) n (⋃ a ∈ F, C a) := by
  classical
  induction F using Finset.induction_on generalizing C with
  | empty => exact (LocalGood.empty _ _).of_eq (by simp)
  | insert a F ha ih =>
    rw [Finset.set_biUnion_insert]
    refine LocalGood.union (hC a (Finset.mem_insert_self a F)).2.isClosed
      (isClosed_biUnion_finset fun b hb => (hC b (Finset.mem_insert_of_mem hb)).2.isClosed)
      (LocalGood.of_convex hn (hC a (Finset.mem_insert_self a F)).1
        (hC a (Finset.mem_insert_self a F)).2)
      (ih C fun b hb => hC b (Finset.mem_insert_of_mem hb)) ?_
    rw [Set.inter_iUnion₂]
    exact ih (fun b => C a ∩ C b) fun b hb =>
      ⟨(hC a (Finset.mem_insert_self a F)).1.inter (hC b (Finset.mem_insert_of_mem hb)).1,
        (hC a (Finset.mem_insert_self a F)).2.inter_right
          (hC b (Finset.mem_insert_of_mem hb)).2.isClosed⟩

/-- finite unions of closed balls are locally good in `ℝⁿ`, `n ≥ 1` -/
theorem LocalGood.of_finset_closedBall (hn : 1 ≤ n) (F : Finset (EU.{u} n)) (r : ℝ) :
    LocalGood R (TopCat.of (EU n)) n (⋃ a ∈ F, closedBall a r) :=
  LocalGood.of_finset_convex R hn F (fun a => closedBall a r) fun a _ =>
    ⟨convex_closedBall a r, isCompact_closedBall a r⟩

/-! ### Approximation of a compact set by a finite union of closed balls -/

/-- **Hatcher 3.27(a), step 4, the approximation.** A class `α ∈ H_{j+1}(ℝⁿ, ℝⁿ ∖ A)`, `A`
compact, is the restriction of a class `β ∈ H_{j+1}(ℝⁿ, ℝⁿ ∖ K)` for a finite union `K ⊇ A` of
closed balls of a common positive radius centred at points of `A`. -/
theorem exists_finset_closedBall_HrelMap_eq {A : Set (EU.{u} n)} (hA : IsCompact A) (j : ℕ)
    (α : Hrel R (TopCat.of (EU n)) Aᶜ (j + 1)) :
    ∃ (F : Finset (EU.{u} n)) (r : ℝ), 0 < r ∧ (∀ a ∈ F, a ∈ A) ∧
      ∃ (hsub : A ⊆ ⋃ a ∈ F, closedBall a r)
        (β : Hrel R (TopCat.of (EU n)) (⋃ a ∈ F, closedBall a r)ᶜ (j + 1)),
        HrelMap R (𝟙 (TopCat.of (EU n)))
          (mapsTo_id_of_subset (Set.compl_subset_compl.2 hsub)) (j + 1) β = α := by
  obtain ⟨Kz, hKz, hKzA, hrange⟩ :=
    exists_isCompact_subset_forall_mem_range R (TopCat.of (EU n)) Aᶜ j
      (δ R (TopCat.of (EU n)) Aᶜ j α)
  have hdisj : Disjoint A Kz := Set.disjoint_left.2 fun a ha haz => hKzA haz ha
  obtain ⟨r, hr, hdisj'⟩ := hdisj.exists_cthickenings hA hKz.isClosed
  obtain ⟨F, hFA, hAF⟩ :=
    hA.elim_nhds_subcover (fun a => ball a r) fun a _ => ball_mem_nhds a hr
  have hsub : A ⊆ ⋃ a ∈ F, closedBall a r :=
    hAF.trans (Set.iUnion₂_mono fun a _ => ball_subset_closedBall)
  refine ⟨F, r, hr, hFA, hsub, ?_⟩
  have hKKz : Kz ⊆ (⋃ a ∈ F, closedBall a r)ᶜ := by
    intro z hz hzK
    obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.1 hzK
    exact Set.disjoint_left.1 hdisj' (closedBall_subset_cthickening (hFA a ha) r hza)
      (self_subset_cthickening Kz hz)
  have hKA : (⋃ a ∈ F, closedBall a r)ᶜ ⊆ Aᶜ := Set.compl_subset_compl.2 hsub
  obtain ⟨γ, hγ⟩ := hrange _ hKA hKKz
  have hγ0 : inclMap R (TopCat.of (EU n)) (⋃ a ∈ F, closedBall a r)ᶜ j γ = 0 := by
    have h0 : δ R (TopCat.of (EU n)) Aᶜ j ≫ inclMap R (TopCat.of (EU n)) Aᶜ j = 0 :=
      (pair (TopCat.of (EU n)) Aᶜ).homologyδ_comp R (j + 1) j rfl
    rw [inclMap_eq_Hmap, ← inclOfLE_incl hKA, Hmap_comp, ModuleCat.comp_apply, hγ,
      ← inclMap_eq_Hmap, ← ModuleCat.comp_apply, h0]
    rfl
  obtain ⟨β, hβ⟩ :=
    (ShortComplex.moduleCat_exact_iff _).1 (les_exact₁ R (TopCat.of (EU n)) _ j) γ hγ0
  refine ⟨β, ?_⟩
  have hmono : Mono (δ R (TopCat.of (EU n)) Aᶜ j) :=
    (les_exact₃ R (TopCat.of (EU n)) Aᶜ j).mono_g_iff.2
      ((isZero_H_EU R n (j + 1) (by omega)).eq_zero_of_src _)
  apply (ModuleCat.mono_iff_injective _).1 hmono
  rw [← ModuleCat.comp_apply, ← δ_natural R (𝟙 (TopCat.of (EU n))) _ j, ModuleCat.comp_apply,
    hβ]
  have hrestr : restr (𝟙 (TopCat.of (EU n))) (mapsTo_id_of_subset hKA) = inclOfLE hKA := by
    ext x
    rfl
  rw [hrestr, hγ]

/-! ### The main theorem -/

/-- **Compact subsets of `ℝⁿ` are locally good** (Hatcher 3.27(a), step 4): for `n ≥ 1` and
`A ⊆ ℝⁿ` compact, `H_i(ℝⁿ, ℝⁿ ∖ A) = 0` for `i > n` and a class in `H_n(ℝⁿ, ℝⁿ ∖ A)` with
vanishing point restrictions is zero. -/
theorem LocalGood.of_isCompact_EU (hn : 1 ≤ n) {A : Set (EU.{u} n)} (hA : IsCompact A) :
    LocalGood R (TopCat.of (EU n)) n A := by
  refine ⟨fun i hi => ?_, fun α hα => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine isZero_of_forall_eq_zero fun α => ?_
    obtain ⟨F, r, hr, -, hsub, β, rfl⟩ := exists_finset_closedBall_HrelMap_eq R hA j α
    rw [eq_zero_of_isZero ((LocalGood.of_finset_closedBall R hn F r).isZero hi) β, map_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨F, r, hr, hF, hsub, β, rfl⟩ := exists_finset_closedBall_HrelMap_eq R hA j α
    have hβ : β = 0 := by
      refine (LocalGood.of_finset_closedBall R hn F r).eq_zero fun x hx => ?_
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 hx
      have hD : closedBall a r ⊆ ⋃ a ∈ F, closedBall a r :=
        Set.subset_iUnion₂ (s := fun a (_ : a ∈ F) => closedBall a r) a ha
      have hβD : HrelMap R (𝟙 (TopCat.of (EU (j + 1))))
          (mapsTo_id_of_subset (Set.compl_subset_compl.2 hD)) (j + 1) β = 0 := by
        have hiso := isIso_ptRes_of_convex R hn (convex_closedBall a r) (isCompact_closedBall a r)
          (mem_closedBall_self hr.le) (j + 1)
        apply (ModuleCat.mono_iff_injective (HrelMap R (𝟙 (TopCat.of (EU (j + 1))))
          (compl_mapsTo (mem_closedBall_self hr.le)) (j + 1))).1 inferInstance
        have ha' : a ∈ closedBall a r := mem_closedBall_self hr.le
        rw [map_zero, HrelMap_id_apply_HrelMap_id_apply _ _ (compl_mapsTo (hD ha')),
          ← HrelMap_id_apply_HrelMap_id_apply
            (mapsTo_id_of_subset (Set.compl_subset_compl.2 hsub)) (compl_mapsTo (hF a ha))
            (compl_mapsTo (hD ha'))]
        exact hα a (hF a ha)
      rw [← HrelMap_id_apply_HrelMap_id_apply (mapsTo_id_of_subset (Set.compl_subset_compl.2 hD))
        (compl_mapsTo hxa) (compl_mapsTo hx), hβD, map_zero]
    rw [hβ, map_zero]

end PoincareHighDim.SingularPair

end
end Ported_Submission_Homology_Local_CompactEuclidean

/-! ===== ported module `Submission.Homology.Local.ChartTransport` ===== -/
section Ported_Submission_Homology_Local_ChartTransport
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Transport of `LocalGood` to charted spaces (Hatcher 3.27(a), step 5)

Let `M` be a Hausdorff space charted on `EuclideanSpace ℝ (Fin n)`.  For a chart
`φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))` and a compact `A ⊆ φ.source`, the
relative homology `H_k(M, M ∖ A)` is identified with `H_k(ℝⁿ, ℝⁿ ∖ φ(A))` (with `ℝⁿ` lifted to
`EU n := ULift (EuclideanSpace ℝ (Fin n))`, so that everything lives in one universe):

* `chartLift φ : φ.source ≃ₜ ULift.down ⁻¹' φ.target`, the chart as a homeomorphism onto its
  lifted target;
* `excisionCompactIso`: for `A` compact inside an open `U`, excision
  `H_k(U, U ∖ A) ≅ H_k(X, X ∖ A)` (interiors form of excision, `U` and `Aᶜ` open);
* `chartTransportIso φ hA hAφ hB k : Hrel R (TopCat.of M) Aᶜ k ≅ Hrel R (TopCat.of (EU n)) Bᶜ k`
  for `B = chartUp φ '' A`, the composite of two excisions and the homeomorphism invariance
  along `chartLift φ`, natural in the subset (`chartTransportIso_natural`).

Consequences:

* `LocalGood.of_subset_chart_source`: compact subsets of a chart source are locally good;
* `LocalGood.of_isCompact`: arbitrary compact subsets of `M` are locally good (finite cover by
  compact subsets of chart sources and the union step `LocalGood.union`);
* `isZero_Hrel_compl_singleton_manifold`, `HrelComplSingletonManifoldIso`: the local homology
  of a point of `M` is `R` in degree `n` and vanishes in the other degrees;
* `exists_chartBall_isIso_ptRes`: every point `x ∈ M` has a compact neighbourhood `D` (a chart
  ball) such that all point restrictions `H_n(M, M ∖ D) → H_n(M, M ∖ {y})`, `y ∈ D`, are
  isomorphisms.
-/

open CategoryTheory Limits Metric

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

/-! ### Bookkeeping -/

/-- morphism-level composition of two `HrelMap`s of the identity -/
lemma HrelMap_id_comp_HrelMap_id {X : TopCat.{u}} {A B C : Set X} (h₁ : Set.MapsTo (𝟙 X) A B)
    (h₂ : Set.MapsTo (𝟙 X) B C) (h₃ : Set.MapsTo (𝟙 X) A C) (k : ℕ) :
    HrelMap R (𝟙 X) h₁ k ≫ HrelMap R (𝟙 X) h₂ k = HrelMap R (𝟙 X) h₃ k := by
  rw [← HrelMap_comp R (𝟙 X) (𝟙 X) h₁ h₂ (mapsTo_comp h₁ h₂) k]
  exact HrelMap_eq_of_eq R (Category.id_comp (𝟙 X)) _ k

/-- a commutative square with an isomorphism on the left commutes with the inverse as well -/
lemma iso_inv_comp_eq_comp_inv {𝒞 : Type*} [Category 𝒞] {a b c d : 𝒞} (i : a ≅ b) (i' : c ≅ d)
    {f : a ⟶ c} {g : b ⟶ d} (h : i.hom ≫ g = f ≫ i'.hom) : i.inv ≫ f = g ≫ i'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-! ### Excision for a compact subset of an open set -/

section excisionCompact

variable {X : Type u} [TopologicalSpace X] [T2Space X]

lemma interior_union_interior_compl_eq_univ {U A : Set X} (hU : IsOpen U) (hA : IsCompact A)
    (hAU : A ⊆ U) : interior U ∪ interior Aᶜ = Set.univ := by
  rw [hU.interior_eq, hA.isClosed.isOpen_compl.interior_eq]
  exact Set.eq_univ_of_forall fun x => by
    by_cases hx : x ∈ A
    · exact Or.inl (hAU hx)
    · exact Or.inr hx

/-- **Excision for a compact subset of an open set**: `H_k(U, U ∖ A) ≅ H_k(X, X ∖ A)` for
`A` compact, `U` open, `A ⊆ U`, in a Hausdorff space `X`. -/
def excisionCompactIso {U A : Set X} (hU : IsOpen U) (hA : IsCompact A) (hAU : A ⊆ U) (k : ℕ) :
    Hrel R (TopCat.of U) (Subtype.val ⁻¹' Aᶜ) k ≅ Hrel R (TopCat.of X) Aᶜ k :=
  excisionIso R (X := TopCat.of X) (U := U) (V := Aᶜ)
    (interior_union_interior_compl_eq_univ hU hA hAU) k

lemma excisionCompactIso_hom {U A : Set X} (hU : IsOpen U) (hA : IsCompact A) (hAU : A ⊆ U)
    (k : ℕ) :
    (excisionCompactIso R hU hA hAU k).hom =
      HrelMap R (incl (TopCat.of X) U) (mapsTo_incl (X := TopCat.of X) U Aᶜ) k :=
  rfl

omit [T2Space X] in
lemma mapsTo_id_preimage_val {U A A' : Set X} (h : A' ⊆ A) :
    Set.MapsTo (𝟙 (TopCat.of U)) (Subtype.val ⁻¹' Aᶜ) (Subtype.val ⁻¹' A'ᶜ) :=
  fun _ hx => Set.compl_subset_compl.2 h hx

/-- naturality of `excisionCompactIso` in the compact subset -/
lemma excisionCompactIso_natural {U A A' : Set X} (hU : IsOpen U) (hA : IsCompact A)
    (hAU : A ⊆ U) (hA' : IsCompact A') (hA'U : A' ⊆ U) (h : A' ⊆ A) (k : ℕ) :
    (excisionCompactIso R hU hA hAU k).hom ≫
        HrelMap R (𝟙 (TopCat.of X)) (mapsTo_id_of_subset (Set.compl_subset_compl.2 h)) k =
      HrelMap R (𝟙 (TopCat.of U)) (mapsTo_id_preimage_val h) k ≫
        (excisionCompactIso R hU hA' hA'U k).hom :=
  HrelMap_comp_id R _ _ _ _ _ k

end excisionCompact

/-! ### Charts, lifted to universe `u` -/

section chart

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))

/-- the chart `φ`, followed by the universe lift `EuclideanSpace ℝ (Fin n) → EU n` -/
def chartUp (m : M) : EU.{u} n := ULift.up (φ m)

@[simp]
lemma chartUp_apply (m : M) : chartUp φ m = ULift.up (φ m) := rfl

/-- the chart as a homeomorphism from its source onto its lifted target -/
def chartLift : φ.source ≃ₜ (ULift.down ⁻¹' φ.target : Set (EU.{u} n)) :=
  φ.toHomeomorphSourceTarget.trans
    ((Homeomorph.ulift.{u} (X := EuclideanSpace ℝ (Fin n))).symm.image φ.target |>.trans
      (Homeomorph.setCongr (Set.ext fun x =>
        ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨x.down, h, rfl⟩⟩)))

@[simp]
lemma chartLift_apply_coe (x : φ.source) : (chartLift φ x : EU.{u} n) = chartUp φ x := rfl

lemma isOpen_liftedTarget : IsOpen (ULift.down ⁻¹' φ.target : Set (EU.{u} n)) :=
  φ.open_target.preimage continuous_uliftDown

lemma chartUp_image_subset {A : Set M} (hAφ : A ⊆ φ.source) :
    chartUp φ '' A ⊆ ULift.down ⁻¹' φ.target := by
  rintro _ ⟨a, ha, rfl⟩
  exact φ.map_source (hAφ ha)

lemma isCompact_chartUp_image {A : Set M} (hA : IsCompact A) (hAφ : A ⊆ φ.source) :
    IsCompact (chartUp φ '' A) :=
  hA.image_of_continuousOn (continuous_uliftUp.comp_continuousOn (φ.continuousOn.mono hAφ))

lemma chartUp_injOn : Set.InjOn (chartUp φ) φ.source :=
  fun _ hx _ hy e => φ.injOn hx hy (ULift.up.inj e)

lemma chartLift_mem_iff {A : Set M} (hAφ : A ⊆ φ.source) {B : Set (EU.{u} n)}
    (hB : chartUp φ '' A = B) (x : φ.source) :
    x ∈ (Subtype.val ⁻¹' Aᶜ : Set φ.source) ↔
      chartLift φ x ∈
        (Subtype.val ⁻¹' Bᶜ : Set (ULift.down ⁻¹' φ.target : Set (EU.{u} n))) := by
  subst hB
  change x.1 ∉ A ↔ chartUp φ x.1 ∉ chartUp φ '' A
  constructor
  · rintro hx ⟨a, ha, e⟩
    exact hx (chartUp_injOn φ (hAφ ha) x.2 e ▸ ha)
  · exact fun h hx => h ⟨x.1, hx, rfl⟩

end chart

/-! ### Transport of relative homology along a chart -/

section transport

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))

/-- **Chart transport.** For a compact `A ⊆ φ.source` and `B = chartUp φ '' A`,
`H_k(M, M ∖ A) ≅ H_k(ℝⁿ, ℝⁿ ∖ B)`. -/
def chartTransportIso {A : Set M} (hA : IsCompact A) (hAφ : A ⊆ φ.source) {B : Set (EU.{u} n)}
    (hB : chartUp φ '' A = B) (k : ℕ) :
    Hrel R (TopCat.of M) Aᶜ k ≅ Hrel R (TopCat.of (EU n)) Bᶜ k :=
  (excisionCompactIso R φ.open_source hA hAφ k).symm ≪≫
    HrelIsoOfHomeomorphIff R (chartLift φ) (chartLift_mem_iff φ hAφ hB) k ≪≫
      excisionCompactIso R (isOpen_liftedTarget φ) (hB ▸ isCompact_chartUp_image φ hA hAφ)
        (hB ▸ chartUp_image_subset φ hAφ) k

/-- naturality of the chart transport in the subset -/
theorem chartTransportIso_natural {A A' : Set M} (hA : IsCompact A) (hAφ : A ⊆ φ.source)
    (hA' : IsCompact A') (hA'φ : A' ⊆ φ.source) {B B' : Set (EU.{u} n)}
    (hB : chartUp φ '' A = B) (hB' : chartUp φ '' A' = B') (h : A' ⊆ A) (h' : B' ⊆ B) (k : ℕ) :
    (chartTransportIso R φ hA hAφ hB k).hom ≫
        HrelMap R (𝟙 (TopCat.of (EU n))) (mapsTo_id_of_subset (Set.compl_subset_compl.2 h')) k =
      HrelMap R (𝟙 (TopCat.of M)) (mapsTo_id_of_subset (Set.compl_subset_compl.2 h)) k ≫
        (chartTransportIso R φ hA' hA'φ hB' k).hom := by
  have e₃ := excisionCompactIso_natural R (isOpen_liftedTarget φ)
    (hB ▸ isCompact_chartUp_image φ hA hAφ) (hB ▸ chartUp_image_subset φ hAφ)
    (hB' ▸ isCompact_chartUp_image φ hA' hA'φ) (hB' ▸ chartUp_image_subset φ hA'φ) h' k
  have e₂ : (HrelIsoOfHomeomorphIff R (chartLift φ) (chartLift_mem_iff φ hAφ hB) k).hom ≫
      HrelMap R (𝟙 (TopCat.of (ULift.down ⁻¹' φ.target : Set (EU.{u} n))))
        (mapsTo_id_preimage_val h') k =
      HrelMap R (𝟙 (TopCat.of φ.source)) (mapsTo_id_preimage_val h) k ≫
        (HrelIsoOfHomeomorphIff R (chartLift φ) (chartLift_mem_iff φ hA'φ hB') k).hom :=
    HrelMap_comp_id R _ _ _ _ _ k
  have e₁ := iso_inv_comp_eq_comp_inv _ _
    (excisionCompactIso_natural R φ.open_source hA hAφ hA' hA'φ h k)
  simp only [chartTransportIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [e₃, ← Category.assoc _ (HrelMap R (𝟙 _) _ k), e₂, Category.assoc,
    ← Category.assoc _ _
      ((HrelIsoOfHomeomorphIff R (chartLift φ) (chartLift_mem_iff φ hA'φ hB') k).hom ≫ _),
    e₁, Category.assoc]

/-- **Chart transport, packaged.** For every compact `A ⊆ φ.source` there is an isomorphism
`H_k(M, M ∖ A) ≅ H_k(ℝⁿ, ℝⁿ ∖ φ(A))`, natural in `A`. -/
theorem exists_HrelTransport :
    ∃ i : ∀ (A : Set M), IsCompact A → A ⊆ φ.source → ∀ k,
        Hrel R (TopCat.of M) Aᶜ k ≅ Hrel R (TopCat.of (EU n)) (chartUp φ '' A)ᶜ k,
      ∀ (A : Set M) (hA : IsCompact A) (hAφ : A ⊆ φ.source) (A' : Set M) (hA' : IsCompact A')
        (hA'φ : A' ⊆ φ.source) (h : A' ⊆ A) (k : ℕ),
        (i A hA hAφ k).hom ≫ HrelMap R (𝟙 (TopCat.of (EU n)))
            (mapsTo_id_of_subset (Set.compl_subset_compl.2 (Set.image_mono h))) k =
          HrelMap R (𝟙 (TopCat.of M)) (mapsTo_id_of_subset (Set.compl_subset_compl.2 h)) k ≫
            (i A' hA' hA'φ k).hom :=
  ⟨fun _ hA hAφ k => chartTransportIso R φ hA hAφ rfl k,
    fun _ hA hAφ _ hA' hA'φ h k =>
      chartTransportIso_natural R φ hA hAφ hA' hA'φ rfl rfl h (Set.image_mono h) k⟩

/-- **Compact subsets of a chart source are locally good.** -/
theorem LocalGood.of_subset_chart_source (hn : 1 ≤ n) {A : Set M} (hA : IsCompact A)
    (hAφ : A ⊆ φ.source) : LocalGood R (TopCat.of M) n A := by
  refine LocalGood.of_iso_map (Y := TopCat.of (EU.{u} n)) (B := chartUp φ '' A) (chartUp φ)
    (fun x hx => ⟨x, hx, rfl⟩) (fun _ ⟨x, hx, e⟩ => ⟨x, hx, e⟩)
    (fun k => chartTransportIso R φ hA hAφ rfl k)
    (fun x hx => (chartTransportIso R φ isCompact_singleton
      (Set.singleton_subset_iff.2 (hAφ hx)) Set.image_singleton n).hom)
    (fun x hx => ?_) (LocalGood.of_isCompact_EU R hn (isCompact_chartUp_image φ hA hAφ))
  exact chartTransportIso_natural R φ hA hAφ isCompact_singleton
    (Set.singleton_subset_iff.2 (hAφ hx)) rfl Set.image_singleton
    (Set.singleton_subset_iff.2 hx) (Set.singleton_subset_iff.2 ⟨x, hx, rfl⟩) n

/-- finite unions of compact subsets of chart sources are locally good -/
theorem LocalGood.of_finset_chart (hn : 1 ≤ n) {ι : Type*} (F : Finset ι) (C : ι → Set M)
    (hC : ∀ a ∈ F, IsCompact (C a) ∧
      ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), C a ⊆ φ.source) :
    LocalGood R (TopCat.of M) n (⋃ a ∈ F, C a) := by
  classical
  induction F using Finset.induction_on generalizing C with
  | empty => exact (LocalGood.empty _ _).of_eq (by simp)
  | insert a F ha ih =>
    rw [Finset.set_biUnion_insert]
    obtain ⟨hCa, φ, hφ⟩ := hC a (Finset.mem_insert_self a F)
    refine LocalGood.union hCa.isClosed
      (isClosed_biUnion_finset fun b hb => (hC b (Finset.mem_insert_of_mem hb)).1.isClosed)
      (LocalGood.of_subset_chart_source R φ hn hCa hφ)
      (ih C fun b hb => hC b (Finset.mem_insert_of_mem hb)) ?_
    rw [Set.inter_iUnion₂]
    exact ih (fun b => C a ∩ C b) fun b hb =>
      ⟨hCa.inter_right (hC b (Finset.mem_insert_of_mem hb)).1.isClosed,
        φ, Set.inter_subset_left.trans hφ⟩

end transport

/-! ### `LocalGood` in a charted space -/

section charted

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Compact subsets of a charted Hausdorff space are locally good** (Hatcher 3.27(a) for
manifolds): for `n ≥ 1` and `A ⊆ M` compact, `H_i(M, M ∖ A) = 0` for `i > n` and a class in
`H_n(M, M ∖ A)` with vanishing point restrictions is zero. -/
theorem LocalGood.of_isCompact (hn : 1 ≤ n) {A : Set M} (hA : IsCompact A) :
    LocalGood R (TopCat.of M) n A := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  choose N hN using fun a : M =>
    exists_compact_subset (chartAt (EuclideanSpace ℝ (Fin n)) a).open_source
      (mem_chart_source (EuclideanSpace ℝ (Fin n)) a)
  obtain ⟨F, -, hAF⟩ := hA.elim_nhds_subcover (fun a => interior (N a))
    fun a _ => isOpen_interior.mem_nhds (hN a).2.1
  refine (LocalGood.of_finset_chart R hn F (fun a => A ∩ N a) fun a _ =>
    ⟨hA.inter_right (hN a).1.isClosed, chartAt (EuclideanSpace ℝ (Fin n)) a,
      Set.inter_subset_right.trans (hN a).2.2⟩).of_eq ?_
  ext x
  constructor
  · intro hx
    obtain ⟨a, -, hxa⟩ := Set.mem_iUnion₂.1 hx
    exact hxa.1
  · intro hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (hAF hx)
    exact Set.mem_iUnion₂.2 ⟨a, ha, hx, interior_subset hxa⟩

/-! ### The local homology of a point -/

/-- `H_k(M, M ∖ {x}) = 0` for `k ≠ n`, `n ≥ 1` -/
theorem isZero_Hrel_compl_singleton_manifold (hn : 1 ≤ n) (x : M) {k : ℕ} (hk : k ≠ n) :
    IsZero (Hrel R (TopCat.of M) {x}ᶜ k) :=
  (isZero_Hrel_EU_compl_singleton R hn (chartUp (chartAt (EuclideanSpace ℝ (Fin n)) x) x)
    hk).of_iso (chartTransportIso R (chartAt (EuclideanSpace ℝ (Fin n)) x) isCompact_singleton
      (Set.singleton_subset_iff.2 (mem_chart_source _ x)) Set.image_singleton k)

/-- `H_n(M, M ∖ {x}) ≅ R` for `n ≥ 1` -/
def HrelComplSingletonManifoldIso (hn : 1 ≤ n) (x : M) :
    Hrel R (TopCat.of M) {x}ᶜ n ≅ R :=
  chartTransportIso R (chartAt (EuclideanSpace ℝ (Fin n)) x) isCompact_singleton
      (Set.singleton_subset_iff.2 (mem_chart_source _ x)) Set.image_singleton n ≪≫
    HrelEUComplSingletonIso R hn (chartUp (chartAt (EuclideanSpace ℝ (Fin n)) x) x)

/-! ### Chart balls -/

/-- the lift of a closed ball is a closed ball -/
lemma uliftUp_image_closedBall (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ULift.up.{u} '' closedBall c r = closedBall (ULift.up c) r := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [ULift.dist_up_up] using hy
  · intro hz
    exact ⟨z.down, by simpa [ULift.dist_eq] using hz, rfl⟩

/-- **Chart balls.** Every point `x` of `M` has a compact neighbourhood `D` such that all the
point restrictions `H_n(M, M ∖ D) → H_n(M, M ∖ {y})`, `y ∈ D`, are isomorphisms. -/
theorem exists_chartBall_isIso_ptRes (hn : 1 ≤ n) (x : M) :
    ∃ D : Set M, IsCompact D ∧ x ∈ interior D ∧ ∀ y (hy : y ∈ D),
      IsIso (HrelMap R (𝟙 (TopCat.of M)) (compl_mapsTo hy) n :
        Hrel R (TopCat.of M) Dᶜ n ⟶ Hrel R (TopCat.of M) {y}ᶜ n) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x with hφ
  have hxs : x ∈ φ.source := mem_chart_source _ x
  obtain ⟨r, hr, hKt⟩ :=
    nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds (φ.map_source hxs))
  have hD : IsCompact (φ.symm '' closedBall (φ x) r) :=
    (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hKt)
  refine ⟨φ.symm '' closedBall (φ x) r, hD, ?_, fun y hy => ?_⟩
  · refine mem_interior.2 ⟨φ.symm '' ball (φ x) r, Set.image_mono ball_subset_closedBall,
      φ.symm.isOpen_image_of_subset_source isOpen_ball
        (φ.symm_source ▸ ball_subset_closedBall.trans hKt),
      ⟨φ x, mem_ball_self hr, φ.left_inv hxs⟩⟩
  · have hDφ : φ.symm '' closedBall (φ x) r ⊆ φ.source :=
      (Set.image_mono hKt).trans φ.symm_image_target_eq_source.subset
    have hB : chartUp φ '' (φ.symm '' closedBall (φ x) r) = closedBall (ULift.up (φ x)) r :=
      calc chartUp φ '' (φ.symm '' closedBall (φ x) r)
          = ULift.up '' (φ '' (φ.symm '' closedBall (φ x) r)) :=
          (Set.image_image ULift.up φ (φ.symm '' closedBall (φ x) r)).symm
        _ = ULift.up '' closedBall (φ x) r :=
          congrArg (ULift.up '' ·) (φ.image_symm_image_of_subset_target hKt)
        _ = closedBall (ULift.up (φ x)) r := uliftUp_image_closedBall _ _
    have hyB : chartUp φ y ∈ closedBall (ULift.up (φ x)) r := hB ▸ ⟨y, hy, rfl⟩
    have hnat := chartTransportIso_natural R φ hD hDφ isCompact_singleton
      (Set.singleton_subset_iff.2 (hDφ hy)) hB Set.image_singleton
      (Set.singleton_subset_iff.2 hy) (Set.singleton_subset_iff.2 hyB) n
    have hiso : IsIso (HrelMap R (𝟙 (TopCat.of (EU n)))
        (mapsTo_id_of_subset (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hyB))) n) :=
      isIso_ptRes_of_convex R hn (convex_closedBall _ _) (isCompact_closedBall _ _) hyB n
    have : HrelMap R (𝟙 (TopCat.of M)) (compl_mapsTo hy) n =
        (chartTransportIso R φ hD hDφ hB n).hom ≫
          HrelMap R (𝟙 (TopCat.of (EU n)))
            (mapsTo_id_of_subset (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hyB))) n ≫
          (chartTransportIso R φ isCompact_singleton (Set.singleton_subset_iff.2 (hDφ hy))
            Set.image_singleton n).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, hnat]
    rw [this]
    infer_instance

end charted

end PoincareHighDim.SingularPair

end
end Ported_Submission_Homology_Local_ChartTransport

/-! ===== ported module `Submission.Homology.Local.PointRestriction` ===== -/
section Ported_Submission_Homology_Local_PointRestriction
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Point restrictions of absolute homology classes

For a space `X` and a class `c ∈ H_n(X)`, the *point restriction* of `c` at `x ∈ X` is its image
`ptRes R X n c x ∈ H_n(X, X ∖ {x})` under `relπ`.

* `ptRes_eq_zero_of_notMem`: a class coming from `H_n(K)` has vanishing point restrictions
  outside `K`;
* `ptRes_res`: the point restriction factors through `H_n(X, X ∖ A)` for `x ∈ A`;
* `isClopen_ptRes_eq_zero`: on a Hausdorff space charted on `ℝⁿ`, `n ≥ 1`, the set of points
  where the point restriction of `c` vanishes is clopen (via the chart balls of
  `exists_chartBall_isIso_ptRes`);
* `ptRes_eq_zero_of_exists`: on a connected such space, one vanishing point restriction forces
  all of them to vanish.
-/

open CategoryTheory Limits

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

/-! ### Definition and elementary properties -/

/-- the point restriction `H_n(X) → H_n(X, X ∖ {x})` of a class -/
abbrev ptRes (X : TopCat.{u}) (n : ℕ) (c : H R X n) (x : X) : Hrel R X {x}ᶜ n :=
  relπ R X {x}ᶜ n c

lemma subset_compl_singleton_of_notMem {X : Type*} {K : Set X} {y : X} (hy : y ∉ K) :
    K ⊆ {y}ᶜ :=
  fun _ hz hzy => hy (Set.mem_singleton_iff.1 hzy ▸ hz)

/-- a class supported in `K` has vanishing point restrictions outside `K` -/
lemma ptRes_eq_zero_of_notMem {X : TopCat.{u}} {K : Set X} {n : ℕ} {c : H R X n}
    (hc : c ∈ Set.range (inclMap R X K n)) {y : X} (hy : y ∉ K) : ptRes R X n c y = 0 := by
  obtain ⟨a, rfl⟩ := hc
  have h0 : inclMap R X {y}ᶜ n ≫ relπ R X {y}ᶜ n = 0 :=
    (pair X {y}ᶜ).homologyMap_hom_homologyπ R n
  change relπ R X {y}ᶜ n (inclMap R X K n a) = 0
  rw [inclMap_eq_Hmap, ← inclOfLE_incl (subset_compl_singleton_of_notMem hy), Hmap_comp,
    ModuleCat.comp_apply, ← inclMap_eq_Hmap, ← ModuleCat.comp_apply, h0]
  rfl

/-- the point restriction factors through `H_n(X, X ∖ A)`, morphism form -/
lemma relπ_comp_HrelMap_compl_mapsTo {X : TopCat.{u}} {A : Set X} {x : X} (hx : x ∈ A)
    (n : ℕ) :
    relπ R X Aᶜ n ≫ HrelMap R (𝟙 X) (compl_mapsTo hx) n = relπ R X {x}ᶜ n := by
  rw [relπ_natural R (𝟙 X) (compl_mapsTo hx) n, Hmap_id, Category.id_comp]

/-- the point restriction factors through `H_n(X, X ∖ A)` -/
lemma ptRes_res {X : TopCat.{u}} {A : Set X} {x : X} (hx : x ∈ A) (n : ℕ) (c : H R X n) :
    HrelMap R (𝟙 X) (compl_mapsTo hx) n (relπ R X Aᶜ n c) = ptRes R X n c x := by
  rw [← ModuleCat.comp_apply, relπ_comp_HrelMap_compl_mapsTo R hx n]

/-- if the restriction `H_n(X, X ∖ A) → H_n(X, X ∖ {x})` is injective, the point restriction
at `x` vanishes iff the restriction to `H_n(X, X ∖ A)` does -/
lemma ptRes_eq_zero_iff_of_mono {X : TopCat.{u}} {A : Set X} {x : X} (hx : x ∈ A) (n : ℕ)
    (hmono : Mono (HrelMap R (𝟙 X) (compl_mapsTo hx) n)) (c : H R X n) :
    ptRes R X n c x = 0 ↔ relπ R X Aᶜ n c = 0 := by
  rw [← ptRes_res R hx n c]
  exact map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 hmono)

/-! ### Local constancy on a charted space -/

section charted

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- the vanishing of point restrictions is locally constant -/
lemma exists_nhds_ptRes_eq_zero_iff (hn : 1 ≤ n) (c : H R (TopCat.of M) n) (x : M) :
    ∃ U ∈ nhds x, ∀ y ∈ U,
      (ptRes R (TopCat.of M) n c y = 0 ↔ ptRes R (TopCat.of M) n c x = 0) := by
  obtain ⟨D, -, hxD, hiso⟩ := exists_chartBall_isIso_ptRes R hn x
  refine ⟨interior D, isOpen_interior.mem_nhds hxD, fun y hy => ?_⟩
  have hx : x ∈ D := interior_subset hxD
  have hy' : y ∈ D := interior_subset hy
  rw [ptRes_eq_zero_iff_of_mono R hy' n (have := hiso y hy'; inferInstance),
    ptRes_eq_zero_iff_of_mono R hx n (have := hiso x hx; inferInstance)]

/-- the set of points where the point restriction of `c` vanishes is open -/
theorem isOpen_ptRes_eq_zero (hn : 1 ≤ n) (c : H R (TopCat.of M) n) :
    IsOpen {x | ptRes R (TopCat.of M) n c x = 0} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hUx⟩ := exists_nhds_ptRes_eq_zero_iff R hn c x
  exact Filter.mem_of_superset hU fun y hy => (hUx y hy).2 hx

/-- the set of points where the point restriction of `c` vanishes is closed -/
theorem isClosed_ptRes_eq_zero (hn : 1 ≤ n) (c : H R (TopCat.of M) n) :
    IsClosed {x | ptRes R (TopCat.of M) n c x = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hUx⟩ := exists_nhds_ptRes_eq_zero_iff R hn c x
  exact Filter.mem_of_superset hU fun y hy hy0 => hx ((hUx y hy).1 hy0)

/-- **Local constancy of point restrictions.** The set of points where the point restriction
of a class `c ∈ H_n(M)` vanishes is clopen. -/
theorem isClopen_ptRes_eq_zero (hn : 1 ≤ n) (c : H R (TopCat.of M) n) :
    IsClopen {x | ptRes R (TopCat.of M) n c x = 0} :=
  ⟨isClosed_ptRes_eq_zero R hn c, isOpen_ptRes_eq_zero R hn c⟩

/-- on a connected charted space, one vanishing point restriction forces all to vanish -/
theorem ptRes_eq_zero_of_exists [ConnectedSpace M] (hn : 1 ≤ n) (c : H R (TopCat.of M) n)
    (h : ∃ x, ptRes R (TopCat.of M) n c x = 0) : ∀ x, ptRes R (TopCat.of M) n c x = 0 :=
  Set.eq_univ_iff_forall.1 ((isClopen_ptRes_eq_zero R hn c).eq_univ h)

end charted

end PoincareHighDim.SingularPair

end
end Ported_Submission_Homology_Local_PointRestriction

/-! ===== ported module `Submission.Homology.Local.Injectivity` ===== -/
section Ported_Submission_Homology_Local_Injectivity
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Injectivity of `H_n(M) → H_n(M, M ∖ {x})` for compact connected manifolds

This is the uniqueness half of Hatcher, Theorem 3.26(a): on a compact connected Hausdorff
space charted on `ℝⁿ` (`n ≥ 1`), a class `c ∈ H_n(M)` whose point restriction at a single
point `x` vanishes is zero.

* `relπ_compl_eq_zero_of_forall_ptRes`: for `A ⊆ M` compact, a class in `H_n(M)` whose point
  restrictions vanish at all points of `A` maps to `0` in `H_n(M, M ∖ A)`
  (`LocalGood.of_isCompact`);
* `mono_relπ_compl_singleton`: `H_n(M) → H_n(M, M ∖ {x})` is a monomorphism for `M` compact
  and connected (one vanishing point restriction forces all to vanish by the clopen argument
  `ptRes_eq_zero_of_exists`; then `A := Set.univ` above and `H_n(M, ∅) ≅ H_n(M)`).

Both statements are generic in the coefficient module `R`.
-/

open CategoryTheory Limits

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

section charted

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- a class of `H_n(M)` whose point restrictions vanish on a compact set `A` maps to zero in
`H_n(M, M ∖ A)` (Hatcher 3.27(a), uniqueness form, for absolute classes) -/
theorem relπ_compl_eq_zero_of_forall_ptRes (hn : 1 ≤ n) {A : Set M} (hA : IsCompact A)
    (c : H R (TopCat.of M) n) (h : ∀ x ∈ A, ptRes R (TopCat.of M) n c x = 0) :
    relπ R (TopCat.of M) Aᶜ n c = 0 :=
  (LocalGood.of_isCompact R hn hA).2 _ fun x hx => by
    rw [ptRes_res R hx n c]
    exact h x hx

/-- on a compact charted space, a class of `H_n(M)` all of whose point restrictions vanish
is zero -/
theorem eq_zero_of_forall_ptRes [CompactSpace M] (hn : 1 ≤ n) (c : H R (TopCat.of M) n)
    (h : ∀ x, ptRes R (TopCat.of M) n c x = 0) : c = 0 := by
  have h0 := relπ_compl_eq_zero_of_forall_ptRes R hn isCompact_univ c fun x _ => h x
  rw [Set.compl_univ] at h0
  have hmono : Mono (relπ R (TopCat.of M) ∅ n) := by
    have := isIso_relπ_empty R (TopCat.of M) n
    infer_instance
  exact ((ModuleCat.mono_iff_injective (relπ R (TopCat.of M) ∅ n)).1 hmono)
    (h0.trans (map_zero _).symm)

/-- **Hatcher 3.26(a), uniqueness.** On a compact connected Hausdorff space charted on `ℝⁿ`
(`n ≥ 1`), the map `H_n(M) → H_n(M, M ∖ {x})` is injective for every `x`. -/
theorem mono_relπ_compl_singleton (hn : 1 ≤ n) [CompactSpace M] [ConnectedSpace M] (x : M) :
    Mono (relπ R (TopCat.of M) {x}ᶜ n) := by
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro c hc
  exact eq_zero_of_forall_ptRes R hn c (ptRes_eq_zero_of_exists R hn c ⟨x, hc⟩)

/-- the injectivity of `H_n(M) → H_n(M, M ∖ {x})`, function form -/
theorem ptRes_injective (hn : 1 ≤ n) [CompactSpace M] [ConnectedSpace M] (x : M) :
    Function.Injective fun c : H R (TopCat.of M) n => ptRes R (TopCat.of M) n c x :=
  (ModuleCat.mono_iff_injective _).1 (mono_relπ_compl_singleton R hn x)

end charted

end PoincareHighDim.SingularPair

end
end Ported_Submission_Homology_Local_Injectivity

/-! ===== ported module `Submission.Homology.Punctures.PuncturedAcyclic` ===== -/
section Ported_Submission_Homology_Punctures_PuncturedAcyclic
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Pairs with contractible subspace, and acyclicity of a punctured homotopy sphere

A space `X` is *acyclic* (`Acyclic R X`) when `H_k(X) = 0` for all `k ≥ 1` and `H̃₀(X) = 0`.

* `isZero_Hrel_of_contractible_of_acyclic`: if `X` is acyclic and `A ⊆ X` is contractible, then
  `H_k(X, A) = 0` for all `k` (long exact sequence of the pair, reduced in degree `0`);
* `acyclic_compl_singleton_of_homotopyEquiv_sphere`: for `n ≥ 2`, a compact Hausdorff space `M`
  charted on `ℝⁿ` and homotopy equivalent to `Sⁿ`, and a point `c` such that
  `H_n(M) → H_n(M, M ∖ {c})` is surjective, the punctured space `M ∖ {c}` is acyclic.  This
  combines `H_*(M) = H_*(Sⁿ)`, the local homology `H_k(M, M ∖ {c}) = 0` for `k ≠ n`
  (`isZero_Hrel_compl_singleton_manifold`) and the injectivity of `H_n(M) → H_n(M, M ∖ {c})`
  (`mono_relπ_compl_singleton`) in the long exact sequence of the pair `(M, M ∖ {c})`;
* `Acyclic.of_homotopyEquiv`, `acyclic_of_homotopyEquivInclusion`: acyclicity is transported
  along homotopy equivalences.

Everything is generic in the coefficient module `R`.
-/

open CategoryTheory Limits
open scoped ContinuousMap

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

variable (R : ModuleCat.{u} ℤ)

/-! ### Acyclic spaces -/

/-- `X` is acyclic: `H_k(X) = 0` for `k ≥ 1` and `H̃₀(X) = 0` -/
abbrev Acyclic (X : TopCat.{u}) : Prop :=
  (∀ k, 1 ≤ k → IsZero (H R X k)) ∧ IsZero (Hred₀ R X)

/-- acyclicity is invariant under homotopy equivalences -/
theorem Acyclic.of_homotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (h : Acyclic R (TopCat.of Y)) :
    Acyclic R (TopCat.of X) :=
  ⟨fun k hk => (h.1 k hk).of_iso (homologyIso R e k), h.2.of_iso (Hred₀Iso R e)⟩

/-- acyclicity is transported from `B` to `A` along a homotopy equivalence `A ≃ₕ B` given by the
inclusion (`IsHomotopyEquivInclusion A B`) -/
theorem acyclic_of_homotopyEquivInclusion {M : Type u} [TopologicalSpace M] {A B : Set M}
    (hAB : IsHomotopyEquivInclusion A B) (h : Acyclic R (TopCat.of B)) :
    Acyclic R (TopCat.of A) := by
  obtain ⟨e, -⟩ := hAB
  exact Acyclic.of_homotopyEquiv R e h

/-- a contractible space is acyclic -/
theorem Acyclic.of_contractible (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    Acyclic R (TopCat.of X) :=
  ⟨fun k hk => isZero_of_contractible R X k (by omega), isZero_Hred₀_of_contractible R X⟩

/-! ### Pairs with contractible subspace -/

/-- on a nonempty space with `H̃₀(X) = 0`, the augmentation `ε : H₀(X) → R` is an
isomorphism -/
theorem isIso_ε_of_isZero_Hred₀ (X : TopCat.{u}) [Nonempty X] (h0 : IsZero (Hred₀ R X)) :
    IsIso (ε R X) := by
  have hmono : Mono (ε R X) := Preadditive.mono_of_isZero_kernel _ h0
  have hepi : Epi (ε R X) :=
    IsSplitEpi.epi _ (hf := ⟨⟨⟨εSection R X, εSection_ε R X⟩⟩⟩)
  exact isIso_of_mono_of_epi _

/-- if `H̃₀(X) = 0` and `A ⊆ X` is contractible then `H₀(A) → H₀(X)` is surjective -/
theorem epi_inclMap_zero_of_contractible (X : TopCat.{u}) (A : Set X) [ContractibleSpace A]
    (h0 : IsZero (Hred₀ R X)) : Epi (inclMap R X A 0) := by
  have hA : Nonempty (TopCat.of A) := inferInstanceAs (Nonempty A)
  have hX : Nonempty X := ⟨(Classical.arbitrary A : A).1⟩
  have hεA : IsIso (ε R (TopCat.of A)) := isIso_ε_of_contractible R A
  have hεX : IsIso (ε R X) := isIso_ε_of_isZero_Hred₀ R X h0
  have h : inclMap R X A 0 = ε R (TopCat.of A) ≫ inv (ε R X) := by
    rw [← inclMap_ε, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

/-- **Pairs with contractible subspace.** If `X` is acyclic (`H_k(X) = 0` for `k ≥ 1` and
`H̃₀(X) = 0`) and `A ⊆ X` is contractible, then `H_k(X, A) = 0` for every `k`. -/
theorem isZero_Hrel_of_contractible_of_acyclic {X : TopCat.{u}} {A : Set X} [ContractibleSpace A]
    (h : ∀ k, 1 ≤ k → IsZero (H R X k)) (h0 : IsZero (Hred₀ R X)) (k : ℕ) :
    IsZero (Hrel R X A k) := by
  rcases k with _ | _ | i
  · -- degree `0`: `H₀(A) → H₀(X)` is surjective
    exact isZero_Hrel_zero_of_epi R X A (epi_inclMap_zero_of_contractible R X A h0)
  · -- degree `1`: `H₁(X) → H₁(X, A) → H̃₀(A)` with both ends zero
    exact (les_red_exact₃ R X A).isZero_X₂ ((h 1 le_rfl).eq_zero_of_src _)
      ((isZero_Hred₀_of_contractible R A).eq_zero_of_tgt _)
  · -- degree `i + 2`: `H_{i+2}(X) → H_{i+2}(X, A) → H_{i+1}(A)` with both ends zero
    exact (les_exact₃ R X A (i + 1)).isZero_X₂ ((h (i + 2) (by omega)).eq_zero_of_src _)
      ((isZero_of_contractible R A (i + 1) i.succ_ne_zero).eq_zero_of_tgt _)

/-- the version of `isZero_Hrel_of_contractible_of_acyclic` with the `Acyclic` predicate -/
theorem isZero_Hrel_of_contractible_of_acyclic' {X : TopCat.{u}} {A : Set X}
    [ContractibleSpace A] (h : Acyclic R X) (k : ℕ) : IsZero (Hrel R X A k) :=
  isZero_Hrel_of_contractible_of_acyclic R h.1 h.2 k

/-! ### Acyclicity of a punctured homotopy sphere -/

section charted

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- a space homotopy equivalent to `Sⁿ`, `n ≥ 1`, is path connected -/
theorem pathConnectedSpace_of_homotopyEquiv_sphere (hn : 1 ≤ n) (e : M ≃ₕ Sph n) :
    PathConnectedSpace M := by
  have := Sphere.pathConnectedSpace_of_one_le hn
  obtain ⟨H⟩ := e.left_inv
  refine ⟨⟨e.invFun (Classical.arbitrary (Sph n))⟩, fun x y => ?_⟩
  have hx : Joined (e.invFun (e.toFun x)) x := ⟨H.evalAt x⟩
  have hy : Joined (e.invFun (e.toFun y)) y := ⟨H.evalAt y⟩
  have hxy : Joined (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) :=
    (PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map e.invFun.continuous
  exact hx.symm.trans (hxy.trans hy)

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Acyclicity of the punctured space.** Let `n ≥ 2`, `M` a compact Hausdorff space charted on
`ℝⁿ` and homotopy equivalent to `Sⁿ`, and `c ∈ M` a point such that
`H_n(M) → H_n(M, M ∖ {c})` is surjective.  Then `H_k(M ∖ {c}) = 0` for all `k ≥ 1` and
`H̃₀(M ∖ {c}) = 0`. -/
theorem acyclic_compl_singleton_of_homotopyEquiv_sphere (hn : 2 ≤ n) (e : M ≃ₕ Sph n) (c : M)
    (hsurj : Epi (relπ R (TopCat.of M) {c}ᶜ n)) :
    (∀ k, 1 ≤ k → IsZero (H R (TopCat.of ({c}ᶜ : Set M)) k)) ∧
      IsZero (Hred₀ R (TopCat.of ({c}ᶜ : Set M))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hn1 : 1 ≤ m + 2 := by omega
  have : PathConnectedSpace M := pathConnectedSpace_of_homotopyEquiv_sphere hn1 e
  -- the homology of `M`
  have hM : ∀ k, k ≠ m + 2 → k ≠ 0 → IsZero (H R (TopCat.of M) k) := fun k hk hk0 =>
    Sphere.isZero_H_of_homotopyEquiv_sphere R e k hk hk0
  have hMred : IsZero (Hred₀ R (TopCat.of M)) :=
    Sphere.isZero_Hred₀_of_homotopyEquiv_sphere R e (by omega)
  -- the local homology at `c`
  have hrel : ∀ k, k ≠ m + 2 → IsZero (Hrel R (TopCat.of M) {c}ᶜ k) := fun k hk =>
    isZero_Hrel_compl_singleton_manifold R hn1 c hk
  have hmono : Mono (relπ R (TopCat.of M) {c}ᶜ (m + 2)) := mono_relπ_compl_singleton R hn1 c
  refine ⟨fun k hk => ?_, ?_⟩
  · by_cases hkn : k = m + 2
    · -- degree `n`: `H_{n+1}(M, M ∖ c) → H_n(M ∖ c) → H_n(M)` with `δ = 0`, `inclMap = 0`
      subst hkn
      have hincl : inclMap R (TopCat.of M) {c}ᶜ (m + 2) = 0 :=
        (les_exact₂ R (TopCat.of M) {c}ᶜ (m + 2)).mono_g_iff.1 hmono
      exact (les_exact₁ R (TopCat.of M) {c}ᶜ (m + 2)).isZero_X₂
        ((hrel (m + 3) (by omega)).eq_zero_of_src _) hincl
    by_cases hkn' : k = m + 1
    · -- degree `n - 1`: `H_n(M, M ∖ c) → H_{n-1}(M ∖ c) → H_{n-1}(M)` with `δ = 0` (as
      -- `relπ` is surjective) and `H_{n-1}(M) = 0`
      subst hkn'
      have hδ : δ R (TopCat.of M) {c}ᶜ (m + 1) = 0 :=
        (les_exact₃ R (TopCat.of M) {c}ᶜ (m + 1)).epi_f_iff.1 hsurj
      exact (les_exact₁ R (TopCat.of M) {c}ᶜ (m + 1)).isZero_X₂ hδ
        ((hM (m + 1) (by omega) (by omega)).eq_zero_of_tgt _)
    · -- other degrees: `H_{k+1}(M, M ∖ c) → H_k(M ∖ c) → H_k(M)` with both ends zero
      exact (les_exact₁ R (TopCat.of M) {c}ᶜ k).isZero_X₂
        ((hrel (k + 1) (by omega)).eq_zero_of_src _)
        ((hM k hkn (by omega)).eq_zero_of_tgt _)
  · -- reduced degree `0`: `H₁(M, M ∖ c) → H̃₀(M ∖ c) → H̃₀(M)` with both ends zero
    exact (les_red_exact₁ R (TopCat.of M) {c}ᶜ).isZero_X₂
      ((hrel 1 (by omega)).eq_zero_of_src _) (hMred.eq_zero_of_tgt _)

/-- `acyclic_compl_singleton_of_homotopyEquiv_sphere` with the `Acyclic` predicate -/
theorem Acyclic.compl_singleton_of_homotopyEquiv_sphere (hn : 2 ≤ n) (e : M ≃ₕ Sph n) (c : M)
    (hsurj : Epi (relπ R (TopCat.of M) {c}ᶜ n)) : Acyclic R (TopCat.of ({c}ᶜ : Set M)) :=
  acyclic_compl_singleton_of_homotopyEquiv_sphere R hn e c hsurj

end charted

end PoincareHighDim.SingularPair

end
end Ported_Submission_Homology_Punctures_PuncturedAcyclic

/-! ===== ported module `Submission.Homology.Punctures.FundamentalClass` ===== -/
section Ported_Submission_Homology_Punctures_FundamentalClass
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/


/-!
# Surjectivity of `H_n(M;ℤ) → H_n(M, M ∖ {c};ℤ)` for a compact homotopy sphere

Let `n ≥ 2`, `M` a compact Hausdorff space charted on `ℝⁿ` and homotopy equivalent to `Sⁿ`,
and `c ∈ M`.  We prove that the "fundamental class" map `φ := relπ : H_n(M;ℤ) → H_n(M, M ∖ {c};ℤ)`
is surjective (`epi_relπ_compl_singleton_Z`), hence an isomorphism (`isIso_relπ_compl_singleton_Z`),
and that `M ∖ {c}` is acyclic with integral coefficients (`acyclic_compl_singleton_Z`).

The argument (which avoids orientation theory and the existence half of Hatcher 3.27) goes
through one auxiliary coefficient ring `ℤ/d`:

* both sides of `φ` are isomorphic to `ℤ` (`H_self_iso_of_homotopyEquiv_sphere`,
  `HrelComplSingletonManifoldIso`) and `φ` is injective (`mono_relπ_compl_singleton`), so
  `φ(g₀) = a • r₀` for generators `g₀`, `r₀` and some `a ≠ 0`; put `d := |a|`;
* with `R := ℤ/d` the same map is an injective self-map of the finite abelian group `ℤ/d`, hence
  surjective, so `M ∖ {c}` is `ℤ/d`-acyclic (`acyclic_compl_singleton_of_homotopyEquiv_sphere`);
  by the Bockstein sequence every class of `G := H_{n-1}(M ∖ {c};ℤ)` is divisible by `d`
  (`exists_smul_eq_of_isZero`);
* on the other hand `d • G = 0`: every `g ∈ G` is `δ β` (as `H_{n-1}(M;ℤ) = 0`), `β = m • r₀`,
  and `d • r₀ = ± φ(g₀)` is killed by `δ` (`δ ∘ φ = 0`).

Hence `G = 0`, so `δ = 0` and `φ` is surjective by exactness of the long exact sequence.
-/

open CategoryTheory Limits
open scoped ContinuousMap

noncomputable section

universe u

namespace PoincareHighDim.SingularPair

/-! ### Elements of modules isomorphic to `Z` -/

/-- every element of `Z = ULift ℤ` is an integer multiple of `⟨1⟩` -/
lemma Z_eq_zsmul_one (a : Z.{u}) : a = a.down • (ULift.up 1 : Z.{u}) :=
  ULift.ext _ _ (by simp)

/-- every element of a module `A ≅ Z` is an integer multiple of `i.inv ⟨1⟩` -/
lemma exists_zsmul_eq_of_iso_Z {A : ModuleCat.{u} ℤ} (i : A ≅ Z.{u}) (x : A) :
    ∃ m : ℤ, m • i.inv (ULift.up 1) = x := by
  refine ⟨(i.hom x).down, ?_⟩
  rw [← map_zsmul, ← Z_eq_zsmul_one, Iso.hom_inv_id_apply]

/-- the generator `i.inv ⟨1⟩` of a module `A ≅ Z` is nonzero -/
lemma iso_Z_inv_one_ne_zero {A : ModuleCat.{u} ℤ} (i : A ≅ Z.{u}) : i.inv (ULift.up 1) ≠ 0 := by
  intro h
  have h1 : i.hom (i.inv (ULift.up 1)) = (ULift.up 1 : Z.{u}) := Iso.inv_hom_id_apply i _
  rw [h, map_zero] at h1
  exact one_ne_zero (congrArg ULift.down h1).symm

/-! ### Surjectivity of the fundamental-class map -/

section charted

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- with finite coefficients `ℤ/d`, the (injective) map `H_n(M) → H_n(M, M ∖ {c})` between two
copies of `ℤ/d` is surjective -/
theorem epi_relπ_compl_singleton_Zd (hn : 2 ≤ n) (e : M ≃ₕ Sph n) (c : M) (d : ℕ) [NeZero d] :
    Epi (relπ (Zd.{u} d) (TopCat.of M) {c}ᶜ n) := by
  have hn1 : 1 ≤ n := by omega
  have : PathConnectedSpace M := pathConnectedSpace_of_homotopyEquiv_sphere hn1 e
  have hmono : Mono (relπ (Zd.{u} d) (TopCat.of M) {c}ᶜ n) :=
    mono_relπ_compl_singleton (Zd d) hn1 c
  let iH : H (Zd.{u} d) (TopCat.of M) n ≅ Zd.{u} d :=
    Sphere.H_self_iso_of_homotopyEquiv_sphere (Zd d) e (by omega)
  let iR : Hrel (Zd.{u} d) (TopCat.of M) {c}ᶜ n ≅ Zd.{u} d :=
    HrelComplSingletonManifoldIso (Zd d) hn1 c
  set f : Zd.{u} d ⟶ Zd.{u} d := iH.inv ≫ relπ (Zd.{u} d) (TopCat.of M) {c}ᶜ n ≫ iR.hom with hf
  have hfmono : Mono f := by infer_instance
  have hfepi : Epi f := by
    rw [ModuleCat.epi_iff_surjective]
    exact (Finite.injective_iff_bijective.1 ((ModuleCat.mono_iff_injective f).1 hfmono)).2
  have : relπ (Zd.{u} d) (TopCat.of M) {c}ᶜ n = iH.hom ≫ f ≫ iR.inv := by
    simp [hf]
  rw [this]
  infer_instance

/-- **Surjectivity of the fundamental-class map.** For `n ≥ 2`, `M` compact Hausdorff, charted on
`ℝⁿ` and homotopy equivalent to `Sⁿ`, the map `H_n(M;ℤ) → H_n(M, M ∖ {c};ℤ)` is surjective. -/
theorem epi_relπ_compl_singleton_Z (hn : 2 ≤ n) (e : M ≃ₕ Sph n) (c : M) :
    Epi (relπ Z.{u} (TopCat.of M) {c}ᶜ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hn1 : 1 ≤ m + 2 := by omega
  have : PathConnectedSpace M := pathConnectedSpace_of_homotopyEquiv_sphere hn1 e
  set X : TopCat.{u} := TopCat.of M with hX
  set φ := relπ Z.{u} X {c}ᶜ (m + 2) with hφ
  have hmono : Mono φ := mono_relπ_compl_singleton Z hn1 c
  let iH : H Z.{u} X (m + 2) ≅ Z.{u} := Sphere.H_self_iso_of_homotopyEquiv_sphere Z e (by omega)
  let iR : Hrel Z.{u} X {c}ᶜ (m + 2) ≅ Z.{u} := HrelComplSingletonManifoldIso Z hn1 c
  set g₀ : H Z.{u} X (m + 2) := iH.inv (ULift.up 1) with hg₀
  set r₀ : Hrel Z.{u} X {c}ᶜ (m + 2) := iR.inv (ULift.up 1) with hr₀
  set a : ℤ := (iR.hom (φ g₀)).down with ha
  -- `φ g₀ = a • r₀`
  have hφg₀ : φ g₀ = a • r₀ := by
    rw [hr₀, ← map_zsmul, ← Z_eq_zsmul_one, Iso.hom_inv_id_apply]
  -- `a ≠ 0`
  have ha0 : a ≠ 0 := by
    intro h0
    apply iso_Z_inv_one_ne_zero iH
    apply (ModuleCat.mono_iff_injective φ).1 hmono
    rw [map_zero, ← hg₀, hφg₀, h0, zero_smul]
  set d : ℕ := a.natAbs with hd
  have : NeZero d := ⟨Int.natAbs_ne_zero.2 ha0⟩
  -- (1) `d • G = 0` for `G := H_{n-1}(M ∖ {c}; ℤ)`
  have hδφ : ∀ x, δ Z.{u} X {c}ᶜ (m + 1) (φ x) = 0 := fun x => by
    have h0 : relπ Z.{u} X {c}ᶜ (m + 2) ≫ δ Z.{u} X {c}ᶜ (m + 1) = 0 :=
      (pair X {c}ᶜ).comp_homologyδ Z (m + 2) (m + 1) rfl
    rw [← ModuleCat.comp_apply, hφ, h0]
    rfl
  have h1 : ∀ g : H Z.{u} (TopCat.of ({c}ᶜ : Set M)) (m + 1), (d : ℤ) • g = 0 := by
    intro g
    have hincl : inclMap Z.{u} X {c}ᶜ (m + 1) g = 0 := by
      rw [(Sphere.isZero_H_of_homotopyEquiv_sphere Z e (m + 1) (by omega) (by omega)).eq_zero_of_tgt
        (inclMap Z.{u} X {c}ᶜ (m + 1))]
      rfl
    obtain ⟨β, hβ⟩ := (ShortComplex.moduleCat_exact_iff _).1 (les_exact₁ Z X {c}ᶜ (m + 1)) g hincl
    obtain ⟨k, hk⟩ := exists_zsmul_eq_of_iso_Z iR β
    obtain ⟨q, hq⟩ : a ∣ (d : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    change δ Z.{u} X {c}ᶜ (m + 1) β = g at hβ
    rw [← hβ, ← map_zsmul, ← hk, smul_comm, hq, mul_smul, smul_comm a, ← hφg₀]
    simp only [map_zsmul, hδφ]
    rw [zsmul_zero, zsmul_zero]
  -- (2) `G` is `d`-divisible, via `ℤ/d` coefficients
  have h2 : IsZero (H (Zd.{u} d) (TopCat.of ({c}ᶜ : Set M)) (m + 1)) :=
    (acyclic_compl_singleton_of_homotopyEquiv_sphere (Zd d) hn e c
      (epi_relπ_compl_singleton_Zd hn e c d)).1 (m + 1) (by omega)
  -- (3) hence `G = 0`
  have hG : IsZero (H Z.{u} (TopCat.of ({c}ᶜ : Set M)) (m + 1)) := by
    have : Subsingleton (H Z.{u} (TopCat.of ({c}ᶜ : Set M)) (m + 1)) := by
      refine subsingleton_of_forall_eq 0 fun g => ?_
      obtain ⟨g', hg'⟩ := exists_smul_eq_of_isZero d _ (m + 1) h2 g
      rw [← hg', h1]
    exact ModuleCat.isZero_of_subsingleton _
  exact (les_exact₃ Z X {c}ᶜ (m + 1)).epi_f_iff.2 (hG.eq_zero_of_tgt _)

/-- the fundamental-class map `H_n(M;ℤ) → H_n(M, M ∖ {c};ℤ)` is an isomorphism -/
theorem isIso_relπ_compl_singleton_Z (hn : 2 ≤ n) (e : M ≃ₕ Sph n) (c : M) :
    IsIso (relπ Z.{u} (TopCat.of M) {c}ᶜ n) := by
  have : PathConnectedSpace M := pathConnectedSpace_of_homotopyEquiv_sphere (by omega) e
  have := mono_relπ_compl_singleton Z (by omega : 1 ≤ n) c
  have := epi_relπ_compl_singleton_Z hn e c
  exact isIso_of_mono_of_epi _

/-- **The punctured homotopy sphere is acyclic** (integral coefficients): for `n ≥ 2`, `M` compact
Hausdorff, charted on `ℝⁿ` and homotopy equivalent to `Sⁿ`, `H_k(M ∖ {c};ℤ) = 0` for `k ≥ 1`
and `H̃₀(M ∖ {c};ℤ) = 0`. -/
theorem acyclic_compl_singleton_Z (hn : 2 ≤ n) (e : M ≃ₕ Sph n) (c : M) :
    Acyclic Z.{u} (TopCat.of ({c}ᶜ : Set M)) :=
  acyclic_compl_singleton_of_homotopyEquiv_sphere Z hn e c (epi_relπ_compl_singleton_Z hn e c)

/-- `H_{n-1}(M ∖ {c};ℤ) = 0` -/
theorem isZero_H_compl_singleton_Z (hn : 2 ≤ n) (e : M ≃ₕ Sph n) (c : M) :
    IsZero (H Z.{u} (TopCat.of ({c}ᶜ : Set M)) (n - 1)) :=
  (acyclic_compl_singleton_Z hn e c).1 (n - 1) (by omega)

end charted

end PoincareHighDim.SingularPair

end
end Ported_Submission_Homology_Punctures_FundamentalClass

/-- The positive-degree integral homology of a punctured homotopy sphere vanishes. -/
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2_H2_R1.H2 := by
  intro n hn M _ _ _ _ e p k hk
  exact (PoincareHighDim.SingularPair.acyclic_compl_singleton_Z (by omega : 2 ≤ n) e p).1 k hk
