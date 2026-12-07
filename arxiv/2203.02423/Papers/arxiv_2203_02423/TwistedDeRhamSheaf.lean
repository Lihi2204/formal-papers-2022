module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Gross, Tyler L. Kelly, Ran J. Tessler,
   "Mirror Symmetry for open r-spin invariants", arXiv:2203.02423,
   https://arxiv.org/abs/2203.02423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Papers.arxiv_2203_02423.TwistedDeRhamSheafComplex

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.Topology.Sheaves.Flasque.Module

/-!
# Twisted de Rham Sheaf Hypercohomology and Serre-Vanishing Comparison

This module defines the genuine sheaf hypercohomology `ℍ^*(X, (Ω_X^•, δ))` of the algebraic
twisted de Rham complex `(Ω_X^•, d + ℏ⁻¹ dW ∧ -)` on `X = 𝔸^n_ℂ = Spec ℂ[x_0, …, x_{n-1}]` via
`RΓ` on `DerivedCategory.Plus` (`Section 2`, `Eq. (2.2)` and `Proposition 2.1`), proves its
collapse to the global sections complex via Serre's affine vanishing theorem, and establishes the
canonical `ℂ`-linear isomorphism `ℍ^n(X, (Ω_X^•, δ)) ≃ₗ[ℂ] TwistedDeRhamTop n r ℏ`
(`twistedDeRhamHypercohEquivTop`) together with the monomial basis and dimension formula
(`Proposition 2.1`).
-/

public section

namespace Papers.arxiv_2203_02423

open CategoryTheory Limits ZeroObject Opposite TopologicalSpace Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Cohomology.AffineDifferentials
open TauCeti.AlgebraicGeometry.Scheme.Modules

/-! ### 1. Generic Derived-Functor Collapse for Bounded Acyclic Complexes -/

section AbstractDerived

variable {C : Type*} [Category* C] [Abelian C]

private noncomputable def stupidTrunc (K : CochainComplex C ℤ) (m : ℕ) :
    CochainComplex C ℤ where
  X i := if (m : ℤ) ≤ i then K.X i else 0
  d i j :=
    if hi : (m : ℤ) ≤ i then
      if hj : (m : ℤ) ≤ j then
        eqToHom (ite_eq_left hi) ≫ K.d i j ≫ eqToHom (ite_eq_left hj).symm
      else 0
    else 0
  shape i j h := by
    by_cases hi : (m : ℤ) ≤ i <;> by_cases hj : (m : ℤ) ≤ j <;> simp [hi, hj, K.shape i j h]
  d_comp_d' i j k _ _ := by
    by_cases hi : (m : ℤ) ≤ i <;> by_cases hj : (m : ℤ) ≤ j <;> by_cases hk : (m : ℤ) ≤ k <;>
      simp [hi, hj, hk, K.d_comp_d_assoc]

private lemma stupidTrunc_X_eq_of_le (K : CochainComplex C ℤ) (m : ℕ) {i : ℤ}
    (h : (m : ℤ) ≤ i) : (stupidTrunc K m).X i = K.X i :=
  ite_eq_left h

private lemma stupidTrunc_d_of_le (K : CochainComplex C ℤ) (m : ℕ) {i j : ℤ}
    (hi : (m : ℤ) ≤ i) (hj : (m : ℤ) ≤ j) :
    (stupidTrunc K m).d i j =
      eqToHom (stupidTrunc_X_eq_of_le K m hi) ≫ K.d i j ≫
        eqToHom (stupidTrunc_X_eq_of_le K m hj).symm := by
  dsimp only [stupidTrunc]
  rw [dite_eq_left hi, dite_eq_left hj]

private lemma stupidTrunc_d_eq_zero_of_not_le_tgt (K : CochainComplex C ℤ) (m : ℕ) {i j : ℤ}
    (hi : (m : ℤ) ≤ i) (hj : ¬ (m : ℤ) ≤ j) :
    (stupidTrunc K m).d i j = 0 := by
  dsimp only [stupidTrunc]
  rw [dite_eq_left hi, dite_eq_right hj]
  rfl

private instance instIsStrictlyGEStupidTrunc (K : CochainComplex C ℤ) (m : ℕ) :
    (stupidTrunc K m).IsStrictlyGE (m : ℤ) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  change IsZero (if (m : ℤ) ≤ i then K.X i else 0)
  rw [ite_eq_right (not_le.mpr hi)]
  exact isZero_zero _

private noncomputable def stupidTruncPlus (K : CochainComplex C ℤ) (m : ℕ) :
    CochainComplex.Plus C :=
  ⟨stupidTrunc K m, ⟨(m : ℤ), inferInstance⟩⟩

private noncomputable def stupidTruncZeroIso (K : CochainComplex C ℤ) [K.IsStrictlyGE 0] :
    stupidTrunc K 0 ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => by
      by_cases hi : ((0 : ℕ) : ℤ) ≤ i
      · exact eqToIso (stupidTrunc_X_eq_of_le K 0 hi)
      · refine IsZero.iso ?_ (K.isZero_of_isStrictlyGE 0 i (by omega))
        change IsZero (if ((0 : ℕ) : ℤ) ≤ i then K.X i else 0)
        rw [ite_eq_right hi]
        exact isZero_zero _)
    (fun i j hij => by
      by_cases hi : ((0 : ℕ) : ℤ) ≤ i
      · have hj : ((0 : ℕ) : ℤ) ≤ j := by change i + 1 = j at hij; omega
        rw [dite_eq_left hi, dite_eq_left hj]
        change eqToHom (stupidTrunc_X_eq_of_le K 0 hi) ≫ K.d i j =
          (stupidTrunc K 0).d i j ≫ eqToHom (stupidTrunc_X_eq_of_le K 0 hj)
        rw [stupidTrunc_d_of_le K 0 hi hj]
        simp
      · refine IsZero.eq_of_src ?_ _ _
        change IsZero (if ((0 : ℕ) : ℤ) ≤ i then K.X i else 0)
        rw [ite_eq_right hi]
        exact isZero_zero _)

private noncomputable def stupidTruncConnecting (K : CochainComplex C ℤ) (m : ℕ) :
    (CochainComplex.singleFunctor C ((m : ℤ) + 1)).obj (K.X m) ⟶ stupidTrunc K (m + 1) where
  f i :=
    if hi : i = (m : ℤ) + 1 then
      (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) ((m : ℤ) + 1) (K.X m) i hi).hom ≫
        K.d m i ≫ eqToHom (stupidTrunc_X_eq_of_le K (m + 1) (by omega)).symm
    else 0
  comm' i j _ := by
    simp only [CochainComplex.singleFunctor_obj_d, zero_comp]
    by_cases hi : i = (m : ℤ) + 1
    · rw [dite_eq_left hi]
      by_cases hj_le : ((m + 1 : ℕ) : ℤ) ≤ j
      · rw [stupidTrunc_d_of_le K (m + 1) (by omega : ((m + 1 : ℕ) : ℤ) ≤ i) hj_le]
        simp [K.d_comp_d_assoc]
      · rw [stupidTrunc_d_eq_zero_of_not_le_tgt K (m + 1) (by omega) hj_le, comp_zero]
    · rw [dite_eq_right hi, zero_comp]

private lemma stupidTruncConnecting_f_eq (K : CochainComplex C ℤ) (m : ℕ) {i : ℤ}
    (hi : i = (m : ℤ) + 1) :
    (stupidTruncConnecting K m).f i =
      (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) ((m : ℤ) + 1) (K.X m) i hi).hom ≫
        K.d m i ≫ eqToHom (stupidTrunc_X_eq_of_le K (m + 1) (by omega)).symm := by
  dsimp only [stupidTruncConnecting]
  exact dite_eq_left hi

private noncomputable def stupidTruncIsoMappingConeComp (K : CochainComplex C ℤ) (m : ℕ) (i : ℤ) :
    (stupidTrunc K m).X i ≅ (CochainComplex.mappingCone (stupidTruncConnecting K m)).X i :=
  let φ := stupidTruncConnecting K m
  let S := (CochainComplex.singleFunctor C ((m : ℤ) + 1)).obj (K.X m)
  if him : i = (m : ℤ) then
    have hi1 : i + 1 = (m : ℤ) + 1 := by omega
    have hs : (stupidTrunc K m).X i = K.X (m : ℤ) :=
      (stupidTrunc_X_eq_of_le K m (by omega)).trans (congrArg K.X him)
    have hz : IsZero ((stupidTrunc K (m + 1)).X i) := by
      change IsZero (if ((m + 1 : ℕ) : ℤ) ≤ i then K.X i else 0)
      rw [ite_eq_right (by omega)]
      exact isZero_zero _
    let eX : S.X (i + 1) ≅ K.X (m : ℤ) :=
      HomologicalComplex.singleObjXIsoOfEq (.up ℤ) ((m : ℤ) + 1) (K.X m) (i + 1) hi1
    { hom := eqToHom hs ≫ eX.inv ≫ (CochainComplex.mappingCone.inl φ).v (i + 1) i (by lia)
      inv := (CochainComplex.mappingCone.fst φ).1.v i (i + 1) rfl ≫ eX.hom ≫ eqToHom hs.symm
      hom_inv_id := by
        simp only [Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc,
          Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl]
      inv_hom_id := by
        apply CochainComplex.mappingCone.ext_from φ (i + 1) i rfl
        · simp only [Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc]
          exact (Category.comp_id ((CochainComplex.mappingCone.inl φ).v (i + 1) i (by lia))).symm
        · exact hz.eq_of_src _ _ }
  else
    have hs : (stupidTrunc K m).X i = (stupidTrunc K (m + 1)).X i := by
      change (if (m : ℤ) ≤ i then K.X i else 0) = if ((m + 1 : ℕ) : ℤ) ≤ i then K.X i else 0
      by_cases hmi : (m : ℤ) ≤ i
      · have hmi1 : ((m + 1 : ℕ) : ℤ) ≤ i := by omega
        rw [ite_eq_left hmi, ite_eq_left hmi1]
      · have hmi1 : ¬ ((m + 1 : ℕ) : ℤ) ≤ i := by omega
        rw [ite_eq_right hmi, ite_eq_right hmi1]
    have hz : IsZero (S.X (i + 1)) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
    { hom := eqToHom hs ≫ (CochainComplex.mappingCone.inr φ).f i
      inv := (CochainComplex.mappingCone.snd φ).v i i (add_zero i) ≫ eqToHom hs.symm
      hom_inv_id := by
        simp [CochainComplex.mappingCone.inr_f_snd_v_assoc]
      inv_hom_id := by
        apply CochainComplex.mappingCone.ext_from φ (i + 1) i rfl
        · exact hz.eq_of_src _ _
        · simp only [Category.assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          exact (Category.comp_id ((CochainComplex.mappingCone.inr φ).f i)).symm }

private lemma stupidTruncIsoMappingConeComp_hom_pos (K : CochainComplex C ℤ) (m : ℕ) {i : ℤ}
    (him : i = (m : ℤ)) :
    (stupidTruncIsoMappingConeComp K m i).hom =
      eqToHom ((stupidTrunc_X_eq_of_le K m (by omega)).trans (congrArg K.X him)) ≫
        (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) ((m : ℤ) + 1) (K.X m) (i + 1)
          (by omega)).inv ≫
          (CochainComplex.mappingCone.inl (stupidTruncConnecting K m)).v (i + 1) i (by lia) := by
  dsimp only [stupidTruncIsoMappingConeComp]
  rw [dite_eq_left him]

private lemma stupidTruncIsoMappingConeComp_hom_neg (K : CochainComplex C ℤ) (m : ℕ) {i : ℤ}
    (him : i ≠ (m : ℤ)) :
    (stupidTruncIsoMappingConeComp K m i).hom =
      eqToHom (show (stupidTrunc K m).X i = (stupidTrunc K (m + 1)).X i by
        change (if (m : ℤ) ≤ i then K.X i else 0) =
          if ((m + 1 : ℕ) : ℤ) ≤ i then K.X i else 0
        by_cases hmi : (m : ℤ) ≤ i
        · have hmi1 : ((m + 1 : ℕ) : ℤ) ≤ i := by omega
          rw [ite_eq_left hmi, ite_eq_left hmi1]
        · have hmi1 : ¬ ((m + 1 : ℕ) : ℤ) ≤ i := by omega
          rw [ite_eq_right hmi, ite_eq_right hmi1]) ≫
        (CochainComplex.mappingCone.inr (stupidTruncConnecting K m)).f i := by
  dsimp only [stupidTruncIsoMappingConeComp]
  rw [dite_eq_right him]

private noncomputable def stupidTruncIsoMappingCone (K : CochainComplex C ℤ) (m : ℕ) :
    stupidTrunc K m ≅ CochainComplex.mappingCone (stupidTruncConnecting K m) := by
  let φ := stupidTruncConnecting K m
  let S := (CochainComplex.singleFunctor C ((m : ℤ) + 1)).obj (K.X m)
  refine HomologicalComplex.Hom.isoOfComponents (stupidTruncIsoMappingConeComp K m)
    (fun i j hij => ?_)
  have hji : j = i + 1 := hij.symm
  subst hji
  by_cases him : i = (m : ℤ)
  · have hjm : i + 1 ≠ (m : ℤ) := by omega
    have hmi : (m : ℤ) ≤ i := by omega
    have hmj : (m : ℤ) ≤ i + 1 := by omega
    rw [stupidTruncIsoMappingConeComp_hom_pos K m him,
      stupidTruncIsoMappingConeComp_hom_neg K m hjm]
    rw [Category.assoc, Category.assoc, CochainComplex.mappingCone.inl_v_d φ (i + 1) i (i + 2)
      (by lia) (by lia)]
    have hSd : S.d (i + 1) (i + 2) = 0 := by simp [S]
    rw [hSd, zero_comp, sub_zero]
    dsimp only [φ]
    rw [stupidTruncConnecting_f_eq K m (by omega : i + 1 = (m : ℤ) + 1),
      stupidTrunc_d_of_le K m hmi hmj]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    cases him
    simp
  · by_cases him1 : ((m + 1 : ℕ) : ℤ) ≤ i
    · have hjm : i + 1 ≠ (m : ℤ) := by omega
      have hj_le : (m : ℤ) ≤ i + 1 := by omega
      have hi_le : (m : ℤ) ≤ i := by omega
      rw [stupidTruncIsoMappingConeComp_hom_neg K m him,
        stupidTruncIsoMappingConeComp_hom_neg K m hjm]
      rw [Category.assoc, CochainComplex.mappingCone.inr_f_d]
      rw [stupidTrunc_d_of_le K (m + 1) him1 (by omega), stupidTrunc_d_of_le K m hi_le hj_le]
      simp
    · have hi_not : ¬ (m : ℤ) ≤ i := by omega
      refine IsZero.eq_of_src ?_ _ _
      change IsZero (if (m : ℤ) ≤ i then K.X i else 0)
      rw [ite_eq_right hi_not]
      exact isZero_zero _

private lemma isIso_rightDerivedFunctorPlusUnit_iff
    {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [EnoughInjectives C] (X : CochainComplex.Plus C) :
    IsIso (F.rightDerivedFunctorPlusUnit.app X) ↔
      IsIso (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj X)) := by
  have h1 :
      IsIso (F.rightDerivedFunctorPlusUnit.app X) ↔
        IsIso ((DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj X) ≫
          DerivedCategory.Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app X) ≫
          F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj X) ≫
          F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).hom.app X)) :=
    iff_of_eq (congrArg IsIso (F.rightDerivedFunctorPlusUnit_app X))
  have h2 :
      IsIso ((DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj X) ≫
          DerivedCategory.Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app X) ≫
          F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj X) ≫
          F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).hom.app X)) ↔
        IsIso (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj X)) := by
    rw [isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff]
  exact h1.trans h2

private lemma isIso_rightDerivedFunctorPlusUnit_of_bounded
    {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [EnoughInjectives C]
    (K : CochainComplex C ℤ) [K.IsStrictlyGE 0] (n : ℕ)
    (hK_hi : ∀ p : ℕ, n < p → IsZero (K.X (p : ℤ)))
    (hK_acyc : ∀ m : ℕ, IsIso (F.rightDerivedFunctorPlusUnit.app
      ⟨(CochainComplex.singleFunctor C ((m : ℤ) + 1)).obj (K.X (m : ℤ)),
        ⟨(m : ℤ) + 1, inferInstance⟩⟩)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app ⟨K, ⟨0, inferInstance⟩⟩) := by
  have h_step : ∀ k : ℕ, k ≤ n + 1 →
      IsIso (F.rightDerivedFunctorPlusUnit.app (stupidTruncPlus K (n + 1 - k))) := by
    intro k hk
    induction k with
    | zero =>
      have hzero_obj : IsZero (stupidTrunc K (n + 1 - 0)) := by
        rw [IsZero.iff_id_eq_zero]
        ext i
        change (𝟙 (stupidTrunc K (n + 1 - 0))).f i = 0
        refine IsZero.eq_of_src ?_ _ _
        change IsZero (if ((n + 1 - 0 : ℕ) : ℤ) ≤ i then K.X i else 0)
        by_cases hi : ((n + 1 - 0 : ℕ) : ℤ) ≤ i
        · rw [ite_eq_left hi]
          obtain ⟨p, hp, hnp⟩ : ∃ p : ℕ, i = (p : ℤ) ∧ n < p := ⟨i.toNat, by omega, by omega⟩
          subst hp
          exact hK_hi p hnp
        · rw [ite_eq_right hi]
          exact isZero_zero _
      have hzero : IsZero (stupidTruncPlus K (n + 1 - 0)) := by
        rw [IsZero.iff_id_eq_zero]
        apply ObjectProperty.hom_ext
        exact hzero_obj.eq_of_src _ _
      have hz1_obj : IsZero (F.mapCochainComplexPlus.obj (stupidTruncPlus K (n + 1 - 0))) := by
        rw [IsZero.iff_id_eq_zero]
        apply ObjectProperty.hom_ext
        exact ((F.mapHomologicalComplex (.up ℤ)).map_isZero hzero_obj).eq_of_src _ _
      have hz1 : IsZero ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).obj
          (stupidTruncPlus K (n + 1 - 0))) :=
        DerivedCategory.Plus.Q.map_isZero hz1_obj
      have hz2 : IsZero ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).obj
          (stupidTruncPlus K (n + 1 - 0))) :=
        F.rightDerivedFunctorPlus.map_isZero (DerivedCategory.Plus.Q.map_isZero hzero)
      exact IsZero.isIso hz1 hz2 _
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      let m := n - k
      have hm_eq : n + 1 - (k + 1) = m := by omega
      have hm1_eq : n + 1 - k = m + 1 := by omega
      rw [hm_eq]
      rw [hm1_eq] at ih'
      let φ := stupidTruncConnecting K m
      let K1 : CochainComplex.Plus C :=
        ⟨(CochainComplex.singleFunctor C ((m : ℤ) + 1)).obj (K.X m),
          ⟨(m : ℤ) + 1, inferInstance⟩⟩
      let K2 : CochainComplex.Plus C := stupidTruncPlus K (m + 1)
      let M : CochainComplex.Plus C :=
        ⟨CochainComplex.mappingCone φ,
          ⟨(m : ℤ), CochainComplex.isStrictlyGE_mappingCone φ ((m : ℤ) + 1) ((m + 1 : ℕ) : ℤ)
            (m : ℤ) (by omega) (by omega)⟩⟩
      let φ' : K1 ⟶ K2 := ObjectProperty.homMk φ
      let iso1 : (HomotopyCategory.Plus.ι C).obj ((HomotopyCategory.Plus.quotient C).obj K1) ≅
          (HomotopyCategory.quotient C (.up ℤ)).obj K1.obj :=
        (HomotopyCategory.Plus.quotientCompιIso C).app K1
      let iso2 : (HomotopyCategory.Plus.ι C).obj ((HomotopyCategory.Plus.quotient C).obj K2) ≅
          (HomotopyCategory.quotient C (.up ℤ)).obj K2.obj :=
        (HomotopyCategory.Plus.quotientCompιIso C).app K2
      let iso3 : (HomotopyCategory.Plus.ι C).obj ((HomotopyCategory.Plus.quotient C).obj M) ≅
          (HomotopyCategory.quotient C (.up ℤ)).obj M.obj :=
        (HomotopyCategory.Plus.quotientCompιIso C).app M
      let T : Pretriangulated.Triangle (HomotopyCategory.Plus C) :=
        Pretriangulated.Triangle.mk
          ((HomotopyCategory.Plus.quotient C).map φ')
          ((HomotopyCategory.Plus.quotient C).map
            (ObjectProperty.homMk (CochainComplex.mappingCone.inr φ) : K2 ⟶ M))
          ((HomotopyCategory.Plus.ι C).preimage
            (iso3.hom ≫ (CochainComplex.mappingCone.triangleh φ).mor₃ ≫
              (iso1.inv)⟦(1 : ℤ)⟧' ≫
              ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).inv.app
                ((HomotopyCategory.Plus.quotient C).obj K1)))
      have hT_dist : T ∈ distTriang (HomotopyCategory.Plus C) := by
        change (HomotopyCategory.Plus.ι C).mapTriangle.obj T ∈
          distTriang (HomotopyCategory C (.up ℤ))
        refine Pretriangulated.isomorphic_distinguished _
          (HomotopyCategory.mappingCone_triangleh_distinguished φ) _ ?_
        refine Pretriangulated.Triangle.isoMk _ _ iso1 iso2 iso3 ?_ ?_ ?_
        · change (HomotopyCategory.quotient C (.up ℤ)).map φ'.hom ≫ iso2.hom =
            iso1.hom ≫ (HomotopyCategory.quotient C (.up ℤ)).map φ
          exact (HomotopyCategory.Plus.quotientCompιIso C).hom.naturality φ'
        · change (HomotopyCategory.quotient C (.up ℤ)).map (CochainComplex.mappingCone.inr φ) ≫
              iso3.hom =
            iso2.hom ≫ (HomotopyCategory.quotient C (.up ℤ)).map (CochainComplex.mappingCone.inr φ)
          exact (HomotopyCategory.Plus.quotientCompιIso C).hom.naturality
            (ObjectProperty.homMk (CochainComplex.mappingCone.inr φ) : K2 ⟶ M)
        · have hpre : (HomotopyCategory.Plus.ι C).map T.mor₃ =
              iso3.hom ≫ (CochainComplex.mappingCone.triangleh φ).mor₃ ≫
                (iso1.inv)⟦(1 : ℤ)⟧' ≫
                ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).inv.app
                  ((HomotopyCategory.Plus.quotient C).obj K1) :=
            (HomotopyCategory.Plus.ι C).map_preimage _
          change ((HomotopyCategory.Plus.ι C).map T.mor₃ ≫
              ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
              iso1.hom⟦(1 : ℤ)⟧' =
            iso3.hom ≫ (CochainComplex.mappingCone.triangleh φ).mor₃
          rw [hpre]
          change ((iso3.hom ≫ (CochainComplex.mappingCone.triangleh φ).mor₃ ≫
              (iso1.inv)⟦(1 : ℤ)⟧' ≫
              ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).inv.app
                ((HomotopyCategory.Plus.quotient C).obj K1)) ≫
              ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).hom.app
                ((HomotopyCategory.Plus.quotient C).obj K1)) ≫
              iso1.hom⟦(1 : ℤ)⟧' =
            iso3.hom ≫ (CochainComplex.mappingCone.triangleh φ).mor₃
          simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
          rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id]
          erw [Category.comp_id]
      let F1 := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
      let F2 := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
      let u := F.rightDerivedFunctorPlusUnith
      let triHom : F1.mapTriangle.obj T ⟶ F2.mapTriangle.obj T :=
        { hom₁ := u.app T.obj₁
          hom₂ := u.app T.obj₂
          hom₃ := u.app T.obj₃
          comm₁ := u.naturality T.mor₁
          comm₂ := u.naturality T.mor₂
          comm₃ := by
            change (F1.map T.mor₃ ≫ (F1.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
                (u.app T.obj₁)⟦(1 : ℤ)⟧' =
              u.app T.obj₃ ≫ (F2.map T.mor₃ ≫ (F2.commShiftIso (1 : ℤ)).hom.app T.obj₁)
            rw [Category.assoc, NatTrans.shift_app_comm u (1 : ℤ) T.obj₁, ← Category.assoc,
              u.naturality T.mor₃, Category.assoc] }
      have hF1_dist : F1.mapTriangle.obj T ∈ distTriang (DerivedCategory.Plus D) :=
        Pretriangulated.isomorphic_distinguished _
          (DerivedCategory.Plus.Qh.map_distinguished _
            (F.mapHomotopyCategoryPlus.map_distinguished _ hT_dist)) _
          ((Functor.mapTriangleCompIso _ _).app T)
      have hF2_dist : F2.mapTriangle.obj T ∈ distTriang (DerivedCategory.Plus D) :=
        Pretriangulated.isomorphic_distinguished _
          (F.rightDerivedFunctorPlus.map_distinguished _
            (DerivedCategory.Plus.Qh.map_distinguished _ hT_dist)) _
          ((Functor.mapTriangleCompIso _ _).app T)
      have h1 : IsIso triHom.hom₁ := by
        change IsIso (u.app ((HomotopyCategory.Plus.quotient _).obj K1))
        exact (isIso_rightDerivedFunctorPlusUnit_iff F K1).mp (hK_acyc m)
      have h2 : IsIso triHom.hom₂ := by
        change IsIso (u.app ((HomotopyCategory.Plus.quotient _).obj K2))
        exact (isIso_rightDerivedFunctorPlusUnit_iff F K2).mp ih'
      have _ : IsIso (u.app T.obj₃) :=
        Pretriangulated.isIso₃_of_isIso₁₂ triHom hF1_dist hF2_dist h1 h2
      have hM_iso : IsIso (F.rightDerivedFunctorPlusUnit.app M) :=
        (isIso_rightDerivedFunctorPlusUnit_iff F M).mpr ‹IsIso (u.app T.obj₃)›
      have h_st_iso : stupidTruncPlus K m ≅ M :=
        ObjectProperty.isoMk _ (stupidTruncIsoMappingCone K m)
      rwa [NatTrans.isIso_app_iff_of_iso F.rightDerivedFunctorPlusUnit h_st_iso]
  have h0 := h_step (n + 1) le_rfl
  rw [Nat.sub_self] at h0
  have hzero : stupidTruncPlus K 0 ≅ ⟨K, ⟨0, inferInstance⟩⟩ :=
    ObjectProperty.isoMk _ (stupidTruncZeroIso K)
  rwa [← NatTrans.isIso_app_iff_of_iso F.rightDerivedFunctorPlusUnit hzero]

end AbstractDerived

/-! ### 2. Sheaf Hypercohomology and Serre-Vanishing Collapse -/

/-- `twistedDeRhamSheafComplex` packaged in `CochainComplex.Plus`. -/
noncomputable def twistedDeRhamSheafComplexPlus (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) :
    CochainComplex.Plus (CSheaf n) :=
  ⟨twistedDeRhamSheafComplex n r ℏ, ⟨0, inferInstance⟩⟩

section Hypercohomology

private noncomputable local instance instHasDerivedCategoryCSheaf (n : ℕ) :
    HasDerivedCategory.{1} (CSheaf n) :=
  HasDerivedCategory.standard _

private noncomputable local instance instHasDerivedCategoryModuleC :
    HasDerivedCategory.{1} (ModuleCat.{0} ℂ) :=
  HasDerivedCategory.standard _

private instance instAdditiveΓX (n : ℕ) : (ΓX n).Additive where
  map_add {X Y f g} := by
    let iso := Sheaf.ΓNatIsoSheafSections
      (Opens.grothendieckTopology (fermatScheme n).toTopCat) (ModuleCat.{0} ℂ) isTerminalTop
    rw [← cancel_mono (iso.hom.app Y)]
    have hnat : ∀ a : X ⟶ Y, (ΓX n).map a ≫ iso.hom.app Y = iso.hom.app X ≫ a.hom.app (op ⊤) :=
      fun a => iso.hom.naturality a
    rw [hnat (f + g), Preadditive.add_comp, hnat f, hnat g, ← Preadditive.comp_add]
    rfl

/-- The `k`-th sheaf hypercohomology `ℂ`-vector space `ℍ^k(X, (Ω_X^•, δ))` of the algebraic
twisted de Rham complex on `X = fermatScheme n`, defined via the right derived functor `RΓ` on
`DerivedCategory.Plus`. -/
noncomputable def TwistedDeRhamSheafHypercoh (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    (k : ℤ) : ModuleCat.{0} ℂ :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) k).obj
    ((ΓX n).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (twistedDeRhamSheafComplexPlus n r ℏ)))

private noncomputable abbrev forgetSheaf (n : ℕ) :
    CSheaf n ⥤ Sheaf (Opens.grothendieckTopology (fermatScheme n).toTopCat) AddCommGrpCat.{0} :=
  sheafCompose (Opens.grothendieckTopology (fermatScheme n).toTopCat)
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})

private lemma subsingleton_forget_extDiff_H'_succ (n p q : ℕ) :
    Subsingleton (((forgetSheaf n).obj (extDiffCSheaf n p)).H' (q + 1) ⊤) := by
  have _ : (extDiff ℂ (fermatScheme n) p).IsQuasicoherent :=
    isQuasicoherent_extDiff ℂ (fermatScheme n) p
  have hsub : Subsingleton (Cohomology (extDiff ℂ (fermatScheme n) p) (q + 1)) :=
    Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (extDiff ℂ (fermatScheme n) p) q
  let e1 := (cohomologyOnTopIso (extDiff ℂ (fermatScheme n) p)
    (q + 1)).addCommGroupIsoToAddEquiv.toEquiv
  let e2 := (((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ (q + 1)).mapIso
    (forgetExtDiffIso n p)).app (op ⊤)).addCommGroupIsoToAddEquiv.toEquiv
  exact ⟨fun x y =>
    e2.injective (e1.injective (@Subsingleton.elim _ hsub (e1 (e2 x)) (e1 (e2 y))))⟩

private lemma exact_of_isLimit_kernelFork {X Y Z : ModuleCat.{0} ℂ}
    {f : X ⟶ Y} {g : Y ⟶ Z} (w : f ≫ g = 0) (hc : IsLimit (KernelFork.ofι f w)) :
    (ShortComplex.mk f g w).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  let l : ModuleCat.of ℂ ℂ ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ Y y)
  have hl : l ≫ g = 0 := by
    ext
    simp [l, hy]
  refine ⟨hc.lift (KernelFork.ofι l hl) (1 : ℂ), ?_⟩
  have hfac := ConcreteCategory.congr_hom (hc.fac (KernelFork.ofι l hl) WalkingParallelPair.zero)
    (1 : ℂ)
  simpa [l] using hfac

private lemma isIso_rightDerivedFunctorPlusUnit_single_of_acyclic {n : ℕ}
    (F : CSheaf n) (hF : ∀ q : ℕ, Subsingleton (((forgetSheaf n).obj F).H' (q + 1) ⊤))
    (m : ℤ) :
    IsIso ((ΓX n).rightDerivedFunctorPlusUnit.app
      ⟨(CochainComplex.singleFunctor (CSheaf n) m).obj F, ⟨m, inferInstance⟩⟩) := by
  suffices h0 : IsIso ((ΓX n).rightDerivedFunctorPlusUnit.app
      ⟨(CochainComplex.singleFunctor (CSheaf n) 0).obj F, ⟨0, inferInstance⟩⟩) by
    let S0 : CochainComplex.Plus (CSheaf n) :=
      ⟨(CochainComplex.singleFunctor (CSheaf n) 0).obj F, ⟨0, inferInstance⟩⟩
    let Sm : CochainComplex.Plus (CSheaf n) :=
      ⟨(CochainComplex.singleFunctor (CSheaf n) m).obj F, ⟨m, inferInstance⟩⟩
    have hshift : S0⟦-m⟧ ≅ Sm :=
      ObjectProperty.isoMk _
        (((CochainComplex.Plus.ι (CSheaf n)).commShiftIso (-m)).app S0 ≪≫
          ((CochainComplex.singleFunctors (CSheaf n)).shiftIso (-m) m 0
            (neg_add_cancel m)).app F)
    refine (NatTrans.isIso_app_iff_of_iso (ΓX n).rightDerivedFunctorPlusUnit hshift).mp ?_
    have _ := h0
    rw [NatTrans.app_shift (ΓX n).rightDerivedFunctorPlusUnit (-m) S0]
    infer_instance
  let I : InjectiveResolution F := InjectiveResolution.of F
  let Iext : CochainComplex (CSheaf n) ℤ := I.cocomplex.extend ComplexShape.embeddingUpNat
  let IPlus : CochainComplex.Plus (CSheaf n) := ⟨Iext, ⟨0, inferInstance⟩⟩
  have hI_inj : ∀ i : ℤ, Injective (Iext.X i) := fun i =>
    match i with
    | .ofNat k =>
      (I.injective k).of_iso (I.cocomplex.extendXIso ComplexShape.embeddingUpNat rfl).symm
    | .negSucc _ =>
      (I.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat _ (by simp)).injective
  let I_inj : CochainComplex (InjectiveObject (CSheaf n)) ℤ :=
    { X := fun i => ⟨Iext.X i, hI_inj i⟩
      d := fun i j => ObjectProperty.homMk (Iext.d i j)
      shape := fun i j h => ObjectProperty.hom_ext _ (Iext.shape i j h)
      d_comp_d' := fun i j k _ _ => ObjectProperty.hom_ext _ (Iext.d_comp_d i j k) }
  have h_inj_ge : I_inj.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext
    exact (Iext.isZero_of_isStrictlyGE 0 i hi).eq_of_src _ _
  let K_inj : CochainComplex.Plus (InjectiveObject (CSheaf n)) := ⟨I_inj, ⟨0, h_inj_ge⟩⟩
  have hK_inj_iso : (InjectiveObject.ι (CSheaf n)).mapCochainComplexPlus.obj K_inj ≅ IPlus :=
    ObjectProperty.isoMk _ (HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
      (fun _ _ _ => by dsimp [K_inj, I_inj, IPlus]; simp))
  have hI_iso : IsIso ((ΓX n).rightDerivedFunctorPlusUnit.app IPlus) :=
    (NatTrans.isIso_app_iff_of_iso (ΓX n).rightDerivedFunctorPlusUnit hK_inj_iso).mp inferInstance
  let single0Iso : ((CochainComplex.single₀ (CSheaf n)).obj F).extend ComplexShape.embeddingUpNat ≅
      (CochainComplex.singleFunctor (CSheaf n) 0).obj F :=
    HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat F 0 0 rfl
  let φ_nat : (CochainComplex.single₀ (CSheaf n)).obj F ⟶ I.cocomplex := I.ι
  let φ : (⟨(CochainComplex.singleFunctor (CSheaf n) 0).obj F,
        ⟨0, inferInstance⟩⟩ : CochainComplex.Plus (CSheaf n)) ⟶ IPlus :=
    ObjectProperty.homMk (single0Iso.inv ≫ HomologicalComplex.extendMap φ_nat _)
  have hφ_qi : QuasiIso φ.hom := by
    have _ : QuasiIso φ_nat := I.quasiIso
    exact quasiIso_comp single0Iso.inv (HomologicalComplex.extendMap φ_nat _)
  have hΓ_nat_qi : QuasiIso (((ΓX n).mapHomologicalComplex (.up ℕ)).map φ_nat) := by
    let ψn := ((ΓX n).mapHomologicalComplex (.up ℕ)).map φ_nat
    change QuasiIso ψn
    rw [quasiIso_iff]
    intro k
    cases k with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff]
      have hw : (ΓX n).map (I.ι.f 0) ≫ (ΓX n).map (I.cocomplex.d 0 1) = 0 := by
        rw [← (ΓX n).map_comp, I.ι_f_zero_comp_complex_d, (ΓX n).map_zero]
      have hlim' : IsLimit (KernelFork.ofι ((ΓX n).map (I.ι.f 0)) hw) :=
        I.kernelFork.mapIsLimit I.isLimitKernelFork (ΓX n)
      have hex : (ShortComplex.mk ((ΓX n).map (I.ι.f 0)) ((ΓX n).map (I.cocomplex.d 0 1))
          hw).Exact :=
        exact_of_isLimit_kernelFork hw hlim'
      change ShortComplex.QuasiIso
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} ℂ) (.up ℕ) 0 0 1).map ψn)
      rw [ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨hex, mono_of_isLimit_fork hlim'⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [ψn, φ_nat]) (by simp)
      · dsimp; exact (ΓX n).map_zero _ _
      · dsimp; exact (ΓX n).map_zero _ _
      · dsimp; simp
    | succ q =>
      have hex_src : (((ΓX n).mapHomologicalComplex (.up ℕ)).obj
          ((CochainComplex.single₀ (CSheaf n)).obj F)).ExactAt (q + 1) :=
        HomologicalComplex.ExactAt.of_isZero ((ΓX n).map_isZero (by
          dsimp [CochainComplex.single₀]; exact isZero_zero _))
      rw [quasiIsoAt_iff_exactAt _ _ hex_src]
      let U := forgetSheaf n
      let F_ab := U.obj F
      let K_ab : CochainComplex (Sheaf (Opens.grothendieckTopology (fermatScheme n).toTopCat)
          AddCommGrpCat.{0}) ℕ := (U.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
      let ι_ab : F_ab ⟶ K_ab.X 0 := U.map (I.ι.f 0)
      have _ : Mono ι_ab := inferInstanceAs (Mono (U.map (I.ι.f 0)))
      have hι_ab : ι_ab ≫ K_ab.d 0 1 = 0 := by
        change U.map (I.ι.f 0) ≫ U.map (I.cocomplex.d 0 1) = 0
        rw [← U.map_comp, I.ι_f_zero_comp_complex_d, U.map_zero]
      have hι_ex : (ShortComplex.mk ι_ab (K_ab.d 0 1) hι_ab).Exact := by
        have hS0 : (ShortComplex.mk (I.ι.f 0) (I.cocomplex.d 0 1)
            I.ι_f_zero_comp_complex_d).Exact := by
          have _ : QuasiIsoAt I.ι 0 := inferInstance
          exact CochainComplex.exact_f_zero_of_quasiIsoAt I.ι
        exact hS0.map U
      have hK_ex : ∀ j, K_ab.ExactAt (j + 1) := fun j =>
        (I.cocomplex_exactAt_succ j).map U
      have hKV : ∀ j k, Subsingleton ((K_ab.X j).H' (k + 1) ⊤) := fun j k => by
        have _ : Injective (I.cocomplex.X j) := I.injective j
        have _ : TopCat.Presheaf.IsFlasque (I.cocomplex.X j).obj :=
          CategoryTheory.Sheaf.isFlasque_of_injective_moduleCat _
        have _ : TopCat.Presheaf.IsFlasque (K_ab.X j).obj :=
          TopCat.Presheaf.isFlasque_comp (I.cocomplex.X j).obj _
        exact TauCeti.Topology.subsingleton_H'_succ_of_isFlasque (K_ab.X j) k ⊤
      rw [HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp)]
      let isoΓ := Sheaf.ΓNatIsoSheafSections
        (Opens.grothendieckTopology (fermatScheme n).toTopCat) (ModuleCat.{0} ℂ) isTerminalTop
      let SF := (sheafSections (Opens.grothendieckTopology (fermatScheme n).toTopCat)
        (ModuleCat.{0} ℂ)).obj (op ⊤)
      let S2 : ShortComplex (ModuleCat.{0} ℂ) :=
        ShortComplex.mk (SF.map (I.cocomplex.d q (q + 1))) (SF.map (I.cocomplex.d (q + 1) (q + 2)))
          (by rw [← SF.map_comp, I.cocomplex.d_comp_d]; rfl)
      rw [ShortComplex.exact_iff_of_iso
        (ShortComplex.isoMk (S₂ := S2) (isoΓ.app (I.cocomplex.X q))
          (isoΓ.app (I.cocomplex.X (q + 1))) (isoΓ.app (I.cocomplex.X (q + 2)))
          (isoΓ.hom.naturality (I.cocomplex.d q (q + 1))).symm
          (isoΓ.hom.naturality (I.cocomplex.d (q + 1) (q + 2))).symm)]
      rw [ShortComplex.moduleCat_exact_iff]
      intro s hs
      exact CategoryTheory.Sheaf.H'.exists_d_hom_app_eq_of_resolution ι_ab hι_ab hι_ex hK_ex
        ⊤ hKV q (hF q) s hs
  have hΓφ_qi : QuasiIso (((ΓX n).mapCochainComplexPlus.map φ).hom) := by
    have eq_upNat : ∀ {k : ℤ}, 0 ≤ k → ComplexShape.embeddingUpNat.f k.toNat = k :=
      fun hk => Int.toNat_of_nonneg hk
    have hmap_inv_hom : ∀ {X Y : CSheaf n} (e : X ≅ Y) {Z : ModuleCat.{0} ℂ}
        (g : (ΓX n).obj Y ⟶ Z),
        (ΓX n).map e.inv ≫ (ΓX n).map e.hom ≫ g = g := fun {_ _} e {_} g => by
      rw [← (ΓX n).map_comp_assoc, e.inv_hom_id, (ΓX n).map_id, Category.id_comp]
    let extendIso (K : CochainComplex (CSheaf n) ℕ) :
        ((ΓX n).mapHomologicalComplex (.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat) ≅
          (((ΓX n).mapHomologicalComplex (.up ℕ)).obj K).extend ComplexShape.embeddingUpNat :=
      HomologicalComplex.Hom.isoOfComponents
        (fun i => if hi : 0 ≤ i then
            (ΓX n).mapIso (K.extendXIso ComplexShape.embeddingUpNat (eq_upNat hi)) ≪≫
              ((((ΓX n).mapHomologicalComplex (.up ℕ)).obj K).extendXIso
                ComplexShape.embeddingUpNat (eq_upNat hi)).symm
          else
            IsZero.iso
              ((ΓX n).map_isZero (K.isZero_extend_X _ _ fun a ha => by
                change (a : ℤ) = i at ha; omega))
              (HomologicalComplex.isZero_extend_X _ _ _ fun a ha => by
                change (a : ℤ) = i at ha; omega))
        (fun i j hij => by
          by_cases hi : 0 ≤ i
          · have hj : 0 ≤ j := by change i + 1 = j at hij; omega
            have hijNat : i.toNat + 1 = j.toNat := by change i + 1 = j at hij; omega
            simp only [Functor.mapHomologicalComplex_obj_d, dite_eq_left hi, dite_eq_left hj]
            rw [K.extend_d_eq ComplexShape.embeddingUpNat (eq_upNat hi) (eq_upNat hj),
              (((ΓX n).mapHomologicalComplex (.up ℕ)).obj K).extend_d_eq
                ComplexShape.embeddingUpNat (eq_upNat hi) (eq_upNat hj)]
            simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
              Functor.mapHomologicalComplex_obj_d, Functor.map_comp, Category.assoc,
              Iso.inv_hom_id_assoc]
            rw [hmap_inv_hom]
          · refine IsZero.eq_of_src ?_ _ _
            exact (ΓX n).map_isZero (K.isZero_extend_X _ _ fun a ha => by
              change (a : ℤ) = i at ha; omega))
    let eArrow : Arrow.mk (((ΓX n).mapHomologicalComplex (.up ℤ)).map
          (HomologicalComplex.extendMap φ_nat ComplexShape.embeddingUpNat)) ≅
        Arrow.mk (HomologicalComplex.extendMap
          (((ΓX n).mapHomologicalComplex (.up ℕ)).map φ_nat) ComplexShape.embeddingUpNat) := by
      refine Arrow.isoMk (extendIso _) (extendIso _) ?_
      ext i
      by_cases hi : 0 ≤ i
      · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Functor.mapHomologicalComplex_map_f,
          HomologicalComplex.comp_f, Functor.mapHomologicalComplex_obj_X,
          HomologicalComplex.Hom.isoOfComponents_hom_f, dite_eq_left hi, Iso.trans_hom,
          Functor.mapIso_hom, Iso.symm_hom, extendIso, Category.assoc]
        rw [HomologicalComplex.extendMap_f φ_nat ComplexShape.embeddingUpNat (eq_upNat hi),
          HomologicalComplex.extendMap_f (((ΓX n).mapHomologicalComplex (.up ℕ)).map φ_nat)
            ComplexShape.embeddingUpNat (eq_upNat hi)]
        simp only [Functor.mapHomologicalComplex_map_f, Functor.map_comp, Category.assoc,
          Iso.inv_hom_id_assoc]
        rw [hmap_inv_hom]
      · exact ConcreteCategory.congr_hom (IsZero.eq_of_src
          ((ΓX n).map_isZero (((CochainComplex.single₀ (CSheaf n)).obj F).isZero_extend_X
            ComplexShape.embeddingUpNat i fun a ha => by
            change (a : ℤ) = i at ha; omega)) _ _) _
    have hqi_ext : QuasiIso (((ΓX n).mapHomologicalComplex (.up ℤ)).map
        (HomologicalComplex.extendMap φ_nat ComplexShape.embeddingUpNat)) :=
      quasiIso_of_arrow_mk_iso _ _ eArrow.symm
    change QuasiIso (((ΓX n).mapHomologicalComplex (.up ℤ)).map
      (single0Iso.inv ≫ HomologicalComplex.extendMap φ_nat _))
    rw [Functor.map_comp]
    exact quasiIso_comp _ _
  have _ : IsIso (DerivedCategory.Plus.Q.map φ) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _ hφ_qi
  have _ : IsIso (DerivedCategory.Plus.Q.map ((ΓX n).mapCochainComplexPlus.map φ)) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _ hΓφ_qi
  have hnat := (ΓX n).rightDerivedFunctorPlusUnit.naturality φ
  dsimp at hnat
  have h_comp : IsIso ((ΓX n).rightDerivedFunctorPlusUnit.app _ ≫
      (ΓX n).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ)) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((ΓX n).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ))

private lemma isIso_rightDerivedFunctorPlusUnit_twistedDeRham (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) :
    IsIso ((ΓX n).rightDerivedFunctorPlusUnit.app (twistedDeRhamSheafComplexPlus n r ℏ)) := by
  refine isIso_rightDerivedFunctorPlusUnit_of_bounded (ΓX n) (twistedDeRhamSheafComplex n r ℏ) n
    (fun p hnp => (isZero_extDiffCSheaf_of_lt hnp).of_iso
      (HomologicalComplex.extendXIso _ _ rfl))
    (fun m => ?_)
  have hKm : (twistedDeRhamSheafComplex n r ℏ).X (m : ℤ) ≅ extDiffCSheaf n m :=
    HomologicalComplex.extendXIso _ _ rfl
  have hK1Iso : (⟨(CochainComplex.singleFunctor (CSheaf n) ((m : ℤ) + 1)).obj
        (extDiffCSheaf n m), ⟨(m : ℤ) + 1, inferInstance⟩⟩ : CochainComplex.Plus (CSheaf n)) ≅
      ⟨(CochainComplex.singleFunctor (CSheaf n) ((m : ℤ) + 1)).obj
        ((twistedDeRhamSheafComplex n r ℏ).X (m : ℤ)), ⟨(m : ℤ) + 1, inferInstance⟩⟩ :=
    ObjectProperty.isoMk _
      ((CochainComplex.singleFunctor (CSheaf n) ((m : ℤ) + 1)).mapIso hKm.symm)
  exact (NatTrans.isIso_app_iff_of_iso (ΓX n).rightDerivedFunctorPlusUnit hK1Iso).mp
    (isIso_rightDerivedFunctorPlusUnit_single_of_acyclic (extDiffCSheaf n m)
      (subsingleton_forget_extDiff_H'_succ n m) ((m : ℤ) + 1))

/-- **Collapse of sheaf hypercohomology by Serre's affine vanishing theorem**:
`TwistedDeRhamSheafHypercoh n r ℏ k` is canonically isomorphic in `ModuleCat.{0} ℂ` to the `k`-th
cohomology of the global sections complex `Γ(X, (Ω_X^•, δ))`. -/
noncomputable def twistedDeRhamSheafHypercohIsoΓ (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (k : ℤ) :
    TwistedDeRhamSheafHypercoh n r ℏ k ≅
      (((ΓX n).mapHomologicalComplex (.up ℤ)).obj
        (twistedDeRhamSheafComplex n r ℏ)).homology k := by
  have _ : IsIso ((ΓX n).rightDerivedFunctorPlusUnit.app (twistedDeRhamSheafComplexPlus n r ℏ)) :=
    isIso_rightDerivedFunctorPlusUnit_twistedDeRham n r ℏ
  let e1 : TwistedDeRhamSheafHypercoh n r ℏ k ≅
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) k).obj
        (DerivedCategory.Plus.Q.obj
          ((ΓX n).mapCochainComplexPlus.obj (twistedDeRhamSheafComplexPlus n r ℏ))) :=
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) k).mapIso
      (asIso ((ΓX n).rightDerivedFunctorPlusUnit.app
        (twistedDeRhamSheafComplexPlus n r ℏ))).symm
  let e2 : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) k).obj
      (DerivedCategory.Plus.Q.obj
        ((ΓX n).mapCochainComplexPlus.obj (twistedDeRhamSheafComplexPlus n r ℏ))) ≅
      ((CochainComplex.Plus.ι (ModuleCat.{0} ℂ) ⋙ DerivedCategory.Q ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{0} ℂ) k).obj
          ((ΓX n).mapCochainComplexPlus.obj (twistedDeRhamSheafComplexPlus n r ℏ))) :=
    (DerivedCategory.homologyFunctor (ModuleCat.{0} ℂ) k).mapIso
      ((DerivedCategory.Plus.QCompιIso (ModuleCat.{0} ℂ)).app _)
  let e3 : ((CochainComplex.Plus.ι (ModuleCat.{0} ℂ) ⋙ DerivedCategory.Q ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{0} ℂ) k).obj
          ((ΓX n).mapCochainComplexPlus.obj (twistedDeRhamSheafComplexPlus n r ℏ))) ≅
      (((ΓX n).mapHomologicalComplex (.up ℤ)).obj (twistedDeRhamSheafComplex n r ℏ)).homology k :=
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℂ) k).app _ ≪≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (.up ℤ) k).mapIso
        (((ΓX n).mapCochainComplexPlusCompι).app (twistedDeRhamSheafComplexPlus n r ℏ))
  exact e1 ≪≫ e2 ≪≫ e3

end Hypercohomology

/-! ### 3. Comparison with `TwistedDeRhamTop` (`Proposition 2.1`) -/

section Comparison

/-- **Comparison Theorem (`Proposition 2.1`)**:
The `n`-th sheaf hypercohomology `ℍ^n(X, (Ω_X^•, δ))` of the algebraic twisted de Rham complex
on `X = 𝔸^n_ℂ` is canonically `ℂ`-linearly isomorphic to `TwistedDeRhamTop n r ℏ`. -/
noncomputable def twistedDeRhamHypercohEquivTop (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    (hn : 1 ≤ n) :
    TwistedDeRhamSheafHypercoh n r ℏ n ≃ₗ[ℂ] TwistedDeRhamTop n r ℏ := by
  let K := ((ΓX n).mapHomologicalComplex (.up ℤ)).obj (twistedDeRhamSheafComplex n r ℏ)
  let eΓ : TwistedDeRhamSheafHypercoh n r ℏ n ≃ₗ[ℂ] (K.homology (n : ℤ)) :=
    (twistedDeRhamSheafHypercohIsoΓ n r ℏ n).toLinearEquiv
  have hXsucc : IsZero (K.X ((n : ℤ) + 1)) := by
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have hz : IsZero (extDiffCSheaf n (n + 1)) := isZero_extDiffCSheaf_of_lt hlt
    have hxi : K.X ((n : ℤ) + 1) ≅ (ΓX n).obj (extDiffCSheaf n (n + 1)) :=
      (ΓX n).mapIso (HomologicalComplex.extendXIso _ _ (show ComplexShape.embeddingUpNat.f (n + 1) =
        ((n : ℤ) + 1) by simp))
    exact ((ΓX n).map_isZero hz).of_iso hxi
  let iso_op := K.isoHomologyι (n : ℤ) ((n : ℤ) + 1) (by simp) (hXsucc.eq_of_tgt _ 0) ≪≫
    K.opcyclesIsoSc' ((n : ℤ) - 1) (n : ℤ) ((n : ℤ) + 1) (by simp) (by simp)
  let e_op : (K.homology (n : ℤ)) ≃ₗ[ℂ] ((K.sc' (n - 1 : ℤ) (n : ℤ) (n + 1 : ℤ)).opcycles) :=
    iso_op.toLinearEquiv
  let e_quot : ((K.sc' (n - 1 : ℤ) (n : ℤ) (n + 1 : ℤ)).opcycles) ≃ₗ[ℂ]
      (↥(K.X (n : ℤ)) ⧸ LinearMap.range (K.d ((n : ℤ) - 1) (n : ℤ)).hom) :=
    (K.sc' (n - 1 : ℤ) (n : ℤ) (n + 1 : ℤ)).moduleCatOpcyclesIso.toLinearEquiv
  let m := n - 1
  have hm : m + 1 = n := Nat.sub_add_cancel hn
  let iso_m : K.X ((n : ℤ) - 1) ≅ (ΓX n).obj (extDiffCSheaf n m) :=
    (ΓX n).mapIso (HomologicalComplex.extendXIso _ _ (by simp [m]; omega))
  let iso_n : K.X (n : ℤ) ≅ (ΓX n).obj (extDiffCSheaf n n) :=
    (ΓX n).mapIso (HomologicalComplex.extendXIso _ _ (by simp))
  let e_top : K.X (n : ℤ) ≃ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :=
    iso_n.toLinearEquiv.trans (sectionsTopToAltEquiv n n)
  have hrange :
      Submodule.map e_top.toLinearMap (LinearMap.range (K.d ((n : ℤ) - 1) (n : ℤ)).hom) =
        twistedCoboundaryTop n r ℏ := by
    have h_cob : twistedCoboundaryTop n r ℏ =
        Submodule.map (domCongrTopLM n hn) (LinearMap.range (twistedDiff n r ℏ (n - 1))) :=
      dite_eq_left hn
    rw [h_cob]
    have hK_d : K.d ((n : ℤ) - 1) (n : ℤ) =
        iso_m.hom ≫ (ΓX n).map (twistedSheafDiff n r ℏ m ≫ eqToHom (by rw [hm])) ≫
          iso_n.inv := by
      change (ΓX n).map (((twistedDeRhamSheafComplexNat n r ℏ).extend
        ComplexShape.embeddingUpNat).d ((n : ℤ) - 1) (n : ℤ)) = _
      have eq_m : ComplexShape.embeddingUpNat.f m = (n : ℤ) - 1 := by
        change (m : ℤ) = (n : ℤ) - 1; omega
      have eq_n : ComplexShape.embeddingUpNat.f n = (n : ℤ) := rfl
      rw [(twistedDeRhamSheafComplexNat n r ℏ).extend_d_eq ComplexShape.embeddingUpNat eq_m eq_n,
        twistedDeRhamSheafComplexNat_d_succ m n n hm r ℏ]
      erw [(ΓX n).map_comp, (ΓX n).map_comp]
      rfl
    have heval : ∀ s : K.X ((n : ℤ) - 1),
        e_top ((K.d ((n : ℤ) - 1) (n : ℤ)).hom s) =
          domCongrTopLM n hn
            (twistedDiff n r ℏ (n - 1) (sectionsTopToAltEquiv n m (iso_m.hom.hom s))) := by
      intro s
      rw [hK_d, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Functor.map_comp,
        ConcreteCategory.comp_apply]
      dsimp [e_top]
      have hni : iso_n.hom.hom (iso_n.inv.hom
          ((ΓX n).map (eqToHom (by rw [hm]))
            ((ΓX n).map (twistedSheafDiff n r ℏ m) (iso_m.hom.hom s)))) =
          (ΓX n).map (eqToHom (by rw [hm]))
            ((ΓX n).map (twistedSheafDiff n r ℏ m) (iso_m.hom.hom s)) := by
        rw [← ConcreteCategory.comp_apply, iso_n.inv_hom_id]
        rfl
      rw [hni, sectionsTopToAltEquiv_domCongrTopLM n hn, sectionsTopToAltEquiv_natural]
    ext ω
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      rw [heval s]
      exact ⟨_, ⟨sectionsTopToAltEquiv n m (iso_m.hom.hom s), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨η, rfl⟩, rfl⟩
      let s : K.X ((n : ℤ) - 1) := iso_m.inv.hom ((sectionsTopToAltEquiv n m).symm η)
      refine ⟨(K.d ((n : ℤ) - 1) (n : ℤ)).hom s, ⟨s, rfl⟩, ?_⟩
      rw [heval s]
      have hs : iso_m.hom.hom s = (sectionsTopToAltEquiv n m).symm η := by
        dsimp [s]
        rw [← ConcreteCategory.comp_apply, iso_m.inv_hom_id]
        rfl
      rw [hs, LinearEquiv.apply_symm_apply]
  exact eΓ.trans (e_op.trans (e_quot.trans (Submodule.Quotient.equiv _ _ e_top hrange)))

/-- Monomial basis `{x^a dx_0 ∧ ⋯ ∧ dx_{n-1} | 0 ≤ a_i ≤ r_i - 2}` of the `n`-th sheaf
hypercohomology `TwistedDeRhamSheafHypercoh n r ℏ n` (`Proposition 2.1`). -/
noncomputable def twistedDeRhamSheafHypercohBasis (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    (hn : 1 ≤ n) (hℏ : ℏ ≠ 0) (hr : ∀ i, 1 ≤ r i) :
    Module.Basis (fermatBox n r) ℂ (TwistedDeRhamSheafHypercoh n r ℏ n) :=
  (hypercohForFermatBasis n r ℏ hn hℏ hr).map
    (twistedDeRhamHypercohEquivTop n r ℏ hn).symm

/-- Dimension formula `dim_ℂ ℍ^n(𝔸^n_ℂ, (Ω^•, δ)) = ∏ i, (r_i - 1)` for the sheaf
hypercohomology (`Proposition 2.1`). -/
theorem finrank_twistedDeRhamSheafHypercoh (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    (hn : 1 ≤ n) (hℏ : ℏ ≠ 0) (hr : ∀ i, 1 ≤ r i) :
    Module.finrank ℂ (TwistedDeRhamSheafHypercoh n r ℏ n) = ∏ i : Fin n, (r i - 1) := by
  rw [(twistedDeRhamHypercohEquivTop n r ℏ hn).finrank_eq,
    finrank_twistedDeRhamTop n r ℏ hn hℏ hr]

end Comparison

end Papers.arxiv_2203_02423
