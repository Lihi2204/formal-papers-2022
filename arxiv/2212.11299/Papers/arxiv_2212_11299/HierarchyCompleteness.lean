module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurens T. Ligthart, David Gross, "The
   inflation hierarchy and the polarization hierarchy are complete for the quantum bilocal
   scenario", arXiv:2212.11299 (v2), https://arxiv.org/abs/2212.11299, DOI:
   https://doi.org/10.1063/5.0143792. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11299.EqBilocalOpt
public import Papers.arxiv_2212_11299.ModelEquivalences
public import Papers.arxiv_2212_11299.FullInflation
public import Papers.arxiv_2212_11299.EntanglementSwapping

import PaperLib.Analysis.IntegralEquation.PartialIntegral.TensorSum
import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Full Two-Index Inflation Completeness

This module completes Section IV of `arXiv:2212.11299v2` under standard Lean axioms by proving
full two-index quantum inflation completeness (`fullInflationOptVal_le_bilocalOptVal` and
`fullInflationOptVal_tendsto_bilocalOptVal`, `bilocal_arxiv_v2.tex` lines 1157–1160) via an
anchored `ℓ²`-coordinate GNS tensor realization.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. IV (lines 1157–1160):
  `fullInflationOptVal_le_bilocalOptVal`, `fullInflationOptVal_tendsto_bilocalOptVal`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open Set Filter WeakDual TopologicalSpace CStarAlgebra InnerProductSpace
open scoped ComplexOrder ENNReal InnerProductSpace Topology

/-! ### Full Two-Index Inflation Completeness -/

section FullInflationCompleteness

section HilbertHelpers

private lemma adjoint_toCLM_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (e : E ≃ₗᵢ[ℂ] F) :
    e.toLinearIsometry.toContinuousLinearMap.adjoint =
      e.symm.toLinearIsometry.toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simpa using LinearIsometryEquiv.inner_map_eq_flip e.symm x y

section ConjCLM
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private def conjCLM (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) : F →L[ℂ] F :=
  e.toLinearIsometry.toContinuousLinearMap ∘L T ∘L e.symm.toLinearIsometry.toContinuousLinearMap

private lemma conjCLM_apply (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (y : F) :
    conjCLM e T y = e (T (e.symm y)) := rfl

private lemma conjCLM_refl (T : E →L[ℂ] E) : conjCLM (LinearIsometryEquiv.refl ℂ E) T = T := by
  ext x; rfl

private lemma conjCLM_one (e : E ≃ₗᵢ[ℂ] F) : conjCLM e (1 : E →L[ℂ] E) = 1 := by
  ext y; simp [conjCLM_apply]

private lemma conjCLM_mul (e : E ≃ₗᵢ[ℂ] F) (T₁ T₂ : E →L[ℂ] E) :
    conjCLM e (T₁ * T₂) = conjCLM e T₁ * conjCLM e T₂ := by ext y; simp [conjCLM_apply]

private lemma conjCLM_add (e : E ≃ₗᵢ[ℂ] F) (T₁ T₂ : E →L[ℂ] E) :
    conjCLM e (T₁ + T₂) = conjCLM e T₁ + conjCLM e T₂ := by ext y; simp [conjCLM_apply]

private lemma conjCLM_zero (e : E ≃ₗᵢ[ℂ] F) : conjCLM e (0 : E →L[ℂ] E) = 0 := by
  ext y; simp [conjCLM_apply]

private lemma conjCLM_sum {ι : Type*} (e : E ≃ₗᵢ[ℂ] F) (s : Finset ι) (f : ι → E →L[ℂ] E) :
    conjCLM e (∑ i ∈ s, f i) = ∑ i ∈ s, conjCLM e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conjCLM_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, conjCLM_add, ih]

private lemma conjCLM_trans {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (e₁ : E ≃ₗᵢ[ℂ] F) (e₂ : F ≃ₗᵢ[ℂ] G) (T : E →L[ℂ] E) :
    conjCLM (e₁.trans e₂) T = conjCLM e₂ (conjCLM e₁ T) := by ext z; simp [conjCLM_apply]

private lemma inner_conjCLM_apply (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (y : F) :
    ⟪y, conjCLM e T y⟫_ℂ = ⟪e.symm y, T (e.symm y)⟫_ℂ :=
  calc ⟪y, conjCLM e T y⟫_ℂ = ⟪e (e.symm y), e (T (e.symm y))⟫_ℂ := by simp [conjCLM_apply]
    _ = ⟪e.symm y, T (e.symm y)⟫_ℂ := e.inner_map_map _ _

private lemma conjCLM_nonneg (e : E ≃ₗᵢ[ℂ] F)
    {T : E →L[ℂ] E} (hT : 0 ≤ T) : 0 ≤ conjCLM e T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro y
  have hpos := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT) (e.symm y)
  simpa [conjCLM_apply, LinearIsometryEquiv.inner_map_eq_flip] using hpos

private def conjStarAlgHom [CompleteSpace E] [CompleteSpace F] (e : E ≃ₗᵢ[ℂ] F) :
    (E →L[ℂ] E) →⋆ₐ[ℂ] (F →L[ℂ] F) where
  toFun := conjCLM e
  map_one' := conjCLM_one e
  map_mul' := conjCLM_mul e
  map_zero' := conjCLM_zero e
  map_add' := conjCLM_add e
  commutes' c := by ext y; simp [Algebra.algebraMap_eq_smul_one, conjCLM_apply]
  map_star' T := by
    simp only [conjCLM, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      adjoint_toCLM_linearIsometryEquiv, LinearIsometryEquiv.symm_symm,
      ContinuousLinearMap.comp_assoc]

private lemma mapL_rankOne_rankOne (x : E) (y : F) :
    HilbertTensor.mapL (InnerProductSpace.rankOne ℂ x x) (InnerProductSpace.rankOne ℂ y y) =
      InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ℂ x y) (HilbertTensor.tmul ℂ x y) :=
  HilbertTensor.hom_ext fun u v ↦ by
    rw [HilbertTensor.mapL_tmul, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, HilbertTensor.smul_tmul', HilbertTensor.tmul_smul,
      smul_smul, HilbertTensor.inner_tmul, mul_comm]

private lemma mapL_sum_left {ι : Type*} (s : Finset ι) (f : ι → E →L[ℂ] E) (T : F →L[ℂ] F) :
    (∑ i ∈ s, HilbertTensor.mapL (f i) T) = HilbertTensor.mapL (∑ i ∈ s, f i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, Finset.sum_insert hi, HilbertTensor.mapL_add_left]

private lemma mapL_sum_right {ι : Type*} (s : Finset ι) (S : E →L[ℂ] E) (f : ι → F →L[ℂ] F) :
    (∑ i ∈ s, HilbertTensor.mapL S (f i)) = HilbertTensor.mapL S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, Finset.sum_insert hi, HilbertTensor.mapL_add_right]

end ConjCLM

private lemma mapL_conjCLM {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] F₁) (e₂ : E₂ ≃ₗᵢ[ℂ] F₂) (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) :
    HilbertTensor.mapL (conjCLM e₁ A) (conjCLM e₂ B) =
      conjCLM (HilbertTensor.congrIsometry e₁ e₂) (HilbertTensor.mapL A B) :=
  HilbertTensor.hom_ext fun _ _ ↦ by simp [conjCLM_apply]

section FourFoldTensor
variable {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [NormedAddCommGroup F₁]
  [InnerProductSpace ℂ F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]

private lemma hom_ext_four {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f g : HilbertTensor ℂ (HilbertTensor ℂ E₁ E₂) (HilbertTensor ℂ F₁ F₂) →L[ℂ] M}
    (h : ∀ x₁ x₂ y₁ y₂,
      f (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ y₁ y₂)) =
        g (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ y₁ y₂))) :
    f = g :=
  HilbertTensor.hom_ext fun u v ↦ by
    simpa [HilbertTensor.tmulRight_apply] using DFunLike.congr_fun
      (HilbertTensor.hom_ext fun y₁ y₂ ↦ by
        simpa [HilbertTensor.tmulRight_apply, HilbertTensor.tmulLeft_apply] using
          DFunLike.congr_fun (HilbertTensor.hom_ext (f := f.comp (HilbertTensor.tmulLeft ℂ
            (HilbertTensor.tmul ℂ y₁ y₂))) (g := g.comp (HilbertTensor.tmulLeft ℂ
            (HilbertTensor.tmul ℂ y₁ y₂))) fun x₁ x₂ ↦ by
            simpa [HilbertTensor.tmulLeft_apply] using h x₁ x₂ y₁ y₂) u :
        f.comp (HilbertTensor.tmulRight ℂ u) = g.comp (HilbertTensor.tmulRight ℂ u)) v

private lemma isometryEquiv_ext_four {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {e₁ e₂ : HilbertTensor ℂ (HilbertTensor ℂ E₁ E₂) (HilbertTensor ℂ F₁ F₂) ≃ₗᵢ[ℂ] M}
    (h : ∀ x₁ x₂ y₁ y₂,
      e₁ (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ y₁ y₂)) =
        e₂ (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ y₁ y₂))) :
    e₁ = e₂ := by
  have hc : e₁.toLinearIsometry.toContinuousLinearMap =
      e₂.toLinearIsometry.toContinuousLinearMap := hom_ext_four h
  ext w; exact DFunLike.congr_fun hc w

private def middleCommSwap :
    HilbertTensor ℂ E₂ (HilbertTensor ℂ F₁ F₂) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ F₁ (HilbertTensor ℂ E₂ F₂) :=
  ((HilbertTensor.assocIsometry ℂ E₂ F₁ F₂).symm.trans
    (HilbertTensor.congrIsometry (HilbertTensor.commIsometry ℂ E₂ F₁)
      (LinearIsometryEquiv.refl ℂ F₂))).trans (HilbertTensor.assocIsometry ℂ F₁ E₂ F₂)

private lemma middleCommSwap_tmul (x₂ : E₂) (y₁ : F₁) (y₂ : F₂) :
    middleCommSwap (E₂ := E₂) (F₁ := F₁) (F₂ := F₂)
        (HilbertTensor.tmul ℂ x₂ (HilbertTensor.tmul ℂ y₁ y₂)) =
      HilbertTensor.tmul ℂ y₁ (HilbertTensor.tmul ℂ x₂ y₂) := by
  simp [middleCommSwap]

private def swapMiddleIso :
    HilbertTensor ℂ (HilbertTensor ℂ E₁ E₂) (HilbertTensor ℂ F₁ F₂) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ E₁ F₁) (HilbertTensor ℂ E₂ F₂) :=
  ((HilbertTensor.assocIsometry ℂ E₁ E₂ (HilbertTensor ℂ F₁ F₂)).trans
    (HilbertTensor.congrIsometry (LinearIsometryEquiv.refl ℂ E₁)
      (middleCommSwap (E₂ := E₂) (F₁ := F₁) (F₂ := F₂)))).trans
    (HilbertTensor.assocIsometry ℂ E₁ F₁ (HilbertTensor ℂ E₂ F₂)).symm

private lemma swapMiddleIso_tmul (x₁ : E₁) (x₂ : E₂) (y₁ : F₁) (y₂ : F₂) :
    swapMiddleIso (E₁ := E₁) (E₂ := E₂) (F₁ := F₁) (F₂ := F₂)
        (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ y₁ y₂)) =
      HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ y₁) (HilbertTensor.tmul ℂ x₂ y₂) := by
  simp [swapMiddleIso, middleCommSwap_tmul]

private lemma swapMiddleIso_symm_tmul (x₁ : E₁) (y₁ : F₁) (x₂ : E₂) (y₂ : F₂) :
    (swapMiddleIso (E₁ := E₁) (E₂ := E₂) (F₁ := F₁) (F₂ := F₂)).symm
        (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ y₁) (HilbertTensor.tmul ℂ x₂ y₂)) =
      HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ y₁ y₂) :=
  (LinearIsometryEquiv.symm_apply_eq _).mpr (swapMiddleIso_tmul x₁ x₂ y₁ y₂).symm

private lemma conjCLM_swapMiddleIso_mapL
    (A₁ : E₁ →L[ℂ] E₁) (A₂ : E₂ →L[ℂ] E₂) (B₁ : F₁ →L[ℂ] F₁) (B₂ : F₂ →L[ℂ] F₂) :
    conjCLM (swapMiddleIso (E₁ := E₁) (E₂ := E₂) (F₁ := F₁) (F₂ := F₂))
        (HilbertTensor.mapL (HilbertTensor.mapL A₁ A₂) (HilbertTensor.mapL B₁ B₂)) =
      HilbertTensor.mapL (HilbertTensor.mapL A₁ B₁) (HilbertTensor.mapL A₂ B₂) := by
  refine hom_ext_four fun x₁ y₁ x₂ y₂ ↦ ?_
  rw [conjCLM_apply, swapMiddleIso_symm_tmul, HilbertTensor.mapL_tmul,
    HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, swapMiddleIso_tmul,
    HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul]

end FourFoldTensor

private lemma commute_conjCLM {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) {S T : E →L[ℂ] E}
    (h : Commute S T) : Commute (conjCLM e S) (conjCLM e T) := by
  rw [Commute, SemiconjBy, ← conjCLM_mul, ← conjCLM_mul, h.eq]

private lemma commute_mapL {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {S₁ S₂ : E →L[ℂ] E} {T₁ T₂ : F →L[ℂ] F}
    (hS : Commute S₁ S₂) (hT : Commute T₁ T₂) :
    Commute (HilbertTensor.mapL S₁ T₁) (HilbertTensor.mapL S₂ T₂) := by
  rw [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, hS.eq, hT.eq]

private lemma conjCLM_assocIsometry_mapL_left {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] (M : E₁ →L[ℂ] E₁) :
    conjCLM (HilbertTensor.assocIsometry ℂ E₁ E₂ E₃)
        (HilbertTensor.mapL (HilbertTensor.mapL M 1) 1) =
      HilbertTensor.mapL M 1 := HilbertTensor.hom_ext_threefold fun u₁ u₂ r ↦ by
  simp only [conjCLM_apply, HilbertTensor.assocIsometry_symm_tmul, HilbertTensor.mapL_tmul,
    one_apply_eq_self, HilbertTensor.assocIsometry_tmul]

private lemma conjCLM_commIsometry_mapL_right {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (M : E₂ →L[ℂ] E₂) :
    conjCLM (HilbertTensor.commIsometry ℂ E₁ E₂) (HilbertTensor.mapL 1 M) =
      HilbertTensor.mapL M 1 := HilbertTensor.hom_ext fun v₁ v₂ ↦ by
  have hsymm : (HilbertTensor.commIsometry ℂ E₁ E₂).symm (HilbertTensor.tmul ℂ v₁ v₂) =
      HilbertTensor.tmul ℂ v₂ v₁ :=
    (LinearIsometryEquiv.symm_apply_eq _).mpr (HilbertTensor.commIsometry_tmul v₂ v₁).symm
  simp only [conjCLM_apply, hsymm, HilbertTensor.mapL_tmul, one_apply_eq_self,
    HilbertTensor.commIsometry_tmul]

private lemma isometryEquiv_ext_six_pair {E₁ E₂ E₃ E₄ R₁ R₂ M : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃]
    [NormedAddCommGroup E₄] [InnerProductSpace ℂ E₄] [NormedAddCommGroup R₁]
    [InnerProductSpace ℂ R₁] [NormedAddCommGroup R₂] [InnerProductSpace ℂ R₂]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {e₁ e₂ : HilbertTensor ℂ
        (HilbertTensor ℂ (HilbertTensor ℂ E₁ E₂) (HilbertTensor ℂ E₃ E₄))
        (HilbertTensor ℂ R₁ R₂) ≃ₗᵢ[ℂ] M}
    (h : ∀ x₁ x₂ x₃ x₄ r₁ r₂,
      e₁ (HilbertTensor.tmul ℂ
        (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ x₃ x₄))
        (HilbertTensor.tmul ℂ r₁ r₂)) =
      e₂ (HilbertTensor.tmul ℂ
        (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ x₃ x₄))
        (HilbertTensor.tmul ℂ r₁ r₂))) : e₁ = e₂ := by
  let f := e₁.toLinearIsometry.toContinuousLinearMap
  let g := e₂.toLinearIsometry.toContinuousLinearMap
  have hc : f = g := HilbertTensor.hom_ext fun u v ↦ by
    have hr (r₁ : R₁) (r₂ : R₂) : f (HilbertTensor.tmul ℂ u (HilbertTensor.tmul ℂ r₁ r₂)) =
        g (HilbertTensor.tmul ℂ u (HilbertTensor.tmul ℂ r₁ r₂)) := by
      have h4 := hom_ext_four
        (f := f.comp (HilbertTensor.tmulLeft ℂ (HilbertTensor.tmul ℂ r₁ r₂)))
        (g := g.comp (HilbertTensor.tmulLeft ℂ (HilbertTensor.tmul ℂ r₁ r₂)))
        fun x₁ x₂ x₃ x₄ ↦ by
          simp only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulLeft_apply]
          exact h x₁ x₂ x₃ x₄ r₁ r₂
      simpa only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulLeft_apply] using
        DFunLike.congr_fun h4 u
    have hv := HilbertTensor.hom_ext (f := f.comp (HilbertTensor.tmulRight ℂ u))
      (g := g.comp (HilbertTensor.tmulRight ℂ u)) fun r₁ r₂ ↦ by
        simp only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply]
        exact hr r₁ r₂
    simpa only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply] using
      DFunLike.congr_fun hv v
  ext w; exact DFunLike.congr_fun hc w

private lemma commute_incL_spatialVNAlgTensor {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {calA calBA : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    (calBC : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)) (hABA : ∀ a ∈ calA, ∀ bA ∈ calBA, Commute a bA)
    {a : H₁ →L[ℂ] H₁} (ha : a ∈ calA) {b : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hb : b ∈ spatialVNAlgTensor calBA calBC) :
    Commute (HilbertTensor.mapL a 1) b := by
  have hmem : HilbertTensor.mapL a (1 : H₂ →L[ℂ] H₂) ∈
      (spatialVNAlgTensor calBA calBC).commutant := by
    rw [spatialVNAlgTensor_def, VonNeumannAlgebra.mem_commutant_tensor_iff_factors]
    refine ⟨fun bA hbA ↦ ?_, fun bC _ ↦ by
      simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, mul_one, one_mul]⟩
    have ha_comm : a ∈ (VonNeumannAlgebra.adjoin (calBA : Set _)).commutant := by
      rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin,
        Set.union_eq_left.mpr (StarMemClass.star_coe_eq _).subset, Set.mem_centralizer_iff]
      exact fun bA' hbA' ↦ (hABA a ha bA' hbA').symm.eq
    have hac := VonNeumannAlgebra.mem_commutant_iff.mp ha_comm bA hbA
    simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, hac.symm, mul_one]
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hmem b hb).symm

private lemma commute_spatialVNAlgTensor_incR {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] (calBA : StarSubalgebra ℂ (H₁ →L[ℂ] H₁))
    {calBC calC : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)} (hBCC : ∀ bC ∈ calBC, ∀ c ∈ calC, Commute bC c)
    {b : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hb : b ∈ spatialVNAlgTensor calBA calBC) {c : H₂ →L[ℂ] H₂} (hc : c ∈ calC) :
    Commute b (HilbertTensor.mapL 1 c) := by
  have hmem : HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) c ∈
      (spatialVNAlgTensor calBA calBC).commutant := by
    rw [spatialVNAlgTensor_def, VonNeumannAlgebra.mem_commutant_tensor_iff_factors]
    refine ⟨fun bA _ ↦ by
      simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, mul_one, one_mul], fun bC hbC ↦ ?_⟩
    have hc_comm : c ∈ (VonNeumannAlgebra.adjoin (calBC : Set _)).commutant := by
      rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin,
        Set.union_eq_left.mpr (StarMemClass.star_coe_eq _).subset, Set.mem_centralizer_iff]
      exact fun bC' hbC' ↦ (hBCC bC' hbC' c hc).eq
    have hcc := VonNeumannAlgebra.mem_commutant_iff.mp hc_comm bC hbC
    simp only [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, hcc.symm, mul_one]
  exact VonNeumannAlgebra.mem_commutant_iff.mp hmem b hb

private lemma exists_hilbertBasis_anchored.{v} {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : H} (hΩ : ‖Ω‖ = 1) :
    ∃ (ι : Type v) (b : HilbertBasis ι ℂ H) (α₀ : ι), b α₀ = Ω := by
  classical
  let S : Submodule ℂ H := Submodule.span ℂ {Ω}
  let P : Submodule ℂ H := Sᗮ
  have : CompleteSpace P := Submodule.instOrthogonalCompleteSpace S
  obtain ⟨ι₀, b₀, _⟩ := exists_hilbertBasis ℂ P
  let v : Option ι₀ → H := fun o ↦ match o with | none => Ω | some i => (b₀ i : H)
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro o₁ o₂
    cases o₁ with
    | none =>
      cases o₂ with
      | none => simp [v, inner_self_eq_norm_sq_to_K, hΩ]
      | some j =>
        have h0 : ⟪(b₀ j : H), Ω⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal' S (b₀ j : H)).mp (b₀ j).2 Ω
            (Submodule.subset_span (Set.mem_singleton Ω))
        simpa [v] using inner_eq_zero_symm.mp h0
    | some i =>
      cases o₂ with
      | none =>
        have h0 : ⟪(b₀ i : H), Ω⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal' S (b₀ i : H)).mp (b₀ i).2 Ω
            (Submodule.subset_span (Set.mem_singleton Ω))
        simpa [v] using h0
      | some j => simpa [v] using orthonormal_iff_ite.mp b₀.orthonormal i j
  have hv_bot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le; intro u hu; rw [Submodule.mem_bot]
    have hu_orth (o : Option ι₀) : ⟪v o, u⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ u).mp hu _
        (Submodule.subset_span ⟨o, rfl⟩))
    have huP : u ∈ P := by
      rw [Submodule.mem_orthogonal']; intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [inner_smul_right, inner_eq_zero_symm.mp (hu_orth none), mul_zero]
    let u' : P := ⟨u, huP⟩
    have hrepr : b₀.repr u' = 0 := by ext i; rw [b₀.repr_apply_apply]; exact hu_orth (some i)
    exact congrArg Subtype.val (b₀.repr.injective (by simpa using hrepr))
  refine ⟨Option ι₀, HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot, none, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma isometryEquiv_ext_hilbertBasis {κ E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis κ ℂ E) {f g : E ≃ₗᵢ[ℂ] F} (h : ∀ k, f (b k) = g (b k)) : f = g := by
  ext x
  let L : E →L[ℂ] F :=
    f.toLinearIsometry.toContinuousLinearMap - g.toLinearIsometry.toContinuousLinearMap
  have hker : Submodule.span ℂ (Set.range b) ≤ LinearMap.ker (L : E →ₗ[ℂ] F) := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; change L (b k) = 0; simp [L, h k]
  have hcl := Submodule.topologicalClosure_minimal _ hker L.isClosed_ker
  rw [b.dense_span] at hcl
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hcl (Submodule.mem_top (x := x))))

private def lpBasis {α β : Type*} (e : α ≃ β) : HilbertBasis α ℂ (lp (fun _ : β ↦ ℂ) 2) := by
  classical
  refine HilbertBasis.mkOfOrthogonalEqBot (v := fun a ↦ lp.single 2 (e a) (1 : ℂ)) ?_ ?_
  · rw [orthonormal_iff_ite]; intro a₁ a₂
    rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]; simp [e.apply_eq_iff_eq]
  · refine le_antisymm ?_ bot_le; intro u hu; rw [Submodule.mem_bot]; ext b
    have h0 : ⟪lp.single 2 b (1 : ℂ), u⟫_ℂ = 0 := inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.subset_span ⟨e.symm b, by simp⟩))
    rw [lp.inner_single_left] at h0; simpa using h0

private def lpCongr {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 := (lpBasis e).repr.symm

private lemma lpCongr_single {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a : α) (c : ℂ) :
    lpCongr e (lp.single 2 a c) = lp.single 2 (e a) c := by
  have h1 : lpCongr e (lp.single 2 a (1 : ℂ)) = lp.single 2 (e a) (1 : ℂ) := by
    dsimp [lpCongr]
    rw [HilbertBasis.repr_symm_single, lpBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; convert rfl
  have hsmul : lp.single (E := fun _ : α ↦ ℂ) 2 a c = c • lp.single 2 a (1 : ℂ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hsmul' : lp.single (E := fun _ : β ↦ ℂ) 2 (e a) c = c • lp.single 2 (e a) (1 : ℂ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, h1, ← hsmul']

private def tensorLpEquiv {E α β γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis α ℂ E) (e : α × β ≃ γ) :
    HilbertTensor ℂ E (lp (fun _ : β ↦ ℂ) 2) ≃ₗᵢ[ℂ] lp (fun _ : γ ↦ ℂ) 2 :=
  (HilbertTensor.tensorHilbertBasis b
    (default : HilbertBasis β ℂ (lp (fun _ : β ↦ ℂ) 2))).repr.trans (lpCongr e)

private lemma tensorLpEquiv_tmul {E α β γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq β] [DecidableEq γ] (b : HilbertBasis α ℂ E) (e : α × β ≃ γ) (a : α) (b' : β) :
    tensorLpEquiv b e (HilbertTensor.tmul ℂ (b a) (lp.single 2 b' (1 : ℂ))) =
      lp.single 2 (e (a, b')) (1 : ℂ) := by
  classical
  have hdef : (default : HilbertBasis β ℂ (lp (fun _ : β ↦ ℂ) 2)) b' = lp.single 2 b' (1 : ℂ) :=
    ((default : HilbertBasis β ℂ (lp (fun _ : β ↦ ℂ) 2)).repr_symm_single b').symm
  have htm : HilbertTensor.tmul ℂ (b a) (lp.single 2 b' (1 : ℂ)) =
      HilbertTensor.tensorHilbertBasis b (default : HilbertBasis β ℂ (lp (fun _ : β ↦ ℂ) 2))
        (a, b') := by rw [HilbertTensor.tensorHilbertBasis_apply, hdef]
  rw [tensorLpEquiv, LinearIsometryEquiv.trans_apply, htm, HilbertBasis.repr_self, lpCongr_single]

private lemma tensorLpEquiv_symm_single {E α β γ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [DecidableEq β] [DecidableEq γ] (b : HilbertBasis α ℂ E)
    (e : α × β ≃ γ) (c : γ) :
    (tensorLpEquiv b e).symm (lp.single 2 c (1 : ℂ)) =
      HilbertTensor.tmul ℂ (b (e.symm c).1) (lp.single 2 (e.symm c).2 (1 : ℂ)) :=
  (LinearIsometryEquiv.symm_apply_eq _).mpr (by rw [tensorLpEquiv_tmul, e.apply_symm_apply])

end HilbertHelpers

section FactorOps

private def idxSplit {ι : Type*} {n : ℕ} (i : Fin n) :
    ι × ({k : Fin n // k ≠ i} → ι) ≃ (Fin n → ι) where
  toFun p k := if h : k = i then p.1 else p.2 ⟨k, h⟩
  invFun f := (f i, fun k ↦ f k.1)
  left_inv p := by
    rcases p with ⟨a, g⟩; exact Prod.ext (by simp) (funext fun ⟨k, hk⟩ ↦ by simp [hk])
  right_inv f := funext fun k ↦ by by_cases h : k = i <;> simp [h]

private def idxRestSplit {ι : Type*} {n : ℕ} {i i' : Fin n} (hij : i ≠ i') :
    ι × ({k : Fin n // k ≠ i ∧ k ≠ i'} → ι) ≃ ({k : Fin n // k ≠ i} → ι) where
  toFun p k := if h : k.1 = i' then p.1 else p.2 ⟨k.1, k.2, h⟩
  invFun g := (g ⟨i', hij.symm⟩, fun k ↦ g ⟨k.1, k.2.1⟩)
  left_inv p := by
    rcases p with ⟨a, g⟩; exact Prod.ext (by simp) (funext fun ⟨k, hk1, hk2⟩ ↦ by simp [hk2])
  right_inv g := funext fun ⟨k, hk⟩ ↦ by by_cases h : k = i' <;> simp [h]

private def restSwapEquiv {ι : Type*} {n : ℕ} {i i' : Fin n} :
    ({k : Fin n // k ≠ i ∧ k ≠ i'} → ι) ≃ ({k : Fin n // k ≠ i' ∧ k ≠ i} → ι) where
  toFun g k := g ⟨k.1, k.2.2, k.2.1⟩
  invFun g k := g ⟨k.1, k.2.2, k.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def permIdx {ι : Type*} {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Fin n → ι) ≃ (Fin n → ι) where
  toFun f k := f (π⁻¹ k)
  invFun f k := f (π k)
  left_inv f := funext fun k ↦ by simp
  right_inv f := funext fun k ↦ by simp

private def permRestEquiv {ι : Type*} {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ({k : Fin n // k ≠ i} → ι) ≃ ({k : Fin n // k ≠ π i} → ι) where
  toFun g k := g ⟨π⁻¹ k.1, fun h ↦ k.2 (by simpa using congrArg π h)⟩
  invFun g k := g ⟨π k.1, fun h ↦ k.2 (π.injective h)⟩
  left_inv g := funext fun ⟨k, hk⟩ ↦ by simp
  right_inv g := funext fun ⟨k, hk⟩ ↦ by simp

private abbrev RestSpace (ι : Type*) (n : ℕ) (i : Fin n) :=
  lp (fun _ : ({k : Fin n // k ≠ i} → ι) ↦ ℂ) 2

private abbrev RestSpace₂ (ι : Type*) (n : ℕ) (i i' : Fin n) :=
  lp (fun _ : ({k : Fin n // k ≠ i ∧ k ≠ i'} → ι) ↦ ℂ) 2

private abbrev CopySpace (ι : Type*) (n : ℕ) :=
  lp (fun _ : (Fin n → ι) ↦ ℂ) 2

section SingleParty
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def splitFactor (b : HilbertBasis ι ℂ H) (n : ℕ) (i : Fin n) :
    HilbertTensor ℂ H (RestSpace ι n i) ≃ₗᵢ[ℂ] CopySpace ι n := tensorLpEquiv b (idxSplit i)

private def splitRestFactor (b : HilbertBasis ι ℂ H) (n : ℕ) {i i' : Fin n} (hij : i ≠ i') :
    HilbertTensor ℂ H (RestSpace₂ ι n i i') ≃ₗᵢ[ℂ] RestSpace ι n i :=
  tensorLpEquiv b (idxRestSplit hij)

private def splitFactor₂ (b : HilbertBasis ι ℂ H) (n : ℕ) {i i' : Fin n} (hij : i ≠ i') :
    HilbertTensor ℂ H (HilbertTensor ℂ H (RestSpace₂ ι n i i')) ≃ₗᵢ[ℂ] CopySpace ι n :=
  (HilbertTensor.congrIsometry (LinearIsometryEquiv.refl ℂ H) (splitRestFactor b n hij)).trans
    (splitFactor b n i)

private def splitSwap (n : ℕ) (i i' : Fin n) :
    HilbertTensor ℂ H (HilbertTensor ℂ H (RestSpace₂ ι n i i')) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ H (HilbertTensor ℂ H (RestSpace₂ ι n i' i)) :=
  (HilbertTensor.assocIsometry ℂ H H (RestSpace₂ ι n i i')).symm.trans <|
    (HilbertTensor.congrIsometry (HilbertTensor.commIsometry ℂ H H)
      (lpCongr (restSwapEquiv (ι := ι) (i := i) (i' := i')))).trans
      (HilbertTensor.assocIsometry ℂ H H (RestSpace₂ ι n i' i))

private lemma splitSwap_tmul (n : ℕ) (i i' : Fin n) (x₁ x₂ : H) (r : RestSpace₂ ι n i i') :
    splitSwap (ι := ι) n i i' (HilbertTensor.tmul ℂ x₁ (HilbertTensor.tmul ℂ x₂ r)) =
      HilbertTensor.tmul ℂ x₂
        (HilbertTensor.tmul ℂ x₁ (lpCongr (restSwapEquiv (ι := ι) (i := i) (i' := i')) r)) := by
  simp [splitSwap]

private lemma splitFactor₂_eq_swap_trans (b : HilbertBasis ι ℂ H) (n : ℕ) {i i' : Fin n}
    (hij : i ≠ i') :
    splitFactor₂ b n hij = (splitSwap (ι := ι) n i i').trans (splitFactor₂ b n hij.symm) := by
  classical
  let d₂ : HilbertBasis ({k : Fin n // k ≠ i ∧ k ≠ i'} → ι) ℂ (RestSpace₂ ι n i i') := default
  let b₂ := HilbertTensor.tensorHilbertBasis b (HilbertTensor.tensorHilbertBasis b d₂)
  refine isometryEquiv_ext_hilbertBasis b₂ ?_
  rintro ⟨a₁, a₂, g⟩
  have hdef : d₂ g = lp.single 2 g (1 : ℂ) := (d₂.repr_symm_single g).symm
  have hb₂ : b₂ (a₁, a₂, g) =
      HilbertTensor.tmul ℂ (b a₁) (HilbertTensor.tmul ℂ (b a₂) (lp.single 2 g (1 : ℂ))) := by
    rw [HilbertTensor.tensorHilbertBasis_apply, HilbertTensor.tensorHilbertBasis_apply, hdef]
  rw [hb₂]
  have hL : splitFactor₂ b n hij
      (HilbertTensor.tmul ℂ (b a₁) (HilbertTensor.tmul ℂ (b a₂) (lp.single 2 g (1 : ℂ)))) =
      lp.single 2 (idxSplit i (a₁, idxRestSplit hij (a₂, g))) (1 : ℂ) := by
    simp only [splitFactor₂, LinearIsometryEquiv.trans_apply, HilbertTensor.congrIsometry_tmul,
      LinearIsometryEquiv.coe_refl, id_eq, splitRestFactor, tensorLpEquiv_tmul, splitFactor]
  have hsw : splitSwap (ι := ι) n i i'
      (HilbertTensor.tmul ℂ (b a₁) (HilbertTensor.tmul ℂ (b a₂) (lp.single 2 g (1 : ℂ)))) =
      HilbertTensor.tmul ℂ (b a₂) (HilbertTensor.tmul ℂ (b a₁)
        (lp.single 2 (restSwapEquiv g) (1 : ℂ))) := by rw [splitSwap_tmul, lpCongr_single]
  have hR : ((splitSwap (ι := ι) n i i').trans (splitFactor₂ b n hij.symm))
      (HilbertTensor.tmul ℂ (b a₁) (HilbertTensor.tmul ℂ (b a₂) (lp.single 2 g (1 : ℂ)))) =
      lp.single 2 (idxSplit i' (a₂, idxRestSplit hij.symm (a₁, restSwapEquiv g))) (1 : ℂ) := by
    rw [LinearIsometryEquiv.trans_apply, hsw]
    simp only [splitFactor₂, LinearIsometryEquiv.trans_apply, HilbertTensor.congrIsometry_tmul,
      LinearIsometryEquiv.coe_refl, id_eq, splitRestFactor, tensorLpEquiv_tmul, splitFactor]
  rw [hL, hR]; congr 1; funext k
  by_cases hk1 : k = i <;> by_cases hk2 : k = i' <;>
    simp [idxSplit, idxRestSplit, restSwapEquiv, hk1, hk2, hij, hij.symm]

private def opSlot (b : HilbertBasis ι ℂ H) (n : ℕ) (i : Fin n) (T : H →L[ℂ] H) :
    CopySpace ι n →L[ℂ] CopySpace ι n := conjCLM (splitFactor b n i) (HilbertTensor.mapL T 1)

private def opSlot₂ (b : HilbertBasis ι ℂ H) (n : ℕ) {i i' : Fin n} (hij : i ≠ i')
    (T₁ T₂ : H →L[ℂ] H) : CopySpace ι n →L[ℂ] CopySpace ι n :=
  conjCLM (splitFactor₂ b n hij) (HilbertTensor.mapL T₁ (HilbertTensor.mapL T₂ 1))

private lemma opSlot₂_one_right (b : HilbertBasis ι ℂ H) (n : ℕ) {i i' : Fin n} (hij : i ≠ i')
    (T₁ : H →L[ℂ] H) : opSlot₂ b n hij T₁ 1 = opSlot b n i T₁ := by
  rw [opSlot₂, splitFactor₂, conjCLM_trans, opSlot]
  congr 1; rw [HilbertTensor.mapL_one_one, ← mapL_conjCLM, conjCLM_one, conjCLM_refl]

private lemma opSlot₂_one_left (b : HilbertBasis ι ℂ H) (n : ℕ) {i i' : Fin n} (hij : i ≠ i')
    (T₂ : H →L[ℂ] H) : opSlot₂ b n hij 1 T₂ = opSlot b n i' T₂ := by
  rw [opSlot₂, splitFactor₂_eq_swap_trans b n hij, conjCLM_trans]
  have h1 : conjCLM (HilbertTensor.assocIsometry ℂ H H (RestSpace₂ ι n i i')).symm
      (HilbertTensor.mapL (1 : H →L[ℂ] H)
        (HilbertTensor.mapL T₂ (1 : RestSpace₂ ι n i i' →L[ℂ] RestSpace₂ ι n i i'))) =
      HilbertTensor.mapL (HilbertTensor.mapL (1 : H →L[ℂ] H) T₂) 1 := by
    refine HilbertTensor.hom_ext_threefold_left fun x₁ x₂ r ↦ ?_
    simp [conjCLM_apply]
  have h2 : conjCLM (HilbertTensor.congrIsometry (HilbertTensor.commIsometry ℂ H H)
        (lpCongr (restSwapEquiv (ι := ι) (i := i) (i' := i'))))
      (HilbertTensor.mapL (HilbertTensor.mapL (1 : H →L[ℂ] H) T₂)
        (1 : RestSpace₂ ι n i i' →L[ℂ] RestSpace₂ ι n i i')) =
      HilbertTensor.mapL (HilbertTensor.mapL T₂ (1 : H →L[ℂ] H)) 1 := by
    rw [← mapL_conjCLM, conjCLM_one]
    congr 1; refine HilbertTensor.hom_ext fun x₁ x₂ ↦ ?_; simp [conjCLM_apply]
  have h3 : conjCLM (HilbertTensor.assocIsometry ℂ H H (RestSpace₂ ι n i' i))
      (HilbertTensor.mapL (HilbertTensor.mapL T₂ (1 : H →L[ℂ] H))
        (1 : RestSpace₂ ι n i' i →L[ℂ] RestSpace₂ ι n i' i)) =
      HilbertTensor.mapL T₂ (HilbertTensor.mapL (1 : H →L[ℂ] H) 1) := by
    refine HilbertTensor.hom_ext_threefold fun x₁ x₂ r ↦ ?_
    simp [conjCLM_apply]
  rw [splitSwap, conjCLM_trans, conjCLM_trans, h1, h2, h3]
  exact opSlot₂_one_right b n hij.symm T₂

private lemma commute_opSlot (b : HilbertBasis ι ℂ H) (n : ℕ) {i i' : Fin n} (hij : i ≠ i')
    (T₁ T₂ : H →L[ℂ] H) : Commute (opSlot b n i T₁) (opSlot b n i' T₂) := by
  rw [← opSlot₂_one_right b n hij T₁, ← opSlot₂_one_left b n hij T₂]
  simp only [opSlot₂, Commute, SemiconjBy, ← conjCLM_mul, ← HilbertTensor.mapL_mul,
    mul_one, one_mul]

private lemma splitFactor_perm (b : HilbertBasis ι ℂ H) (n : ℕ) (π : Equiv.Perm (Fin n))
    (i : Fin n) :
    (splitFactor b n i).trans (lpCongr (permIdx π)) =
      (HilbertTensor.congrIsometry (LinearIsometryEquiv.refl ℂ H)
        (lpCongr (permRestEquiv π i))).trans (splitFactor b n (π i)) := by
  classical
  let d₁ : HilbertBasis ({k : Fin n // k ≠ i} → ι) ℂ (RestSpace ι n i) := default
  let b₁ := HilbertTensor.tensorHilbertBasis b d₁
  refine isometryEquiv_ext_hilbertBasis b₁ ?_
  rintro ⟨a, g⟩
  have hdef : d₁ g = lp.single 2 g (1 : ℂ) := (d₁.repr_symm_single g).symm
  have hb₁ : b₁ (a, g) = HilbertTensor.tmul ℂ (b a) (lp.single 2 g (1 : ℂ)) := by
    rw [HilbertTensor.tensorHilbertBasis_apply, hdef]
  rw [hb₁]
  have hL : ((splitFactor b n i).trans (lpCongr (permIdx π)))
      (HilbertTensor.tmul ℂ (b a) (lp.single 2 g (1 : ℂ))) =
      lp.single 2 (permIdx π (idxSplit i (a, g))) (1 : ℂ) := by
    rw [LinearIsometryEquiv.trans_apply, splitFactor, tensorLpEquiv_tmul, lpCongr_single]
  have hR : ((HilbertTensor.congrIsometry (LinearIsometryEquiv.refl ℂ H)
        (lpCongr (permRestEquiv π i))).trans (splitFactor b n (π i)))
      (HilbertTensor.tmul ℂ (b a) (lp.single 2 g (1 : ℂ))) =
      lp.single 2 (idxSplit (π i) (a, permRestEquiv π i g)) (1 : ℂ) := by
    simp only [LinearIsometryEquiv.trans_apply, HilbertTensor.congrIsometry_tmul,
      LinearIsometryEquiv.coe_refl, id_eq, lpCongr_single, splitFactor, tensorLpEquiv_tmul]
  rw [hL, hR]; congr 1; funext k
  by_cases hk : k = π i
  · subst hk; simp [permIdx, idxSplit]
  · have hpi : π.symm k ≠ i := fun h ↦ hk (by simpa using congrArg π h)
    simp [permIdx, idxSplit, permRestEquiv, hk, hpi]

private lemma conjCLM_perm_opSlot (b : HilbertBasis ι ℂ H) (n : ℕ) (π : Equiv.Perm (Fin n))
    (i : Fin n) (T : H →L[ℂ] H) :
    conjCLM (lpCongr (permIdx π)) (opSlot b n i T) = opSlot b n (π i) T := by
  rw [opSlot, ← conjCLM_trans, splitFactor_perm, conjCLM_trans, opSlot]
  congr 1; rw [← mapL_conjCLM, conjCLM_one, conjCLM_refl]

private lemma splitFactor_symm_const [DecidableEq ι] (b : HilbertBasis ι ℂ H) (n : ℕ) (α₀ : ι)
    (i : Fin n) :
    (splitFactor b n i).symm (lp.single 2 (fun _ : Fin n ↦ α₀) (1 : ℂ)) =
      HilbertTensor.tmul ℂ (b α₀)
        (lp.single 2 (fun _ : {k : Fin n // k ≠ i} ↦ α₀) (1 : ℂ)) := by
  rw [splitFactor, tensorLpEquiv_symm_single]; rfl

private lemma splitFactor₂_tmul_const [DecidableEq ι] (b : HilbertBasis ι ℂ H) (n : ℕ) (α₀ : ι)
    {i i' : Fin n} (hij : i ≠ i') :
    splitFactor₂ b n hij (HilbertTensor.tmul ℂ (b α₀) (HilbertTensor.tmul ℂ (b α₀)
        (lp.single 2 (fun _ : {k : Fin n // k ≠ i ∧ k ≠ i'} ↦ α₀) (1 : ℂ)))) =
      lp.single 2 (fun _ : Fin n ↦ α₀) (1 : ℂ) := by
  have hrest : idxRestSplit hij (α₀, fun _ : {k : Fin n // k ≠ i ∧ k ≠ i'} ↦ α₀) =
      fun _ : {k : Fin n // k ≠ i} ↦ α₀ := funext fun ⟨k, hk⟩ ↦ by simp [idxRestSplit]
  have hsp : idxSplit i (α₀, fun _ : {k : Fin n // k ≠ i} ↦ α₀) = fun _ : Fin n ↦ α₀ :=
    funext fun k ↦ by simp [idxSplit]
  simp only [splitFactor₂, LinearIsometryEquiv.trans_apply, HilbertTensor.congrIsometry_tmul,
    LinearIsometryEquiv.coe_refl, id_eq, splitRestFactor, tensorLpEquiv_tmul, hrest,
    splitFactor, hsp]

end SingleParty
end FactorOps

section TwoPartyPairOps
variable {H_A H_C ιA ιC : Type*} [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
  [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]

private def pairIso (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    (i j : Fin n) :
    HilbertTensor ℂ (HilbertTensor ℂ H_A H_C)
        (HilbertTensor ℂ (RestSpace ιA n i) (RestSpace ιC n j)) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n) :=
  swapMiddleIso.trans (HilbertTensor.congrIsometry (splitFactor bA n i) (splitFactor bC n j))

private def pairIso₂ (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    {i i' j j' : Fin n} (hij : i ≠ i') (hjj' : j ≠ j') :
    HilbertTensor ℂ (HilbertTensor ℂ (HilbertTensor ℂ H_A H_C) (HilbertTensor ℂ H_A H_C))
        (HilbertTensor ℂ (RestSpace₂ ιA n i i') (RestSpace₂ ιC n j j')) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n) :=
  (HilbertTensor.congrIsometry swapMiddleIso (LinearIsometryEquiv.refl ℂ _)).trans <|
    swapMiddleIso.trans <|
    (HilbertTensor.congrIsometry
      (HilbertTensor.assocIsometry ℂ H_A H_A (RestSpace₂ ιA n i i'))
      (HilbertTensor.assocIsometry ℂ H_C H_C (RestSpace₂ ιC n j j'))).trans <|
    HilbertTensor.congrIsometry (splitFactor₂ bA n hij) (splitFactor₂ bC n hjj')

private lemma pairIso₂_tmul (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    {i i' j j' : Fin n} (hij : i ≠ i') (hjj' : j ≠ j') (xA₁ xA₂ : H_A) (xC₁ xC₂ : H_C)
    (rA : RestSpace₂ ιA n i i') (rC : RestSpace₂ ιC n j j') :
    pairIso₂ bA bC n hij hjj'
        (HilbertTensor.tmul ℂ
          (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ xA₁ xC₁) (HilbertTensor.tmul ℂ xA₂ xC₂))
          (HilbertTensor.tmul ℂ rA rC)) =
      HilbertTensor.tmul ℂ
        (splitFactor₂ bA n hij (HilbertTensor.tmul ℂ xA₁ (HilbertTensor.tmul ℂ xA₂ rA)))
        (splitFactor₂ bC n hjj' (HilbertTensor.tmul ℂ xC₁ (HilbertTensor.tmul ℂ xC₂ rC))) := by
  simp only [pairIso₂, LinearIsometryEquiv.trans_apply, HilbertTensor.congrIsometry_tmul,
    swapMiddleIso_tmul, LinearIsometryEquiv.coe_refl, id_eq, HilbertTensor.assocIsometry_tmul]

private lemma pairIso₂_eq_assoc_tail_pair (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C)
    (n : ℕ) {i i' j j' : Fin n} (hij : i ≠ i') (hjj' : j ≠ j') :
    pairIso₂ bA bC n hij hjj' =
      (HilbertTensor.assocIsometry ℂ (HilbertTensor ℂ H_A H_C) (HilbertTensor ℂ H_A H_C)
          (HilbertTensor ℂ (RestSpace₂ ιA n i i') (RestSpace₂ ιC n j j'))).trans
        ((HilbertTensor.congrIsometry (LinearIsometryEquiv.refl ℂ (HilbertTensor ℂ H_A H_C))
          ((swapMiddleIso (E₁ := H_A) (E₂ := H_C)
              (F₁ := RestSpace₂ ιA n i i') (F₂ := RestSpace₂ ιC n j j')).trans
            (HilbertTensor.congrIsometry
              (splitRestFactor bA n hij) (splitRestFactor bC n hjj')))).trans
          (pairIso bA bC n i j)) := by
  refine isometryEquiv_ext_six_pair fun xA₁ xC₁ xA₂ xC₂ rA rC ↦ ?_
  simp only [pairIso₂_tmul, pairIso, splitFactor₂, LinearIsometryEquiv.trans_apply,
    HilbertTensor.assocIsometry_tmul, HilbertTensor.congrIsometry_tmul,
    LinearIsometryEquiv.coe_refl, id_eq, swapMiddleIso_tmul]

private def pairSwap₂ (n : ℕ) (i i' j j' : Fin n) :
    HilbertTensor ℂ (HilbertTensor ℂ (HilbertTensor ℂ H_A H_C) (HilbertTensor ℂ H_A H_C))
        (HilbertTensor ℂ (RestSpace₂ ιA n i i') (RestSpace₂ ιC n j j')) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ (HilbertTensor ℂ H_A H_C) (HilbertTensor ℂ H_A H_C))
        (HilbertTensor ℂ (RestSpace₂ ιA n i' i) (RestSpace₂ ιC n j' j)) :=
  HilbertTensor.congrIsometry
    (HilbertTensor.commIsometry ℂ (HilbertTensor ℂ H_A H_C) (HilbertTensor ℂ H_A H_C))
    (HilbertTensor.congrIsometry (lpCongr (restSwapEquiv (ι := ιA) (i := i) (i' := i')))
      (lpCongr (restSwapEquiv (ι := ιC) (i := j) (i' := j'))))

private lemma pairIso₂_eq_swap_trans (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C)
    (n : ℕ) {i i' j j' : Fin n} (hij : i ≠ i') (hjj' : j ≠ j') :
    pairIso₂ bA bC n hij hjj' =
      (pairSwap₂ (ιA := ιA) (ιC := ιC) n i i' j j').trans
        (pairIso₂ bA bC n hij.symm hjj'.symm) := by
  refine isometryEquiv_ext_six_pair fun xA₁ xC₁ xA₂ xC₂ rA rC ↦ ?_
  simp only [pairIso₂_tmul, LinearIsometryEquiv.trans_apply, pairSwap₂,
    HilbertTensor.congrIsometry_tmul, HilbertTensor.commIsometry_tmul,
    splitFactor₂_eq_swap_trans bA n hij, splitFactor₂_eq_swap_trans bC n hjj', splitSwap_tmul]

private def opA (bA : HilbertBasis ιA ℂ H_A) (n : ℕ) (i : Fin n) (T : H_A →L[ℂ] H_A) :
    HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n) →L[ℂ]
      HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n) :=
  HilbertTensor.mapL (opSlot bA n i T) 1

private def opC (bC : HilbertBasis ιC ℂ H_C) (n : ℕ) (j : Fin n) (S : H_C →L[ℂ] H_C) :
    HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n) →L[ℂ]
      HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n) :=
  HilbertTensor.mapL 1 (opSlot bC n j S)

private def opB (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ) (i j : Fin n)
    (B : HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C) :
    HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n) →L[ℂ]
      HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n) :=
  conjCLM (pairIso bA bC n i j) (HilbertTensor.mapL B 1)

private lemma opA_eq_conj_pairIso (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    (i j : Fin n) (T : H_A →L[ℂ] H_A) :
    opA (ιC := ιC) bA n i T =
      conjCLM (pairIso bA bC n i j) (HilbertTensor.mapL (HilbertTensor.mapL T 1) 1) := by
  rw [pairIso, conjCLM_trans, ← HilbertTensor.mapL_one_one, conjCLM_swapMiddleIso_mapL,
    ← mapL_conjCLM, HilbertTensor.mapL_one_one, conjCLM_one]; rfl

private lemma opC_eq_conj_pairIso (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    (i j : Fin n) (S : H_C →L[ℂ] H_C) :
    opC (ιA := ιA) bC n j S =
      conjCLM (pairIso bA bC n i j) (HilbertTensor.mapL (HilbertTensor.mapL 1 S) 1) := by
  rw [pairIso, conjCLM_trans, ← HilbertTensor.mapL_one_one, conjCLM_swapMiddleIso_mapL,
    ← mapL_conjCLM, HilbertTensor.mapL_one_one, conjCLM_one]; rfl

private lemma opA_eq_conj_pairIso_tail (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C)
    (n : ℕ) {i i' : Fin n} (hij : i ≠ i') (j' : Fin n) (T : H_A →L[ℂ] H_A) :
    opA (ιC := ιC) bA n i T =
      conjCLM (pairIso bA bC n i' j')
        (HilbertTensor.mapL 1 (HilbertTensor.mapL
          (conjCLM (splitRestFactor bA n hij.symm) (HilbertTensor.mapL T 1)) 1)) := by
  rw [pairIso, conjCLM_trans, ← HilbertTensor.mapL_one_one (𝕜 := ℂ) (E := H_A) (F := H_C),
    conjCLM_swapMiddleIso_mapL, ← mapL_conjCLM, HilbertTensor.mapL_one_one, conjCLM_one]
  have hop : conjCLM (splitFactor bA n i')
      (HilbertTensor.mapL 1 (conjCLM (splitRestFactor bA n hij.symm) (HilbertTensor.mapL T 1))) =
      opSlot bA n i T := by
    rw [← opSlot₂_one_left bA n hij.symm T, opSlot₂, splitFactor₂, conjCLM_trans]
    congr 1; rw [← mapL_conjCLM, conjCLM_one]
  rw [hop]; rfl

private lemma opC_eq_conj_pairIso_tail (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C)
    (n : ℕ) (i' : Fin n) {j j' : Fin n} (hjj' : j ≠ j') (S : H_C →L[ℂ] H_C) :
    opC (ιA := ιA) bC n j S =
      conjCLM (pairIso bA bC n i' j')
        (HilbertTensor.mapL 1 (HilbertTensor.mapL 1
          (conjCLM (splitRestFactor bC n hjj'.symm) (HilbertTensor.mapL S 1)))) := by
  let S_rest := conjCLM (splitRestFactor bC n hjj'.symm) (HilbertTensor.mapL S 1)
  rw [pairIso, conjCLM_trans, ← HilbertTensor.mapL_one_one (𝕜 := ℂ) (E := H_A) (F := H_C),
    conjCLM_swapMiddleIso_mapL, ← mapL_conjCLM, HilbertTensor.mapL_one_one, conjCLM_one]
  have hop : conjCLM (splitFactor bC n j') (HilbertTensor.mapL 1 S_rest) = opSlot bC n j S := by
    rw [← opSlot₂_one_left bC n hjj'.symm S, opSlot₂, splitFactor₂, conjCLM_trans]
    congr 1; rw [← mapL_conjCLM, conjCLM_one]
  rw [hop]; rfl

private lemma commute_opA_opB_of_ne (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C)
    (n : ℕ) {i i' : Fin n} (hii' : i ≠ i') (j' : Fin n) (T : H_A →L[ℂ] H_A)
    (B : HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C) :
    Commute (opA (ιC := ιC) bA n i T) (opB bA bC n i' j' B) := by
  rw [opA_eq_conj_pairIso_tail bA bC n hii' j' T, opB]
  exact commute_conjCLM _ (commute_mapL (Commute.one_left _) (Commute.one_right _))

private lemma commute_opB_opC_of_ne (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C)
    (n : ℕ) (i : Fin n) {j j' : Fin n} (hjj' : j ≠ j')
    (B : HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C) (S : H_C →L[ℂ] H_C) :
    Commute (opB bA bC n i j B) (opC (ιA := ιA) bC n j' S) := by
  rw [opC_eq_conj_pairIso_tail bA bC n i hjj'.symm S, opB]
  exact commute_conjCLM _ (commute_mapL (Commute.one_right _) (Commute.one_left _))

private lemma conjCLM_pairIso₂_left (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C)
    (n : ℕ) {i i' j j' : Fin n} (hij : i ≠ i') (hjj' : j ≠ j')
    (M : HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C) :
    conjCLM (pairIso₂ bA bC n hij hjj') (HilbertTensor.mapL (HilbertTensor.mapL M 1) 1) =
      conjCLM (pairIso bA bC n i j) (HilbertTensor.mapL M 1) := by
  rw [pairIso₂_eq_assoc_tail_pair bA bC n hij hjj', conjCLM_trans, conjCLM_trans,
    conjCLM_assocIsometry_mapL_left]
  congr 1
  simp only [← mapL_conjCLM, conjCLM_refl, conjCLM_one]

private lemma conjCLM_pairIso₂_right (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C)
    (n : ℕ) {i i' j j' : Fin n} (hij : i ≠ i') (hjj' : j ≠ j')
    (M : HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C) :
    conjCLM (pairIso₂ bA bC n hij hjj') (HilbertTensor.mapL (HilbertTensor.mapL 1 M) 1) =
      conjCLM (pairIso bA bC n i' j') (HilbertTensor.mapL M 1) := by
  rw [pairIso₂_eq_swap_trans bA bC n hij hjj', conjCLM_trans]
  have h1 : conjCLM (pairSwap₂ (ιA := ιA) (ιC := ιC) n i i' j j')
      (HilbertTensor.mapL (HilbertTensor.mapL 1 M) 1) =
      HilbertTensor.mapL (HilbertTensor.mapL M 1) 1 := by
    simp only [pairSwap₂, ← mapL_conjCLM, conjCLM_commIsometry_mapL_right, conjCLM_one]
  rw [h1]; exact conjCLM_pairIso₂_left bA bC n hij.symm hjj'.symm M

private lemma commute_opB_opB (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C)
    (n : ℕ) {i i' j j' : Fin n} (hii' : i ≠ i') (hjj' : j ≠ j')
    (B₁ B₂ : HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C) :
    Commute (opB bA bC n i j B₁) (opB bA bC n i' j' B₂) := by
  rw [opB, opB, ← conjCLM_pairIso₂_left bA bC n hii' hjj' B₁,
    ← conjCLM_pairIso₂_right bA bC n hii' hjj' B₂]
  exact commute_conjCLM _
    (commute_mapL (commute_mapL (Commute.one_right _) (Commute.one_left _)) (Commute.refl _))

private lemma pairIso_perm (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    (π₁ π₂ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (pairIso bA bC n i j).trans
        (HilbertTensor.congrIsometry (lpCongr (permIdx π₁)) (lpCongr (permIdx π₂))) =
      (HilbertTensor.congrIsometry (LinearIsometryEquiv.refl ℂ (HilbertTensor ℂ H_A H_C))
        (HilbertTensor.congrIsometry (lpCongr (permRestEquiv π₁ i))
          (lpCongr (permRestEquiv π₂ j)))).trans (pairIso bA bC n (π₁ i) (π₂ j)) := by
  refine isometryEquiv_ext_four fun xA xC rA rC ↦ ?_
  simp only [pairIso, LinearIsometryEquiv.trans_apply, HilbertTensor.congrIsometry_tmul,
    swapMiddleIso_tmul, LinearIsometryEquiv.coe_refl, id_eq]
  have hA := DFunLike.congr_fun (splitFactor_perm bA n π₁ i) (HilbertTensor.tmul ℂ xA rA)
  have hC := DFunLike.congr_fun (splitFactor_perm bC n π₂ j) (HilbertTensor.tmul ℂ xC rC)
  simp only [LinearIsometryEquiv.trans_apply, HilbertTensor.congrIsometry_tmul,
    LinearIsometryEquiv.coe_refl, id_eq] at hA hC
  rw [hA, hC]

private lemma conjCLM_perm_opB (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    (π₁ π₂ : Equiv.Perm (Fin n)) (i j : Fin n)
    (B : HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C) :
    conjCLM (HilbertTensor.congrIsometry (lpCongr (permIdx π₁)) (lpCongr (permIdx π₂)))
        (opB bA bC n i j B) =
      opB bA bC n (π₁ i) (π₂ j) B := by
  rw [opB, ← conjCLM_trans, pairIso_perm, conjCLM_trans, opB]
  congr 1
  simp only [← mapL_conjCLM, conjCLM_refl, conjCLM_one]

private lemma opA_sum_eq_one {α : Type*} [Fintype α] (bA : HilbertBasis ιA ℂ H_A) (n : ℕ)
    (i : Fin n) {f : α → H_A →L[ℂ] H_A} (hf : ∑ a, f a = 1) :
    ∑ a, opA (ιC := ιC) bA n i (f a) = 1 := by
  dsimp only [opA, opSlot]
  rw [mapL_sum_left, ← conjCLM_sum, mapL_sum_left, hf, HilbertTensor.mapL_one_one, conjCLM_one,
    HilbertTensor.mapL_one_one]

private lemma opC_sum_eq_one {α : Type*} [Fintype α] (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    (j : Fin n) {f : α → H_C →L[ℂ] H_C} (hf : ∑ c, f c = 1) :
    ∑ c, opC (ιA := ιA) bC n j (f c) = 1 := by
  dsimp only [opC, opSlot]
  rw [mapL_sum_right, ← conjCLM_sum, mapL_sum_left, hf, HilbertTensor.mapL_one_one, conjCLM_one,
    HilbertTensor.mapL_one_one]

private lemma opB_sum_eq_one {α : Type*} [Fintype α] (bA : HilbertBasis ιA ℂ H_A)
    (bC : HilbertBasis ιC ℂ H_C) (n : ℕ) (i j : Fin n)
    {f : α → HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C} (hf : ∑ b, f b = 1) :
    ∑ b, opB bA bC n i j (f b) = 1 := by
  dsimp only [opB]
  rw [← conjCLM_sum, mapL_sum_left, hf, HilbertTensor.mapL_one_one, conjCLM_one]

private lemma pairIso_symm_const [DecidableEq ιA] [DecidableEq ιC]
    (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ) (α₀ : ιA) (γ₀ : ιC)
    (i₀ : Fin n) :
    (pairIso bA bC n i₀ i₀).symm
        (HilbertTensor.tmul ℂ (lp.single 2 (fun _ : Fin n ↦ α₀) (1 : ℂ))
          (lp.single 2 (fun _ : Fin n ↦ γ₀) (1 : ℂ))) =
      HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ (bA α₀) (bC γ₀))
        (HilbertTensor.tmul ℂ (lp.single 2 (fun _ : {k : Fin n // k ≠ i₀} ↦ α₀) (1 : ℂ))
          (lp.single 2 (fun _ : {k : Fin n // k ≠ i₀} ↦ γ₀) (1 : ℂ))) := by
  refine (LinearIsometryEquiv.symm_apply_eq _).mpr ?_
  rw [pairIso, LinearIsometryEquiv.trans_apply, swapMiddleIso_tmul,
    HilbertTensor.congrIsometry_tmul, ← splitFactor_symm_const bA n α₀ i₀,
    ← splitFactor_symm_const bC n γ₀ i₀, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

private lemma pairIso₂_symm_const [DecidableEq ιA] [DecidableEq ιC]
    (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ) (α₀ : ιA) (γ₀ : ιC)
    {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) :
    (pairIso₂ bA bC n h01 h01).symm
        (HilbertTensor.tmul ℂ (lp.single 2 (fun _ : Fin n ↦ α₀) (1 : ℂ))
          (lp.single 2 (fun _ : Fin n ↦ γ₀) (1 : ℂ))) =
      HilbertTensor.tmul ℂ
        (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ (bA α₀) (bC γ₀))
          (HilbertTensor.tmul ℂ (bA α₀) (bC γ₀)))
        (HilbertTensor.tmul ℂ
          (lp.single 2 (fun _ : {k : Fin n // k ≠ i₀ ∧ k ≠ i₁} ↦ α₀) (1 : ℂ))
          (lp.single 2 (fun _ : {k : Fin n // k ≠ i₀ ∧ k ≠ i₁} ↦ γ₀) (1 : ℂ))) := by
  refine (LinearIsometryEquiv.symm_apply_eq _).mpr ?_
  rw [pairIso₂_tmul, splitFactor₂_tmul_const bA n α₀ h01, splitFactor₂_tmul_const bC n γ₀ h01]

end TwoPartyPairOps

section FullCompletenessProof

universe u

variable {X Y Z A B C : Type u} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
  [Fintype C]

omit [Fintype X] [Fintype Y] [Fintype Z] in
private def fullInflationRep {H_A H_C ιA ιC : Type*} [NormedAddCommGroup H_A]
    [InnerProductSpace ℂ H_A] [CompleteSpace H_A] [NormedAddCommGroup H_C]
    [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {calA_m calBA_m : StarSubalgebra ℂ (H_A →L[ℂ] H_A)}
    {calBC_m calC_m : StarSubalgebra ℂ (H_C →L[ℂ] H_C)}
    {EA_m : X → A → H_A →L[ℂ] H_A}
    {EB_m : Y → B → HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C}
    {EC_m : Z → C → H_C →L[ℂ] H_C}
    (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    (hABA : ∀ a ∈ calA_m, ∀ bA ∈ calBA_m, Commute a bA)
    (hBCC : ∀ bC ∈ calBC_m, ∀ c ∈ calC_m, Commute bC c)
    (hEA : ∀ x, IsSubalgebraPOVM (calA_m : Set (H_A →L[ℂ] H_A)) (EA_m x))
    (hEB : ∀ y, IsSubalgebraPOVM
      (spatialVNAlgTensor calBA_m calBC_m : Set (HilbertTensor ℂ H_A H_C →L[ℂ] _)) (EB_m y))
    (hEC : ∀ z, IsSubalgebraPOVM (calC_m : Set (H_C →L[ℂ] H_C)) (EC_m z)) :
    FullInflationCStar X Y Z A B C n →⋆ₐ[ℂ]
      (HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n) →L[ℂ]
        HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n)) :=
  liftFullInflation (fun i x a ↦ opA bA n i (EA_m x a))
    (fun i j y b ↦ opB bA bC n i j (EB_m y b)) (fun j z c ↦ opC bC n j (EC_m z c))
    (fun _ x a ↦ mapL_nonneg
      (conjCLM_nonneg _ (mapL_nonneg ((hEA x).isPOVM.nonneg a) zero_le_one)) zero_le_one)
    (fun i x ↦ opA_sum_eq_one bA n i (hEA x).isPOVM.sum_eq_one)
    (fun _ _ y b ↦ conjCLM_nonneg _ (mapL_nonneg ((hEB y).isPOVM.nonneg b) zero_le_one))
    (fun i j y ↦ opB_sum_eq_one bA bC n i j (hEB y).isPOVM.sum_eq_one)
    (fun _ z c ↦ mapL_nonneg zero_le_one
      (conjCLM_nonneg _ (mapL_nonneg ((hEC z).isPOVM.nonneg c) zero_le_one)))
    (fun j z ↦ opC_sum_eq_one bC n j (hEC z).isPOVM.sum_eq_one)
    (fun i x a i' j' y b ↦ by
      by_cases hii' : i = i'
      · subst hii'; rw [opA_eq_conj_pairIso bA bC n i j' (EA_m x a), opB]
        exact commute_conjCLM _ (commute_mapL (commute_incL_spatialVNAlgTensor calBC_m hABA
          ((hEA x).mem a) ((hEB y).mem b)) (Commute.refl _))
      · exact commute_opA_opB_of_ne bA bC n hii' j' (EA_m x a) (EB_m y b))
    (fun i j y b j' z c ↦ by
      by_cases hjj' : j = j'
      · subst hjj'; rw [opC_eq_conj_pairIso bA bC n i j (EC_m z c), opB]
        exact commute_conjCLM _ (commute_mapL (commute_spatialVNAlgTensor_incR calBA_m hBCC
          ((hEB y).mem b) ((hEC z).mem c)) (Commute.refl _))
      · exact commute_opB_opC_of_ne bA bC n i hjj' (EB_m y b) (EC_m z c))
    (fun _ _ _ _ _ _ ↦ commute_mapL (Commute.one_left _) (Commute.one_right _))
    (fun _ _ hii' _ _ _ _ ↦ commute_mapL (commute_opSlot bA n hii' _ _) (Commute.refl _))
    (fun _ _ hjj' _ _ _ _ ↦ commute_mapL (Commute.refl _) (commute_opSlot bC n hjj' _ _))
    (fun _ _ _ _ hii' hjj' _ _ _ _ ↦ commute_opB_opB bA bC n hii' hjj' _ _)

omit [Fintype X] [Fintype Y] [Fintype Z] in
private lemma fullInflationRep_perm {H_A H_C ιA ιC : Type*} [NormedAddCommGroup H_A]
    [InnerProductSpace ℂ H_A] [CompleteSpace H_A] [NormedAddCommGroup H_C]
    [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {calA_m calBA_m : StarSubalgebra ℂ (H_A →L[ℂ] H_A)}
    {calBC_m calC_m : StarSubalgebra ℂ (H_C →L[ℂ] H_C)}
    {EA_m : X → A → H_A →L[ℂ] H_A}
    {EB_m : Y → B → HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C}
    {EC_m : Z → C → H_C →L[ℂ] H_C}
    (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    (hABA : ∀ a ∈ calA_m, ∀ bA ∈ calBA_m, Commute a bA)
    (hBCC : ∀ bC ∈ calBC_m, ∀ c ∈ calC_m, Commute bC c)
    (hEA : ∀ x, IsSubalgebraPOVM (calA_m : Set (H_A →L[ℂ] H_A)) (EA_m x))
    (hEB : ∀ y, IsSubalgebraPOVM
      (spatialVNAlgTensor calBA_m calBC_m : Set (HilbertTensor ℂ H_A H_C →L[ℂ] _)) (EB_m y))
    (hEC : ∀ z, IsSubalgebraPOVM (calC_m : Set (H_C →L[ℂ] H_C)) (EC_m z))
    (π₁ π₂ : Equiv.Perm (Fin n)) :
    (fullInflationRep bA bC n hABA hBCC hEA hEB hEC).comp (fullPermAut π₁ π₂).toStarAlgHom =
      (conjStarAlgHom (HilbertTensor.congrIsometry (lpCongr (permIdx π₁))
        (lpCongr (permIdx π₂)))).comp (fullInflationRep bA bC n hABA hBCC hEA hEB hEC) := by
  let Φ := fullInflationRep bA bC n hABA hBCC hEA hEB hEC
  have hΦA (i x a) : Φ (fullGenA i x a) = opA (ιC := ιC) bA n i (EA_m x a) :=
    liftFullInflation_fullGenA ..
  have hΦB (i j y b) : Φ (fullGenB i j y b) = opB bA bC n i j (EB_m y b) :=
    liftFullInflation_fullGenB ..
  have hΦC (j z c) : Φ (fullGenC j z c) = opC (ιA := ιA) bC n j (EC_m z c) :=
    liftFullInflation_fullGenC ..
  refine fullInflation_hom_ext (fun i x a ↦ ?_) (fun i j y b ↦ ?_) (fun j z c ↦ ?_)
  · change Φ (fullPermAut π₁ π₂ (fullGenA i x a)) = conjCLM _ (Φ (fullGenA i x a))
    rw [fullPermAut_fullGenA, hΦA, hΦA]
    simp only [opA, ← mapL_conjCLM, conjCLM_perm_opSlot, conjCLM_one]
  · change Φ (fullPermAut π₁ π₂ (fullGenB i j y b)) = conjCLM _ (Φ (fullGenB i j y b))
    rw [fullPermAut_fullGenB, hΦB, hΦB]
    exact (conjCLM_perm_opB bA bC n π₁ π₂ i j (EB_m y b)).symm
  · change Φ (fullPermAut π₁ π₂ (fullGenC j z c)) = conjCLM _ (Φ (fullGenC j z c))
    rw [fullPermAut_fullGenC, hΦC, hΦC]
    simp only [opC, ← mapL_conjCLM, conjCLM_one, conjCLM_perm_opSlot]

private lemma mapL_mul_one_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S₁ S₂ : E →L[ℂ] E) :
    HilbertTensor.mapL S₁ (1 : F →L[ℂ] F) * HilbertTensor.mapL S₂ (1 : F →L[ℂ] F) =
      HilbertTensor.mapL (S₁ * S₂) (1 : F →L[ℂ] F) :=
  HilbertTensor.hom_ext fun x y ↦ by
    simp only [mul_apply_eq_comp, HilbertTensor.mapL_tmul, one_apply_eq_self]

private lemma conjCLM_mapL_mul_three {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] (e : HilbertTensor ℂ E F ≃ₗᵢ[ℂ] G)
    (T₁ T₂ T₃ : E →L[ℂ] E) :
    conjCLM e (HilbertTensor.mapL T₁ (1 : F →L[ℂ] F)) *
        conjCLM e (HilbertTensor.mapL T₂ (1 : F →L[ℂ] F)) *
        conjCLM e (HilbertTensor.mapL T₃ (1 : F →L[ℂ] F)) =
      conjCLM e (HilbertTensor.mapL (T₁ * T₂ * T₃) (1 : F →L[ℂ] F)) := by
  rw [← conjCLM_mul, ← conjCLM_mul, mapL_mul_one_right, mapL_mul_one_right]

private lemma mapL_mul_left_one_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (M₁ : E →L[ℂ] E) (M₂ : F →L[ℂ] F) :
    HilbertTensor.mapL M₁ (1 : F →L[ℂ] F) * HilbertTensor.mapL (1 : E →L[ℂ] E) M₂ =
      HilbertTensor.mapL M₁ M₂ :=
  HilbertTensor.hom_ext fun x y ↦ by
    simp only [mul_apply_eq_comp, HilbertTensor.mapL_tmul, one_apply_eq_self]

private lemma conjCLM_pairIso_mul_pairIso {H_A H_C ιA ιC : Type*} [NormedAddCommGroup H_A]
    [InnerProductSpace ℂ H_A] [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    {i i' j j' : Fin n} (hij : i ≠ i') (hjj' : j ≠ j')
    (M₁ M₂ : HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C) :
    conjCLM (pairIso bA bC n i j) (HilbertTensor.mapL M₁
        (1 : HilbertTensor ℂ (RestSpace ιA n i) (RestSpace ιC n j) →L[ℂ] _)) *
      conjCLM (pairIso bA bC n i' j') (HilbertTensor.mapL M₂
        (1 : HilbertTensor ℂ (RestSpace ιA n i') (RestSpace ιC n j') →L[ℂ] _)) =
      conjCLM (pairIso₂ bA bC n hij hjj') (HilbertTensor.mapL (HilbertTensor.mapL M₁ M₂)
        (1 : HilbertTensor ℂ (RestSpace₂ ιA n i i') (RestSpace₂ ιC n j j') →L[ℂ] _)) := by
  rw [← conjCLM_pairIso₂_left bA bC n hij hjj' M₁, ← conjCLM_pairIso₂_right bA bC n hij hjj' M₂,
    ← conjCLM_mul (pairIso₂ bA bC n hij hjj'),
    mapL_mul_one_right (HilbertTensor.mapL M₁ 1) (HilbertTensor.mapL 1 M₂),
    mapL_mul_left_one_right M₁ M₂]

omit [Fintype X] [Fintype Y] [Fintype Z] in
private lemma fullInflationRep_copy {H_A H_C ιA ιC : Type*} [NormedAddCommGroup H_A]
    [InnerProductSpace ℂ H_A] [CompleteSpace H_A] [NormedAddCommGroup H_C]
    [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {calA_m calBA_m : StarSubalgebra ℂ (H_A →L[ℂ] H_A)}
    {calBC_m calC_m : StarSubalgebra ℂ (H_C →L[ℂ] H_C)}
    {EA_m : X → A → H_A →L[ℂ] H_A}
    {EB_m : Y → B → HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C}
    {EC_m : Z → C → H_C →L[ℂ] H_C}
    (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    (hABA : ∀ a ∈ calA_m, ∀ bA ∈ calBA_m, Commute a bA)
    (hBCC : ∀ bC ∈ calBC_m, ∀ c ∈ calC_m, Commute bC c)
    (hEA : ∀ x, IsSubalgebraPOVM (calA_m : Set (H_A →L[ℂ] H_A)) (EA_m x))
    (hEB : ∀ y, IsSubalgebraPOVM
      (spatialVNAlgTensor calBA_m calBC_m : Set (HilbertTensor ℂ H_A H_C →L[ℂ] _)) (EB_m y))
    (hEC : ∀ z, IsSubalgebraPOVM (calC_m : Set (H_C →L[ℂ] H_C)) (EC_m z))
    (k : Fin n) (x : X) (y : Y) (z : Z) (a : A) (b : B) (c : C) :
    fullInflationRep bA bC n hABA hBCC hEA hEB hEC
        (copyToFullInflation n k (genA x a * genB y b * genC z c)) =
      conjCLM (pairIso bA bC n k k) (HilbertTensor.mapL
        (HilbertTensor.mapL (EA_m x a) (1 : H_C →L[ℂ] H_C) * EB_m y b *
          HilbertTensor.mapL (1 : H_A →L[ℂ] H_A) (EC_m z c)) 1) := by
  let Φ := fullInflationRep bA bC n hABA hBCC hEA hEB hEC
  have hΦA (i x a) : Φ (fullGenA i x a) = opA (ιC := ιC) bA n i (EA_m x a) :=
    liftFullInflation_fullGenA ..
  have hΦB (i j y b) : Φ (fullGenB i j y b) = opB bA bC n i j (EB_m y b) :=
    liftFullInflation_fullGenB ..
  have hΦC (j z c) : Φ (fullGenC j z c) = opC (ιA := ιA) bC n j (EC_m z c) :=
    liftFullInflation_fullGenC ..
  change Φ (copyToFullInflation n k (genA x a * genB y b * genC z c)) = _
  simp only [map_mul, copyToFullInflation_genA, copyToFullInflation_genB,
    copyToFullInflation_genC, hΦA, hΦB, hΦC]
  rw [opA_eq_conj_pairIso bA bC n k k (EA_m x a), opB, opC_eq_conj_pairIso bA bC n k k (EC_m z c)]
  exact conjCLM_mapL_mul_three (pairIso bA bC n k k)
    (HilbertTensor.mapL (EA_m x a) (1 : H_C →L[ℂ] H_C)) (EB_m y b)
    (HilbertTensor.mapL (1 : H_A →L[ℂ] H_A) (EC_m z c))

private lemma inner_lp_single_one {κ : Type u} [DecidableEq κ] (x₀ : κ) :
    ⟪(lp.single 2 x₀ (1 : ℂ) : lp (fun _ : κ ↦ ℂ) 2),
      (lp.single 2 x₀ (1 : ℂ) : lp (fun _ : κ ↦ ℂ) 2)⟫_ℂ = 1 := by
  rw [lp.inner_single_left]; simp

private lemma inner_pair_single_val {H_A H_C R_A R_C : Type*} [NormedAddCommGroup H_A]
    [InnerProductSpace ℂ H_A] [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    [NormedAddCommGroup R_A] [InnerProductSpace ℂ R_A] [NormedAddCommGroup R_C]
    [InnerProductSpace ℂ R_C] (Ω : HilbertTensor ℂ H_A H_C) (rA : R_A) (rC : R_C)
    (hrA : ⟪rA, rA⟫_ℂ = 1) (hrC : ⟪rC, rC⟫_ℂ = 1)
    (M : HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C) :
    ⟪HilbertTensor.tmul ℂ Ω (HilbertTensor.tmul ℂ rA rC),
      HilbertTensor.mapL M (1 : HilbertTensor ℂ R_A R_C →L[ℂ] _)
        (HilbertTensor.tmul ℂ Ω (HilbertTensor.tmul ℂ rA rC))⟫_ℂ = ⟪Ω, M Ω⟫_ℂ := by
  rw [HilbertTensor.mapL_tmul, HilbertTensor.inner_tmul, one_apply_eq_self,
    HilbertTensor.inner_tmul, hrA, hrC, mul_one, mul_one]

private lemma inner_pair₂_single_val {H_A H_C R_A R_C : Type*} [NormedAddCommGroup H_A]
    [InnerProductSpace ℂ H_A] [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    [NormedAddCommGroup R_A] [InnerProductSpace ℂ R_A] [NormedAddCommGroup R_C]
    [InnerProductSpace ℂ R_C] (Ω : HilbertTensor ℂ H_A H_C) (rA : R_A) (rC : R_C)
    (hrA : ⟪rA, rA⟫_ℂ = 1) (hrC : ⟪rC, rC⟫_ℂ = 1)
    (M : HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C) :
    ⟪HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ Ω Ω) (HilbertTensor.tmul ℂ rA rC),
      HilbertTensor.mapL (HilbertTensor.mapL M M) (1 : HilbertTensor ℂ R_A R_C →L[ℂ] _)
        (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ Ω Ω) (HilbertTensor.tmul ℂ rA rC))⟫_ℂ =
      ⟪Ω, M Ω⟫_ℂ * ⟪Ω, M Ω⟫_ℂ := by
  rw [HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, one_apply_eq_self,
    HilbertTensor.inner_tmul, HilbertTensor.inner_tmul, HilbertTensor.inner_tmul,
    hrA, hrC, mul_one, mul_one]

omit [Fintype X] [Fintype Y] [Fintype Z] in
private lemma fullInflationRep_copy_mul_eval {H_A H_C : Type u} {ιA ιC : Type u}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {calA_m calBA_m : StarSubalgebra ℂ (H_A →L[ℂ] H_A)}
    {calBC_m calC_m : StarSubalgebra ℂ (H_C →L[ℂ] H_C)}
    {EA_m : X → A → H_A →L[ℂ] H_A}
    {EB_m : Y → B → HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C}
    {EC_m : Z → C → H_C →L[ℂ] H_C}
    (bA : HilbertBasis ιA ℂ H_A) (bC : HilbertBasis ιC ℂ H_C) (n : ℕ)
    (hABA : ∀ a ∈ calA_m, ∀ bA ∈ calBA_m, Commute a bA)
    (hBCC : ∀ bC ∈ calBC_m, ∀ c ∈ calC_m, Commute bC c)
    (hEA : ∀ x, IsSubalgebraPOVM (calA_m : Set (H_A →L[ℂ] H_A)) (EA_m x))
    (hEB : ∀ y, IsSubalgebraPOVM
      (spatialVNAlgTensor calBA_m calBC_m : Set (HilbertTensor ℂ H_A H_C →L[ℂ] _)) (EB_m y))
    (hEC : ∀ z, IsSubalgebraPOVM (calC_m : Set (H_C →L[ℂ] H_C)) (EC_m z))
    {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) (Ω : HilbertTensor ℂ H_A H_C)
    (Ω_tot : HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n))
    (rA₂ : RestSpace₂ ιA n i₀ i₁) (rC₂ : RestSpace₂ ιC n i₀ i₁)
    (hpair2 : (pairIso₂ bA bC n h01 h01).symm Ω_tot =
      HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ Ω Ω) (HilbertTensor.tmul ℂ rA₂ rC₂))
    (hrA₂ : ⟪rA₂, rA₂⟫_ℂ = 1) (hrC₂ : ⟪rC₂, rC₂⟫_ℂ = 1)
    (x : X) (y : Y) (z : Z) (a : A) (b : B) (c : C) :
    ⟪Ω_tot, fullInflationRep bA bC n hABA hBCC hEA hEB hEC
        (copyToFullInflation n i₀ (genA x a * genB y b * genC z c) *
          copyToFullInflation n i₁ (genA x a * genB y b * genC z c)) Ω_tot⟫_ℂ =
      ⟪Ω, (HilbertTensor.mapL (EA_m x a) (1 : H_C →L[ℂ] H_C) * EB_m y b *
          HilbertTensor.mapL (1 : H_A →L[ℂ] H_A) (EC_m z c)) Ω⟫_ℂ *
        ⟪Ω, (HilbertTensor.mapL (EA_m x a) (1 : H_C →L[ℂ] H_C) * EB_m y b *
          HilbertTensor.mapL (1 : H_A →L[ℂ] H_A) (EC_m z c)) Ω⟫_ℂ := by
  let M := HilbertTensor.mapL (EA_m x a) (1 : H_C →L[ℂ] H_C) * EB_m y b *
    HilbertTensor.mapL (1 : H_A →L[ℂ] H_A) (EC_m z c)
  rw [map_mul (fullInflationRep bA bC n hABA hBCC hEA hEB hEC),
    fullInflationRep_copy bA bC n hABA hBCC hEA hEB hEC i₀ x y z a b c,
    fullInflationRep_copy bA bC n hABA hBCC hEA hEB hEC i₁ x y z a b c,
    conjCLM_pairIso_mul_pairIso bA bC n h01 h01 M M, inner_conjCLM_apply, hpair2]
  exact inner_pair₂_single_val Ω rA₂ rC₂ hrA₂ hrC₂ M

private lemma exists_fullInflationFeasibleState_of_mixed {H_A H_C : Type u}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {calA_m calBA_m : StarSubalgebra ℂ (H_A →L[ℂ] H_A)}
    {calBC_m calC_m : StarSubalgebra ℂ (H_C →L[ℂ] H_C)}
    {EA_m : X → A → H_A →L[ℂ] H_A}
    {EB_m : Y → B → HilbertTensor ℂ H_A H_C →L[ℂ] HilbertTensor ℂ H_A H_C}
    {EC_m : Z → C → H_C →L[ℂ] H_C} {ΩA : H_A} {ΩC : H_C} (hΩA : ‖ΩA‖ = 1) (hΩC : ‖ΩC‖ = 1)
    {p pσ : X → Y → Z → A → B → C → ℝ}
    (hmix : IsBilocalMixedRealization pσ calA_m calBA_m calBC_m calC_m EA_m EB_m EC_m
      (InnerProductSpace.rankOne ℂ ΩA ΩA) (InnerProductSpace.rankOne ℂ ΩC ΩC))
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n),
      IsFullInflationFeasibleState n ρ ∧
        (ρ (diagToFullInflation n (castLeHom hn (objectiveElem p)))).re =
          ∑ x : X, ∑ y : Y, ∑ z : Z, ∑ a : A, ∑ b : B, ∑ c : C,
            (pσ x y z a b c - p x y z a b c) ^ 2 := by
  obtain ⟨hABA, hBCC, hEA, hEB, hEC, _, _, hp_mix⟩ :=
    (isBilocalMixedRealization_iff pσ calA_m calBA_m calBC_m calC_m EA_m EB_m EC_m
      (InnerProductSpace.rankOne ℂ ΩA ΩA) (InnerProductSpace.rankOne ℂ ΩC ΩC)).mp hmix
  classical
  obtain ⟨ιA, bA, α₀, hbA⟩ := exists_hilbertBasis_anchored hΩA
  obtain ⟨ιC, bC, γ₀, hbC⟩ := exists_hilbertBasis_anchored hΩC
  let Φ := fullInflationRep bA bC n hABA hBCC hEA hEB hEC
  let ΩA_n : CopySpace ιA n := lp.single 2 (fun _ : Fin n ↦ α₀) (1 : ℂ)
  let ΩC_n : CopySpace ιC n := lp.single 2 (fun _ : Fin n ↦ γ₀) (1 : ℂ)
  let Ω_tot : HilbertTensor ℂ (CopySpace ιA n) (CopySpace ιC n) := HilbertTensor.tmul ℂ ΩA_n ΩC_n
  have hΩA_n : ‖ΩA_n‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  have hΩC_n : ‖ΩC_n‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  have hΩ_tot : ‖Ω_tot‖ = 1 := by rw [HilbertTensor.norm_tmul, hΩA_n, hΩC_n, mul_one]
  let ρ_tot := densityState (InnerProductSpace.rankOne ℂ Ω_tot Ω_tot)
    (isDensityOperator_rankOne hΩ_tot)
  let ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n) :=
    TauCeti.pullbackFunctional (FullInflationCStar X Y Z A B C n) Φ ρ_tot
  have hρ_apply (z : FullInflationCStar X Y Z A B C n) : ρ z = ⟪Ω_tot, Φ z Ω_tot⟫_ℂ := by
    simp [ρ, ρ_tot, densityState_apply, operatorTrace_rankOne_mul]
  have hρ_feas : IsFullInflationFeasibleState n ρ := by
    refine isFullInflationFeasibleState_iff.mpr
      ⟨TauCeti.mapsTo_pullbackFunctional_stateSpace Φ (densityState_mem_stateSpace _ _),
        fun π₁ π₂ z ↦ ?_⟩
    let U := HilbertTensor.congrIsometry (lpCongr (permIdx (ι := ιA) π₁))
      (lpCongr (permIdx (ι := ιC) π₂))
    have hΦ_perm := fullInflationRep_perm bA bC n hABA hBCC hEA hEB hEC π₁ π₂
    have hUΩ : U Ω_tot = Ω_tot := by
      simp only [U, Ω_tot, ΩA_n, ΩC_n, HilbertTensor.congrIsometry_tmul, lpCongr_single]; rfl
    have hUΩ_symm : U.symm Ω_tot = Ω_tot := (LinearIsometryEquiv.symm_apply_eq U).mpr hUΩ.symm
    rw [hρ_apply, hρ_apply,
      show Φ (fullPermAut π₁ π₂ z) = conjCLM U (Φ z) from DFunLike.congr_fun hΦ_perm z,
      inner_conjCLM_apply, hUΩ_symm]
  let i₀ : Fin n := Fin.castLE hn 0
  let i₁ : Fin n := Fin.castLE hn 1
  have h01 : i₀ ≠ i₁ := (Fin.castLE_injective hn).ne (by decide)
  have hM_val (x : X) (y : Y) (z : Z) (a : A) (b : B) (c : C) :
      ⟪HilbertTensor.tmul ℂ ΩA ΩC,
        (HilbertTensor.mapL (EA_m x a) (1 : H_C →L[ℂ] H_C) * EB_m y b *
            HilbertTensor.mapL (1 : H_A →L[ℂ] H_A) (EC_m z c))
          (HilbertTensor.tmul ℂ ΩA ΩC)⟫_ℂ = (pσ x y z a b c : ℂ) := by
    have h := (hp_mix x y z a b c).symm; rwa [mapL_rankOne_rankOne, operatorTrace_rankOne_mul] at h
  let rA₀ : RestSpace ιA n i₀ := lp.single 2 (fun _ : {k : Fin n // k ≠ i₀} ↦ α₀) (1 : ℂ)
  let rC₀ : RestSpace ιC n i₀ := lp.single 2 (fun _ : {k : Fin n // k ≠ i₀} ↦ γ₀) (1 : ℂ)
  have hpair0_symm : (pairIso bA bC n i₀ i₀).symm Ω_tot =
      HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ ΩA ΩC) (HilbertTensor.tmul ℂ rA₀ rC₀) := by
    simpa only [Ω_tot, ΩA_n, ΩC_n, rA₀, rC₀, hbA, hbC] using
      pairIso_symm_const bA bC n α₀ γ₀ i₀
  let rA₂ : RestSpace₂ ιA n i₀ i₁ :=
    lp.single 2 (fun _ : {k : Fin n // k ≠ i₀ ∧ k ≠ i₁} ↦ α₀) (1 : ℂ)
  let rC₂ : RestSpace₂ ιC n i₀ i₁ :=
    lp.single 2 (fun _ : {k : Fin n // k ≠ i₀ ∧ k ≠ i₁} ↦ γ₀) (1 : ℂ)
  have hpair2_symm : (pairIso₂ bA bC n h01 h01).symm Ω_tot =
      HilbertTensor.tmul ℂ
        (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ ΩA ΩC) (HilbertTensor.tmul ℂ ΩA ΩC))
        (HilbertTensor.tmul ℂ rA₂ rC₂) := by
    simpa only [Ω_tot, ΩA_n, ΩC_n, rA₂, rC₂, hbA, hbC] using
      pairIso₂_symm_const bA bC n α₀ γ₀ h01
  have hrA₀ : ⟪rA₀, rA₀⟫_ℂ = 1 := inner_lp_single_one _
  have hrC₀ : ⟪rC₀, rC₀⟫_ℂ = 1 := inner_lp_single_one _
  have hrA₂ : ⟪rA₂, rA₂⟫_ℂ = 1 := inner_lp_single_one _
  have hrC₂ : ⟪rC₂, rC₂⟫_ℂ = 1 := inner_lp_single_one _
  have hterm1 (x : X) (y : Y) (z : Z) (a : A) (b : B) (c : C) :
      ρ (diagToFullInflation n (castLeHom hn (includeCopy (0 : Fin 2)
        (genA x a * genB y b * genC z c)))) = (pσ x y z a b c : ℂ) := by
    rw [castLeHom_includeCopy, diagToFullInflation_includeCopy, hρ_apply,
      fullInflationRep_copy bA bC n hABA hBCC hEA hEB hEC i₀, inner_conjCLM_apply, hpair0_symm]
    exact (inner_pair_single_val (HilbertTensor.tmul ℂ ΩA ΩC) rA₀ rC₀ hrA₀ hrC₀ _).trans
      (hM_val x y z a b c)
  have hterm2 (x : X) (y : Y) (z : Z) (a : A) (b : B) (c : C) :
      ρ (diagToFullInflation n (castLeHom hn (includeCopy (0 : Fin 2)
          (genA x a * genB y b * genC z c) *
        includeCopy (1 : Fin 2) (genA x a * genB y b * genC z c)))) =
      (pσ x y z a b c : ℂ) * (pσ x y z a b c : ℂ) := by
    rw [map_mul (castLeHom hn), map_mul (diagToFullInflation n), castLeHom_includeCopy,
      castLeHom_includeCopy, diagToFullInflation_includeCopy, diagToFullInflation_includeCopy,
      hρ_apply, fullInflationRep_copy_mul_eval bA bC n hABA hBCC hEA hEB hEC h01
        (HilbertTensor.tmul ℂ ΩA ΩC) Ω_tot rA₂ rC₂ hpair2_symm hrA₂ hrC₂ x y z a b c,
      hM_val x y z a b c]
  refine ⟨ρ, hρ_feas, ?_⟩
  have h1 : ρ 1 = 1 :=
    TauCeti.map_one_of_mem_stateSpace (isFullInflationFeasibleState_iff.mp hρ_feas).1
  let ψ : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 2 →ₗ[ℂ] ℂ :=
    ρ.toLinearMap.comp ((diagToFullInflation n).toLinearMap.comp (castLeHom hn).toLinearMap)
  have hC : ψ (objectiveElem p) =
      ((∑ x : X, ∑ y : Y, ∑ z : Z, ∑ a : A, ∑ b : B, ∑ c : C,
        (pσ x y z a b c - p x y z a b c) ^ 2 : ℝ) : ℂ) := by
    rw [objectiveElem_def]
    simp only [map_sum, map_add, map_sub, map_smul, smul_eq_mul, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hψ1 : ψ (includeCopy (0 : Fin 2) (genA x a * genB y b * genC z c)) =
        (pσ x y z a b c : ℂ) := hterm1 x y z a b c
    have hψ2 : ψ (includeCopy (0 : Fin 2) (genA x a * genB y b * genC z c) *
        includeCopy (1 : Fin 2) (genA x a * genB y b * genC z c)) =
        (pσ x y z a b c : ℂ) * (pσ x y z a b c : ℂ) := hterm2 x y z a b c
    have hψone : ψ 1 = 1 := by
      change ρ (diagToFullInflation n (castLeHom hn 1)) = 1
      rw [map_one (castLeHom hn), map_one (diagToFullInflation n), h1]
    rw [hψ1, hψ2, hψone]; push_cast; ring
  change (ψ (objectiveElem p)).re = _
  rw [hC, Complex.ofReal_re]

/-- **Full two-index quantum inflation upper bound** (`bilocal_arxiv_v2.tex` lines 1157–1160):
`fullInflationOptVal p n ≤ bilocalOptVal p` for all `n : ℕ`. -/
theorem fullInflationOptVal_le_bilocalOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) : fullInflationOptVal p n ≤ bilocalOptVal p := by
  by_cases hn : 2 ≤ n
  · obtain ⟨σ, hσ, hσ_opt⟩ := exists_isLeast_bilocalOptVal p
    let D := UniversalBilocalCStar X Y Z A B C
    have hclA : IsClosed ((aliceSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
        (C := C)) : Set D) := (closure_span_range_aliceWord (X := X) (Y := Y) (Z := Z)
        (A := A) (B := B) (C := C)).symm ▸ isClosed_closure
    have hclB : IsClosed ((bobSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
        (C := C)) : Set D) := (closure_span_range_bobWord (X := X) (Y := Y) (Z := Z)
        (A := A) (B := B) (C := C)).symm ▸ isClosed_closure
    have hclC : IsClosed ((charlieSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
        (C := C)) : Set D) := (closure_span_range_charlieWord (X := X) (Y := Y) (Z := Z)
        (A := A) (B := B) (C := C)).symm ▸ isClosed_closure
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hΩA, hΩC, _, _, hmix⟩ :=
      reduced_to_gnsMixed_witness hclA hclB hclC (isFactorizedUniversalState_iff.mp hσ).1
        (isBilocalReducedRealization_of_factorized_re hσ)
    obtain ⟨ρ, hρ_feas, hval⟩ := exists_fullInflationFeasibleState_of_mixed hΩA hΩC hmix hn
    rw [fullInflationOptVal_of_ge_two p hn, ← hσ_opt, bilocalObjective_apply, ← hval]
    exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦
      (isFullInflationFeasibleState_iff.mp h).1) ⟨ρ, hρ_feas, rfl⟩
  · rw [fullInflationOptVal_def, dite_eq_right hn]; exact bilocalOptVal_nonneg p

/-- **Full two-index quantum inflation completeness** (`bilocal_arxiv_v2.tex` lines 1157–1160):
$\lim_{n \to \infty} f_{\mathrm{full}}^n = f^*$, by squeezing between single-index inflation
(`inflationOptVal_le_fullInflationOptVal`, `inflationOptVal_tendsto_bilocalOptVal`) and
`fullInflationOptVal_le_bilocalOptVal`. -/
theorem fullInflationOptVal_tendsto_bilocalOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) :
    Tendsto (fullInflationOptVal p) atTop (𝓝 (bilocalOptVal p)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (inflationOptVal_tendsto_bilocalOptVal p)
    tendsto_const_nhds (inflationOptVal_le_fullInflationOptVal p)
    (fullInflationOptVal_le_bilocalOptVal p)

end FullCompletenessProof

end FullInflationCompleteness

end Papers.arxiv_2212_11299
