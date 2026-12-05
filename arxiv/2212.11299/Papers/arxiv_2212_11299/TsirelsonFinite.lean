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

public import PaperLib.Analysis.VonNeumannAlgebra.CommutingSplit
public import Papers.arxiv_2212_11299.Defs

import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Subalgebra

/-!
# Finite-Dimensional Tsirelson Decomposition and Bilocal Model Bridges

This module formalizes the finite-dimensional commuting-subalgebra tensor decomposition, the
sharpness counterexample to the reversed-adjoint inclusion, finite-dimensional GNS bounds, and
equivalences and bridges between finite-dimensional bilocal quantum correlation models (including
mixed-to-tensor, tensor-to-mixed, mixed-to-commuting, mixed-to-Renou–Xu, and local
finite-dimensional algebra inclusions) under standard Lean axioms.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. III.E (lines 818–881):
  - Lemma 13 (`lem:tsirelson finite`, lines 824–835) and reversed-adjoint counterexample:
    `tsirelson_finite_embedding_fin`, `tsirelson_finite_embedding`,
    `not_exists_reversed_conj_tsirelson_finite`.
  - Finite-dimensional GNS and model bridges (lines 840–881):
    `finiteDimensional_gns`, `finiteDimensional_gns_of_finiteDimensional`,
    `IsFiniteDimBilocalMixedCorrelation.to_tensor`,
    `IsFiniteDimBilocalTensorCorrelation.to_mixed`,
    `IsFiniteDimBilocalMixedCorrelation.to_commutingNorm`,
    `IsFiniteDimBilocalMixedCorrelation.to_commuting`,
    `IsFiniteDimBilocalCommutingCorrelation.to_reduced`,
    `IsFiniteDimBilocalTensorCorrelation.to_reduced`,
    `IsFiniteDimBilocalMixedCorrelation.to_renouXu`,
    and finite-dimensional to local finite-dimensional Alice/Charlie inclusions.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open InnerProductSpace
open scoped ComplexOrder ENNReal InnerProductSpace

/-! ### 1. Linear-Isometry Conjugation, Finite-Dimensional Helpers, and Lemma 13 -/

section Helpers

private lemma finiteDimensional_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : FiniteDimensional ℂ (E →L[ℂ] E) :=
  LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := E))

private lemma finiteDimensional_starSubalgebra {D : Type*} [CStarAlgebra D]
    [FiniteDimensional ℂ D] (S : StarSubalgebra ℂ D) : FiniteDimensional ℂ S :=
  FiniteDimensional.of_injective S.toSubalgebra.toSubmodule.subtype Subtype.val_injective

private lemma isClosed_starSubalgebra_of_finiteDimensional {D : Type*} [CStarAlgebra D]
    [FiniteDimensional ℂ D] (S : StarSubalgebra ℂ D) : IsClosed (S : Set D) :=
  have : FiniteDimensional ℂ S.toSubalgebra.toSubmodule := finiteDimensional_starSubalgebra S
  Submodule.isClosed_of_finiteDimensional S.toSubalgebra.toSubmodule

private lemma finiteDimensional_hilbertTensor {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ (HilbertTensor ℂ E F) := by
  let f : TensorProduct ℂ E F →ₗ[ℂ] HilbertTensor ℂ E F :=
    UniformSpace.Completion.toComplL.toLinearMap
  have := LinearMap.finiteDimensional_range f
  have htop : LinearMap.range f = ⊤ := eq_top_iff.mpr fun x _ ↦
    (Submodule.isClosed_of_finiteDimensional (LinearMap.range f)).closure_subset <| by
      rw [LinearMap.coe_range, show (⇑f) = ((↑) : TensorProduct ℂ E F → _) from rfl,
        UniformSpace.Completion.denseRange_coe.closure_eq]; trivial
  exact (LinearEquiv.ofTop (LinearMap.range f) htop).finiteDimensional

private lemma adjoint_comp_self_of_linearIsometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (W : E →ₗᵢ[ℂ] F) :
    W.toContinuousLinearMap.adjoint ∘L W.toContinuousLinearMap = 1 := by
  ext x; refine ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, W.inner_map_map, one_apply_eq_self]

private lemma adjoint_toCLM_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (e : E ≃ₗᵢ[ℂ] F) :
    e.toLinearIsometry.toContinuousLinearMap.adjoint =
      e.symm.toLinearIsometry.toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simpa using LinearIsometryEquiv.inner_map_eq_flip e.symm x y

private def conjStarAlgEquiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) : (E →L[ℂ] E) ≃⋆ₐ[ℂ] (F →L[ℂ] F) where
  toFun T := e.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
    e.symm.toLinearIsometry.toContinuousLinearMap
  invFun S := e.symm.toLinearIsometry.toContinuousLinearMap ∘L S ∘L
    e.toLinearIsometry.toContinuousLinearMap
  left_inv T := by ext x; simp
  right_inv S := by ext y; simp
  map_mul' T₁ T₂ := by ext y; simp
  map_add' T₁ T₂ := by ext y; simp
  map_smul' c T := by ext y; simp
  map_star' T := by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      adjoint_toCLM_linearIsometryEquiv, LinearIsometryEquiv.symm_symm,
      ContinuousLinearMap.comp_assoc]

private lemma conjStarAlgEquiv_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (y : F) :
    conjStarAlgEquiv e T y = e (T (e.symm y)) := rfl

private lemma mapL_conjStarAlgEquiv {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] F₁) (e₂ : E₂ ≃ₗᵢ[ℂ] F₂) (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) :
    HilbertTensor.mapL (conjStarAlgEquiv e₁ A) (conjStarAlgEquiv e₂ B) =
      conjStarAlgEquiv (HilbertTensor.congrIsometry e₁ e₂) (HilbertTensor.mapL A B) :=
  HilbertTensor.hom_ext fun _ _ ↦ by simp [conjStarAlgEquiv_apply]

private lemma operatorTrace_conj_linearIsometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] (W : E →ₗᵢ[ℂ] F)
    (T : E →L[ℂ] E) :
    (W.toContinuousLinearMap ∘L T ∘L W.toContinuousLinearMap.adjoint).operatorTrace =
      T.operatorTrace := by
  rw [operatorTrace_eq_linearMap_trace, operatorTrace_eq_linearMap_trace]
  change LinearMap.trace ℂ F
      (((W.toContinuousLinearMap ∘L T : E →L[ℂ] F) : E →ₗ[ℂ] F) ∘ₗ
        (W.toContinuousLinearMap.adjoint : F →ₗ[ℂ] E)) = LinearMap.trace ℂ E (T : E →ₗ[ℂ] E)
  rw [LinearMap.trace_comp_comm']
  change LinearMap.trace ℂ E (((W.toContinuousLinearMap.adjoint ∘L
    W.toContinuousLinearMap ∘L T : E →L[ℂ] E) : E →ₗ[ℂ] E)) = _
  rw [← ContinuousLinearMap.comp_assoc, adjoint_comp_self_of_linearIsometry W,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

private lemma operatorTrace_isometry_mul {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] (V : E →L[ℂ] F)
    (hVV : V.adjoint ∘L V = 1) (σ X : E →L[ℂ] E) (X' : F →L[ℂ] F)
    (hinter : V ∘L X = X' ∘L V) :
    ((V ∘L σ ∘L V.adjoint) * X').operatorTrace = (σ * X).operatorTrace := by
  rw [operatorTrace_eq_linearMap_trace, operatorTrace_eq_linearMap_trace]
  change LinearMap.trace ℂ F
      (((V ∘L σ : E →L[ℂ] F) : E →ₗ[ℂ] F) ∘ₗ ((V.adjoint ∘L X' : F →L[ℂ] E) : F →ₗ[ℂ] E)) =
    LinearMap.trace ℂ E (((σ : E →ₗ[ℂ] E) * (X : E →ₗ[ℂ] E)))
  rw [LinearMap.trace_comp_comm']
  have hcomp :
      ((V.adjoint ∘L X' : F →L[ℂ] E) : F →ₗ[ℂ] E) ∘ₗ
          ((V ∘L σ : E →L[ℂ] F) : E →ₗ[ℂ] F) =
        ((X : E →ₗ[ℂ] E) ∘ₗ (σ : E →ₗ[ℂ] E)) := by
    ext x
    change V.adjoint (X' (V (σ x))) = X (σ x)
    have hx : V (X (σ x)) = X' (V (σ x)) := DFunLike.congr_fun hinter (σ x)
    rw [← hx]
    exact DFunLike.congr_fun hVV (X (σ x))
  rw [hcomp]
  change LinearMap.trace ℂ E ((X : E →ₗ[ℂ] E) * (σ : E →ₗ[ℂ] E)) =
    LinearMap.trace ℂ E ((σ : E →ₗ[ℂ] E) * (X : E →ₗ[ℂ] E))
  exact LinearMap.trace_mul_comm (R := ℂ) (X : E →ₗ[ℂ] E) (σ : E →ₗ[ℂ] E)

private lemma isDensityOperator_conj_linearIsometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] (W : E →ₗᵢ[ℂ] F)
    {σ : E →L[ℂ] E} (hσ : IsDensityOperator σ) :
    IsDensityOperator (W.toContinuousLinearMap ∘L σ ∘L W.toContinuousLinearMap.adjoint) := by
  rw [isDensityOperator_iff_finiteDimensional]
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.isPositive_iff_complex _).mpr fun x ↦ ?_), ?_⟩
  · simpa [ContinuousLinearMap.adjoint_inner_right] using
      (ContinuousLinearMap.isPositive_iff_complex σ).mp
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hσ.nonneg)
        (W.toContinuousLinearMap.adjoint x)
  · rw [← operatorTrace_eq_linearMap_trace, operatorTrace_conj_linearIsometry W σ,
      hσ.operatorTrace_eq_one]

private lemma threePartyTensorOp_add_mid {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (b₁ b₂ : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) :
    threePartyTensorOp (1 : H_A →L[ℂ] H_A) (b₁ + b₂) (1 : H_C →L[ℂ] H_C) =
      threePartyTensorOp (1 : H_A →L[ℂ] H_A) b₁ (1 : H_C →L[ℂ] H_C) +
        threePartyTensorOp (1 : H_A →L[ℂ] H_A) b₂ (1 : H_C →L[ℂ] H_C) := by
  ext x
  simp only [threePartyTensorOp_def, ContinuousLinearMap.comp_apply,
    HilbertTensor.mapL_add_left, HilbertTensor.mapL_add_right,
    add_apply, map_add]

private lemma threePartyTensorOp_zero_mid {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] :
    threePartyTensorOp (1 : H_A →L[ℂ] H_A)
      (0 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) (1 : H_C →L[ℂ] H_C) = 0 := by
  ext x
  simp only [threePartyTensorOp_def, ContinuousLinearMap.comp_apply,
    HilbertTensor.mapL_zero_left, HilbertTensor.mapL_zero_right,
    zero_apply, map_zero]

private lemma threePartyTensorOp_smul_mid {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (r : ℂ) (b : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) :
    threePartyTensorOp (1 : H_A →L[ℂ] H_A) (r • b) (1 : H_C →L[ℂ] H_C) =
      r • threePartyTensorOp (1 : H_A →L[ℂ] H_A) b (1 : H_C →L[ℂ] H_C) := by
  ext x
  simp only [threePartyTensorOp_def, ContinuousLinearMap.comp_apply,
    HilbertTensor.mapL_smul_left, HilbertTensor.mapL_smul_right,
    smul_apply, map_smul]

private def threePartyMiddleStarAlgHom {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace H_C] :
    (HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) →⋆ₐ[ℂ]
      (HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA) (HilbertTensor ℂ H_BC H_C) →L[ℂ]
        HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA) (HilbertTensor ℂ H_BC H_C)) where
  toFun b := threePartyTensorOp 1 b 1
  map_one' := threePartyTensorOp_one
  map_mul' b₁ b₂ := by
    have h := threePartyTensorOp_mul (1 : H_A →L[ℂ] H_A) 1 b₁ b₂ (1 : H_C →L[ℂ] H_C) 1
    rwa [mul_one, mul_one] at h
  map_zero' := threePartyTensorOp_zero_mid
  map_add' := threePartyTensorOp_add_mid
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      threePartyTensorOp_smul_mid, threePartyTensorOp_one]
  map_star' b := by
    rw [threePartyTensorOp_star, star_one, star_one]

private lemma threePartyMiddleStarAlgHom_apply {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    (b : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) :
    threePartyMiddleStarAlgHom (H_A := H_A) (H_C := H_C) b = threePartyTensorOp 1 b 1 := rfl

private lemma hom_ext_four {E₁ E₂ F₁ F₂ M : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [NormedAddCommGroup M] [NormedSpace ℂ M]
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

private lemma threePartyTensorOp_left {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] (a : H_A →L[ℂ] H_A) :
    threePartyTensorOp a (1 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)
      (1 : H_C →L[ℂ] H_C) = HilbertTensor.mapL (HilbertTensor.mapL a 1) 1 := by
  rw [← HilbertTensor.mapL_one_one (𝕜 := ℂ) (E := H_BA) (F := H_BC), threePartyTensorOp_mapL,
    HilbertTensor.mapL_one_one]

private lemma threePartyTensorOp_right {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] (c : H_C →L[ℂ] H_C) :
    threePartyTensorOp (1 : H_A →L[ℂ] H_A)
      (1 : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) c =
      HilbertTensor.mapL 1 (HilbertTensor.mapL 1 c) := by
  rw [← HilbertTensor.mapL_one_one (𝕜 := ℂ) (E := H_BA) (F := H_BC), threePartyTensorOp_mapL,
    HilbertTensor.mapL_one_one]

private lemma adjoin_eq_toVonNeumannAlgebraOfFiniteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    VonNeumannAlgebra.adjoin (S : Set (H →L[ℂ] H)) =
      have : FiniteDimensional ℂ (H →L[ℂ] H) := finiteDimensional_clm
      have : FiniteDimensional ℂ S := finiteDimensional_starSubalgebra S
      S.toVonNeumannAlgebraOfFiniteDimensional := by
  have : FiniteDimensional ℂ (H →L[ℂ] H) := finiteDimensional_clm
  have : FiniteDimensional ℂ S := finiteDimensional_starSubalgebra S
  exact le_antisymm
    (VonNeumannAlgebra.adjoin_le_iff.mpr fun _ hx ↦
      S.mem_toVonNeumannAlgebraOfFiniteDimensional.mpr hx)
    (fun _ hx ↦ VonNeumannAlgebra.subset_adjoin _
      (S.mem_toVonNeumannAlgebraOfFiniteDimensional.mp hx))

private lemma coe_spatialVNAlgTensor_of_finiteDimensional {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [FiniteDimensional ℂ H₂]
    (B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)) (B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)) :
    (spatialVNAlgTensor B₁ B₂ : Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)) =
      (StarAlgebra.adjoin ℂ {HilbertTensor.mapL b₁ b₂ | (b₁ ∈ B₁) (b₂ ∈ B₂)} :
        Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)) := by
  have : FiniteDimensional ℂ (H₁ →L[ℂ] H₁) := finiteDimensional_clm
  have : FiniteDimensional ℂ (H₂ →L[ℂ] H₂) := finiteDimensional_clm
  have : FiniteDimensional ℂ B₁ := finiteDimensional_starSubalgebra B₁
  have : FiniteDimensional ℂ B₂ := finiteDimensional_starSubalgebra B₂
  rw [spatialVNAlgTensor_def, adjoin_eq_toVonNeumannAlgebraOfFiniteDimensional B₁,
    adjoin_eq_toVonNeumannAlgebraOfFiniteDimensional B₂,
    VonNeumannAlgebra.coe_tensor_eq_starAlgebra_adjoin_of_finiteDimensional]
  congr 1

private lemma commute_mapL_left_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (a : E →L[ℂ] E) (b : F →L[ℂ] F) :
    Commute (HilbertTensor.mapL a 1) (HilbertTensor.mapL 1 b) := by
  rw [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
    mul_one, one_mul, one_mul, mul_one]

private lemma commute_map_includeLeft_includeRight {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (S : StarSubalgebra ℂ (E →L[ℂ] E)) (T : StarSubalgebra ℂ (F →L[ℂ] F)) :
    ∀ u ∈ S.map (HilbertTensor.includeLeftStarAlgHom ℂ E F),
      ∀ v ∈ T.map (HilbertTensor.includeRightStarAlgHom ℂ E F), Commute u v := by
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
  simpa [HilbertTensor.includeLeftStarAlgHom_apply, HilbertTensor.includeRightStarAlgHom_apply,
    ContinuousLinearMap.one_def] using commute_mapL_left_right a b

private lemma isPOVM_mapL_one_right {E F α : Type*} [Fintype α] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {P : α → E →L[ℂ] E} (hP : IsPOVM P) :
    IsPOVM (fun a ↦ HilbertTensor.mapL (P a) (1 : F →L[ℂ] F)) := by
  simpa [HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def] using
    hP.map_starAlgHom (HilbertTensor.includeLeftStarAlgHom ℂ E F)

private lemma isPOVM_mapL_one_left {E F α : Type*} [Fintype α] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Q : α → F →L[ℂ] F} (hQ : IsPOVM Q) :
    IsPOVM (fun b ↦ HilbertTensor.mapL (1 : E →L[ℂ] E) (Q b)) := by
  simpa [HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def] using
    hQ.map_starAlgHom (HilbertTensor.includeRightStarAlgHom ℂ E F)

end Helpers

section TsirelsonFinite

/-- Finite-dimensional Scholz–Werner / Tsirelson spatial decomposition into `EuclideanSpace ℂ`
factors at universe level `0`. -/
theorem tsirelson_finite_embedding_fin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (F G : StarSubalgebra ℂ (H →L[ℂ] H)) (hcomm : ∀ f ∈ F, ∀ g ∈ G, Commute f g) :
    ∃ (dF dG : ℕ)
      (W : H →ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin dF)) (EuclideanSpace ℂ (Fin dG)))
      (πF : F →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin dF) →L[ℂ] EuclideanSpace ℂ (Fin dF)))
      (πG : G →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin dG) →L[ℂ] EuclideanSpace ℂ (Fin dG))),
      Function.Injective πF ∧ Function.Injective πG ∧
      (∀ (f : F) (ξ : H), W (f.1 ξ) = HilbertTensor.mapL (πF f) 1 (W ξ)) ∧
      (∀ (g : G) (ξ : H), W (g.1 ξ) = HilbertTensor.mapL 1 (πG g) (W ξ)) ∧
      (∀ f : F, W.toContinuousLinearMap.adjoint ∘L
        HilbertTensor.mapL (πF f) 1 ∘L W.toContinuousLinearMap = f.1) ∧
      (∀ g : G, W.toContinuousLinearMap.adjoint ∘L
        HilbertTensor.mapL 1 (πG g) ∘L W.toContinuousLinearMap = g.1) ∧
      (Nontrivial H → 0 < dF ∧ 0 < dG) :=
  VonNeumannAlgebra.exists_commuting_starSubalgebra_tensor_embedding F G hcomm

/-- Universe-polymorphic finite-dimensional Scholz–Werner / Tsirelson spatial decomposition into
lifted Euclidean Hilbert spaces `EuclideanSpace ℂ (ULift.{w} (Fin d))`. -/
theorem tsirelson_finite_embedding.{u, w} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (F G : StarSubalgebra ℂ (H →L[ℂ] H)) (hcomm : ∀ f ∈ F, ∀ g ∈ G, Commute f g) :
    ∃ (dF dG : ℕ)
      (W : H →ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (ULift.{w} (Fin dF)))
        (EuclideanSpace ℂ (ULift.{w} (Fin dG))))
      (πF : F →⋆ₐ[ℂ] (EuclideanSpace ℂ (ULift.{w} (Fin dF)) →L[ℂ]
        EuclideanSpace ℂ (ULift.{w} (Fin dF))))
      (πG : G →⋆ₐ[ℂ] (EuclideanSpace ℂ (ULift.{w} (Fin dG)) →L[ℂ]
        EuclideanSpace ℂ (ULift.{w} (Fin dG)))),
      Function.Injective πF ∧ Function.Injective πG ∧
      (∀ (f : F) (ξ : H), W (f.1 ξ) = HilbertTensor.mapL (πF f) 1 (W ξ)) ∧
      (∀ (g : G) (ξ : H), W (g.1 ξ) = HilbertTensor.mapL 1 (πG g) (W ξ)) ∧
      (∀ f : F, W.toContinuousLinearMap.adjoint ∘L
        HilbertTensor.mapL (πF f) 1 ∘L W.toContinuousLinearMap = f.1) ∧
      (∀ g : G, W.toContinuousLinearMap.adjoint ∘L
        HilbertTensor.mapL 1 (πG g) ∘L W.toContinuousLinearMap = g.1) ∧
      (Nontrivial H → 0 < dF ∧ 0 < dG) := by
  obtain ⟨dF, dG, W₀, πF₀, πG₀, hinjF₀, hinjG₀, hWF₀, hWG₀, _, _, hpos⟩ :=
    tsirelson_finite_embedding_fin F G hcomm
  let eF : EuclideanSpace ℂ (Fin dF) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ULift.{w} (Fin dF)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.ulift (α := Fin dF)).symm
  let eG : EuclideanSpace ℂ (Fin dG) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ULift.{w} (Fin dG)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.ulift (α := Fin dG)).symm
  let U := HilbertTensor.congrIsometry eF eG
  let W := U.toLinearIsometry.comp W₀
  let πF : F →⋆ₐ[ℂ] _ := (conjStarAlgEquiv eF).toStarAlgHom.comp πF₀
  let πG : G →⋆ₐ[ℂ] _ := (conjStarAlgEquiv eG).toStarAlgHom.comp πG₀
  have hWF : ∀ (f : F) (ξ : H), W (f.1 ξ) = HilbertTensor.mapL (πF f) 1 (W ξ) := fun f ξ ↦ by
    have h1 : U (W₀ (f.1 ξ)) = U (HilbertTensor.mapL (πF₀ f) 1 (W₀ ξ)) := congrArg U (hWF₀ f ξ)
    have h2 : HilbertTensor.mapL (πF f) (1 : EuclideanSpace ℂ (ULift.{w} (Fin dG)) →L[ℂ] _) =
        conjStarAlgEquiv U (HilbertTensor.mapL (πF₀ f) 1) := by
      have h1G : (1 : EuclideanSpace ℂ (ULift.{w} (Fin dG)) →L[ℂ] _) =
          conjStarAlgEquiv eG 1 := (map_one (conjStarAlgEquiv eG)).symm
      rw [h1G]
      exact mapL_conjStarAlgEquiv eF eG (πF₀ f) 1
    change U (W₀ (f.1 ξ)) = HilbertTensor.mapL (πF f) 1 (U (W₀ ξ))
    rw [h1, h2, conjStarAlgEquiv_apply, U.symm_apply_apply]
  have hWG : ∀ (g : G) (ξ : H), W (g.1 ξ) = HilbertTensor.mapL 1 (πG g) (W ξ) := fun g ξ ↦ by
    have h1 : U (W₀ (g.1 ξ)) = U (HilbertTensor.mapL 1 (πG₀ g) (W₀ ξ)) := congrArg U (hWG₀ g ξ)
    have h2 : HilbertTensor.mapL (1 : EuclideanSpace ℂ (ULift.{w} (Fin dF)) →L[ℂ] _) (πG g) =
        conjStarAlgEquiv U (HilbertTensor.mapL 1 (πG₀ g)) := by
      have h1F : (1 : EuclideanSpace ℂ (ULift.{w} (Fin dF)) →L[ℂ] _) =
          conjStarAlgEquiv eF 1 := (map_one (conjStarAlgEquiv eF)).symm
      rw [h1F]
      exact mapL_conjStarAlgEquiv eF eG 1 (πG₀ g)
    change U (W₀ (g.1 ξ)) = HilbertTensor.mapL 1 (πG g) (U (W₀ ξ))
    rw [h1, h2, conjStarAlgEquiv_apply, U.symm_apply_apply]
  refine ⟨dF, dG, W, πF, πG, (conjStarAlgEquiv eF).injective.comp hinjF₀,
    (conjStarAlgEquiv eG).injective.comp hinjG₀, hWF, hWG, fun f ↦ ?_, fun g ↦ ?_, hpos⟩
  · ext ξ; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, ← hWF f ξ]
    exact DFunLike.congr_fun (adjoint_comp_self_of_linearIsometry W) (f.1 ξ)
  · ext ξ; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, ← hWG g ξ]
    exact DFunLike.congr_fun (adjoint_comp_self_of_linearIsometry W) (g.1 ξ)

/-- Sharpness counterexample to the reversed-adjoint inclusion: on `EuclideanSpace ℂ (Fin 3)`,
the mutually commuting diagonal `⋆`-subalgebras
`F = G = VonNeumannAlgebra.diagThreeStarSubalgebra` admit no linear isometry
`W : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] HilbertTensor ℂ H_F H_G` such that
`W ∘L f ∘L W.adjoint ∈ B(H_F) ⊗ 1` and `W ∘L g ∘L W.adjoint ∈ 1 ⊗ B(H_G)`. -/
theorem not_exists_reversed_conj_tsirelson_finite {H_F H_G : Type*} [NormedAddCommGroup H_F]
    [InnerProductSpace ℂ H_F] [NormedAddCommGroup H_G] [InnerProductSpace ℂ H_G]
    [CompleteSpace H_G] :
    (∀ f ∈ VonNeumannAlgebra.diagThreeStarSubalgebra,
      ∀ g ∈ VonNeumannAlgebra.diagThreeStarSubalgebra, Commute f g) ∧
    ¬ ∃ W : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] HilbertTensor ℂ H_F H_G,
      (∀ f ∈ VonNeumannAlgebra.diagThreeStarSubalgebra, ∃ f' : H_F →L[ℂ] H_F,
        W.toContinuousLinearMap ∘L f ∘L W.toContinuousLinearMap.adjoint =
          HilbertTensor.mapL f' 1) ∧
      (∀ g ∈ VonNeumannAlgebra.diagThreeStarSubalgebra, ∃ g' : H_G →L[ℂ] H_G,
        W.toContinuousLinearMap ∘L g ∘L W.toContinuousLinearMap.adjoint =
          HilbertTensor.mapL 1 g') :=
  ⟨fun _ hf _ hg ↦ VonNeumannAlgebra.commute_of_mem_diagThreeStarSubalgebra hf hg,
   VonNeumannAlgebra.not_exists_reversed_conj_tensor_embedding_fin_three⟩

end TsirelsonFinite

/-! ### 2. Finite-Dimensional GNS and Bilocal Model Equivalences -/

section FiniteDimGNS

/-- The GNS Hilbert space of any state on a finite-dimensional unital $C^*$-algebra is
finite-dimensional. -/
theorem finiteDimensional_gns {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [FiniteDimensional ℂ D] (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D) :
    FiniteDimensional ℂ (stateToPositiveLinearMap ρ hρ).GNS := by
  let ω := stateToPositiveLinearMap ρ hρ
  have _ := LinearMap.finiteDimensional_range ω.toGNS.toLinearMap
  have htop : LinearMap.range ω.toGNS.toLinearMap = ⊤ := Submodule.eq_top_iff'.mpr fun v ↦
    (Submodule.isClosed_of_finiteDimensional _).closure_subset (by
      change v ∈ closure (Set.range ω.toGNS); rw [ω.denseRange_toGNS.closure_range]; trivial)
  exact (LinearEquiv.ofTop _ htop).finiteDimensional

/-- Restricting a state `ρ ∈ TauCeti.stateSpace D` to a closed finite-dimensional `⋆`-subalgebra
`S : StarSubalgebra ℂ D` produces a finite-dimensional GNS Hilbert space. -/
theorem finiteDimensional_gns_of_finiteDimensional {D : Type*} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] (S : StarSubalgebra ℂ D) [IsClosed (S : Set D)] [FiniteDimensional ℂ S]
    (ρ : WeakDual ℂ D) (hρ : ρ ∈ TauCeti.stateSpace D) :
    FiniteDimensional ℂ
      (stateToPositiveLinearMap (TauCeti.pullbackFunctional S S.subtype ρ)
        (TauCeti.mapsTo_pullbackFunctional_stateSpace S.subtype hρ)).GNS :=
  finiteDimensional_gns (TauCeti.pullbackFunctional S S.subtype ρ)
    (TauCeti.mapsTo_pullbackFunctional_stateSpace S.subtype hρ)

end FiniteDimGNS

section FiniteDimBridges

universe uX uY uZ uA uB uC w

variable {X : Type uX} {Y : Type uY} {Z : Type uZ}
  {A : Type uA} {B : Type uB} {C : Type uC} [Fintype A] [Fintype B] [Fintype C]

private lemma threePartyTensorOp_split {H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (a : H_A →L[ℂ] H_A)
    (b : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)
    (c : H_C →L[ℂ] H_C) :
    threePartyTensorOp a b c =
      threePartyTensorOp a 1 1 * threePartyTensorOp 1 b 1 * threePartyTensorOp 1 1 c := by
  rw [← threePartyTensorOp_mul, ← threePartyTensorOp_mul, mul_one, one_mul, one_mul, mul_one,
    mul_one, one_mul]

private lemma comp_threeParty_of_intertwines {E₁ E₂ H_A H_BA H_BC H_C : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (W : HilbertTensor ℂ E₁ E₂ →L[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA) (HilbertTensor ℂ H_BC H_C))
    (ea : E₁ →L[ℂ] E₁) (eb : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂) (ec : E₂ →L[ℂ] E₂)
    (ea' : H_A →L[ℂ] H_A) (eb' : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)
    (ec' : H_C →L[ℂ] H_C)
    (hA : W ∘L HilbertTensor.mapL ea 1 = threePartyTensorOp ea' 1 1 ∘L W)
    (hB : W ∘L eb = threePartyTensorOp 1 eb' 1 ∘L W)
    (hC : W ∘L HilbertTensor.mapL 1 ec = threePartyTensorOp 1 1 ec' ∘L W) :
    W ∘L (HilbertTensor.mapL ea 1 * eb * HilbertTensor.mapL 1 ec) =
      threePartyTensorOp ea' eb' ec' ∘L W := by
  rw [threePartyTensorOp_split]
  simp only [ContinuousLinearMap.mul_def]
  calc W ∘L ((HilbertTensor.mapL ea 1 ∘L eb) ∘L HilbertTensor.mapL 1 ec)
    _ = ((W ∘L HilbertTensor.mapL ea 1) ∘L eb) ∘L HilbertTensor.mapL 1 ec := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = ((threePartyTensorOp ea' 1 1 ∘L W) ∘L eb) ∘L HilbertTensor.mapL 1 ec := by
      rw [hA]
    _ = threePartyTensorOp ea' 1 1 ∘L ((W ∘L eb) ∘L HilbertTensor.mapL 1 ec) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = threePartyTensorOp ea' 1 1 ∘L
        ((threePartyTensorOp 1 eb' 1 ∘L W) ∘L HilbertTensor.mapL 1 ec) := by
      rw [hB]
    _ = threePartyTensorOp ea' 1 1 ∘L
        threePartyTensorOp 1 eb' 1 ∘L (W ∘L HilbertTensor.mapL 1 ec) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = threePartyTensorOp ea' 1 1 ∘L
        threePartyTensorOp 1 eb' 1 ∘L (threePartyTensorOp 1 1 ec' ∘L W) := by
      rw [hC]
    _ = ((threePartyTensorOp ea' 1 1 ∘L threePartyTensorOp 1 eb' 1) ∘L
        threePartyTensorOp 1 1 ec') ∘L W := by
      simp only [ContinuousLinearMap.comp_assoc]

private lemma finiteDimMixed_trace_conj_aux {H_ABA H_BCC H_A H_BA H_BC H_C : Type w}
    [NormedAddCommGroup H_ABA] [InnerProductSpace ℂ H_ABA] [CompleteSpace H_ABA]
    [FiniteDimensional ℂ H_ABA] [NormedAddCommGroup H_BCC] [InnerProductSpace ℂ H_BCC]
    [CompleteSpace H_BCC] [FiniteDimensional ℂ H_BCC] [NormedAddCommGroup H_A]
    [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A] [NormedAddCommGroup H_BA]
    [InnerProductSpace ℂ H_BA] [FiniteDimensional ℂ H_BA] [NormedAddCommGroup H_BC]
    [InnerProductSpace ℂ H_BC] [FiniteDimensional ℂ H_BC] [NormedAddCommGroup H_C]
    [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    (WA : H_ABA →ₗᵢ[ℂ] HilbertTensor ℂ H_A H_BA)
    (WC : H_BCC →ₗᵢ[ℂ] HilbertTensor ℂ H_BC H_C)
    (σ_ABA : H_ABA →L[ℂ] H_ABA) (σ_BCC : H_BCC →L[ℂ] H_BCC)
    (ea : H_ABA →L[ℂ] H_ABA)
    (eb : HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC)
    (ec : H_BCC →L[ℂ] H_BCC) (ea' : H_A →L[ℂ] H_A)
    (eb' : HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC) (ec' : H_C →L[ℂ] H_C)
    (hWA_A : WA.toContinuousLinearMap ∘L ea =
      HilbertTensor.mapL ea' (1 : H_BA →L[ℂ] H_BA) ∘L WA.toContinuousLinearMap)
    (hEB_inter : HilbertTensor.mapL WA.toContinuousLinearMap WC.toContinuousLinearMap ∘L eb =
      threePartyTensorOp 1 eb' 1 ∘L
        HilbertTensor.mapL WA.toContinuousLinearMap WC.toContinuousLinearMap)
    (hWC_C : WC.toContinuousLinearMap ∘L ec =
      HilbertTensor.mapL (1 : H_BC →L[ℂ] H_BC) ec' ∘L WC.toContinuousLinearMap) :
    (HilbertTensor.mapL σ_ABA σ_BCC *
        (HilbertTensor.mapL ea 1 * eb * HilbertTensor.mapL 1 ec)).operatorTrace =
      (HilbertTensor.mapL (WA.toContinuousLinearMap ∘L σ_ABA ∘L WA.toContinuousLinearMap.adjoint)
          (WC.toContinuousLinearMap ∘L σ_BCC ∘L WC.toContinuousLinearMap.adjoint) *
        threePartyTensorOp ea' eb' ec').operatorTrace := by
  let W_mid := HilbertTensor.mapL WA.toContinuousLinearMap WC.toContinuousLinearMap
  have hW_mid_adj : W_mid.adjoint ∘L W_mid = 1 := by
    rw [HilbertTensor.adjoint_mapL, ← HilbertTensor.mapL_comp,
      adjoint_comp_self_of_linearIsometry WA, adjoint_comp_self_of_linearIsometry WC,
      HilbertTensor.mapL_one_one]
  have hσ_mid : HilbertTensor.mapL
        (WA.toContinuousLinearMap ∘L σ_ABA ∘L WA.toContinuousLinearMap.adjoint)
        (WC.toContinuousLinearMap ∘L σ_BCC ∘L WC.toContinuousLinearMap.adjoint) =
      W_mid ∘L HilbertTensor.mapL σ_ABA σ_BCC ∘L W_mid.adjoint := by
    rw [HilbertTensor.adjoint_mapL, ← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp]
  have hA_inter : W_mid ∘L HilbertTensor.mapL ea 1 =
      threePartyTensorOp ea' 1 1 ∘L W_mid := by
    have hL : W_mid ∘L HilbertTensor.mapL ea (1 : H_BCC →L[ℂ] H_BCC) =
        HilbertTensor.mapL (WA.toContinuousLinearMap ∘L ea)
          (WC.toContinuousLinearMap ∘L (1 : H_BCC →L[ℂ] H_BCC)) :=
      (HilbertTensor.mapL_comp WA.toContinuousLinearMap ea WC.toContinuousLinearMap
        (1 : H_BCC →L[ℂ] H_BCC)).symm
    have hR : HilbertTensor.mapL (HilbertTensor.mapL ea' (1 : H_BA →L[ℂ] H_BA))
          (1 : HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC H_C) ∘L W_mid =
        HilbertTensor.mapL (HilbertTensor.mapL ea' 1 ∘L WA.toContinuousLinearMap)
          ((1 : HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC H_C) ∘L
            WC.toContinuousLinearMap) :=
      (HilbertTensor.mapL_comp _ WA.toContinuousLinearMap _ WC.toContinuousLinearMap).symm
    rw [threePartyTensorOp_left, hL, hR, hWA_A]
    simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
  have hC_inter : W_mid ∘L HilbertTensor.mapL 1 ec =
      threePartyTensorOp 1 1 ec' ∘L W_mid := by
    have hL : W_mid ∘L HilbertTensor.mapL (1 : H_ABA →L[ℂ] H_ABA) ec =
        HilbertTensor.mapL (WA.toContinuousLinearMap ∘L (1 : H_ABA →L[ℂ] H_ABA))
          (WC.toContinuousLinearMap ∘L ec) :=
      (HilbertTensor.mapL_comp WA.toContinuousLinearMap (1 : H_ABA →L[ℂ] H_ABA)
        WC.toContinuousLinearMap ec).symm
    have hR : HilbertTensor.mapL (1 : HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ H_A H_BA)
          (HilbertTensor.mapL (1 : H_BC →L[ℂ] H_BC) ec') ∘L W_mid =
        HilbertTensor.mapL ((1 : HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ H_A H_BA) ∘L
            WA.toContinuousLinearMap)
          (HilbertTensor.mapL (1 : H_BC →L[ℂ] H_BC) ec' ∘L WC.toContinuousLinearMap) :=
      (HilbertTensor.mapL_comp _ WA.toContinuousLinearMap _ WC.toContinuousLinearMap).symm
    rw [threePartyTensorOp_right, hL, hR, hWC_C]
    simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
  have hABC_inter : W_mid ∘L (HilbertTensor.mapL ea 1 * eb * HilbertTensor.mapL 1 ec) =
      threePartyTensorOp ea' eb' ec' ∘L W_mid :=
    comp_threeParty_of_intertwines W_mid ea eb ec ea' eb' ec' hA_inter hEB_inter hC_inter
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_ABA H_BCC) :=
    finiteDimensional_hilbertTensor (E := H_ABA) (F := H_BCC)
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_A H_BA) :=
    finiteDimensional_hilbertTensor (E := H_A) (F := H_BA)
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_BC H_C) :=
    finiteDimensional_hilbertTensor (E := H_BC) (F := H_C)
  have : FiniteDimensional ℂ
      (HilbertTensor ℂ (HilbertTensor ℂ H_A H_BA) (HilbertTensor ℂ H_BC H_C)) :=
    finiteDimensional_hilbertTensor
  rw [hσ_mid]
  exact (operatorTrace_isometry_mul W_mid hW_mid_adj (HilbertTensor.mapL σ_ABA σ_BCC)
    (HilbertTensor.mapL ea 1 * eb * HilbertTensor.mapL 1 ec)
    (threePartyTensorOp ea' eb' ec') hABC_inter).symm

private lemma finiteDimMixed_trace_conj {H_ABA H_BCC H_A H_BA H_BC H_C : Type w}
    [NormedAddCommGroup H_ABA] [InnerProductSpace ℂ H_ABA] [CompleteSpace H_ABA]
    [FiniteDimensional ℂ H_ABA] [NormedAddCommGroup H_BCC] [InnerProductSpace ℂ H_BCC]
    [CompleteSpace H_BCC] [FiniteDimensional ℂ H_BCC] [NormedAddCommGroup H_A]
    [InnerProductSpace ℂ H_A] [CompleteSpace H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_BA] [InnerProductSpace ℂ H_BA] [CompleteSpace H_BA]
    [FiniteDimensional ℂ H_BA] [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC]
    [CompleteSpace H_BC] [FiniteDimensional ℂ H_BC] [NormedAddCommGroup H_C]
    [InnerProductSpace ℂ H_C] [CompleteSpace H_C] [FiniteDimensional ℂ H_C]
    {calA calBA : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA)}
    {calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)}
    (WA : H_ABA →ₗᵢ[ℂ] HilbertTensor ℂ H_A H_BA)
    (WC : H_BCC →ₗᵢ[ℂ] HilbertTensor ℂ H_BC H_C)
    (πA : calA →⋆ₐ[ℂ] (H_A →L[ℂ] H_A)) (πBA : calBA →⋆ₐ[ℂ] (H_BA →L[ℂ] H_BA))
    (πBC : calBC →⋆ₐ[ℂ] (H_BC →L[ℂ] H_BC)) (πC : calC →⋆ₐ[ℂ] (H_C →L[ℂ] H_C))
    (hWA_A : ∀ (f : calA) (ξ : H_ABA), WA (f.1 ξ) = HilbertTensor.mapL (πA f) 1 (WA ξ))
    (hWA_BA : ∀ (g : calBA) (ξ : H_ABA), WA (g.1 ξ) = HilbertTensor.mapL 1 (πBA g) (WA ξ))
    (hWC_BC : ∀ (f : calBC) (ξ : H_BCC), WC (f.1 ξ) = HilbertTensor.mapL (πBC f) 1 (WC ξ))
    (hWC_C : ∀ (g : calC) (ξ : H_BCC), WC (g.1 ξ) = HilbertTensor.mapL 1 (πC g) (WC ξ))
    (σ_ABA : H_ABA →L[ℂ] H_ABA) (σ_BCC : H_BCC →L[ℂ] H_BCC)
    {ea : H_ABA →L[ℂ] H_ABA} (hea : ea ∈ calA) {ec : H_BCC →L[ℂ] H_BCC} (hec : ec ∈ calC)
    {eb : HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC}
    (heb : eb ∈ StarAlgebra.adjoin ℂ {HilbertTensor.mapL bA bC | (bA ∈ calBA) (bC ∈ calBC)}) :
    (HilbertTensor.mapL σ_ABA σ_BCC *
        (HilbertTensor.mapL ea 1 * eb * HilbertTensor.mapL 1 ec)).operatorTrace =
      (HilbertTensor.mapL (WA.toContinuousLinearMap ∘L σ_ABA ∘L WA.toContinuousLinearMap.adjoint)
          (WC.toContinuousLinearMap ∘L σ_BCC ∘L WC.toContinuousLinearMap.adjoint) *
        threePartyTensorOp (πA ⟨ea, hea⟩)
          (VonNeumannAlgebra.spatialTensorStarAlgHom πBA πBC ⟨eb, heb⟩)
          (πC ⟨ec, hec⟩)).operatorTrace := by
  let W_mid := HilbertTensor.mapL WA.toContinuousLinearMap WC.toContinuousLinearMap
  let Φ := VonNeumannAlgebra.spatialTensorStarAlgHom πBA πBC
  have hEB_inter : W_mid ∘L eb = threePartyTensorOp 1 (Φ ⟨eb, heb⟩) 1 ∘L W_mid := by
    have hcomp := VonNeumannAlgebra.comp_adjoin_mapL_eq_of_forall_mapL W_mid
      ((threePartyMiddleStarAlgHom (H_A := H_A) (H_C := H_C)).comp Φ)
      (fun bA hbA bC hbC ↦ by
        rw [StarAlgHom.comp_apply]
        change W_mid ∘L HilbertTensor.mapL bA bC =
          threePartyMiddleStarAlgHom (H_A := H_A) (H_C := H_C)
            (Φ ⟨HilbertTensor.mapL bA bC, VonNeumannAlgebra.mem_adjoin_mapL hbA hbC⟩) ∘L W_mid
        rw [threePartyMiddleStarAlgHom_apply,
          VonNeumannAlgebra.spatialTensorStarAlgHom_apply_mapL πBA πBC hbA hbC,
          threePartyTensorOp_mapL, ← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp]
        congr 1
        · exact ContinuousLinearMap.ext fun ξ ↦ hWA_BA ⟨bA, hbA⟩ ξ
        · exact ContinuousLinearMap.ext fun ξ ↦ hWC_BC ⟨bC, hbC⟩ ξ)
      ⟨eb, heb⟩
    rwa [StarAlgHom.comp_apply, threePartyMiddleStarAlgHom_apply] at hcomp
  exact finiteDimMixed_trace_conj_aux WA WC σ_ABA σ_BCC ea eb ec
    (πA ⟨ea, hea⟩) (Φ ⟨eb, heb⟩) (πC ⟨ec, hec⟩)
    (ContinuousLinearMap.ext fun ξ ↦ hWA_A ⟨ea, hea⟩ ξ) hEB_inter
    (ContinuousLinearMap.ext fun ξ ↦ hWC_C ⟨ec, hec⟩ ξ)

private lemma isPOVM_map_subalgebra_starAlgHom {H E α : Type*} [Fintype α]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (π : S →⋆ₐ[ℂ] (E →L[ℂ] E))
    {P : α → H →L[ℂ] H} (hP : IsSubalgebraPOVM (S : Set (H →L[ℂ] H)) P) :
    IsPOVM (fun a ↦ π ⟨P a, hP.mem a⟩) := by
  have hS : IsClosed (S : Set (H →L[ℂ] H)) := isClosed_starSubalgebra_of_finiteDimensional S
  let SR : StarSubalgebra ℝ (H →L[ℂ] H) :=
    { S.toSubalgebra.restrictScalars ℝ with star_mem' := S.star_mem' }
  have : IsClosed (SR : Set (H →L[ℂ] H)) := hS
  have : ContinuousFunctionalCalculus ℝ SR (fun u : SR ↦ IsSelfAdjoint (u : H →L[ℂ] H)) :=
    SR.continuousFunctionalCalculus
  refine (isPOVM_iff _).mpr ⟨fun a ↦ ?_, ?_⟩
  · let sR : SR := cfc Real.sqrt (⟨P a, hP.mem a⟩ : SR)
    have hcont : ContinuousOn Real.sqrt (spectrum ℝ (P a)) := Real.continuous_sqrt.continuousOn
    have hst : star (cfc Real.sqrt (P a)) = cfc Real.sqrt (P a) := by
      rw [← cfc_star]; exact cfc_congr fun _ _ ↦ star_trivial _
    let s : S := ⟨sR.1, sR.2⟩
    have hsq : star s * s = ⟨P a, hP.mem a⟩ := Subtype.ext <| by
      change star (sR : H →L[ℂ] H) * (sR : H →L[ℂ] H) = P a
      rw [SR.coe_cfc (𝕜 := ℝ) (q := IsSelfAdjoint) Real.sqrt _, hst,
        ← cfc_mul Real.sqrt Real.sqrt (P a) hcont hcont]
      exact (cfc_congr fun t ht ↦ Real.mul_self_sqrt
        (spectrum_nonneg_of_nonneg (hP.isPOVM.nonneg a) ht)).trans
        (cfc_id' ℝ (P a) (hP.isPOVM.nonneg a).isSelfAdjoint)
    rw [← hsq, map_mul, map_star]; exact star_mul_self_nonneg _
  · have hsum : (∑ a : α, (⟨P a, hP.mem a⟩ : S)) = 1 :=
      Subtype.ext (by simpa using hP.isPOVM.sum_eq_one)
    rw [← map_sum π, hsum, map_one]

private lemma isFiniteDimBilocalTensorCorrelation_mk.{uX', uY', uZ', uA', uB', uC', w'}
    {X' : Type uX'} {Y' : Type uY'} {Z' : Type uZ'}
    {A' : Type uA'} {B' : Type uB'} {C' : Type uC'}
    [Fintype A'] [Fintype B'] [Fintype C'] {p : X' → Y' → Z' → A' → B' → C' → ℝ}
    (H_A H_BA H_BC H_C : Type w') [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [CompleteSpace H_A] [FiniteDimensional ℂ H_A] [NormedAddCommGroup H_BA]
    [InnerProductSpace ℂ H_BA] [CompleteSpace H_BA] [FiniteDimensional ℂ H_BA]
    [NormedAddCommGroup H_BC] [InnerProductSpace ℂ H_BC] [CompleteSpace H_BC]
    [FiniteDimensional ℂ H_BC] [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    [CompleteSpace H_C] [FiniteDimensional ℂ H_C]
    (EA : X' → A' → H_A →L[ℂ] H_A)
    (EB : Y' → B' → HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)
    (EC : Z' → C' → H_C →L[ℂ] H_C)
    (σ_ABA : HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ H_A H_BA)
    (σ_BCC : HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC H_C)
    (h : IsBilocalTensorRealization p EA EB EC σ_ABA σ_BCC) :
    IsFiniteDimBilocalTensorCorrelation.{uX', uY', uZ', uA', uB', uC', w'} p :=
  (isFiniteDimBilocalTensorCorrelation_iff p).mpr
    ⟨H_A, H_BA, H_BC, H_C, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      EA, EB, EC, σ_ABA, σ_BCC, h⟩

private lemma finiteDimMixed_to_tensor_of_realization {p : X → Y → Z → A → B → C → ℝ}
    {H_ABA H_BCC : Type w} [NormedAddCommGroup H_ABA] [InnerProductSpace ℂ H_ABA]
    [CompleteSpace H_ABA] [FiniteDimensional ℂ H_ABA] [NormedAddCommGroup H_BCC]
    [InnerProductSpace ℂ H_BCC] [CompleteSpace H_BCC] [FiniteDimensional ℂ H_BCC]
    {calA calBA : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA)}
    {calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)}
    {EA : X → A → H_ABA →L[ℂ] H_ABA}
    {EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC}
    {EC : Z → C → H_BCC →L[ℂ] H_BCC} {σ_ABA : H_ABA →L[ℂ] H_ABA} {σ_BCC : H_BCC →L[ℂ] H_BCC}
    (hreal : IsBilocalMixedRealization p calA calBA calBC calC EA EB EC σ_ABA σ_BCC) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨hABA, hBCC, hEA, hEB, hEC, hσA, hσC, hp_eq⟩ :=
    (isBilocalMixedRealization_iff p calA calBA calBC calC EA EB EC σ_ABA σ_BCC).mp hreal
  obtain ⟨dA, dBA, WA, πA, πBA, _, _, hWA_A, hWA_BA, _, _, _⟩ :=
    tsirelson_finite_embedding.{w, w} calA calBA hABA
  obtain ⟨dBC, dC, WC, πBC, πC, _, _, hWC_BC, hWC_C, _, _, _⟩ :=
    tsirelson_finite_embedding.{w, w} calBC calC hBCC
  let H_A := EuclideanSpace ℂ (ULift.{w} (Fin dA))
  let H_BA := EuclideanSpace ℂ (ULift.{w} (Fin dBA))
  let H_BC := EuclideanSpace ℂ (ULift.{w} (Fin dBC))
  let H_C := EuclideanSpace ℂ (ULift.{w} (Fin dC))
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_A H_BA) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_BC H_C) := finiteDimensional_hilbertTensor
  let S_B := StarAlgebra.adjoin ℂ {HilbertTensor.mapL bA bC | (bA ∈ calBA) (bC ∈ calBC)}
  have hmem_adj : ∀ y b, EB y b ∈ S_B := fun y b ↦ by
    have h := (hEB y).mem b; rwa [coe_spatialVNAlgTensor_of_finiteDimensional calBA calBC] at h
  let Φ := VonNeumannAlgebra.spatialTensorStarAlgHom πBA πBC
  let EA' := fun x a ↦ πA ⟨EA x a, (hEA x).mem a⟩
  let EB' := fun y b ↦ Φ ⟨EB y b, hmem_adj y b⟩
  let EC' := fun z c ↦ πC ⟨EC z c, (hEC z).mem c⟩
  let σ_ABA' := WA.toContinuousLinearMap ∘L σ_ABA ∘L WA.toContinuousLinearMap.adjoint
  let σ_BCC' := WC.toContinuousLinearMap ∘L σ_BCC ∘L WC.toContinuousLinearMap.adjoint
  have hEB' : ∀ y, IsSubalgebraPOVM (((⊤ : VonNeumannAlgebra H_BA).tensor
      (⊤ : VonNeumannAlgebra H_BC) : VonNeumannAlgebra (HilbertTensor ℂ H_BA H_BC)) :
      Set (HilbertTensor ℂ H_BA H_BC →L[ℂ] HilbertTensor ℂ H_BA H_BC)) (EB' y) := fun y ↦ by
    refine (isSubalgebraPOVM_iff _ _).mpr ⟨(isPOVM_iff _).mpr ⟨fun b ↦
      VonNeumannAlgebra.spatialTensorStarAlgHom_nonneg πBA πBC ((hEB y).isPOVM.nonneg b), ?_⟩,
      fun b ↦ (VonNeumannAlgebra.top_tensor_top (H₁ := H_BA) (H₂ := H_BC)).symm ▸
        VonNeumannAlgebra.mem_top⟩
    have hsum : (∑ b : B, (⟨EB y b, hmem_adj y b⟩ : S_B)) = 1 :=
      Subtype.ext (by simpa using (hEB y).isPOVM.sum_eq_one)
    rw [← map_sum Φ, hsum, map_one]
  exact isFiniteDimBilocalTensorCorrelation_mk H_A H_BA H_BC H_C EA' EB' EC' σ_ABA' σ_BCC'
    ((isBilocalTensorRealization_iff p EA' EB' EC' σ_ABA' σ_BCC').mpr
      ⟨fun x ↦ isPOVM_map_subalgebra_starAlgHom calA πA (hEA x), hEB',
        fun z ↦ isPOVM_map_subalgebra_starAlgHom calC πC (hEC z),
        isDensityOperator_conj_linearIsometry WA hσA,
        isDensityOperator_conj_linearIsometry WC hσC, fun x y z a b c ↦
          (hp_eq x y z a b c).trans <| finiteDimMixed_trace_conj WA WC πA πBA πBC πC
            hWA_A hWA_BA hWC_BC hWC_C σ_ABA σ_BCC ((hEA x).mem a) ((hEC z).mem c)
            (hmem_adj y b)⟩)

/-- Every finite-dimensional mixed bilocal correlation admits a finite-dimensional bilocal
tensor-product realization. -/
theorem IsFiniteDimBilocalMixedCorrelation.to_tensor {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  rcases (isFiniteDimBilocalMixedCorrelation_iff p).mp hp with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreal⟩
  exact finiteDimMixed_to_tensor_of_realization hreal

/-- Every finite-dimensional bilocal tensor-product correlation admits a finite-dimensional mixed
bilocal realization. -/
theorem IsFiniteDimBilocalTensorCorrelation.to_mixed {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H_A, H_BA, H_BC, H_C, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    EA, EB, EC, σ_ABA, σ_BCC, hreal⟩ := (isFiniteDimBilocalTensorCorrelation_iff p).mp hp
  obtain ⟨hEA, hEB, hEC, hσA, hσC, hp_eq⟩ :=
    (isBilocalTensorRealization_iff p EA EB EC σ_ABA σ_BCC).mp hreal
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_A H_BA) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_BC H_C) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_A H_BA →L[ℂ] HilbertTensor ℂ H_A H_BA) :=
    finiteDimensional_clm
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_BC H_C →L[ℂ] HilbertTensor ℂ H_BC H_C) :=
    finiteDimensional_clm
  let incL1 := HilbertTensor.includeLeftStarAlgHom ℂ H_A H_BA
  let incR1 := HilbertTensor.includeRightStarAlgHom ℂ H_A H_BA
  let incL2 := HilbertTensor.includeLeftStarAlgHom ℂ H_BC H_C
  let incR2 := HilbertTensor.includeRightStarAlgHom ℂ H_BC H_C
  let calA := (⊤ : StarSubalgebra ℂ (H_A →L[ℂ] H_A)).map incL1
  let calBA := (⊤ : StarSubalgebra ℂ (H_BA →L[ℂ] H_BA)).map incR1
  let calBC := (⊤ : StarSubalgebra ℂ (H_BC →L[ℂ] H_BC)).map incL2
  let calC := (⊤ : StarSubalgebra ℂ (H_C →L[ℂ] H_C)).map incR2
  let EA' := fun x a ↦ HilbertTensor.mapL (EA x a) (1 : H_BA →L[ℂ] H_BA)
  let EB' := fun y b ↦ threePartyTensorOp (1 : H_A →L[ℂ] H_A) (EB y b) (1 : H_C →L[ℂ] H_C)
  let EC' := fun z c ↦ HilbertTensor.mapL (1 : H_BC →L[ℂ] H_BC) (EC z c)
  have hEB' : ∀ y, IsSubalgebraPOVM (spatialVNAlgTensor calBA calBC : Set _) (EB' y) := fun y ↦ by
    have hEB_povm : IsPOVM (EB' y) := by
      have h := (hEB y).isPOVM.map_starAlgHom
        (threePartyMiddleStarAlgHom (H_A := H_A) (H_BA := H_BA) (H_BC := H_BC) (H_C := H_C))
      simp only [threePartyMiddleStarAlgHom_apply] at h; exact h
    refine (isSubalgebraPOVM_iff _ _).mpr ⟨hEB_povm, fun b ↦ ?_⟩
    have hmem := (hEB y).mem b
    rw [VonNeumannAlgebra.coe_tensor_eq_starAlgebra_adjoin_of_finiteDimensional] at hmem
    change threePartyTensorOp (1 : H_A →L[ℂ] H_A) (EB y b) (1 : H_C →L[ℂ] H_C) ∈
      spatialVNAlgTensor calBA calBC
    rw [← threePartyMiddleStarAlgHom_apply (H_A := H_A) (H_BA := H_BA)
      (H_BC := H_BC) (H_C := H_C)]
    refine StarAlgebra.adjoin_induction
      (p := fun T _ ↦ threePartyMiddleStarAlgHom (H_A := H_A) (H_BA := H_BA) (H_BC := H_BC)
        (H_C := H_C) T ∈ spatialVNAlgTensor calBA calBC)
      (fun T hT ↦ ?_) (fun r ↦ ?_)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
      (fun _ _ hx ↦ by rw [map_star]; exact star_mem hx) hmem
    · rcases hT with ⟨bA, -, bC, -, rfl⟩
      rw [threePartyMiddleStarAlgHom_apply, threePartyTensorOp_mapL,
        spatialVNAlgTensor_eq_adjoin_mapL]
      exact VonNeumannAlgebra.subset_adjoin _
        ⟨HilbertTensor.mapL 1 bA, ⟨bA, trivial, by simp [incR1, ContinuousLinearMap.one_def]⟩,
          HilbertTensor.mapL bC 1, ⟨bC, trivial, by simp [incL2, ContinuousLinearMap.one_def]⟩, rfl⟩
    · rw [AlgHomClass.commutes]; exact (spatialVNAlgTensor calBA calBC).algebraMap_mem r
  refine (isFiniteDimBilocalMixedCorrelation_iff p).mpr
    ⟨HilbertTensor ℂ H_A H_BA, HilbertTensor ℂ H_BC H_C,
      inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      calA, calBA, calBC, calC,
      isClosed_starSubalgebra_of_finiteDimensional calA,
      isClosed_starSubalgebra_of_finiteDimensional calBA,
      isClosed_starSubalgebra_of_finiteDimensional calBC,
      isClosed_starSubalgebra_of_finiteDimensional calC,
      EA', EB', EC', σ_ABA, σ_BCC,
      (isBilocalMixedRealization_iff p calA calBA calBC calC EA' EB' EC' σ_ABA σ_BCC).mpr
      ⟨commute_map_includeLeft_includeRight _ _, commute_map_includeLeft_includeRight _ _,
        fun x ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_mapL_one_right (hEA x),
          fun a ↦ ⟨EA x a, trivial, by simp [incL1, EA', ContinuousLinearMap.one_def]⟩⟩,
        hEB',
        fun z ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_mapL_one_left (hEC z),
          fun c ↦ ⟨EC z c, trivial, by simp [incR2, EC', ContinuousLinearMap.one_def]⟩⟩,
        hσA, hσC, fun x y z a b c ↦ ?_⟩⟩
  change (p x y z a b c : ℂ) = (HilbertTensor.mapL σ_ABA σ_BCC *
    (HilbertTensor.mapL (EA' x a) 1 * EB' y b * HilbertTensor.mapL 1 (EC' z c))).operatorTrace
  rw [← threePartyTensorOp_left (H_BA := H_BA) (H_BC := H_BC) (H_C := H_C) (EA x a),
    ← threePartyTensorOp_right (H_A := H_A) (H_BA := H_BA) (H_BC := H_BC) (EC z c)]
  change (p x y z a b c : ℂ) = (HilbertTensor.mapL σ_ABA σ_BCC *
    (threePartyTensorOp (EA x a) 1 1 * threePartyTensorOp 1 (EB y b) 1 *
      threePartyTensorOp 1 1 (EC z c))).operatorTrace
  rw [← threePartyTensorOp_mul, ← threePartyTensorOp_mul, mul_one, one_mul, one_mul,
    mul_one, mul_one, one_mul, hp_eq x y z a b c]

private lemma finiteDimMixed_to_commutingNorm_of_realization {p : X → Y → Z → A → B → C → ℝ}
    {H_ABA H_BCC : Type w} [NormedAddCommGroup H_ABA] [InnerProductSpace ℂ H_ABA]
    [CompleteSpace H_ABA] [FiniteDimensional ℂ H_ABA] [NormedAddCommGroup H_BCC]
    [InnerProductSpace ℂ H_BCC] [CompleteSpace H_BCC] [FiniteDimensional ℂ H_BCC]
    {calA calBA : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA)}
    {calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)}
    {EA : X → A → H_ABA →L[ℂ] H_ABA}
    {EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC}
    {EC : Z → C → H_BCC →L[ℂ] H_BCC} {σ_ABA : H_ABA →L[ℂ] H_ABA} {σ_BCC : H_BCC →L[ℂ] H_BCC}
    (hreal : IsBilocalMixedRealization p calA calBA calBC calC EA EB EC σ_ABA σ_BCC) :
    IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨hABA, hBCC, hEA, hEB, hEC, hσA, hσC, hp_eq⟩ :=
    (isBilocalMixedRealization_iff p calA calBA calBC calC EA EB EC σ_ABA σ_BCC).mp hreal
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_ABA H_BCC) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC) :=
    finiteDimensional_clm
  let incL := HilbertTensor.includeLeftStarAlgHom ℂ H_ABA H_BCC
  let incR := HilbertTensor.includeRightStarAlgHom ℂ H_ABA H_BCC
  let calA' := calA.map incL; let calBA' := calBA.map incL
  let calBC' := calBC.map incR; let calC' := calC.map incR
  let ρ := densityState (HilbertTensor.mapL σ_ABA σ_BCC) (isDensityOperator_mapL hσA hσC)
  have hincL : ∀ u, incL u = HilbertTensor.mapL u 1 := fun u ↦ by
    simp [incL, HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.one_def]
  have hincR : ∀ v, incR v = HilbertTensor.mapL 1 v := fun v ↦ by
    simp [incR, HilbertTensor.includeRightStarAlgHom_apply, ContinuousLinearMap.one_def]
  refine (isFiniteDimBilocalCommutingNormCorrelation_iff p).mpr
    ⟨HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC,
      inferInstance, inferInstance, inferInstance, inferInstance,
      calA', calBA', calBC', calC',
      isClosed_starSubalgebra_of_finiteDimensional calA',
      isClosed_starSubalgebra_of_finiteDimensional calBA',
      isClosed_starSubalgebra_of_finiteDimensional calBC',
      isClosed_starSubalgebra_of_finiteDimensional calC',
      fun x a ↦ HilbertTensor.mapL (EA x a) 1, EB, fun z c ↦ HilbertTensor.mapL 1 (EC z c), ρ,
      (isBilocalCommutingNormRealization_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨?_, commute_map_includeLeft_includeRight calA calBC,
        commute_map_includeLeft_includeRight calA calC,
        commute_map_includeLeft_includeRight calBA calBC,
        commute_map_includeLeft_includeRight calBA calC, ?_,
        fun x ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_mapL_one_right (hEA x).isPOVM,
          fun a ↦ ⟨EA x a, (hEA x).mem a, hincL _⟩⟩,
        fun y ↦ ?_,
        fun z ↦ (isSubalgebraPOVM_iff _ _).mpr ⟨isPOVM_mapL_one_left (hEC z).isPOVM,
          fun c ↦ ⟨EC z c, (hEC z).mem c, hincR _⟩⟩,
        densityState_mem_stateSpace _ _, ?_, fun x y z a b c ↦ ?_⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨bA, hbA, rfl⟩
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, (hABA a ha bA hbA).eq]
  · rintro _ ⟨bC, hbC, rfl⟩ _ ⟨c, hc, rfl⟩
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, (hBCC bC hbC c hc).eq]
  · refine (isSubalgebraPOVM_iff _ _).mpr ⟨(hEB y).isPOVM, fun b ↦ ?_⟩
    have hmem := (hEB y).mem b
    rw [coe_spatialVNAlgTensor_of_finiteDimensional calBA calBC] at hmem
    have hle : StarAlgebra.adjoin ℂ {HilbertTensor.mapL bA bC | (bA ∈ calBA) (bC ∈ calBC)} ≤
        (StarAlgebra.adjoin ℂ ((calBA' : Set _) ∪ calBC')).topologicalClosure := by
      rw [StarAlgebra.adjoin_le_iff]; rintro _ ⟨bA, hbA, bC, hbC, rfl⟩
      rw [show HilbertTensor.mapL bA bC = HilbertTensor.mapL bA 1 * HilbertTensor.mapL 1 bC by
        rw [← HilbertTensor.mapL_mul, mul_one, one_mul]]
      exact mul_mem (StarSubalgebra.le_topologicalClosure _
          (StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨bA, hbA, hincL bA⟩)))
        (StarSubalgebra.le_topologicalClosure _
          (StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨bC, hbC, hincR bC⟩)))
    exact hle hmem
  · rintro _ ⟨a, -, rfl⟩ _ ⟨bA, -, rfl⟩ _ ⟨bC, -, rfl⟩ _ ⟨c, -, rfl⟩
    have hl : incL a * incL bA = HilbertTensor.mapL (a * bA) 1 := by rw [← map_mul, hincL]
    have hr : incR bC * incR c = HilbertTensor.mapL 1 (bC * c) := by rw [← map_mul, hincR]
    have hmul : incL a * incL bA * incR bC * incR c = HilbertTensor.mapL (a * bA) (bC * c) := by
      rw [mul_assoc (incL a * incL bA), hl, hr, ← HilbertTensor.mapL_mul, mul_one, one_mul]
    change ρ (incL a * incL bA * incR bC * incR c) = ρ (incL a * incL bA) * ρ (incR bC * incR c)
    rw [hmul, hl, hr, densityState_apply, densityState_apply, densityState_apply]
    simp only [operatorTrace_mapL_mul_mapL hσA hσC, mul_one, one_mul, hσA.operatorTrace_eq_one,
      hσC.operatorTrace_eq_one]
  · rw [hp_eq x y z a b c, densityState_apply]

/-- Every finite-dimensional mixed bilocal correlation admits a finite-dimensional norm-closed
commuting bilocal realization. -/
theorem IsFiniteDimBilocalMixedCorrelation.to_commutingNorm {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalCommutingNormCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  rcases (isFiniteDimBilocalMixedCorrelation_iff p).mp hp with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreal⟩
  exact finiteDimMixed_to_commutingNorm_of_realization hreal

/-- Every finite-dimensional mixed bilocal correlation admits a finite-dimensional GNS-WOT
commuting bilocal realization. -/
theorem IsFiniteDimBilocalMixedCorrelation.to_commuting {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  (isFiniteDimBilocalCommutingCorrelation_iff_norm p).mpr hp.to_commutingNorm

/-- Every finite-dimensional commuting bilocal correlation admits a finite-dimensional reduced
bilocal realization. -/
theorem IsFiniteDimBilocalCommutingCorrelation.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨D, _, _, _, _, calA, calBA, calBC, calB, calC, _, _, _, _, _, EA, EB, EC, ρ, hρ,
    hreal⟩ := (isFiniteDimBilocalCommutingCorrelation_iff p).mp hp
  obtain ⟨_, _, hAB, hBC, _, _, hAC, _, _, _, _, hEA, hEB, hEC, hcov, hp_eq⟩ :=
    (isBilocalCommutingRealization_iff p calA calBA calBC calB calC EA EB EC ρ hρ).mp hreal
  exact (isFiniteDimBilocalReducedCorrelation_iff p).mpr
    ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, calA, calB, calC,
      inferInstance, inferInstance, inferInstance, EA, EB, EC, ρ,
      (isBilocalReducedRealization_iff _ _ _ _ _ _ _ _).mpr
      ⟨hAB, hBC, hAC, hEA, hEB, hEC, hρ,
        fun a ha c hc ↦ by simpa using hcov a ha 1 (one_mem calBA) 1 (one_mem calBC) c hc, hp_eq⟩⟩

/-- Every finite-dimensional bilocal tensor-product correlation admits a finite-dimensional
reduced bilocal realization. -/
theorem IsFiniteDimBilocalTensorCorrelation.to_reduced {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p :=
  hp.to_mixed.to_commuting.to_reduced

section PurificationHelpers

private noncomputable def purificationVec {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (s : E →L[ℂ] E) : HilbertTensor ℂ E E :=
  ∑ i, HilbertTensor.tmul ℂ (s (b i)) (b i)

private lemma inner_purification_mapL_one {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis ι ℂ E) {S : E →L[ℂ] E} (hS : IsSelfAdjoint S) (T : E →L[ℂ] E) :
    ⟪purificationVec b S, HilbertTensor.mapL T 1 (purificationVec b S)⟫_ℂ =
      ((S * S) * T).operatorTrace := by
  classical
  have hmap : HilbertTensor.mapL T 1 (purificationVec b S) =
      ∑ i, HilbertTensor.tmul ℂ (T (S (b i))) (b i) := by
    simp [purificationVec, map_sum, HilbertTensor.mapL_tmul]
  rw [hmap, purificationVec, sum_inner]
  have hsum : (∑ i, ⟪HilbertTensor.tmul ℂ (S (b i)) (b i),
        ∑ j, HilbertTensor.tmul ℂ (T (S (b j))) (b j)⟫_ℂ) =
      ∑ i, ⟪b i, (S * T * S) (b i)⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [HilbertTensor.inner_tmul, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      norm_num; rw [← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq]
    · intro j _ hji; rw [HilbertTensor.inner_tmul, b.orthonormal.2 (Ne.symm hji), mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  rw [hsum, operatorTrace_eq_linearMap_trace]
  change ∑ i, ⟪b i, (((S * T * S : E →L[ℂ] E) : E →ₗ[ℂ] E)) (b i)⟫_ℂ = _
  rw [← LinearMap.trace_eq_sum_inner (((S * T * S : E →L[ℂ] E) : E →ₗ[ℂ] E)) b]
  have hmul : (((S * T * S : E →L[ℂ] E) : E →ₗ[ℂ] E)) =
      ((S * T : E →L[ℂ] E) : E →ₗ[ℂ] E) * (S : E →ₗ[ℂ] E) := rfl
  have hmul2 : ((S : E →ₗ[ℂ] E) * ((S * T : E →L[ℂ] E) : E →ₗ[ℂ] E)) =
      (((S * S) * T : E →L[ℂ] E) : E →ₗ[ℂ] E) := by ext x; simp [mul_assoc]
  rw [hmul, LinearMap.trace_mul_comm, hmul2]

private lemma isStarProjection_rankOne_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ψ : E} (hψ : ‖ψ‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ ψ ψ) :=
  ⟨by change InnerProductSpace.rankOne ℂ ψ ψ * InnerProductSpace.rankOne ℂ ψ ψ = _
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
        inner_self_eq_norm_sq_to_K, hψ]; simp,
   by rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]⟩

private lemma mapL_rankOne_rankOne {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (y : F) :
    HilbertTensor.mapL (InnerProductSpace.rankOne ℂ x x) (InnerProductSpace.rankOne ℂ y y) =
      InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ℂ x y) (HilbertTensor.tmul ℂ x y) :=
  HilbertTensor.hom_ext fun u v ↦ by
    rw [HilbertTensor.mapL_tmul, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, HilbertTensor.smul_tmul', HilbertTensor.tmul_smul,
      smul_smul, HilbertTensor.inner_tmul]

private def tensorOrthonormalBasis {ι₁ ι₂ E F : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (b₁ : OrthonormalBasis ι₁ ℂ E) (b₂ : OrthonormalBasis ι₂ ℂ F) :
    OrthonormalBasis (ι₁ × ι₂) ℂ (HilbertTensor ℂ E F) := by
  classical
  have : FiniteDimensional ℂ (HilbertTensor ℂ E F) := finiteDimensional_hilbertTensor
  refine OrthonormalBasis.mk (v := fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul ℂ (b₁ p.1) (b₂ p.2))
    ?_ ?_
  · rw [orthonormal_iff_ite]; intro p q
    rw [HilbertTensor.inner_tmul, orthonormal_iff_ite.mp b₁.orthonormal p.1 q.1,
      orthonormal_iff_ite.mp b₂.orthonormal p.2 q.2]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, Prod.ext_iff]
  · rw [← HilbertTensor.topologicalClosure_span_tmul]
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_of_finiteDimensional _)
    rw [Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
    rw [← b₁.sum_repr' x, ← b₂.sum_repr' y, ← HilbertTensor.tmulLeft_apply, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, HilbertTensor.tmulLeft_apply, ← HilbertTensor.tmulRight_apply, map_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    rw [map_smul, HilbertTensor.tmulRight_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

private lemma tensorOrthonormalBasis_apply {ι₁ ι₂ E F : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (b₁ : OrthonormalBasis ι₁ ℂ E) (b₂ : OrthonormalBasis ι₂ ℂ F) (i : ι₁) (j : ι₂) :
    tensorOrthonormalBasis b₁ b₂ (i, j) = HilbertTensor.tmul ℂ (b₁ i) (b₂ j) := by
  simp [tensorOrthonormalBasis]

private def swapMiddleIso {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [FiniteDimensional ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [FiniteDimensional ℂ F₂] :
    HilbertTensor ℂ (HilbertTensor ℂ E₁ E₂) (HilbertTensor ℂ F₁ F₂) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ E₁ F₁) (HilbertTensor ℂ E₂ F₂) :=
  have : FiniteDimensional ℂ (HilbertTensor ℂ E₁ E₂) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ F₁ F₂) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ E₁ F₁) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ E₂ F₂) := finiteDimensional_hilbertTensor
  (tensorOrthonormalBasis
    (tensorOrthonormalBasis (stdOrthonormalBasis ℂ E₁) (stdOrthonormalBasis ℂ E₂))
    (tensorOrthonormalBasis (stdOrthonormalBasis ℂ F₁) (stdOrthonormalBasis ℂ F₂))).equiv
    (tensorOrthonormalBasis
      (tensorOrthonormalBasis (stdOrthonormalBasis ℂ E₁) (stdOrthonormalBasis ℂ F₁))
      (tensorOrthonormalBasis (stdOrthonormalBasis ℂ E₂) (stdOrthonormalBasis ℂ F₂)))
    (Equiv.prodProdProdComm _ _ _ _)

private lemma tmul_sum_left {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (s : Finset ι) (f : ι → E) (y : F) :
    HilbertTensor.tmul ℂ (∑ i ∈ s, f i) y = ∑ i ∈ s, HilbertTensor.tmul ℂ (f i) y := by
  rw [← HilbertTensor.tmulLeft_apply, map_sum]
  simp only [HilbertTensor.tmulLeft_apply]

private lemma tmul_sum_right {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (s : Finset ι) (g : ι → F) :
    HilbertTensor.tmul ℂ x (∑ i ∈ s, g i) = ∑ i ∈ s, HilbertTensor.tmul ℂ x (g i) := by
  rw [← HilbertTensor.tmulRight_apply, map_sum]
  simp only [HilbertTensor.tmulRight_apply]

private lemma swapMiddleIso_tmul {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [FiniteDimensional ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [FiniteDimensional ℂ F₂]
    (x₁ : E₁) (x₂ : E₂) (y₁ : F₁) (y₂ : F₂) :
    swapMiddleIso (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂)
        (HilbertTensor.tmul ℂ y₁ y₂)) =
      HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ y₁) (HilbertTensor.tmul ℂ x₂ y₂) := by
  let b₁ := stdOrthonormalBasis ℂ E₁; let b₂ := stdOrthonormalBasis ℂ E₂
  let c₁ := stdOrthonormalBasis ℂ F₁; let c₂ := stdOrthonormalBasis ℂ F₂
  have hbase (i₁ : Fin (Module.finrank ℂ E₁)) (i₂ : Fin (Module.finrank ℂ E₂))
      (j₁ : Fin (Module.finrank ℂ F₁)) (j₂ : Fin (Module.finrank ℂ F₂)) :
      swapMiddleIso (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ (b₁ i₁) (b₂ i₂))
          (HilbertTensor.tmul ℂ (c₁ j₁) (c₂ j₂))) =
        HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ (b₁ i₁) (c₁ j₁))
          (HilbertTensor.tmul ℂ (b₂ i₂) (c₂ j₂)) := by
    have : FiniteDimensional ℂ (HilbertTensor ℂ E₁ E₂) := finiteDimensional_hilbertTensor
    have : FiniteDimensional ℂ (HilbertTensor ℂ F₁ F₂) := finiteDimensional_hilbertTensor
    have : FiniteDimensional ℂ (HilbertTensor ℂ E₁ F₁) := finiteDimensional_hilbertTensor
    have : FiniteDimensional ℂ (HilbertTensor ℂ E₂ F₂) := finiteDimensional_hilbertTensor
    have hL : HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ (b₁ i₁) (b₂ i₂))
        (HilbertTensor.tmul ℂ (c₁ j₁) (c₂ j₂)) =
        tensorOrthonormalBasis (tensorOrthonormalBasis (stdOrthonormalBasis ℂ E₁)
            (stdOrthonormalBasis ℂ E₂))
          (tensorOrthonormalBasis (stdOrthonormalBasis ℂ F₁) (stdOrthonormalBasis ℂ F₂))
          ((i₁, i₂), (j₁, j₂)) := by
      simp [b₁, b₂, c₁, c₂, tensorOrthonormalBasis_apply]
    have hR : HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ (b₁ i₁) (c₁ j₁))
        (HilbertTensor.tmul ℂ (b₂ i₂) (c₂ j₂)) =
        tensorOrthonormalBasis (tensorOrthonormalBasis (stdOrthonormalBasis ℂ E₁)
            (stdOrthonormalBasis ℂ F₁))
          (tensorOrthonormalBasis (stdOrthonormalBasis ℂ E₂) (stdOrthonormalBasis ℂ F₂))
          ((i₁, j₁), (i₂, j₂)) := by
      simp [b₁, b₂, c₁, c₂, tensorOrthonormalBasis_apply]
    rw [hL, hR, swapMiddleIso, OrthonormalBasis.equiv_apply, OrthonormalBasis.repr_self]
    simp
  rw [← b₁.sum_repr' x₁, ← b₂.sum_repr' x₂, ← c₁.sum_repr' y₁, ← c₂.sum_repr' y₂]
  simp only [tmul_sum_left, tmul_sum_right, HilbertTensor.smul_tmul', HilbertTensor.tmul_smul,
    map_sum, map_smul, hbase]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  congr 1
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1; ring

private lemma swapMiddleIso_symm_tmul {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [FiniteDimensional ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [FiniteDimensional ℂ F₂]
    (x₁ : E₁) (y₁ : F₁) (x₂ : E₂) (y₂ : F₂) :
    (swapMiddleIso (E₁ := E₁) (E₂ := E₂) (F₁ := F₁) (F₂ := F₂)).symm
        (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ y₁) (HilbertTensor.tmul ℂ x₂ y₂)) =
      HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ x₁ x₂) (HilbertTensor.tmul ℂ y₁ y₂) :=
  (LinearIsometryEquiv.symm_apply_eq
      (swapMiddleIso (E₁ := E₁) (E₂ := E₂) (F₁ := F₁) (F₂ := F₂))).mpr
    (swapMiddleIso_tmul x₁ x₂ y₁ y₂).symm

end PurificationHelpers

private lemma trace_mapL_purification {E₁ E₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] [FiniteDimensional ℂ E₂]
    (b₁ : OrthonormalBasis ι₁ ℂ E₁) (b₂ : OrthonormalBasis ι₂ ℂ E₂)
    {s₁ : E₁ →L[ℂ] E₁} {s₂ : E₂ →L[ℂ] E₂} (hs₁_sa : IsSelfAdjoint s₁) (hs₂_sa : IsSelfAdjoint s₂)
    {σ₁ : E₁ →L[ℂ] E₁} {σ₂ : E₂ →L[ℂ] E₂} (hs₁_sq : s₁ * s₁ = σ₁) (hs₂_sq : s₂ * s₂ = σ₂)
    (T : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂) :
    ((HilbertTensor.mapL σ₁ σ₂) * T).operatorTrace =
      (InnerProductSpace.rankOne ℂ
          (HilbertTensor.tmul ℂ (purificationVec b₁ s₁) (purificationVec b₂ s₂))
          (HilbertTensor.tmul ℂ (purificationVec b₁ s₁) (purificationVec b₂ s₂)) *
        (conjStarAlgEquiv
          (swapMiddleIso (E₁ := E₁) (E₂ := E₁) (F₁ := E₂) (F₂ := E₂)).symm).toStarAlgHom
          (HilbertTensor.includeLeftStarAlgHom ℂ (HilbertTensor ℂ E₁ E₂)
            (HilbertTensor ℂ E₁ E₂) T)).operatorTrace := by
  classical
  have : FiniteDimensional ℂ (HilbertTensor ℂ E₁ E₁) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ E₂ E₂) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ (HilbertTensor ℂ E₁ E₁) (HilbertTensor ℂ E₂ E₂)) :=
    finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ E₁ E₂) := finiteDimensional_hilbertTensor
  rw [operatorTrace_rankOne_mul, StarAlgEquiv.toStarAlgHom_apply, conjStarAlgEquiv_apply,
    LinearIsometryEquiv.symm_symm, HilbertTensor.includeLeftStarAlgHom_apply,
    ← ContinuousLinearMap.one_def, ← swapMiddleIso.inner_map_eq_flip]
  have hsw : swapMiddleIso
        (HilbertTensor.tmul ℂ (purificationVec b₁ s₁) (purificationVec b₂ s₂)) =
      purificationVec (tensorOrthonormalBasis b₁ b₂) (HilbertTensor.mapL s₁ s₂) := by
    change _ = ∑ p : ι₁ × ι₂, HilbertTensor.tmul ℂ
      (HilbertTensor.mapL s₁ s₂ (tensorOrthonormalBasis b₁ b₂ p)) (tensorOrthonormalBasis b₁ b₂ p)
    rw [Fintype.sum_prod_type]
    have htmul : HilbertTensor.tmul ℂ (purificationVec b₁ s₁) (purificationVec b₂ s₂) =
        ∑ i, ∑ j, HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ (s₁ (b₁ i)) (b₁ i))
          (HilbertTensor.tmul ℂ (s₂ (b₂ j)) (b₂ j)) := by
      dsimp only [purificationVec]
      rw [← HilbertTensor.tmulLeft_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [HilbertTensor.tmulLeft_apply, ← HilbertTensor.tmulRight_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [HilbertTensor.tmulRight_apply]
    rw [htmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [swapMiddleIso_tmul]
    simp [tensorOrthonormalBasis, HilbertTensor.mapL_tmul]
  rw [hsw]
  have hs_sa : IsSelfAdjoint (HilbertTensor.mapL s₁ s₂) := by
    rw [IsSelfAdjoint, HilbertTensor.star_mapL, hs₁_sa.star_eq, hs₂_sa.star_eq]
  have hpur := inner_purification_mapL_one (tensorOrthonormalBasis b₁ b₂) hs_sa T
  rw [← HilbertTensor.mapL_mul, hs₁_sq, hs₂_sq] at hpur
  exact hpur.symm

private lemma norm_purification_eq_one {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis ι ℂ E) {s σ : E →L[ℂ] E} (hs_sa : IsSelfAdjoint s)
    (hs_sq : s * s = σ) (hσ : IsDensityOperator σ) :
    ‖purificationVec b s‖ = 1 := by
  have : FiniteDimensional ℂ (HilbertTensor ℂ E E) := finiteDimensional_hilbertTensor
  have h := inner_purification_mapL_one b hs_sa 1
  rw [HilbertTensor.mapL_one_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    hs_sq, mul_one, hσ.operatorTrace_eq_one, inner_self_eq_norm_sq_to_K] at h
  have hR : ‖purificationVec b s‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
  nlinarith [norm_nonneg (purificationVec b s)]

private lemma commute_mapL_left_spatialVNAlgTensor {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    {calA calBA : StarSubalgebra ℂ (E →L[ℂ] E)} (calBC : StarSubalgebra ℂ (F →L[ℂ] F))
    (hABA : ∀ a ∈ calA, ∀ bA ∈ calBA, Commute a bA) {a : E →L[ℂ] E} (ha : a ∈ calA)
    {T : HilbertTensor ℂ E F →L[ℂ] HilbertTensor ℂ E F}
    (hT : T ∈ spatialVNAlgTensor calBA calBC) :
    Commute (HilbertTensor.mapL a 1) T := by
  have : FiniteDimensional ℂ (E →L[ℂ] E) := finiteDimensional_clm
  have : FiniteDimensional ℂ calBA := finiteDimensional_starSubalgebra calBA
  have hmem : HilbertTensor.mapL a (1 : F →L[ℂ] F) ∈
      (spatialVNAlgTensor calBA calBC).commutant := by
    rw [spatialVNAlgTensor_def, VonNeumannAlgebra.mem_commutant_tensor_iff_factors]
    refine ⟨fun bA hbA ↦ ?_, fun bC _ ↦ commute_mapL_left_right _ bC⟩
    have ha_c : a ∈ (VonNeumannAlgebra.adjoin (calBA : Set _)).commutant := by
      rw [adjoin_eq_toVonNeumannAlgebraOfFiniteDimensional calBA,
        VonNeumannAlgebra.mem_commutant_iff]
      exact fun w hw ↦
        (hABA a ha w ((calBA.mem_toVonNeumannAlgebraOfFiniteDimensional).mp hw)).eq.symm
    have hca : Commute a bA := ((VonNeumannAlgebra.mem_commutant_iff.mp ha_c) bA hbA).symm
    rw [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, hca.eq]
  exact ((VonNeumannAlgebra.mem_commutant_iff.mp hmem) T hT).symm

private lemma commute_spatialVNAlgTensor_mapL_right {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
    (calBA : StarSubalgebra ℂ (E →L[ℂ] E)) {calBC calC : StarSubalgebra ℂ (F →L[ℂ] F)}
    (hBCC : ∀ bC ∈ calBC, ∀ c ∈ calC, Commute bC c) {c : F →L[ℂ] F} (hc : c ∈ calC)
    {T : HilbertTensor ℂ E F →L[ℂ] HilbertTensor ℂ E F}
    (hT : T ∈ spatialVNAlgTensor calBA calBC) :
    Commute T (HilbertTensor.mapL 1 c) := by
  have : FiniteDimensional ℂ (F →L[ℂ] F) := finiteDimensional_clm
  have : FiniteDimensional ℂ calBC := finiteDimensional_starSubalgebra calBC
  have hmem : HilbertTensor.mapL (1 : E →L[ℂ] E) c ∈
      (spatialVNAlgTensor calBA calBC).commutant := by
    rw [spatialVNAlgTensor_def, VonNeumannAlgebra.mem_commutant_tensor_iff_factors]
    refine ⟨fun bA _ ↦ (commute_mapL_left_right bA _).symm, fun bC hbC ↦ ?_⟩
    have hc_c : c ∈ (VonNeumannAlgebra.adjoin (calBC : Set _)).commutant := by
      rw [adjoin_eq_toVonNeumannAlgebraOfFiniteDimensional calBC,
        VonNeumannAlgebra.mem_commutant_iff]
      exact fun w hw ↦
        (hBCC w ((calBC.mem_toVonNeumannAlgebraOfFiniteDimensional).mp hw) c hc).eq
    have hcc : Commute c bC := ((VonNeumannAlgebra.mem_commutant_iff.mp hc_c) bC hbC).symm
    rw [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, hcc.eq]
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hmem) T hT

private lemma finiteDimMixed_to_renouXu_of_realization {p : X → Y → Z → A → B → C → ℝ}
    {H_ABA H_BCC : Type w} [NormedAddCommGroup H_ABA] [InnerProductSpace ℂ H_ABA]
    [CompleteSpace H_ABA] [FiniteDimensional ℂ H_ABA] [NormedAddCommGroup H_BCC]
    [InnerProductSpace ℂ H_BCC] [CompleteSpace H_BCC] [FiniteDimensional ℂ H_BCC]
    {calA calBA : StarSubalgebra ℂ (H_ABA →L[ℂ] H_ABA)}
    {calBC calC : StarSubalgebra ℂ (H_BCC →L[ℂ] H_BCC)}
    {EA : X → A → H_ABA →L[ℂ] H_ABA}
    {EB : Y → B → HilbertTensor ℂ H_ABA H_BCC →L[ℂ] HilbertTensor ℂ H_ABA H_BCC}
    {EC : Z → C → H_BCC →L[ℂ] H_BCC} {σ_ABA : H_ABA →L[ℂ] H_ABA} {σ_BCC : H_BCC →L[ℂ] H_BCC}
    (hreal : IsBilocalMixedRealization p calA calBA calBC calC EA EB EC σ_ABA σ_BCC) :
    IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨hABA, hBCC, hEA, hEB, hEC, hσA, hσC, hp_eq⟩ :=
    (isBilocalMixedRealization_iff p calA calBA calBC calC EA EB EC σ_ABA σ_BCC).mp hreal
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_ABA H_ABA) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_BCC H_BCC) := finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ
      (HilbertTensor ℂ (HilbertTensor ℂ H_ABA H_ABA) (HilbertTensor ℂ H_BCC H_BCC)) :=
    finiteDimensional_hilbertTensor
  have : FiniteDimensional ℂ (HilbertTensor ℂ H_ABA H_BCC) := finiteDimensional_hilbertTensor
  let bA := stdOrthonormalBasis ℂ H_ABA; let bC := stdOrthonormalBasis ℂ H_BCC
  let sA := CFC.sqrt σ_ABA; let sC := CFC.sqrt σ_BCC
  have hsA_sa : IsSelfAdjoint sA := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg σ_ABA)
  have hsC_sa : IsSelfAdjoint sC := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg σ_BCC)
  have hsA_sq : sA * sA = σ_ABA := CFC.sqrt_mul_sqrt_self σ_ABA hσA.nonneg
  have hsC_sq : sC * sC = σ_BCC := CFC.sqrt_mul_sqrt_self σ_BCC hσC.nonneg
  let ψA := purificationVec bA sA; let ψC := purificationVec bC sC
  have hψA_norm : ‖ψA‖ = 1 := norm_purification_eq_one bA hsA_sa hsA_sq hσA
  have hψC_norm : ‖ψC‖ = 1 := norm_purification_eq_one bC hsC_sa hsC_sq hσC
  let P := HilbertTensor.mapL (InnerProductSpace.rankOne ℂ ψA ψA)
    (1 : HilbertTensor ℂ H_BCC H_BCC →L[ℂ] HilbertTensor ℂ H_BCC H_BCC)
  let Q := HilbertTensor.mapL
    (1 : HilbertTensor ℂ H_ABA H_ABA →L[ℂ] HilbertTensor ℂ H_ABA H_ABA)
    (InnerProductSpace.rankOne ℂ ψC ψC)
  let liftPhys := (conjStarAlgEquiv (swapMiddleIso (E₁ := H_ABA) (E₂ := H_ABA)
    (F₁ := H_BCC) (F₂ := H_BCC)).symm).toStarAlgHom.comp
    (HilbertTensor.includeLeftStarAlgHom ℂ (HilbertTensor ℂ H_ABA H_BCC)
      (HilbertTensor ℂ H_ABA H_BCC))
  let EA' : X → A → _ := fun x a ↦ liftPhys (HilbertTensor.mapL (EA x a) 1)
  let EB' : Y → B → _ := fun y b ↦ liftPhys (EB y b)
  let EC' : Z → C → _ := fun z c ↦ liftPhys (HilbertTensor.mapL 1 (EC z c))
  have hPQ : P * Q = InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ℂ ψA ψC)
      (HilbertTensor.tmul ℂ ψA ψC) := by
    rw [show P * Q = HilbertTensor.mapL (InnerProductSpace.rankOne ℂ ψA ψA)
      (InnerProductSpace.rankOne ℂ ψC ψC) by
      dsimp only [P, Q]; rw [← HilbertTensor.mapL_mul, mul_one, one_mul], mapL_rankOne_rankOne]
  have hPA := isStarProjection_rankOne_of_norm_eq_one hψA_norm
  have hQC := isStarProjection_rankOne_of_norm_eq_one hψC_norm
  have hP_proj : IsStarProjection P :=
    ⟨by change HilbertTensor.mapL _ (1 : HilbertTensor ℂ H_BCC H_BCC →L[ℂ] _) *
            HilbertTensor.mapL _ 1 = _
        rw [← HilbertTensor.mapL_mul, hPA.isIdempotentElem.eq, mul_one],
      by rw [IsSelfAdjoint, HilbertTensor.star_mapL, hPA.isSelfAdjoint.star_eq, star_one]⟩
  have hQ_proj : IsStarProjection Q :=
    ⟨by change HilbertTensor.mapL (1 : HilbertTensor ℂ H_ABA H_ABA →L[ℂ] _) _ *
            HilbertTensor.mapL 1 _ = _
        rw [← HilbertTensor.mapL_mul, hQC.isIdempotentElem.eq, mul_one],
      by rw [IsSelfAdjoint, HilbertTensor.star_mapL, hQC.isSelfAdjoint.star_eq, star_one]⟩
  refine (isFiniteDimBilocalRenouXuCorrelation_iff p).mpr
    ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, P, Q, EA', EB', EC',
      (isBilocalRenouXuRealization_iff _ _ _ _ _ _).mpr
      ⟨hP_proj, hQ_proj, commute_mapL_left_right _ _,
        ⟨HilbertTensor.tmul ℂ ψA ψC,
          by rw [HilbertTensor.norm_tmul, hψA_norm, hψC_norm, mul_one], hPQ⟩,
        fun x ↦ (isPOVM_mapL_one_right (hEA x).isPOVM).map_starAlgHom liftPhys,
        fun y ↦ (hEB y).isPOVM.map_starAlgHom liftPhys,
        fun z ↦ (isPOVM_mapL_one_left (hEC z).isPOVM).map_starAlgHom liftPhys,
        fun x a y b ↦ (commute_mapL_left_spatialVNAlgTensor calBC hABA ((hEA x).mem a)
          ((hEB y).mem b)).map liftPhys,
        fun y b z c ↦ (commute_spatialVNAlgTensor_mapL_right calBA hBCC ((hEC z).mem c)
          ((hEB y).mem b)).map liftPhys,
        fun x a z c ↦ (commute_mapL_left_right (EA x a) (EC z c)).map liftPhys,
        fun x a ↦ by
          rw [show EA' x a = HilbertTensor.mapL (HilbertTensor.mapL (EA x a) 1) 1 from
            hom_ext_four fun x₁ x₂ y₁ y₂ ↦ by
              simp only [EA', liftPhys, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
                conjStarAlgEquiv_apply, LinearIsometryEquiv.symm_symm,
                HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.id_apply,
                HilbertTensor.mapL_tmul, swapMiddleIso_tmul, swapMiddleIso_symm_tmul,
                one_apply_eq_self]]
          exact commute_mapL_left_right _ _,
        fun z c ↦ by
          rw [show EC' z c = HilbertTensor.mapL 1 (HilbertTensor.mapL (EC z c) 1) from
            hom_ext_four fun x₁ x₂ y₁ y₂ ↦ by
              simp only [EC', liftPhys, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
                conjStarAlgEquiv_apply, LinearIsometryEquiv.symm_symm,
                HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.id_apply,
                HilbertTensor.mapL_tmul, swapMiddleIso_tmul, swapMiddleIso_symm_tmul,
                one_apply_eq_self]]
          exact commute_mapL_left_right _ _,
        fun x y z a b c ↦ ?_⟩⟩
  let T := HilbertTensor.mapL (EA x a) 1 * EB y b * HilbertTensor.mapL 1 (EC z c)
  have hprod : EA' x a * EB' y b * EC' z c = liftPhys T := by
    simp only [EA', EB', EC', T, ← map_mul]
  rw [hp_eq x y z a b c, hPQ, hprod]
  exact trace_mapL_purification bA bC hsA_sa hsC_sa hsA_sq hsC_sq T

/-- Every finite-dimensional mixed bilocal correlation admits a finite-dimensional Renou–Xu
commuting-projections realization via finite-dimensional purification. -/
theorem IsFiniteDimBilocalMixedCorrelation.to_renouXu {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p := by
  rcases (isFiniteDimBilocalMixedCorrelation_iff p).mp hp with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreal⟩
  exact finiteDimMixed_to_renouXu_of_realization hreal

/-- Every full finite-dimensional tensor-product correlation has finite-dimensional Alice and
Charlie generated algebras. -/
theorem IsFiniteDimBilocalTensorCorrelation.to_hasFiniteDimAC {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalTensorCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    HasFiniteDimACBilocalTensor.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H_A, H_BA, H_BC, H_C, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    EA, EB, EC, σ_ABA, σ_BCC, hreal⟩ := (isFiniteDimBilocalTensorCorrelation_iff p).mp hp
  have : FiniteDimensional ℂ (H_A →L[ℂ] H_A) := finiteDimensional_clm
  have : FiniteDimensional ℂ (H_C →L[ℂ] H_C) := finiteDimensional_clm
  exact (hasFiniteDimACBilocalTensor_iff p).mpr
    ⟨H_A, H_BA, H_BC, H_C, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, EA, EB, EC, σ_ABA, σ_BCC,
      finiteDimensional_starSubalgebra _, finiteDimensional_starSubalgebra _, hreal⟩

/-- Every full finite-dimensional commuting correlation has finite-dimensional Alice and Charlie
generated algebras. -/
theorem IsFiniteDimBilocalCommutingCorrelation.to_hasFiniteDimAC {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalCommutingCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    HasFiniteDimACBilocalCommuting.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨D, _, _, _, _, calA, calBA, calBC, calB, calC, _, _, _, _, _,
    EA, EB, EC, ρ, hρ, hreal⟩ := (isFiniteDimBilocalCommutingCorrelation_iff p).mp hp
  exact (hasFiniteDimACBilocalCommuting_iff p).mpr
    ⟨D, inferInstance, inferInstance, inferInstance, calA, calBA, calBC, calB, calC,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      EA, EB, EC, ρ, hρ, finiteDimensional_starSubalgebra _, finiteDimensional_starSubalgebra _,
      hreal⟩

/-- Every full finite-dimensional reduced correlation has finite-dimensional Alice and Charlie
generated algebras. -/
theorem IsFiniteDimBilocalReducedCorrelation.to_hasFiniteDimAC {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalReducedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    HasFiniteDimACBilocalReduced.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨D, _, _, _, _, calA, calB, calC, _, _, _, EA, EB, EC, ρ, hreal⟩ :=
    (isFiniteDimBilocalReducedCorrelation_iff p).mp hp
  exact (hasFiniteDimACBilocalReduced_iff p).mpr
    ⟨D, inferInstance, inferInstance, inferInstance, calA, calB, calC,
      inferInstance, inferInstance, inferInstance, EA, EB, EC, ρ,
      finiteDimensional_starSubalgebra _, finiteDimensional_starSubalgebra _, hreal⟩

/-- Every full finite-dimensional mixed correlation has finite-dimensional Alice and Charlie
generated algebras. -/
theorem IsFiniteDimBilocalMixedCorrelation.to_hasFiniteDimAC {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalMixedCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    HasFiniteDimACBilocalMixed.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H_ABA, H_BCC, _, _, _, _, _, _, _, _, calA, calBA, calBC, calC, _, _, _, _,
    EA, EB, EC, σ_ABA, σ_BCC, hreal⟩ := (isFiniteDimBilocalMixedCorrelation_iff p).mp hp
  have : FiniteDimensional ℂ (H_ABA →L[ℂ] H_ABA) := finiteDimensional_clm
  have : FiniteDimensional ℂ (H_BCC →L[ℂ] H_BCC) := finiteDimensional_clm
  exact (hasFiniteDimACBilocalMixed_iff p).mpr
    ⟨H_ABA, H_BCC, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, calA, calBA, calBC, calC, inferInstance, inferInstance, inferInstance,
      inferInstance, EA, EB, EC, σ_ABA, σ_BCC,
      finiteDimensional_starSubalgebra _, finiteDimensional_starSubalgebra _, hreal⟩

/-- Every full finite-dimensional Renou–Xu correlation has finite-dimensional Alice and Charlie
generated algebras. -/
theorem IsFiniteDimBilocalRenouXuCorrelation.to_hasFiniteDimAC {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsFiniteDimBilocalRenouXuCorrelation.{uX, uY, uZ, uA, uB, uC, w} p) :
    HasFiniteDimACBilocalRenouXu.{uX, uY, uZ, uA, uB, uC, w} p := by
  obtain ⟨H, _, _, _, _, P, Q, EA, EB, EC, hreal⟩ :=
    (isFiniteDimBilocalRenouXuCorrelation_iff p).mp hp
  have : FiniteDimensional ℂ (H →L[ℂ] H) := finiteDimensional_clm
  exact (hasFiniteDimACBilocalRenouXu_iff p).mpr
    ⟨H, inferInstance, inferInstance, inferInstance, P, Q, EA, EB, EC,
      finiteDimensional_starSubalgebra _, finiteDimensional_starSubalgebra _, hreal⟩

end FiniteDimBridges

end Papers.arxiv_2212_11299
