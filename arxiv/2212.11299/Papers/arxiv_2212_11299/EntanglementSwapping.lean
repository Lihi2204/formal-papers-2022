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

public import Papers.arxiv_2212_11299.Defs

import PaperLib.Analysis.IntegralEquation.PartialIntegral.TensorSum
import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Concrete Two-Qubit Entanglement-Swapping Witness

This module constructs an explicit two-qubit entanglement-swapping correlation
`twoQubitSwappingDist` in the bilocal scenario using two maximally entangled Bell states
`|Φ+⟩⟨Φ+|`, Alice and Charlie measuring in `{Z, X}`, and Bob performing the Bell projection
`{|Φ+⟩⟨Φ+|, 1 - |Φ+⟩⟨Φ+|}`. It proves membership in the finite-dimensional bilocal tensor-product
correlation set at all universe levels and computes explicit outcome probabilities under standard
Lean axioms.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. I & Sec. III.B (lines 112, 343–367):
  `twoQubitSwappingDist`, `isFiniteDimBilocalTensorCorrelation_twoQubitSwappingDist`,
  `twoQubitSwappingDist_zero_zero_zero`, `twoQubitSwappingDist_zero_zero_one`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open InnerProductSpace
open scoped ComplexOrder ENNReal InnerProductSpace

section TwoQubitSwapping

private abbrev Qubit := EuclideanSpace ℂ (Fin 2)
private def ket0 : Qubit := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
private def ket1 : Qubit := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
private def invSqrt2C : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
private def ketPlus : Qubit := invSqrt2C • (ket0 + ket1)
private def ketMinus : Qubit := invSqrt2C • (ket0 - ket1)
private def bellPhiPlus : HilbertTensor ℂ Qubit Qubit :=
  invSqrt2C • (HilbertTensor.tmul ℂ ket0 ket0 + HilbertTensor.tmul ℂ ket1 ket1)
private def bellDensity : HilbertTensor ℂ Qubit Qubit →L[ℂ] HilbertTensor ℂ Qubit Qubit :=
  InnerProductSpace.rankOne ℂ bellPhiPlus bellPhiPlus

private def qubitZXPOVM : Fin 2 → Fin 2 → Qubit →L[ℂ] Qubit
  | 0, 0 => InnerProductSpace.rankOne ℂ ket0 ket0
  | 0, 1 => InnerProductSpace.rankOne ℂ ket1 ket1
  | 1, 0 => InnerProductSpace.rankOne ℂ ketPlus ketPlus
  | 1, 1 => InnerProductSpace.rankOne ℂ ketMinus ketMinus

private def bellSwapPOVM : Unit → Fin 2 →
    HilbertTensor ℂ Qubit Qubit →L[ℂ] HilbertTensor ℂ Qubit Qubit
  | (), 0 => bellDensity
  | (), 1 => 1 - bellDensity

private lemma inner_ket0_left (v : Qubit) : ⟪ket0, v⟫_ℂ = v 0 := by
  simp [ket0, PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]

private lemma inner_ket1_left (v : Qubit) : ⟪ket1, v⟫_ℂ = v 1 := by
  simp [ket1, PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]

private lemma inner_ket0_ket0 : ⟪ket0, ket0⟫_ℂ = 1 := by simp [ket0, EuclideanSpace.single]
private lemma inner_ket1_ket1 : ⟪ket1, ket1⟫_ℂ = 1 := by simp [ket1, EuclideanSpace.single]
private lemma inner_ket0_ket1 : ⟪ket0, ket1⟫_ℂ = 0 := by
  simp [ket0, ket1, PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
private lemma inner_ket1_ket0 : ⟪ket1, ket0⟫_ℂ = 0 := by
  simp [ket0, ket1, PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
private lemma star_invSqrt2C : star invSqrt2C = invSqrt2C := by simp [invSqrt2C]

private lemma invSqrt2C_mul_self : invSqrt2C * invSqrt2C = (2⁻¹ : ℂ) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [invSqrt2C, ← Complex.ofReal_mul, ← mul_inv, hsq]; norm_num

private lemma norm_bellPhiPlus : ‖bellPhiPlus‖ = 1 := by
  have h : ⟪bellPhiPlus, bellPhiPlus⟫_ℂ = 1 := by
    simp only [bellPhiPlus, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      HilbertTensor.inner_tmul, inner_ket0_ket0, inner_ket1_ket1, inner_ket0_ket1,
      inner_ket1_ket0, starRingEnd_apply, star_invSqrt2C]
    calc invSqrt2C * (invSqrt2C * (1 * 1 + 0 * 0) + invSqrt2C * (0 * 0 + 1 * 1))
        = (invSqrt2C * invSqrt2C) * 2 := by ring
      _ = 1 := by rw [invSqrt2C_mul_self]; norm_num
  rw [inner_self_eq_norm_sq_to_K] at h
  have hR : ‖bellPhiPlus‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
  nlinarith [norm_nonneg bellPhiPlus]

private lemma rankOne_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) : 0 ≤ InnerProductSpace.rankOne ℂ v v :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self v)

private lemma isPOVM_qubitZXPOVM (x : Fin 2) : IsPOVM (qubitZXPOVM x) := by
  refine (isPOVM_iff _).mpr ⟨fun a ↦ by fin_cases x <;> fin_cases a <;> exact rankOne_nonneg _,
    ?_⟩
  fin_cases x
  · ext v i; fin_cases i <;>
      simp [qubitZXPOVM, ket0, ket1, PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
  · rw [Fin.sum_univ_two]; ext v i
    have hv0 : ⟪ketPlus, v⟫_ℂ = invSqrt2C * (v 0 + v 1) := by
      rw [ketPlus, inner_smul_left, inner_add_left, inner_ket0_left, inner_ket1_left,
        starRingEnd_apply, star_invSqrt2C]
    have hv1 : ⟪ketMinus, v⟫_ℂ = invSqrt2C * (v 0 - v 1) := by
      rw [ketMinus, inner_smul_left, inner_sub_left, inner_ket0_left, inner_ket1_left,
        starRingEnd_apply, star_invSqrt2C]
    change (InnerProductSpace.rankOne ℂ ketPlus ketPlus v +
      InnerProductSpace.rankOne ℂ ketMinus ketMinus v) i = v i
    rw [PiLp.add_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      hv0, hv1]
    have h0P : ketPlus 0 = invSqrt2C := by simp [ketPlus, ket0, ket1, EuclideanSpace.single]
    have h0M : ketMinus 0 = invSqrt2C := by simp [ketMinus, ket0, ket1, EuclideanSpace.single]
    have h1P : ketPlus 1 = invSqrt2C := by simp [ketPlus, ket0, ket1, EuclideanSpace.single]
    have h1M : ketMinus 1 = -invSqrt2C := by simp [ketMinus, ket0, ket1, EuclideanSpace.single]
    fin_cases i
    · change invSqrt2C * (v 0 + v 1) * ketPlus 0 + invSqrt2C * (v 0 - v 1) * ketMinus 0 = v 0
      rw [h0P, h0M]
      calc invSqrt2C * (v 0 + v 1) * invSqrt2C + invSqrt2C * (v 0 - v 1) * invSqrt2C
          = (invSqrt2C * invSqrt2C) * (2 * v 0) := by ring
        _ = v 0 := by rw [invSqrt2C_mul_self]; ring
    · change invSqrt2C * (v 0 + v 1) * ketPlus 1 + invSqrt2C * (v 0 - v 1) * ketMinus 1 = v 1
      rw [h1P, h1M]
      calc invSqrt2C * (v 0 + v 1) * invSqrt2C + invSqrt2C * (v 0 - v 1) * -invSqrt2C
          = (invSqrt2C * invSqrt2C) * (2 * v 1) := by ring
        _ = v 1 := by rw [invSqrt2C_mul_self]; ring

private lemma isStarProjection_rankOne_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ψ : E} (hψ : ‖ψ‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ ψ ψ) :=
  ⟨by change InnerProductSpace.rankOne ℂ ψ ψ * InnerProductSpace.rankOne ℂ ψ ψ = _
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
        inner_self_eq_norm_sq_to_K, hψ]; simp,
   by rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]⟩

private lemma isSubalgebraPOVM_bellSwapPOVM (y : Unit) :
    IsSubalgebraPOVM (((⊤ : VonNeumannAlgebra Qubit).tensor (⊤ : VonNeumannAlgebra Qubit) :
      VonNeumannAlgebra (HilbertTensor ℂ Qubit Qubit)) : Set _) (bellSwapPOVM y) := by
  cases y
  have hP := isStarProjection_rankOne_of_norm_eq_one norm_bellPhiPlus
  have h1mP_nonneg : 0 ≤ (1 : HilbertTensor ℂ Qubit Qubit →L[ℂ] _) - bellDensity := by
    have hsq : star (1 - bellDensity) * (1 - bellDensity) = 1 - bellDensity := by
      have hst : star bellDensity = bellDensity := hP.isSelfAdjoint.star_eq
      have hid : bellDensity * bellDensity = bellDensity := hP.isIdempotentElem.eq
      rw [star_sub, star_one, hst, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hid,
        sub_self, sub_zero]
    rw [← hsq]; exact star_mul_self_nonneg _
  refine (isSubalgebraPOVM_iff _ _).mpr ⟨(isPOVM_iff _).mpr ⟨fun b ↦ ?_, ?_⟩, fun b ↦ ?_⟩
  · fin_cases b; exacts [rankOne_nonneg bellPhiPlus, h1mP_nonneg]
  · rw [Fin.sum_univ_two]; simp [bellSwapPOVM]
  · rw [VonNeumannAlgebra.top_tensor_top]; exact VonNeumannAlgebra.mem_top

/-- Concrete two-qubit entanglement-swapping distribution: two Bell states `|Φ+⟩⟨Φ+|` on
`EuclideanSpace ℂ (Fin 2) ⊗ EuclideanSpace ℂ (Fin 2)`, Alice and Charlie measuring in the `{Z, X}`
bases, and Bob performing the binary projection `{|Φ+⟩⟨Φ+|, 1 - |Φ+⟩⟨Φ+|}`. -/
def twoQubitSwappingDist (x : Fin 2) (y : Unit) (z : Fin 2) (a b c : Fin 2) : ℝ :=
  (((HilbertTensor.mapL bellDensity bellDensity) *
    threePartyTensorOp (qubitZXPOVM x a) (bellSwapPOVM y b) (qubitZXPOVM z c)).operatorTrace).re

private lemma isBilocalTensorRealization_twoQubitSwappingDist :
    IsBilocalTensorRealization twoQubitSwappingDist qubitZXPOVM bellSwapPOVM qubitZXPOVM
      bellDensity bellDensity := by
  have hbell : IsDensityOperator bellDensity := isDensityOperator_rankOne norm_bellPhiPlus
  refine (isBilocalTensorRealization_iff _ _ _ _ _ _).mpr
    ⟨isPOVM_qubitZXPOVM, isSubalgebraPOVM_bellSwapPOVM, isPOVM_qubitZXPOVM, hbell, hbell,
      fun x y z a b c ↦ ?_⟩
  have hM : 0 ≤ threePartyTensorOp (qubitZXPOVM x a) (bellSwapPOVM y b) (qubitZXPOVM z c) :=
    threePartyTensorOp_nonneg ((isPOVM_qubitZXPOVM x).nonneg a)
      ((isSubalgebraPOVM_bellSwapPOVM y).isPOVM.nonneg b) ((isPOVM_qubitZXPOVM z).nonneg c)
  have hstate := densityState_mem_stateSpace (HilbertTensor.mapL bellDensity bellDensity)
    (isDensityOperator_mapL hbell hbell)
  have hnonneg : (0 : ℂ) ≤ ((HilbertTensor.mapL bellDensity bellDensity) *
      threePartyTensorOp (qubitZXPOVM x a) (bellSwapPOVM y b) (qubitZXPOVM z c)).operatorTrace := by
    rw [← densityState_apply (HilbertTensor.mapL bellDensity bellDensity)
      (isDensityOperator_mapL hbell hbell)]
    exact TauCeti.map_nonneg_of_mem_stateSpace hstate hM
  exact Complex.ext rfl (Complex.nonneg_iff.mp hnonneg).2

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

private lemma congrIsometry_threePartyReassoc_symm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F)
    (a₁ : E) (bc : HilbertTensor ℂ E E) (c₁ : E) :
    let U := HilbertTensor.congrIsometry e e
    HilbertTensor.congrIsometry U U
        ((threePartyReassoc (H_A := E) (H_BA := E) (H_BC := E) (H_C := E)).symm
          (HilbertTensor.tmul ℂ a₁ (HilbertTensor.tmul ℂ bc c₁))) =
      (threePartyReassoc (H_A := F) (H_BA := F) (H_BC := F) (H_C := F)).symm
        (HilbertTensor.tmul ℂ (e a₁) (HilbertTensor.tmul ℂ (U bc) (e c₁))) := by
  let U := HilbertTensor.congrIsometry e e
  let V := HilbertTensor.congrIsometry U U
  let L₁ : HilbertTensor ℂ E E →L[ℂ] _ := (V.toLinearIsometry.toContinuousLinearMap.comp
    (threePartyReassoc (H_A := E) (H_BA := E) (H_BC := E)
      (H_C := E)).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((HilbertTensor.tmulRight ℂ a₁).comp (HilbertTensor.tmulLeft ℂ c₁))
  let L₂ : HilbertTensor ℂ E E →L[ℂ] _ := ((threePartyReassoc (H_A := F) (H_BA := F)
      (H_BC := F) (H_C := F)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((HilbertTensor.tmulRight ℂ (e a₁)).comp (HilbertTensor.tmulLeft ℂ (e c₁)))).comp
    U.toLinearIsometry.toContinuousLinearMap
  simpa [L₁, L₂] using DFunLike.congr_fun
    (HilbertTensor.hom_ext (f := L₁) (g := L₂) fun u v ↦ by simp [L₁, L₂, V, U]) bc

private lemma threePartyTensorOp_conjStarAlgEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (A C : E →L[ℂ] E)
    (B : HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E) :
    threePartyTensorOp (conjStarAlgEquiv e A)
        (conjStarAlgEquiv (HilbertTensor.congrIsometry e e) B) (conjStarAlgEquiv e C) =
      conjStarAlgEquiv
        (HilbertTensor.congrIsometry (HilbertTensor.congrIsometry e e)
          (HilbertTensor.congrIsometry e e))
        (threePartyTensorOp A B C) := by
  refine hom_ext_four fun x₁ x₂ y₁ y₂ ↦ ?_
  rw [conjStarAlgEquiv_apply, HilbertTensor.congrIsometry_symm, HilbertTensor.congrIsometry_symm,
    HilbertTensor.congrIsometry_tmul, HilbertTensor.congrIsometry_tmul,
    HilbertTensor.congrIsometry_tmul, threePartyTensorOp_def, threePartyTensorOp_def]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, threePartyReassoc_tmul, HilbertTensor.mapL_tmul,
    conjStarAlgEquiv_apply, congrIsometry_threePartyReassoc_symm]
  rw [HilbertTensor.congrIsometry_symm, HilbertTensor.congrIsometry_tmul]

private lemma isFiniteDimBilocalTensorCorrelation_of_iso.{uX', uY', uZ', uA', uB', uC', uE, w}
    {X' : Type uX'} {Y' : Type uY'} {Z' : Type uZ'}
    {A' : Type uA'} {B' : Type uB'} {C' : Type uC'}
    [Fintype A'] [Fintype B'] [Fintype C'] {p : X' → Y' → Z' → A' → B' → C' → ℝ}
    {E : Type uE} {F : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℂ F] (e : E ≃ₗᵢ[ℂ] F)
    {EA : X' → A' → E →L[ℂ] E}
    {EB : Y' → B' → HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E}
    {EC : Z' → C' → E →L[ℂ] E} {σ : HilbertTensor ℂ E E →L[ℂ] HilbertTensor ℂ E E}
    (hreal : IsBilocalTensorRealization p EA EB EC σ σ) :
    IsFiniteDimBilocalTensorCorrelation.{uX', uY', uZ', uA', uB', uC', w} p := by
  obtain ⟨hEA, hEB, hEC, hσ, _, hp_eq⟩ :=
    (isBilocalTensorRealization_iff p EA EB EC σ σ).mp hreal
  let U := HilbertTensor.congrIsometry e e; let V := HilbertTensor.congrIsometry U U
  have : FiniteDimensional ℂ (HilbertTensor ℂ E E) :=
    HilbertTensor.finiteDimensional_of_finiteDimensional
  have : FiniteDimensional ℂ (HilbertTensor ℂ F F) :=
    HilbertTensor.finiteDimensional_of_finiteDimensional
  have : FiniteDimensional ℂ (HilbertTensor ℂ (HilbertTensor ℂ E E) (HilbertTensor ℂ E E)) :=
    HilbertTensor.finiteDimensional_of_finiteDimensional
  have : FiniteDimensional ℂ (HilbertTensor ℂ (HilbertTensor ℂ F F) (HilbertTensor ℂ F F)) :=
    HilbertTensor.finiteDimensional_of_finiteDimensional
  have hσ'_def : conjStarAlgEquiv U σ = U.toLinearIsometry.toContinuousLinearMap ∘L σ ∘L
      U.toLinearIsometry.toContinuousLinearMap.adjoint := by
    rw [adjoint_toCLM_linearIsometryEquiv]; rfl
  have hσ' : IsDensityOperator (conjStarAlgEquiv U σ) :=
    hσ'_def ▸ isDensityOperator_conj_linearIsometry U.toLinearIsometry hσ
  have htr_V (T : HilbertTensor ℂ (HilbertTensor ℂ E E) (HilbertTensor ℂ E E) →L[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ E E) (HilbertTensor ℂ E E)) :
      (conjStarAlgEquiv V T).operatorTrace = T.operatorTrace := by
    have h := operatorTrace_conj_linearIsometry V.toLinearIsometry T
    rwa [adjoint_toCLM_linearIsometryEquiv] at h
  exact (isFiniteDimBilocalTensorCorrelation_iff p).mpr
    ⟨F, F, F, F, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x a ↦ conjStarAlgEquiv e (EA x a), fun y b ↦ conjStarAlgEquiv U (EB y b),
      fun z c ↦ conjStarAlgEquiv e (EC z c), conjStarAlgEquiv U σ, conjStarAlgEquiv U σ,
      ((isBilocalTensorRealization_iff _ _ _ _ _ _).mpr
        ⟨fun x ↦ (hEA x).map_starAlgHom (conjStarAlgEquiv e).toStarAlgHom,
          fun y ↦ (isSubalgebraPOVM_iff _ _).mpr
            ⟨(hEB y).isPOVM.map_starAlgHom (conjStarAlgEquiv U).toStarAlgHom,
              fun _ ↦ by rw [VonNeumannAlgebra.top_tensor_top]; exact VonNeumannAlgebra.mem_top⟩,
          fun z ↦ (hEC z).map_starAlgHom (conjStarAlgEquiv e).toStarAlgHom,
          hσ', hσ', fun x y z a b c ↦ by
            rw [hp_eq x y z a b c, mapL_conjStarAlgEquiv U U σ σ,
              threePartyTensorOp_conjStarAlgEquiv e (EA x a) (EC z c) (EB y b),
              ← map_mul (conjStarAlgEquiv V), htr_V]⟩)⟩

/-- Non-vacuity witness: `twoQubitSwappingDist` belongs to the finite-dimensional bilocal
tensor-product correlation set at every universe level. -/
theorem isFiniteDimBilocalTensorCorrelation_twoQubitSwappingDist.{w} :
    IsFiniteDimBilocalTensorCorrelation.{0, 0, 0, 0, 0, 0, w} twoQubitSwappingDist :=
  isFiniteDimBilocalTensorCorrelation_of_iso
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.ulift (α := Fin 2)).symm)
    isBilocalTensorRealization_twoQubitSwappingDist

private lemma mapL_rankOne_rankOne {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (y : F) :
    HilbertTensor.mapL (InnerProductSpace.rankOne ℂ x x) (InnerProductSpace.rankOne ℂ y y) =
      InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ℂ x y) (HilbertTensor.tmul ℂ x y) :=
  HilbertTensor.hom_ext fun u v ↦ by
    rw [HilbertTensor.mapL_tmul, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, HilbertTensor.smul_tmul', HilbertTensor.tmul_smul,
      smul_smul, HilbertTensor.inner_tmul]

private lemma operatorTrace_mapL_rankOne_threePartyTensorOp {E₁ E₂ E₃ E₄ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃]
    [NormedAddCommGroup E₄] [InnerProductSpace ℂ E₄]
    (φ₁ : HilbertTensor ℂ E₁ E₂) (φ₂ : HilbertTensor ℂ E₃ E₄)
    (A : E₁ →L[ℂ] E₁) (B : HilbertTensor ℂ E₂ E₃ →L[ℂ] HilbertTensor ℂ E₂ E₃)
    (C : E₄ →L[ℂ] E₄) :
    ((HilbertTensor.mapL (InnerProductSpace.rankOne ℂ φ₁ φ₁)
        (InnerProductSpace.rankOne ℂ φ₂ φ₂)) *
      threePartyTensorOp A B C).operatorTrace =
      ⟪threePartyReassoc (HilbertTensor.tmul ℂ φ₁ φ₂),
        HilbertTensor.mapL A (HilbertTensor.mapL B C)
          (threePartyReassoc (HilbertTensor.tmul ℂ φ₁ φ₂))⟫_ℂ := by
  let Φ := HilbertTensor.tmul ℂ φ₁ φ₂
  let re := threePartyReassoc (H_A := E₁) (H_BA := E₂) (H_BC := E₃) (H_C := E₄)
  rw [mapL_rankOne_rankOne, operatorTrace_rankOne_mul, threePartyTensorOp_def]
  exact (re.inner_map_eq_flip Φ (HilbertTensor.mapL A (HilbertTensor.mapL B C) (re Φ))).symm

private lemma mapL_rankOne_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (y : F) (z : HilbertTensor ℂ E F) :
    HilbertTensor.mapL (InnerProductSpace.rankOne ℂ x x) (InnerProductSpace.rankOne ℂ y y) z =
      ⟪HilbertTensor.tmul ℂ x y, z⟫_ℂ • HilbertTensor.tmul ℂ x y := by
  rw [mapL_rankOne_rankOne, InnerProductSpace.rankOne_apply]

private lemma operatorTrace_mapL_rankOne_threePartyTensorOp_rankOne {E₁ E₂ E₃ E₄ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃]
    [NormedAddCommGroup E₄] [InnerProductSpace ℂ E₄]
    (φ₁ : HilbertTensor ℂ E₁ E₂) (φ₂ : HilbertTensor ℂ E₃ E₄)
    (v₁ : E₁) (v₂ : HilbertTensor ℂ E₂ E₃) (v₃ : E₄) :
    ((HilbertTensor.mapL (InnerProductSpace.rankOne ℂ φ₁ φ₁)
        (InnerProductSpace.rankOne ℂ φ₂ φ₂)) *
      threePartyTensorOp (InnerProductSpace.rankOne ℂ v₁ v₁)
        (InnerProductSpace.rankOne ℂ v₂ v₂)
        (InnerProductSpace.rankOne ℂ v₃ v₃)).operatorTrace =
      ⟪HilbertTensor.tmul ℂ v₁ (HilbertTensor.tmul ℂ v₂ v₃),
        threePartyReassoc (HilbertTensor.tmul ℂ φ₁ φ₂)⟫_ℂ *
      ⟪threePartyReassoc (HilbertTensor.tmul ℂ φ₁ φ₂),
        HilbertTensor.tmul ℂ v₁ (HilbertTensor.tmul ℂ v₂ v₃)⟫_ℂ := by
  rw [operatorTrace_mapL_rankOne_threePartyTensorOp, mapL_rankOne_rankOne,
    mapL_rankOne_apply v₁ (HilbertTensor.tmul ℂ v₂ v₃), inner_smul_right]

private lemma inner_tmul_ket_bellPhiPlus (i j : Fin 2) :
    ⟪HilbertTensor.tmul ℂ (if i = 0 then ket0 else ket1) (if j = 0 then ket0 else ket1),
      bellPhiPlus⟫_ℂ = if i = j then invSqrt2C else 0 := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · change ⟪HilbertTensor.tmul ℂ ket0 ket0, bellPhiPlus⟫_ℂ = invSqrt2C
    simp only [bellPhiPlus, inner_smul_right, inner_add_right, HilbertTensor.inner_tmul,
      inner_ket0_ket0, inner_ket0_ket1, mul_one, mul_zero, add_zero]
  · change ⟪HilbertTensor.tmul ℂ ket0 ket1, bellPhiPlus⟫_ℂ = 0
    simp only [bellPhiPlus, inner_smul_right, inner_add_right, HilbertTensor.inner_tmul,
      inner_ket1_ket0, inner_ket0_ket1, mul_zero, zero_mul, add_zero]
  · change ⟪HilbertTensor.tmul ℂ ket1 ket0, bellPhiPlus⟫_ℂ = 0
    simp only [bellPhiPlus, inner_smul_right, inner_add_right, HilbertTensor.inner_tmul,
      inner_ket1_ket0, inner_ket0_ket1, mul_zero, zero_mul, add_zero]
  · change ⟪HilbertTensor.tmul ℂ ket1 ket1, bellPhiPlus⟫_ℂ = invSqrt2C
    simp only [bellPhiPlus, inner_smul_right, inner_add_right, HilbertTensor.inner_tmul,
      inner_ket1_ket0, inner_ket1_ket1, mul_zero, zero_add, mul_one]

private lemma tmul_bellPhiPlus_left (y : Qubit) :
    HilbertTensor.tmul ℂ bellPhiPlus y =
      invSqrt2C • (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ ket0 ket0) y +
        HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ ket1 ket1) y) := by
  simp only [← HilbertTensor.tmulLeft_apply, bellPhiPlus, map_smul, map_add]

private lemma inner_bell_tmul_ket (a c : Fin 2) :
    ⟪HilbertTensor.tmul ℂ (if a = 0 then ket0 else ket1)
        (HilbertTensor.tmul ℂ bellPhiPlus (if c = 0 then ket0 else ket1)),
      threePartyReassoc (HilbertTensor.tmul ℂ bellPhiPlus bellPhiPlus)⟫_ℂ =
      if a = c then invSqrt2C * (2⁻¹ : ℂ) else 0 := by
  let ket : Fin 2 → Qubit := fun i ↦ if i = 0 then ket0 else ket1
  let ψ := HilbertTensor.tmul ℂ (ket a) (HilbertTensor.tmul ℂ bellPhiPlus (ket c))
  let re := threePartyReassoc (H_A := Qubit) (H_BA := Qubit) (H_BC := Qubit) (H_C := Qubit)
  have hre_ψ : re.symm ψ = invSqrt2C •
      (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ (ket a) ket0)
          (HilbertTensor.tmul ℂ ket0 (ket c)) +
        HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ (ket a) ket1)
          (HilbertTensor.tmul ℂ ket1 (ket c))) := by
    have h1 : ψ = invSqrt2C •
        (HilbertTensor.tmul ℂ (ket a)
            (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ ket0 ket0) (ket c)) +
          HilbertTensor.tmul ℂ (ket a)
            (HilbertTensor.tmul ℂ (HilbertTensor.tmul ℂ ket1 ket1) (ket c))) := by
      dsimp only [ψ]; rw [tmul_bellPhiPlus_left]
      simp only [← HilbertTensor.tmulRight_apply, map_smul, map_add]
    rw [h1, map_smul, map_add, threePartyReassoc_symm_tmul, threePartyReassoc_symm_tmul]
  have hfin : ⟪ψ, re (HilbertTensor.tmul ℂ bellPhiPlus bellPhiPlus)⟫_ℂ =
      if a = c then invSqrt2C * (2⁻¹ : ℂ) else 0 := by
    rw [← re.symm.inner_map_map ψ (re _), re.symm_apply_apply, hre_ψ, inner_smul_left,
      inner_add_left, starRingEnd_apply, star_invSqrt2C, HilbertTensor.inner_tmul,
      HilbertTensor.inner_tmul]
    have h0a := inner_tmul_ket_bellPhiPlus a 0
    have h0c := inner_tmul_ket_bellPhiPlus 0 c
    have h1a := inner_tmul_ket_bellPhiPlus a 1
    have h1c := inner_tmul_ket_bellPhiPlus 1 c
    change invSqrt2C *
        (⟪HilbertTensor.tmul ℂ (ket a) (ket 0), bellPhiPlus⟫_ℂ *
          ⟪HilbertTensor.tmul ℂ (ket 0) (ket c), bellPhiPlus⟫_ℂ +
        ⟪HilbertTensor.tmul ℂ (ket a) (ket 1), bellPhiPlus⟫_ℂ *
          ⟪HilbertTensor.tmul ℂ (ket 1) (ket c), bellPhiPlus⟫_ℂ) = _
    rw [h0a, h0c, h1a, h1c]
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · simp [invSqrt2C_mul_self]
    · simp
    · simp
    · simp [invSqrt2C_mul_self]
  exact hfin

private lemma twoQubitSwappingDist_zero_b0_eval (a c : Fin 2) :
    twoQubitSwappingDist 0 () 0 a 0 c = if a = c then 1 / 8 else 0 := by
  let ket : Fin 2 → Qubit := fun i ↦ if i = 0 then ket0 else ket1
  have hqa : qubitZXPOVM 0 a = InnerProductSpace.rankOne ℂ (ket a) (ket a) := by
    fin_cases a <;> rfl
  have hqc : qubitZXPOVM 0 c = InnerProductSpace.rankOne ℂ (ket c) (ket c) := by
    fin_cases c <;> rfl
  rw [twoQubitSwappingDist, hqa, hqc, show bellSwapPOVM () 0 = bellDensity from rfl]
  dsimp only [bellDensity]
  rw [operatorTrace_mapL_rankOne_threePartyTensorOp_rankOne bellPhiPlus bellPhiPlus
    (ket a) bellPhiPlus (ket c)]
  have hinner := inner_bell_tmul_ket a c
  have hinner' :
      ⟪threePartyReassoc (HilbertTensor.tmul ℂ bellPhiPlus bellPhiPlus),
        HilbertTensor.tmul ℂ (ket a) (HilbertTensor.tmul ℂ bellPhiPlus (ket c))⟫_ℂ =
      starRingEnd ℂ (if a = c then invSqrt2C * (2⁻¹ : ℂ) else 0) := by
    rw [← inner_conj_symm]; exact congrArg (starRingEnd ℂ) hinner
  rw [hinner, hinner']
  split_ifs
  · simp only [starRingEnd_apply, map_mul, star_invSqrt2C, map_inv₀, map_ofNat]
    have h : (invSqrt2C * (2⁻¹ : ℂ)) * (invSqrt2C * (2⁻¹ : ℂ)) = (1 / 8 : ℂ) := by
      calc (invSqrt2C * (2⁻¹ : ℂ)) * (invSqrt2C * (2⁻¹ : ℂ))
          = (invSqrt2C * invSqrt2C) * (2⁻¹ * 2⁻¹ : ℂ) := by ring
        _ = (1 / 8 : ℂ) := by rw [invSqrt2C_mul_self]; norm_num
    rw [h]; norm_num
  · simp

/-- Explicit non-zero value of the two-qubit entanglement-swapping distribution:
`twoQubitSwappingDist 0 () 0 0 0 0 = 1 / 8`. -/
theorem twoQubitSwappingDist_zero_zero_zero : twoQubitSwappingDist 0 () 0 0 0 0 = 1 / 8 := by
  simpa using twoQubitSwappingDist_zero_b0_eval 0 0

/-- Explicit anti-correlated zero value of the two-qubit entanglement-swapping distribution:
`twoQubitSwappingDist 0 () 0 0 0 1 = 0`. -/
theorem twoQubitSwappingDist_zero_zero_one : twoQubitSwappingDist 0 () 0 0 0 1 = 0 := by
  simpa using twoQubitSwappingDist_zero_b0_eval 0 1

end TwoQubitSwapping

end Papers.arxiv_2212_11299
