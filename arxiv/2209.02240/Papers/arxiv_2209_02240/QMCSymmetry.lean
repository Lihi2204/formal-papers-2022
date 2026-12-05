/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Papers.arxiv_2209_02240.PetzEquality
import Papers.arxiv_2209_02240.Prelims
import Papers.arxiv_2209_02240.ProtocolLift

/-!
# Left/Right Petz Symmetry of Tripartite Quantum Markov Chains

This module establishes the left/right Petz symmetry of tripartite quantum Markov chains
(`main.tex` L1242–1245) unconditionally under standard Lean axioms, together with functional
calculus commutation and support-projection identities for product and lifted operators:

* `isQuantumMarkovChain_eq_petzRecoveryStateLeft`: every tripartite quantum Markov chain satisfies
  `ρ = petzRecoveryStateLeft ρ`, proved unconditionally via Lemma 2.5 (`lemma_2_5_petz_equality`).
* `swapABC`, `reindex_swapABC_petzRecoveryStateLeft`, and `isQuantumMarkovChain_swapABC`:
  swapping the outer subsystems `A ↔ C` interchanges left and right Petz recovery states and
  preserves `IsQuantumMarkovChain`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Functional Calculus Identities for Product and Lifted Matrices -/

section FunctionalCalculusHelpers

/-- Star-algebra homomorphism `M ↦ 1_α ⊗ₖ M`. -/
private def oneKroneckerStarAlgHom (α κ : Type*) [Fintype α] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] :
    Matrix κ κ ℂ →⋆ₐ[ℂ] Matrix (α × κ) (α × κ) ℂ where
  toFun M := (1 : Matrix α α ℂ) ⊗ₖ M
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := by ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩; simp [kroneckerMap_apply]
  map_add' X Y := by ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩; simp [kroneckerMap_apply, mul_add]
  commutes' r := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
      kroneckerMap_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hk : k₁ = k₂ <;> simp [ha, hk]
  map_star' M := by simp [Matrix.star_eq_conjTranspose, conjTranspose_kronecker]

/-- Star-algebra homomorphism `M ↦ M ⊗ₖ 1_κ`. -/
private def kroneckerOneStarAlgHom (α κ : Type*) [Fintype α] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] :
    Matrix α α ℂ →⋆ₐ[ℂ] Matrix (α × κ) (α × κ) ℂ where
  toFun M := M ⊗ₖ (1 : Matrix κ κ ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := by ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩; simp [kroneckerMap_apply]
  map_add' X Y := by ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩; simp [kroneckerMap_apply, add_mul]
  commutes' r := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
      kroneckerMap_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hk : k₁ = k₂ <;> simp [ha, hk]
  map_star' M := by simp [Matrix.star_eq_conjTranspose, conjTranspose_kronecker]

private theorem liftBC_eq_one_kronecker {A B C : Type*} [DecidableEq A]
    (Y : Matrix (B × C) (B × C) ℂ) :
    liftBC (A := A) Y = (1 : Matrix A A ℂ) ⊗ₖ Y := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp [liftBC_apply, kroneckerMap_apply, Matrix.one_apply]

private theorem liftAB_eq_reindex_kronecker_one {A B C : Type*} [DecidableEq C]
    (X : Matrix (A × B) (A × B) ℂ) :
    liftAB (C := C) X =
      Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)
        (X ⊗ₖ (1 : Matrix C C ℂ)) := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp [liftAB_apply, Matrix.reindex_apply, kroneckerMap_apply, Matrix.one_apply]

/-- `supportProj M` agrees with `cfc supportFn M` for Hermitian `M`. -/
theorem supportProj_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    supportProj M = cfc supportFn M := by
  rw [supportProj_spectral hM, hM.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

/-- `matrixInvSqrt M` agrees with `cfc invSqrtFn M` for Hermitian `M`. -/
theorem matrixInvSqrt_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    matrixInvSqrt M = cfc invSqrtFn M := by
  rw [matrixInvSqrt_spectral hM, hM.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

/-- Functional calculus commutes with `1_α ⊗ₖ ·`. -/
theorem cfc_one_kronecker {α κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] (f : ℝ → ℝ) {M : Matrix κ κ ℂ} (hM : M.IsHermitian) :
    cfc f ((1 : Matrix α α ℂ) ⊗ₖ M) = (1 : Matrix α α ℂ) ⊗ₖ cfc f M := by
  let F := oneKroneckerStarAlgHom α κ
  have h := StarAlgHomClass.map_cfc F f M (M.finite_real_spectrum.continuousOn _)
    F.toAlgHom.toLinearMap.continuous_of_finiteDimensional
    hM.isSelfAdjoint (hM.isSelfAdjoint.map F)
  exact h.symm

/-- Functional calculus commutes with `· ⊗ₖ 1_κ`. -/
theorem cfc_kronecker_one {α κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] (f : ℝ → ℝ) {M : Matrix α α ℂ} (hM : M.IsHermitian) :
    cfc f (M ⊗ₖ (1 : Matrix κ κ ℂ)) = cfc f M ⊗ₖ (1 : Matrix κ κ ℂ) := by
  let F := kroneckerOneStarAlgHom α κ
  have h := StarAlgHomClass.map_cfc F f M (M.finite_real_spectrum.continuousOn _)
    F.toAlgHom.toLinearMap.continuous_of_finiteDimensional
    hM.isSelfAdjoint (hM.isSelfAdjoint.map F)
  exact h.symm

/-- Functional calculus commutes with `liftBC`. -/
theorem cfc_liftBC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (f : ℝ → ℝ)
    {Y : Matrix (B × C) (B × C) ℂ} (hY : Y.IsHermitian) :
    cfc f (liftBC (A := A) Y) = liftBC (A := A) (cfc f Y) := by
  rw [liftBC_eq_one_kronecker, liftBC_eq_one_kronecker]
  exact cfc_one_kronecker f hY

/-- Functional calculus commutes with `liftAB`. -/
theorem cfc_liftAB {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (f : ℝ → ℝ)
    {X : Matrix (A × B) (A × B) ℂ} (hX : X.IsHermitian) :
    cfc f (liftAB (C := C) X) = liftAB (C := C) (cfc f X) := by
  let F := (Matrix.reindexStarAlgEquiv ℂ ℂ (Equiv.prodAssoc A B C)).toStarAlgHom.comp
    (kroneckerOneStarAlgHom (A × B) C)
  have hF : ∀ M : Matrix (A × B) (A × B) ℂ, F M = liftAB (C := C) M := fun M => by
    change Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)
      (M ⊗ₖ (1 : Matrix C C ℂ)) = liftAB (C := C) M
    exact (liftAB_eq_reindex_kronecker_one M).symm
  have h := StarAlgHomClass.map_cfc F f X (X.finite_real_spectrum.continuousOn _)
    F.toAlgHom.toLinearMap.continuous_of_finiteDimensional
    hX.isSelfAdjoint (hX.isSelfAdjoint.map F)
  rw [hF, hF] at h
  exact h.symm

/-- Scaling law for `cfc`: `cfc f (c • M) = cfc (fun x => f (c * x)) M`. -/
theorem cfc_smul_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) {c : ℝ} {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    cfc f ((c : ℂ) • M) = cfc (fun x => f (c * x)) M := by
  have hsa : IsSelfAdjoint M := hM.isSelfAdjoint
  have hcm : (c : ℂ) • M = cfc (fun x : ℝ => c * x) M := by
    rw [cfc_const_mul c (fun x : ℝ => x) M (hf := continuousOn_id), cfc_id' ℝ M]
    ext i j; simp [Complex.real_smul]
  rw [hcm]
  have hcomp := cfc_comp f (fun x : ℝ => c * x) M
    (hg := (M.finite_real_spectrum.image (fun x : ℝ => c * x)).continuousOn _)
    (hf := M.finite_real_spectrum.continuousOn _)
  exact hcomp.symm

/-- Scaling law for `cfc Real.log` on positive semidefinite matrices (`0 < c`). -/
private theorem cfc_log_smul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 < c) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    cfc Real.log ((c : ℂ) • M) = (Real.log c : ℂ) • supportProj M + cfc Real.log M := by
  have hsa : IsSelfAdjoint M := hM.isHermitian.isSelfAdjoint
  rw [cfc_smul_real Real.log hM.isHermitian]
  have hcongr : cfc (fun x => Real.log (c * x)) M =
      cfc (fun x => Real.log c * supportFn x + Real.log x) M := by
    refine cfc_congr fun x hx => ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_posSemidef hM hx
    rcases hx0.eq_or_lt with rfl | hpos
    · simp [supportFn_of_nonpos le_rfl]
    · rw [Real.log_mul hc.ne' hpos.ne', supportFn_of_pos hpos, mul_one]
  rw [hcongr, cfc_add (hf := M.finite_real_spectrum.continuousOn _)
      (hg := M.finite_real_spectrum.continuousOn _),
    cfc_const_mul (Real.log c) supportFn M (hf := M.finite_real_spectrum.continuousOn _),
    ← supportProj_eq_cfc hM.isHermitian]
  have hsmul : Real.log c • supportProj M = (Real.log c : ℂ) • supportProj M := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]

/-- Scaling law for `cfc Real.sqrt` on positive semidefinite matrices (`0 < c`). -/
theorem cfc_sqrt_smul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 < c) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    cfc Real.sqrt ((c : ℂ) • M) = (Real.sqrt c : ℂ) • cfc Real.sqrt M := by
  have hsa : IsSelfAdjoint M := hM.isHermitian.isSelfAdjoint
  rw [cfc_smul_real Real.sqrt hM.isHermitian]
  have hcongr : cfc (fun x => Real.sqrt (c * x)) M =
      cfc (fun x => Real.sqrt c * Real.sqrt x) M := by
    refine cfc_congr fun x _ => Real.sqrt_mul hc.le x
  rw [hcongr, cfc_const_mul (Real.sqrt c) Real.sqrt M (hf := M.finite_real_spectrum.continuousOn _)]
  ext i j; simp [Complex.real_smul]

/-- Scaling law for `matrixInvSqrt` on positive semidefinite matrices (`0 < c`). -/
theorem matrixInvSqrt_smul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 < c) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    matrixInvSqrt ((c : ℂ) • M) = ((Real.sqrt c)⁻¹ : ℂ) • matrixInvSqrt M := by
  have hcm_psd : ((c : ℂ) • M).PosSemidef := by
    have heq : (c : ℂ) • M = c • M := by ext i j; simp [Complex.real_smul]
    rw [heq]; exact hM.smul hc.le
  have hsa : IsSelfAdjoint M := hM.isHermitian.isSelfAdjoint
  rw [matrixInvSqrt_eq_cfc hcm_psd.isHermitian, matrixInvSqrt_eq_cfc hM.isHermitian,
    cfc_smul_real invSqrtFn hM.isHermitian]
  have hcongr : cfc (fun x => invSqrtFn (c * x)) M =
      cfc (fun x => (Real.sqrt c)⁻¹ * invSqrtFn x) M := by
    refine cfc_congr fun x hx => ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_posSemidef hM hx
    rcases hx0.eq_or_lt with rfl | hpos
    · simp [invSqrtFn_of_nonpos le_rfl]
    · rw [invSqrtFn_of_pos (mul_pos hc hpos), invSqrtFn_of_pos hpos, Real.sqrt_mul hc.le, mul_inv]
  rw [hcongr, cfc_const_mul (Real.sqrt c)⁻¹ invSqrtFn M
    (hf := M.finite_real_spectrum.continuousOn _)]
  ext i j; simp [Complex.real_smul]

end FunctionalCalculusHelpers

/-! ### Support Projections and Product-Reference Relative Entropy -/

section LeftRightSymmetry

private theorem posSemidef_partialTraceLeft {α κ : Type*} [Fintype α]
    {ρ : Matrix (α × κ) (α × κ) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceLeft ρ).PosSemidef := by
  rw [partialTraceLeft_eq_sum_submatrix]
  exact Matrix.posSemidef_sum Finset.univ fun a _ => hρ.submatrix (fun k => (a, k))

/-- Support projection satisfies `supportProj σ * ρ = ρ` whenever `SupportLE ρ σ` holds. -/
private theorem supportProj_mul_eq_of_supportLE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hs : SupportLE ρ σ) :
    supportProj σ * ρ = ρ := by
  have hright : ρ * (1 - supportProj σ) = 0 := by
    ext i j
    have hv : σ *ᵥ (fun k => (1 - supportProj σ) k j) = 0 := by
      have hmul : σ * (1 - supportProj σ) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, self_mul_supportProj_eq hσ, sub_self]
      ext k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hmul k) j
    have hρv := hs _ hv
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun hρv i
  have hρP : ρ * supportProj σ = ρ := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hright
    exact hright.symm
  have hct := congrArg Matrix.conjTranspose hρP
  rw [conjTranspose_mul, hρ.isHermitian.eq, (posSemidef_supportProj σ).isHermitian.eq] at hct
  exact hct

/-- Conversely, `supportProj σ * ρ = ρ` implies `SupportLE ρ σ` for PSD `ρ, σ`. -/
private theorem supportLE_of_supportProj_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hP : supportProj σ * ρ = ρ) : SupportLE ρ σ := by
  have hρP : ρ * supportProj σ = ρ := by
    have hct := congrArg Matrix.conjTranspose hP
    rw [conjTranspose_mul, hρ.isHermitian.eq, (posSemidef_supportProj σ).isHermitian.eq] at hct
    exact hct
  have hsp : supportProj σ = matrixInvSqrt σ * (matrixInvSqrt σ * σ) := by
    rw [matrixInvSqrt_mul_self hσ, matrixInvSqrt_mul_sqrt hσ]
  intro v hv
  have hPv : supportProj σ *ᵥ v = 0 := by
    rw [hsp, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero, mulVec_zero]
  rw [← hρP, ← mulVec_mulVec, hPv, mulVec_zero]

/-- For PSD `ρ` on `α × κ`, `1_α ⊗ₖ supportProj (partialTraceLeft ρ)` fixes `ρ` on the left. -/
theorem one_kronecker_supportProj_partialTraceLeft_mul {α κ : Type*}
    [Fintype α] [Fintype κ] [DecidableEq α] [DecidableEq κ]
    {ρ : Matrix (α × κ) (α × κ) ℂ} (hρ : ρ.PosSemidef) :
    ((1 : Matrix α α ℂ) ⊗ₖ supportProj (partialTraceLeft ρ)) * ρ = ρ := by
  have hpt_psd : (partialTraceLeft ρ).PosSemidef := posSemidef_partialTraceLeft hρ
  set P : Matrix κ κ ℂ := supportProj (partialTraceLeft ρ)
  set Q : Matrix (α × κ) (α × κ) ℂ := (1 : Matrix α α ℂ) ⊗ₖ (1 - P)
  have hPh : Pᴴ = P := (posSemidef_supportProj _).isHermitian.eq
  have hPid : P * P = P := supportProj_mul_supportProj hpt_psd.isHermitian
  have hQh : Qᴴ = Q := by
    simp only [Q, conjTranspose_kronecker, conjTranspose_one, conjTranspose_sub, hPh]
  have hQid : Q * Q = Q := by
    simp only [Q, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hPid]
    congr 1; abel
  have htr0 : ((Q * CFC.sqrt ρ) * (Q * CFC.sqrt ρ)ᴴ).trace.re = 0 := by
    have hsρ : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    have h1 : ((Q * CFC.sqrt ρ) * (Q * CFC.sqrt ρ)ᴴ).trace = (Q * ρ).trace := by
      calc ((Q * CFC.sqrt ρ) * (Q * CFC.sqrt ρ)ᴴ).trace
          = (Q * (CFC.sqrt ρ * CFC.sqrt ρ) * Q).trace := by
            simp only [conjTranspose_mul, hsρ, hQh, Matrix.mul_assoc]
        _ = (Q * Q * ρ).trace := by
            rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, trace_mul_comm _ Q]
            simp only [Matrix.mul_assoc]
        _ = (Q * ρ).trace := by rw [hQid]
    rw [h1, ← trace_partialTraceLeft (Q * ρ)]
    have hpt' : partialTraceLeft (Q * ρ) = (1 - P) * partialTraceLeft ρ := by
      ext k₁ k₂
      simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, Q,
        kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      calc ∑ a : α, ∑ a' : α, ∑ k : κ,
              (if a = a' then (1 - P) k₁ k * ρ (a', k) (a, k₂) else 0)
          = ∑ a : α, ∑ k : κ, (1 - P) k₁ k * ρ (a, k) (a, k₂) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
            · simp
        _ = ∑ k : κ, (1 - P) k₁ k * ∑ a : α, ρ (a, k) (a, k₂) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    rw [hpt', Matrix.sub_mul, Matrix.one_mul, supportProj_mul_self_eq hpt_psd,
      sub_self, trace_zero, Complex.zero_re]
  have hQsqrt : Q * CFC.sqrt ρ = 0 := by
    have hhs : hilbertSchmidtNorm (Q * CFC.sqrt ρ) ^ 2 = 0 := by
      rw [hilbertSchmidtNorm_sq, trace_mul_comm, htr0]
    exact (hilbertSchmidtNorm_eq_zero_iff _).mp
      (by nlinarith [hilbertSchmidtNorm_nonneg (Q * CFC.sqrt ρ)])
  have hQρ : Q * ρ = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, ← Matrix.mul_assoc, hQsqrt, Matrix.zero_mul]
  have hQeq : Q = 1 - (1 : Matrix α α ℂ) ⊗ₖ P := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    simp only [Q, Matrix.sub_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> simp [ha, mul_sub]
  rw [hQeq, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hQρ
  exact hQρ.symm

/-- For PSD `ρ` on `α × κ`, `supportProj (partialTraceRight ρ) ⊗ₖ 1_κ` fixes `ρ` on the left. -/
theorem supportProj_partialTraceRight_kronecker_one_mul {α κ : Type*}
    [Fintype α] [Fintype κ] [DecidableEq α] [DecidableEq κ]
    {ρ : Matrix (α × κ) (α × κ) ℂ} (hρ : ρ.PosSemidef) :
    (supportProj (partialTraceRight ρ) ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ = ρ := by
  let e := Equiv.prodComm α κ
  have hre : (Matrix.reindex e e ρ).PosSemidef := hρ.submatrix e.symm
  have hpt : partialTraceLeft (Matrix.reindex e e ρ) = partialTraceRight ρ := by
    ext a₁ a₂
    simp [partialTraceLeft_apply, partialTraceRight_apply, Matrix.reindex_apply, e]
  have h1 := one_kronecker_supportProj_partialTraceLeft_mul hre
  rw [hpt] at h1
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  have h2 := congrFun (congrFun h1 (k₁, a₁)) (k₂, a₂)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk] at h2 ⊢
  rw [Finset.sum_comm]
  convert h2 using 2 with k
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Exact trace-log formula for `relativeEntropyReal ρ ((1/d_A) • (1_A ⊗ₖ Y))`. -/
private theorem relativeEntropyReal_one_kronecker {α κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] [Nonempty α]
    {ρ : Matrix (α × κ) (α × κ) ℂ} {Y : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hY : Y.PosSemidef)
    (hs : SupportLE ρ (((Fintype.card α : ℂ)⁻¹) • ((1 : Matrix α α ℂ) ⊗ₖ Y))) :
    relativeEntropyReal ρ (((Fintype.card α : ℂ)⁻¹) • ((1 : Matrix α α ℂ) ⊗ₖ Y)) =
      (ρ * cfc Real.log ρ).trace.re + Real.log (Fintype.card α : ℝ) -
        (partialTraceLeft ρ * cfc Real.log Y).trace.re := by
  have ha_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : (0 : ℝ) < (Fintype.card α : ℝ)⁻¹ := inv_pos.mpr ha_pos
  have h1Y_psd : ((1 : Matrix α α ℂ) ⊗ₖ Y).PosSemidef := Matrix.PosSemidef.one.kronecker hY
  have hσ_psd : (((Fintype.card α : ℂ)⁻¹) • ((1 : Matrix α α ℂ) ⊗ₖ Y)).PosSemidef := by
    have heq : (((Fintype.card α : ℂ)⁻¹) • ((1 : Matrix α α ℂ) ⊗ₖ Y)) =
        ((Fintype.card α : ℝ)⁻¹ : ℝ) • ((1 : Matrix α α ℂ) ⊗ₖ Y) := by
      ext i j; simp [Complex.real_smul]
    rw [heq]; exact h1Y_psd.smul hc_pos.le
  have hsp_eq : supportProj (((Fintype.card α : ℂ)⁻¹) • ((1 : Matrix α α ℂ) ⊗ₖ Y)) =
      supportProj ((1 : Matrix α α ℂ) ⊗ₖ Y) := by
    rw [supportProj_eq_cfc hσ_psd.isHermitian, supportProj_eq_cfc h1Y_psd.isHermitian,
      show ((Fintype.card α : ℂ)⁻¹) = (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      cfc_smul_real supportFn h1Y_psd.isHermitian]
    refine cfc_congr fun x hx => ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_posSemidef h1Y_psd hx
    rcases hx0.eq_or_lt with rfl | hpos
    · simp [supportFn_of_nonpos le_rfl]
    · rw [supportFn_of_pos (mul_pos hc_pos hpos), supportFn_of_pos hpos]
  have hρP : ρ * supportProj ((1 : Matrix α α ℂ) ⊗ₖ Y) = ρ := by
    have h1 := supportProj_mul_eq_of_supportLE hρ.posSemidef hσ_psd hs
    rw [hsp_eq] at h1
    have hct := congrArg Matrix.conjTranspose h1
    rw [conjTranspose_mul, hρ.posSemidef.isHermitian.eq,
      (posSemidef_supportProj _).isHermitian.eq] at hct
    exact hct
  have hlog_eq : cfc Real.log (((Fintype.card α : ℂ)⁻¹) • ((1 : Matrix α α ℂ) ⊗ₖ Y)) =
      (Real.log (Fintype.card α : ℝ)⁻¹ : ℂ) • supportProj ((1 : Matrix α α ℂ) ⊗ₖ Y) +
        (1 : Matrix α α ℂ) ⊗ₖ cfc Real.log Y := by
    have h1 := cfc_log_smul_pos hc_pos h1Y_psd
    have h2 : (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card α : ℂ)⁻¹ := by push_cast; rfl
    rw [h2] at h1
    rw [h1, cfc_one_kronecker Real.log hY.isHermitian]
  have htr_logY : (ρ * ((1 : Matrix α α ℂ) ⊗ₖ cfc Real.log Y)).trace =
      (partialTraceLeft ρ * cfc Real.log Y).trace := by
    rw [← trace_partialTraceLeft]
    congr 1
    ext k₁ k₂
    simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    calc ∑ a : α, ∑ a' : α, ∑ k : κ,
            ρ (a, k₁) (a', k) * ((if a' = a then 1 else 0) * cfc Real.log Y k k₂)
        = ∑ a : α, ∑ k : κ, ρ (a, k₁) (a, k) * cfc Real.log Y k k₂ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
          · simp
      _ = ∑ k : κ, (∑ a : α, ρ (a, k₁) (a, k)) * cfc Real.log Y k k₂ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  unfold relativeEntropyReal
  rw [hlog_eq, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, hρP, trace_sub, trace_add,
    trace_smul, hρ.trace_eq_one, htr_logY, smul_eq_mul, mul_one, Real.log_inv]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  ring

/-- Exact trace-log formula for `relativeEntropyReal ρ ((1/d_κ) • (X ⊗ₖ 1_κ))`. -/
private theorem relativeEntropyReal_kronecker_one {α κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] [Nonempty κ]
    {ρ : Matrix (α × κ) (α × κ) ℂ} {X : Matrix α α ℂ}
    (hρ : IsDensityMatrix ρ) (hX : X.PosSemidef)
    (hs : SupportLE ρ (((Fintype.card κ : ℂ)⁻¹) • (X ⊗ₖ (1 : Matrix κ κ ℂ)))) :
    relativeEntropyReal ρ (((Fintype.card κ : ℂ)⁻¹) • (X ⊗ₖ (1 : Matrix κ κ ℂ))) =
      (ρ * cfc Real.log ρ).trace.re + Real.log (Fintype.card κ : ℝ) -
        (partialTraceRight ρ * cfc Real.log X).trace.re := by
  let e := Equiv.prodComm α κ
  have hre_ρ : IsDensityMatrix (Matrix.reindex e e ρ) := isDensityMatrix_reindex e hρ
  have hre_σ : Matrix.reindex e e (((Fintype.card κ : ℂ)⁻¹) • (X ⊗ₖ (1 : Matrix κ κ ℂ))) =
      ((Fintype.card κ : ℂ)⁻¹) • ((1 : Matrix κ κ ℂ) ⊗ₖ X) := by
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
    simp [Matrix.reindex_apply, e, kroneckerMap_apply, Matrix.one_apply, mul_comm]
  have hσ_psd : (((Fintype.card κ : ℂ)⁻¹) • (X ⊗ₖ (1 : Matrix κ κ ℂ))).PosSemidef := by
    have hc : (0 : ℝ) < (Fintype.card κ : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have heq : (((Fintype.card κ : ℂ)⁻¹) • (X ⊗ₖ (1 : Matrix κ κ ℂ))) =
        ((Fintype.card κ : ℝ)⁻¹ : ℝ) • (X ⊗ₖ (1 : Matrix κ κ ℂ)) := by
      ext i j; simp [Complex.real_smul]
    rw [heq]; exact (hX.kronecker Matrix.PosSemidef.one).smul hc.le
  have hs' : SupportLE (Matrix.reindex e e ρ)
      (((Fintype.card κ : ℂ)⁻¹) • ((1 : Matrix κ κ ℂ) ⊗ₖ X)) := by
    rw [← hre_σ]; exact hs.submatrix hσ_psd e.symm
  have hrel_eq : relativeEntropyReal (Matrix.reindex e e ρ)
        (((Fintype.card κ : ℂ)⁻¹) • ((1 : Matrix κ κ ℂ) ⊗ₖ X)) =
      relativeEntropyReal ρ (((Fintype.card κ : ℂ)⁻¹) • (X ⊗ₖ (1 : Matrix κ κ ℂ))) := by
    have h1 := relativeEntropy_reindex e hρ.posSemidef.isHermitian hσ_psd
    rw [hre_σ, relativeEntropy_of_supportLE hs', relativeEntropy_of_supportLE hs] at h1
    exact WithTop.coe_injective h1
  have hpt : partialTraceLeft (Matrix.reindex e e ρ) = partialTraceRight ρ := by
    ext a₁ a₂; simp [partialTraceLeft_apply, partialTraceRight_apply, Matrix.reindex_apply, e]
  have htr_log : (Matrix.reindex e e ρ * cfc Real.log (Matrix.reindex e e ρ)).trace.re =
      (ρ * cfc Real.log ρ).trace.re := by
    let F := Matrix.reindexStarAlgEquiv ℂ ℂ e
    have hlog : F (cfc Real.log ρ) = cfc Real.log (F ρ) :=
      StarAlgHomClass.map_cfc F Real.log ρ (ρ.finite_real_spectrum.continuousOn _)
        F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
        hρ.posSemidef.isHermitian.isSelfAdjoint (hρ.posSemidef.isHermitian.isSelfAdjoint.map F)
    have htr : ∀ M : Matrix (α × κ) (α × κ) ℂ, (F M).trace = M.trace := fun M => by
      change (Matrix.reindex e e M).trace = M.trace
      simpa only [Matrix.trace, diag_apply, reindex_apply, submatrix_apply] using
        e.symm.sum_comp fun i => M i i
    change (F ρ * cfc Real.log (F ρ)).trace.re = _
    rw [← hlog, ← map_mul, htr]
  rw [← hrel_eq, relativeEntropyReal_one_kronecker hre_ρ hX hs', hpt, htr_log]

/-- Partial trace over `C` as an explicit `QuantumChannel (A × B × C) (A × B) C`. -/
noncomputable def partialTraceCChannel (A B C : Type*) [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    QuantumChannel (A × B × C) (A × B) C where
  kraus c := Matrix.of fun ab abc => if abc = (ab.1, ab.2, c) then 1 else 0
  trace_preserving := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq]
    rw [Finset.sum_eq_single c₁]
    · rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
            simp [ha, hb, hc, eq_comm]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
      · simp
    · intro c _ hc
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc]
    · simp

/-- Applying `partialTraceCChannel` equals `partialTraceC`. -/
theorem partialTraceCChannel_apply {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (M : Matrix (A × B × C) (A × B × C) ℂ) :
    (partialTraceCChannel A B C).apply M = partialTraceC M := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [QuantumChannel.apply_eq_sum]
  simp only [partialTraceCChannel, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    of_apply, partialTraceC_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single b₂]
    · rw [Finset.sum_eq_single c]
      · simp only [and_self, ↓reduceIte, star_one, mul_one]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · rw [Finset.sum_eq_single c]
            · simp
            · intro c' _ hc'; simp [hc']
            · simp
          · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [hb']
          · simp
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha']
        · simp
      · intro c' _ hc'; simp [hc']
      · simp
    · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [hb']
    · simp
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha']
  · simp

private theorem partialTraceCChannel_adjoint {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (X : Matrix (A × B) (A × B) ℂ) :
    (partialTraceCChannel A B C).adjoint X = liftAB X := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  rw [QuantumChannel.adjoint_eq_sum]
  simp only [partialTraceCChannel, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    of_apply, liftAB_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single c₁]
  · rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · by_cases hc : c₁ = c₂ <;> simp [hc, eq_comm]
          · intro b' _ hb'; simp [Ne.symm hb']
          · simp
        · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
        · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · simp
    · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
    · simp
  · intro c _ hc
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc]
  · simp

/-- Partial trace over `A` as an explicit `QuantumChannel (A × B × C) (B × C) A`. -/
private noncomputable def partialTraceAChannel (A B C : Type*) [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    QuantumChannel (A × B × C) (B × C) A where
  kraus a := Matrix.of fun bc abc => if abc = (a, bc.1, bc.2) then 1 else 0
  trace_preserving := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single c₁]
        · by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
            simp [ha, hb, hc, eq_comm]
        · intro c _ hc; simp [Ne.symm hc]
        · simp
      · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]
      · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
    · simp

private theorem partialTraceAChannel_apply {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (M : Matrix (A × B × C) (A × B × C) ℂ) :
    (partialTraceAChannel A B C).apply M = partialTraceA M := by
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  rw [QuantumChannel.apply_eq_sum]
  simp only [partialTraceAChannel, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    of_apply, partialTraceA_eq, partialTraceLeft_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b₂]
    · rw [Finset.sum_eq_single c₂]
      · simp only [and_self, ↓reduceIte, star_one, mul_one]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b₁]
          · rw [Finset.sum_eq_single c₁]
            · simp
            · intro c' _ hc'; simp [hc']
            · simp
          · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [hb']
          · simp
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha']
        · simp
      · intro c' _ hc'; simp [hc']
      · simp
    · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [hb']
    · simp
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha']
  · simp

private theorem partialTraceAChannel_adjoint {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (Y : Matrix (B × C) (B × C) ℂ) :
    (partialTraceAChannel A B C).adjoint Y = liftBC Y := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  rw [QuantumChannel.adjoint_eq_sum]
  simp only [partialTraceAChannel, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    of_apply, liftBC_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single b₂]
    · rw [Finset.sum_eq_single c₂]
      · rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single c₁]
          · by_cases ha : a₁ = a₂ <;> simp [ha, eq_comm]
          · intro c' _ hc'; simp [Ne.symm hc']
          · simp
        · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb']
        · simp
      · intro c' _ hc'; simp [Ne.symm hc']
      · simp
    · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb']
    · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
  · simp

/-- **Left/Right Petz Symmetry of Quantum Markov Chains** (`main.tex` L1242–1245):
every tripartite quantum Markov chain (`ρ = petzRecoveryState ρ`) also equals its symmetric left
Petz recovery state `petzRecoveryStateLeft ρ = ρ_{AB}^{1/2} ρ_B^{-1/2} (I_A ⊗ ρ_{BC}) ρ_B^{-1/2}
ρ_{AB}^{1/2}`. Holds unconditionally for all density matrices (including singular marginals). -/
theorem isQuantumMarkovChain_eq_petzRecoveryStateLeft {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty C]
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : IsQuantumMarkovChain ρ) :
    ρ = petzRecoveryStateLeft ρ := by
  have hdA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdC_pos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let ΦC := partialTraceCChannel A B C
  let ΦA := partialTraceAChannel A B C
  let ρAB := partialTraceC ρ
  let ρBC := partialTraceA ρ
  let ρB := marginalB ρ
  have hρAB : IsDensityMatrix ρAB := isDensityMatrix_partialTraceC hρ.isDensity
  have hρBC : IsDensityMatrix ρBC := isDensityMatrix_partialTraceA hρ.isDensity
  have hρB : IsDensityMatrix ρB := isDensityMatrix_marginalB hρ.isDensity
  let σR : Matrix (A × B × C) (A × B × C) ℂ := ((Fintype.card A : ℂ)⁻¹) • liftBC ρBC
  let σL : Matrix (A × B × C) (A × B × C) ℂ := ((Fintype.card C : ℂ)⁻¹) • liftAB ρAB
  have hσR_d : IsDensityMatrix σR := by
    have heq : σR = embedBCProdMaxMixed (A := A) ρBC := by
      rw [embedBCProdMaxMixed_eq_reindex]
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      simp [σR, Matrix.reindex_apply, kroneckerMap_apply, Matrix.one_apply, mul_comm]
    rw [heq]; exact (isQuantumMarkovChain_embedBCProdMaxMixed hρBC).isDensity
  have hσL_d : IsDensityMatrix σL := by
    have heq : σL = embedABProdMaxMixed (C := C) ρAB := by
      rw [embedABProdMaxMixed_eq_reindex]
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      simp [σL, Matrix.reindex_apply, kroneckerMap_apply, Matrix.one_apply, mul_comm]
    rw [heq]; exact (isQuantumMarkovChain_embedABProdMaxMixed hρAB).isDensity
  have h1BC : (liftBC (A := A) ρBC).PosSemidef := by
    rw [liftBC_eq_one_kronecker]; exact Matrix.PosSemidef.one.kronecker hρBC.posSemidef
  have h1AB : (liftAB (C := C) ρAB).PosSemidef := by
    rw [liftAB_eq_reindex_kronecker_one]
    exact (hρAB.posSemidef.kronecker Matrix.PosSemidef.one).submatrix (Equiv.prodAssoc A B C).symm
  have hsR : SupportLE ρ σR := by
    refine supportLE_of_supportProj_mul_eq hρ.isDensity.posSemidef hσR_d.posSemidef ?_
    have hsp : supportProj σR = (1 : Matrix A A ℂ) ⊗ₖ supportProj ρBC := by
      rw [supportProj_eq_cfc hσR_d.posSemidef.isHermitian,
        show σR = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • liftBC ρBC by simp [σR],
        cfc_smul_real supportFn h1BC.isHermitian]
      have hcongr : cfc (fun x => supportFn ((Fintype.card A : ℝ)⁻¹ * x)) (liftBC (A := A) ρBC) =
          cfc supportFn (liftBC (A := A) ρBC) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spectrum_nonneg_of_posSemidef h1BC hx
        rcases hx0.eq_or_lt with rfl | hpos
        · simp [supportFn_of_nonpos le_rfl]
        · rw [supportFn_of_pos (mul_pos (inv_pos.mpr hdA_pos) hpos), supportFn_of_pos hpos]
      rw [hcongr, cfc_liftBC supportFn hρBC.posSemidef.isHermitian,
        ← supportProj_eq_cfc hρBC.posSemidef.isHermitian, liftBC_eq_one_kronecker]
    rw [hsp]
    exact one_kronecker_supportProj_partialTraceLeft_mul hρ.isDensity.posSemidef
  have hsL : SupportLE ρ σL := by
    refine supportLE_of_supportProj_mul_eq hρ.isDensity.posSemidef hσL_d.posSemidef ?_
    let e := (Equiv.prodAssoc A B C).symm
    have hsp : supportProj σL = liftAB (C := C) (supportProj ρAB) := by
      rw [supportProj_eq_cfc hσL_d.posSemidef.isHermitian,
        show σL = (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) • liftAB ρAB by simp [σL],
        cfc_smul_real supportFn h1AB.isHermitian]
      have hcongr : cfc (fun x => supportFn ((Fintype.card C : ℝ)⁻¹ * x)) (liftAB (C := C) ρAB) =
          cfc supportFn (liftAB (C := C) ρAB) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spectrum_nonneg_of_posSemidef h1AB hx
        rcases hx0.eq_or_lt with rfl | hpos
        · simp [supportFn_of_nonpos le_rfl]
        · rw [supportFn_of_pos (mul_pos (inv_pos.mpr hdC_pos) hpos), supportFn_of_pos hpos]
      rw [hcongr, cfc_liftAB supportFn hρAB.posSemidef.isHermitian,
        ← supportProj_eq_cfc hρAB.posSemidef.isHermitian]
    rw [hsp]
    have h2 := supportProj_partialTraceRight_kronecker_one_mul
      (hρ.isDensity.posSemidef.submatrix e.symm)
    have hpt : partialTraceRight (ρ.submatrix e.symm e.symm) = ρAB := rfl
    rw [hpt] at h2
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    have h3 := congrFun (congrFun h2 ((a₁, b₁), c₁)) ((a₂, b₂), c₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, e, Equiv.symm_symm, Equiv.prodAssoc_apply, liftAB_apply] at h3 ⊢
    exact h3
  have hΦC_σR : ΦC.apply σR = ((Fintype.card A : ℂ)⁻¹) • ((1 : Matrix A A ℂ) ⊗ₖ ρB) := by
    rw [partialTraceCChannel_apply]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [σR, partialTraceC_apply, Matrix.smul_apply, liftBC_apply, kroneckerMap_apply,
      Matrix.one_apply, smul_eq_mul, ρB, marginalB_eq, partialTraceRight_apply, Finset.mul_sum]
    rfl
  have hΦA_σL : ΦA.apply σL = ((Fintype.card C : ℂ)⁻¹) • (ρB ⊗ₖ (1 : Matrix C C ℂ)) := by
    rw [partialTraceAChannel_apply]
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [σL, partialTraceA_eq, partialTraceLeft_apply, Matrix.smul_apply, liftAB_apply,
      kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, ρB,
      marginalB_eq_partialTraceLeft_partialTraceC, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hPetzR : generalPetzMap ΦC σR (ΦC.apply ρ) = petzRecoveryState ρ := by
    rw [generalPetzMap_eq, hΦC_σR, partialTraceCChannel_apply, partialTraceCChannel_adjoint,
      petzRecoveryState_eq, petzTripartiteState_eq]
    have h1B : ((1 : Matrix A A ℂ) ⊗ₖ ρB).PosSemidef :=
      Matrix.PosSemidef.one.kronecker hρB.posSemidef
    have hs1 : CFC.sqrt σR =
        ((Real.sqrt (Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • liftBC (CFC.sqrt ρBC) := by
      have h := cfc_sqrt_smul_pos (inv_pos.mpr hdA_pos) h1BC
      have h2 : (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card A : ℂ)⁻¹ := by push_cast; rfl
      rw [h2] at h
      rw [cfcSqrt_eq_cfc_real_sqrt hσR_d.posSemidef,
        show σR = (Fintype.card A : ℂ)⁻¹ • liftBC ρBC from rfl, h,
        cfc_liftBC Real.sqrt hρBC.posSemidef.isHermitian,
        ← cfcSqrt_eq_cfc_real_sqrt hρBC.posSemidef]
    have hi1 : matrixInvSqrt (((Fintype.card A : ℂ)⁻¹) • ((1 : Matrix A A ℂ) ⊗ₖ ρB)) =
        ((Real.sqrt (Fintype.card A : ℝ)⁻¹)⁻¹ : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ matrixInvSqrt ρB) := by
      have h := matrixInvSqrt_smul_pos (inv_pos.mpr hdA_pos) h1B
      have h2 : (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card A : ℂ)⁻¹ := by push_cast; rfl
      rw [h2] at h
      rw [h, matrixInvSqrt_eq_cfc h1B.isHermitian,
        cfc_one_kronecker invSqrtFn hρB.posSemidef.isHermitian,
        ← matrixInvSqrt_eq_cfc hρB.posSemidef.isHermitian]
    rw [hs1, hi1]
    have hlift_smul : ∀ (z : ℂ) (X : Matrix (A × B) (A × B) ℂ),
        liftAB (C := C) (z • X) = z • liftAB X := fun z X => by
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩; simp [liftAB_apply]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hlift_smul, liftAB_mul, ← liftB_eq_liftAB,
      smul_smul]
    have hcancel : (Real.sqrt (Fintype.card A : ℝ)⁻¹ : ℂ) *
        (((Real.sqrt (Fintype.card A : ℝ)⁻¹)⁻¹ : ℂ) *
          ((Real.sqrt (Fintype.card A : ℝ)⁻¹)⁻¹ : ℂ) *
            (Real.sqrt (Fintype.card A : ℝ)⁻¹ : ℂ)) = 1 := by
      have hne : (Real.sqrt (Fintype.card A : ℝ)⁻¹ : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (inv_pos.mpr hdA_pos)).ne'
      field_simp [hne]
    rw [hcancel, one_smul]
    simp only [Matrix.mul_assoc]
    rfl
  have hPetzL : generalPetzMap ΦA σL (ΦA.apply ρ) = petzRecoveryStateLeft ρ := by
    rw [generalPetzMap_eq, hΦA_σL, partialTraceAChannel_apply, partialTraceAChannel_adjoint,
      petzRecoveryStateLeft_eq]
    have hB1 : (ρB ⊗ₖ (1 : Matrix C C ℂ)).PosSemidef :=
      hρB.posSemidef.kronecker Matrix.PosSemidef.one
    have hs1 : CFC.sqrt σL =
        ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) • liftAB (CFC.sqrt ρAB) := by
      have h := cfc_sqrt_smul_pos (inv_pos.mpr hdC_pos) h1AB
      have h2 : (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card C : ℂ)⁻¹ := by push_cast; rfl
      rw [h2] at h
      rw [cfcSqrt_eq_cfc_real_sqrt hσL_d.posSemidef,
        show σL = (Fintype.card C : ℂ)⁻¹ • liftAB ρAB from rfl, h,
        cfc_liftAB Real.sqrt hρAB.posSemidef.isHermitian,
        ← cfcSqrt_eq_cfc_real_sqrt hρAB.posSemidef]
    have hi1 : matrixInvSqrt (((Fintype.card C : ℂ)⁻¹) • (ρB ⊗ₖ (1 : Matrix C C ℂ))) =
        ((Real.sqrt (Fintype.card C : ℝ)⁻¹)⁻¹ : ℂ) • (matrixInvSqrt ρB ⊗ₖ (1 : Matrix C C ℂ)) := by
      have h := matrixInvSqrt_smul_pos (inv_pos.mpr hdC_pos) hB1
      have h2 : (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card C : ℂ)⁻¹ := by push_cast; rfl
      rw [h2] at h
      rw [h, matrixInvSqrt_eq_cfc hB1.isHermitian,
        cfc_kronecker_one invSqrtFn hρB.posSemidef.isHermitian,
        ← matrixInvSqrt_eq_cfc hρB.posSemidef.isHermitian]
    rw [hs1, hi1]
    have hlift_smul : ∀ (z : ℂ) (Y : Matrix (B × C) (B × C) ℂ),
        liftBC (A := A) (z • Y) = z • liftBC Y := fun z Y => by
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩; simp [liftBC_apply]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hlift_smul, liftBC_mul, ← liftB_eq_liftBC,
      smul_smul]
    have hcancel : (Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) *
        (((Real.sqrt (Fintype.card C : ℝ)⁻¹)⁻¹ : ℂ) *
          ((Real.sqrt (Fintype.card C : ℝ)⁻¹)⁻¹ : ℂ) *
            (Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ)) = 1 := by
      have hne : (Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (inv_pos.mpr hdC_pos)).ne'
      field_simp [hne]
    rw [hcancel, one_smul]
    simp only [Matrix.mul_assoc]
    rfl
  have hΦC_sR : SupportLE (ΦC.apply ρ) (ΦC.apply σR) := supportLE_apply ΦC hsR hσR_d.posSemidef
  have hΦA_sL : SupportLE (ΦA.apply ρ) (ΦA.apply σL) := supportLE_apply ΦA hsL hσL_d.posSemidef
  have hrelR : relativeEntropy ρ σR = relativeEntropy (ΦC.apply ρ) (ΦC.apply σR) := by
    refine (lemma_2_5_petz_equality ΦC hρ.isDensity hσR_d hsR).1.mpr ?_
    refine ⟨C ⊕ (A × B), inferInstance, generalPetzChannel ΦC hσR_d, ?_, ?_⟩
    · rw [generalPetzChannel_apply_of_support ΦC hσR_d
        (supportProj_mul_eq_of_supportLE (ΦC.isDensityMatrix_apply hρ.isDensity).posSemidef
          (ΦC.isDensityMatrix_apply hσR_d).posSemidef hΦC_sR), hPetzR, ← hρ.eq_petzRecovery]
    · rw [generalPetzChannel_apply_of_support ΦC hσR_d
        (supportProj_mul_self_eq (ΦC.isDensityMatrix_apply hσR_d).posSemidef),
        generalPetzMap_apply_self ΦC hσR_d.posSemidef]
  have hrelR_real : relativeEntropyReal ρ σR = relativeEntropyReal (ΦC.apply ρ) (ΦC.apply σR) := by
    rw [relativeEntropy_of_supportLE hsR, relativeEntropy_of_supportLE hΦC_sR] at hrelR
    exact WithTop.coe_injective hrelR
  have hR1 : relativeEntropyReal ρ σR =
      (ρ * cfc Real.log ρ).trace.re + Real.log (Fintype.card A : ℝ) -
        (ρBC * cfc Real.log ρBC).trace.re := by
    have hσR_eq : σR = ((Fintype.card A : ℂ)⁻¹) • ((1 : Matrix A A ℂ) ⊗ₖ ρBC) := by
      simp only [σR, liftBC_eq_one_kronecker]
    rw [hσR_eq] at hsR ⊢
    exact relativeEntropyReal_one_kronecker hρ.isDensity hρBC.posSemidef hsR
  have hR2 : relativeEntropyReal (ΦC.apply ρ) (ΦC.apply σR) =
      (ρAB * cfc Real.log ρAB).trace.re + Real.log (Fintype.card A : ℝ) -
        (ρB * cfc Real.log ρB).trace.re := by
    have h1 := relativeEntropyReal_one_kronecker hρAB hρB.posSemidef
      (by rwa [partialTraceCChannel_apply, hΦC_σR] at hΦC_sR)
    have hB1 : partialTraceLeft ρAB = ρB := (marginalB_eq_partialTraceLeft_partialTraceC ρ).symm
    rw [hB1] at h1
    rw [partialTraceCChannel_apply, hΦC_σR]
    exact h1
  have hL1 : relativeEntropyReal ρ σL =
      (ρ * cfc Real.log ρ).trace.re + Real.log (Fintype.card C : ℝ) -
        (ρAB * cfc Real.log ρAB).trace.re := by
    let e := (Equiv.prodAssoc A B C).symm
    have hre_ρ : IsDensityMatrix (Matrix.reindex e e ρ) := isDensityMatrix_reindex e hρ.isDensity
    have hre_σL : Matrix.reindex e e σL =
        ((Fintype.card C : ℂ)⁻¹) • (ρAB ⊗ₖ (1 : Matrix C C ℂ)) := by
      ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
      simp [σL, Matrix.reindex_apply, e, liftAB_apply, kroneckerMap_apply, Matrix.one_apply]
    have hsL' : SupportLE (Matrix.reindex e e ρ)
        (((Fintype.card C : ℂ)⁻¹) • (ρAB ⊗ₖ (1 : Matrix C C ℂ))) := by
      rw [← hre_σL]; exact hsL.submatrix hσL_d.posSemidef e.symm
    have hrel_eq : relativeEntropyReal (Matrix.reindex e e ρ)
          (((Fintype.card C : ℂ)⁻¹) • (ρAB ⊗ₖ (1 : Matrix C C ℂ))) =
        relativeEntropyReal ρ σL := by
      have h1 := relativeEntropy_reindex e hρ.isDensity.posSemidef.isHermitian hσL_d.posSemidef
      rw [hre_σL, relativeEntropy_of_supportLE hsL', relativeEntropy_of_supportLE hsL] at h1
      exact WithTop.coe_injective h1
    have htr_log : (Matrix.reindex e e ρ * cfc Real.log (Matrix.reindex e e ρ)).trace.re =
        (ρ * cfc Real.log ρ).trace.re := by
      let F := Matrix.reindexStarAlgEquiv ℂ ℂ e
      have hlog : F (cfc Real.log ρ) = cfc Real.log (F ρ) :=
        StarAlgHomClass.map_cfc F Real.log ρ (ρ.finite_real_spectrum.continuousOn _)
          F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
          hρ.isDensity.posSemidef.isHermitian.isSelfAdjoint
          (hρ.isDensity.posSemidef.isHermitian.isSelfAdjoint.map F)
      have htr : ∀ M : Matrix (A × B × C) (A × B × C) ℂ, (F M).trace = M.trace := fun M => by
        change (Matrix.reindex e e M).trace = M.trace
        simpa only [Matrix.trace, diag_apply, reindex_apply, submatrix_apply] using
          e.symm.sum_comp fun i => M i i
      change (F ρ * cfc Real.log (F ρ)).trace.re = _
      rw [← hlog, ← map_mul, htr]
    rw [← hrel_eq, relativeEntropyReal_kronecker_one hre_ρ hρAB.posSemidef hsL', htr_log]
    rfl
  have hL2 : relativeEntropyReal (ΦA.apply ρ) (ΦA.apply σL) =
      (ρBC * cfc Real.log ρBC).trace.re + Real.log (Fintype.card C : ℝ) -
        (ρB * cfc Real.log ρB).trace.re := by
    have h1 := relativeEntropyReal_kronecker_one hρBC hρB.posSemidef
      (by rwa [partialTraceAChannel_apply, hΦA_σL] at hΦA_sL)
    have hB2 : partialTraceRight ρBC = ρB := (marginalB_eq ρ).symm
    rw [hB2] at h1
    rw [partialTraceAChannel_apply, hΦA_σL]
    exact h1
  have hrelL : relativeEntropy ρ σL = relativeEntropy (ΦA.apply ρ) (ΦA.apply σL) := by
    rw [relativeEntropy_of_supportLE hsL, relativeEntropy_of_supportLE hΦA_sL]
    congr 1
    linarith
  have hrecL := ((lemma_2_5_petz_equality ΦA hρ.isDensity hσL_d hsL).2 hrelL).1
  rw [hPetzL] at hrecL
  exact hrecL.symm

/-- Reversal equivalence `A × B × C ≃ C × B × A` swapping outer subsystems `A` and `C`. -/
def swapABC (A B C : Type*) : A × B × C ≃ C × B × A where
  toFun p := (p.2.2, p.2.1, p.1)
  invFun q := (q.2.2, q.2.1, q.1)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

/-- Swapping `A` and `C` turns `petzRecoveryStateLeft ρ` into `petzRecoveryState (swap ρ)`. -/
theorem reindex_swapABC_petzRecoveryStateLeft {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : IsDensityMatrix ρ) :
    Matrix.reindex (swapABC A B C) (swapABC A B C) (petzRecoveryStateLeft ρ) =
      petzRecoveryState (Matrix.reindex (swapABC A B C) (swapABC A B C) ρ) := by
  let e := swapABC A B C
  let eAB : A × B ≃ B × A := Equiv.prodComm A B
  let eBC : B × C ≃ C × B := Equiv.prodComm B C
  let ρ' := Matrix.reindex e e ρ
  have hptC' : partialTraceC ρ' = Matrix.reindex eBC eBC (partialTraceA ρ) := by
    ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    simp [ρ', partialTraceC_apply, partialTraceA_eq, partialTraceLeft_apply, Matrix.reindex_apply,
      e, eBC, swapABC]
  have hptA' : partialTraceA ρ' = Matrix.reindex eAB eAB (partialTraceC ρ) := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    simp [ρ', partialTraceC_apply, partialTraceA_eq, partialTraceLeft_apply, Matrix.reindex_apply,
      e, eAB, swapABC]
  have hB' : marginalB ρ' = marginalB ρ := by
    ext b₁ b₂
    rw [marginalB_eq, marginalB_eq_partialTraceLeft_partialTraceC]
    simp only [partialTraceRight_apply, partialTraceLeft_apply, hptA', Matrix.reindex_apply,
      Matrix.submatrix_apply, eAB, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
  have hsqrt_re : CFC.sqrt (Matrix.reindex eAB eAB (partialTraceC ρ)) =
      Matrix.reindex eAB eAB (CFC.sqrt (partialTraceC ρ)) := by
    let F := Matrix.reindexStarAlgEquiv ℂ ℂ eAB
    have hAB := (isDensityMatrix_partialTraceC hρ).posSemidef
    have h1 := StarAlgHomClass.map_cfc F Real.sqrt (partialTraceC ρ)
      ((partialTraceC ρ).finite_real_spectrum.continuousOn _)
      F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
      hAB.isHermitian.isSelfAdjoint (hAB.isHermitian.isSelfAdjoint.map F)
    have hre_psd : (Matrix.reindex eAB eAB (partialTraceC ρ)).PosSemidef := hAB.submatrix eAB.symm
    rw [cfcSqrt_eq_cfc_real_sqrt hre_psd, cfcSqrt_eq_cfc_real_sqrt hAB]
    exact h1.symm
  have hre_mul : ∀ X Y : Matrix (A × B × C) (A × B × C) ℂ,
      Matrix.reindex e e (X * Y) = Matrix.reindex e e X * Matrix.reindex e e Y := fun X Y => by
    simpa only [Matrix.reindex_apply] using
      (Matrix.submatrix_mul_equiv X Y e.symm e.symm e.symm).symm
  have hre_liftAB : ∀ X : Matrix (A × B) (A × B) ℂ,
      Matrix.reindex e e (liftAB (C := C) X) = liftBC (A := C) (Matrix.reindex eAB eAB X) := by
    intro X; ext ⟨c₁, b₁, a₁⟩ ⟨c₂, b₂, a₂⟩
    simp [Matrix.reindex_apply, e, eAB, swapABC, liftAB_apply, liftBC_apply, mul_comm]
  have hre_liftBC : ∀ Y : Matrix (B × C) (B × C) ℂ,
      Matrix.reindex e e (liftBC (A := A) Y) = liftAB (C := A) (Matrix.reindex eBC eBC Y) := by
    intro Y; ext ⟨c₁, b₁, a₁⟩ ⟨c₂, b₂, a₂⟩
    simp [Matrix.reindex_apply, e, eBC, swapABC, liftAB_apply, liftBC_apply, mul_comm]
  have hre_liftB : ∀ Z : Matrix B B ℂ,
      Matrix.reindex e e (liftB (A := A) (C := C) Z) = liftB (A := C) (C := A) Z := by
    intro Z; ext ⟨c₁, b₁, a₁⟩ ⟨c₂, b₂, a₂⟩
    have he1 : e.symm (c₁, b₁, a₁) = (a₁, b₁, c₁) := rfl
    have he2 : e.symm (c₂, b₂, a₂) = (a₂, b₂, c₂) := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he1, he2, liftB_apply]
    ring
  rw [petzRecoveryStateLeft_eq, petzRecoveryState_eq, petzTripartiteState_eq]
  change Matrix.reindex e e _ =
    liftBC (CFC.sqrt (partialTraceA ρ')) * liftB (matrixInvSqrt (marginalB ρ')) *
      liftAB (partialTraceC ρ') * liftB (matrixInvSqrt (marginalB ρ')) *
      liftBC (CFC.sqrt (partialTraceA ρ'))
  rw [hptC', hptA', hB', hsqrt_re]
  simp only [hre_mul, hre_liftAB, hre_liftBC, hre_liftB]

/-- Swapping outer subsystems `A` and `C` preserves `IsQuantumMarkovChain`. -/
theorem isQuantumMarkovChain_swapABC {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty C]
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : IsQuantumMarkovChain ρ) :
    IsQuantumMarkovChain (Matrix.reindex (swapABC A B C) (swapABC A B C) ρ) := by
  refine ⟨isDensityMatrix_reindex (swapABC A B C) hρ.isDensity, ?_⟩
  rw [← reindex_swapABC_petzRecoveryStateLeft hρ.isDensity,
    ← isQuantumMarkovChain_eq_petzRecoveryStateLeft hρ]

end LeftRightSymmetry

end

end Papers.arxiv_2209_02240
