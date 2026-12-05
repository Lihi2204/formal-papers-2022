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

public import Papers.arxiv_2209_02240.BuresDicke
public import Papers.arxiv_2209_02240.SchurWeylKeyl

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.LDL

/-!
# Keyl Tomography Upper Bound: Lemma 2.2 (HHJ)

This module proves the **Lemma 2.2 (Haah–Harrow–Ji–Wu–Yu 2016)** quantum state tomography upper
bound used in `arXiv:2209.02240` unconditionally under standard Lean axioms, and constructs the
discretized Keyl POVM over a finite Borel partition of `U(d)` reused by `KeylOW16.lean`:

* `Papers.arxiv_2209_02240.lemma_2_2_hhj_upper_exp` and
  `Papers.arxiv_2209_02240.lemma_2_2_hhj_upper`: discretized Keyl measurement on `ρ^{⊗ n}`
  achieves fidelity `F(ρ̂, ρ) ≥ 1 - δ` with probability at least `1 - (n + 1)^{3 d²} e^{-2 n δ}`
  (and `≥ 1 - e^{-k d² log(d / δ)}` for `n ≥ 100 k d² log(d / δ) / δ`), valid for all
  `1 ≤ d`, `1 ≤ k`, `0 < δ`.

## Main definitions

* `Papers.arxiv_2209_02240.keylStateEst`: empirical Keyl density-matrix estimate
  `U diag(μ_r / n) Uᴴ`.
* `Papers.arxiv_2209_02240.keylPartitionPOVM`: discretized Keyl POVM obtained by integrating
  `keylDensity` over a finite disjoint Borel partition of `U(d)`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum TauCeti MeasureTheory
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate InnerProductSpace

public section

/-! ### Empirical Keyl state estimate and Cholesky–AM–GM fidelity bound -/

section KeylOverlap

/-- Empirical Keyl density-matrix estimate `σ̂(μ, U) = U · diag(μ_r / n) · Uᴴ`. -/
noncomputable def keylStateEst (n d : ℕ) (μ : n.Partition)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (U : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun r : Fin d => (((partRowLen μ r : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
    (U : Matrix (Fin d) (Fin d) ℂ)ᴴ

/-- `keylStateEst n d μ U` is a valid density matrix whenever `1 ≤ n` and `μ.parts.card ≤ d`. -/
theorem isDensityMatrix_keylStateEst {n d : ℕ} (hn : 1 ≤ n) (μ : n.Partition)
    (hμ : μ.parts.card ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    IsDensityMatrix (keylStateEst n d μ U) := by
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun r : Fin d => (((partRowLen μ r : ℝ) / (n : ℝ) : ℝ) : ℂ)
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro r
    exact_mod_cast div_nonneg (Nat.cast_nonneg (partRowLen μ r)) (Nat.cast_nonneg n)
  refine ⟨hD_psd.mul_mul_conjTranspose_same (U : Matrix (Fin d) (Fin d) ℂ), ?_⟩
  have hUhU : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [keylStateEst, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, ← Nat.cast_sum, sum_partRowLen_eq μ hμ,
    div_self (Nat.cast_ne_zero.mpr (by omega)), Complex.ofReal_one]

/-- Exact operator square root of `keylStateEst`. -/
private theorem sqrt_keylStateEst {n d : ℕ} (μ : n.Partition)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    CFC.sqrt (keylStateEst n d μ U) =
      (U : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun r : Fin d => (Real.sqrt ((partRowLen μ r : ℝ) / (n : ℝ)) : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  set U₀ : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
  have hUhU : U₀ᴴ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  set D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun r : Fin d => (((partRowLen μ r : ℝ) / (n : ℝ) : ℝ) : ℂ)
  set Dsq : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun r : Fin d => (Real.sqrt ((partRowLen μ r : ℝ) / (n : ℝ)) : ℂ)
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro r; exact_mod_cast div_nonneg (Nat.cast_nonneg (partRowLen μ r)) (Nat.cast_nonneg n)
  have hDsq_psd : Dsq.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro r; exact_mod_cast Real.sqrt_nonneg _
  refine (CFC.sqrt_eq_iff (keylStateEst n d μ U) (U₀ * Dsq * U₀ᴴ)
    (hD_psd.mul_mul_conjTranspose_same U₀).nonneg
    (hDsq_psd.mul_mul_conjTranspose_same U₀).nonneg).mpr ?_
  calc (U₀ * Dsq * U₀ᴴ) * (U₀ * Dsq * U₀ᴴ)
      = U₀ * (Dsq * (U₀ᴴ * U₀) * Dsq) * U₀ᴴ := by simp only [Matrix.mul_assoc]
    _ = U₀ * (Dsq * Dsq) * U₀ᴴ := by rw [hUhU, Matrix.mul_one]
    _ = U₀ * D * U₀ᴴ := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext r
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

/-- Keyl overlap bound for strictly positive definite `ρ`:
`Re Tr(K_μ(U) ρ^{⊗ n}) ≤ weylDim d μ · F(σ̂(μ, U), ρ)^{2 n}`. -/
private theorem trace_keylDensity_mul_tensorPowerState_le_posDef {n d : ℕ} (hn : 1 ≤ n)
    (μ : n.Partition) (hμ : μ.parts.card ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ_pd : ρ.PosDef) :
    (keylDensity n d μ hμ U * tensorPowerState n ρ).trace.re ≤
      (weylDim d μ : ℝ) * (rootFidelity (keylStateEst n d μ U) ρ) ^ (2 * n) := by
  set U₀ : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
  have hUUh : U₀ * U₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hUhU : U₀ᴴ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  -- 1. Cholesky factorization of S = Uᴴ ρ U = Rᴴ R with upper-triangular R and R_{r,r} > 0
  set S : Matrix (Fin d) (Fin d) ℂ := U₀ᴴ * ρ * U₀
  have hS_pd : S.PosDef := by
    have hS_eq : S = U₀ᴴ * ρ * (U₀ᴴ)ᴴ := by rw [conjTranspose_conjTranspose]
    rw [hS_eq]
    refine hρ_pd.mul_mul_conjTranspose_same ?_
    intro x y hxy
    have h1 := congrArg (fun v => v ᵥ* U₀) hxy
    simpa [Matrix.vecMul_vecMul, hUhU] using h1
  obtain ⟨R, hR_ut, hR_pos, hR_eq⟩ := hS_pd.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hR_re_pos : ∀ r : Fin d, 0 < (R r r).re := fun r => (Complex.pos_iff.mp (hR_pos r)).1
  have hR_im : ∀ r : Fin d, (R r r).im = 0 := fun r => (Complex.pos_iff.mp (hR_pos r)).2.symm
  have hR_norm : ∀ r : Fin d, ‖R r r‖ = (R r r).re := fun r => by
    have hEq : R r r = ((R r r).re : ℂ) := Complex.ext (by simp) (by simp [hR_im r])
    conv_lhs => rw [hEq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR_re_pos r)]
  -- 2. Evaluate Tr(K_μ(U) ρ^{⊗ n}) = f^μ d_μ ∏_r ((R r r).re ^ 2)^{μ_r}
  have htr_eq : (keylDensity n d μ hμ U * tensorPowerState n ρ).trace.re =
      (spechtDim μ : ℝ) * (weylDim d μ : ℝ) *
        ∏ r : Fin d, ((R r r).re ^ 2) ^ (partRowLen μ r) := by
    have hperm_term : ∀ π : Equiv.Perm (Fin n),
        ((permTensorMatrix n d π * tensorPowerState n U₀) * slaterProj n d μ hμ *
          (permTensorMatrix n d π * tensorPowerState n U₀)ᴴ * tensorPowerState n ρ).trace =
        ∏ r : Fin d, ((((R r r).re : ℝ) ^ 2 : ℝ) : ℂ) ^ (partRowLen μ r) := by
      intro π
      have hcomm := commute_permTensorMatrix_tensorPowerState n d π ρ
      have hcyc' : ((permTensorMatrix n d π * tensorPowerState n U₀) * slaterProj n d μ hμ *
            (permTensorMatrix n d π * tensorPowerState n U₀)ᴴ * tensorPowerState n ρ).trace =
          (slaterProj n d μ hμ * tensorPowerState n (Rᴴ * R)).trace := by
        rw [hR_eq]
        set W := permTensorMatrix n d π * tensorPowerState n U₀
        calc (W * slaterProj n d μ hμ * Wᴴ * tensorPowerState n ρ).trace
            = (slaterProj n d μ hμ * (Wᴴ * tensorPowerState n ρ * W)).trace := by
              rw [Matrix.mul_assoc W (slaterProj n d μ hμ) Wᴴ, Matrix.mul_assoc W,
                Matrix.trace_mul_comm W]; simp only [Matrix.mul_assoc]
          _ = (slaterProj n d μ hμ * tensorPowerState n S).trace := by
              congr 1
              simp only [W, conjTranspose_mul, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (tensorPowerState n ρ), ← hcomm,
                Matrix.mul_assoc (permTensorMatrix n d π),
                ← Matrix.mul_assoc (permTensorMatrix n d π)ᴴ,
                permTensorMatrix_conjTranspose_mul, Matrix.one_mul,
                tensorPowerState_conjTranspose, tensorPowerState_mul, tensorPowerState_mul,
                ← Matrix.mul_assoc U₀ᴴ ρ U₀]
      rw [hcyc', trace_slaterProj_mul_tensorPowerState_conjTranspose_mul μ hμ hR_ut]
      exact Finset.prod_congr rfl fun r _ => by rw [hR_norm r]
    have htr_c : (keylDensity n d μ hμ U * tensorPowerState n ρ).trace =
        (((spechtDim μ : ℝ) * (weylDim d μ : ℝ) *
          ∏ r : Fin d, ((R r r).re ^ 2) ^ (partRowLen μ r) : ℝ) : ℂ) := by
      simp only [keylDensity_eq, Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum,
        smul_eq_mul]
      rw [Finset.sum_congr rfl fun π _ => hperm_term π, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      push_cast; rfl
    rw [htr_c, Complex.ofReal_re]
  -- 3. Trace-norm bound: ∑ r, √(μ_r / n) * (R r r).re ≤ F(σ̂, ρ)
  set w : Fin d → ℝ := fun r => (partRowLen μ r : ℝ) / (n : ℝ)
  have hw_nn : ∀ r : Fin d, 0 ≤ w r := fun r => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hw_sum : ∑ r : Fin d, w r = 1 := by
    simp only [w, ← Finset.sum_div, ← Nat.cast_sum, sum_partRowLen_eq μ hμ]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  have htrace_le_F : ∑ r : Fin d, Real.sqrt (w r) * (R r r).re ≤
      rootFidelity (keylStateEst n d μ U) ρ := by
    set Dsq : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun r : Fin d => (Real.sqrt (w r) : ℂ)
    set A : Matrix (Fin d) (Fin d) ℂ := R * Dsq
    have hAtr : A.trace.re = ∑ r : Fin d, Real.sqrt (w r) * (R r r).re := by
      simp only [A, Dsq, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Complex.mul_re, hR_im r, mul_comm]
    have hDsq_h : Dsqᴴ = Dsq := by
      ext r s; simp only [Dsq, conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hrs : s = r
      · subst hrs; simp
      · simp [hrs, Ne.symm hrs]
    have hAUh_sq : (A * U₀ᴴ)ᴴ * (A * U₀ᴴ) =
        (CFC.sqrt ρ * CFC.sqrt (keylStateEst n d μ U))ᴴ *
          (CFC.sqrt ρ * CFC.sqrt (keylStateEst n d μ U)) := by
      have hρs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
      have hσs : (CFC.sqrt (keylStateEst n d μ U))ᴴ = CFC.sqrt (keylStateEst n d μ U) :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
      conv_rhs =>
        rw [conjTranspose_mul, hρs, hσs, Matrix.mul_assoc,
          ← Matrix.mul_assoc (CFC.sqrt ρ) (CFC.sqrt ρ),
          CFC.sqrt_mul_sqrt_self ρ hρ_pd.posSemidef.nonneg, sqrt_keylStateEst]
      simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, hDsq_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rᴴ R, hR_eq]
      simp only [S, U₀, Dsq, w, Matrix.mul_assoc]
    have hAnorm : A.traceNorm = rootFidelity (keylStateEst n d μ U) ρ := by
      rw [rootFidelity_comm, rootFidelity, ← traceNorm_mul_unitary_right A U⁻¹]
      have hUinv : ((U⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = U₀ᴴ := rfl
      rw [hUinv]
      unfold Matrix.traceNorm
      rw [hAUh_sq]
    rw [← hAtr, ← hAnorm]
    exact re_trace_le_traceNorm A
  -- 4. Weighted AM-GM on supp = {r | 0 < partRowLen μ r}
  let supp : Finset (Fin d) := Finset.univ.filter fun r : Fin d => 0 < partRowLen μ r
  have hw_supp_sum : ∑ r ∈ supp, w r = 1 := by
    rw [← hw_sum]
    refine Finset.sum_subset (Finset.subset_univ supp) fun r _ hr => ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hr
    simp [w, hr]
  set z : Fin d → ℝ := fun r => (R r r).re / Real.sqrt (w r)
  have hgm_le : ∏ r ∈ supp, (z r) ^ (w r) ≤ rootFidelity (keylStateEst n d μ U) ρ := by
    have ham := Real.geom_mean_le_arith_mean_weighted supp w z
      (fun r _ => hw_nn r) hw_supp_sum (fun r _ => div_nonneg (hR_re_pos r).le (Real.sqrt_nonneg _))
    have hsum_eq : ∑ r ∈ supp, w r * z r = ∑ r : Fin d, Real.sqrt (w r) * (R r r).re := by
      have hpt : ∀ r ∈ supp, w r * z r = Real.sqrt (w r) * (R r r).re := fun r hr => by
        have hw_pos : 0 < w r := div_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hr).2)
          (Nat.cast_pos.mpr (by omega))
        have hsq_ne : Real.sqrt (w r) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
        dsimp only [z]
        field_simp [hsq_ne]
        rw [Real.sq_sqrt hw_pos.le]; ring
      rw [Finset.sum_congr rfl hpt]
      refine Finset.sum_subset (Finset.subset_univ supp) fun r _ hr => ?_
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hr
      simp [w, hr]
    exact ham.trans (hsum_eq.le.trans htrace_le_F)
  -- 5. Raise to the (2 * n)-th power and apply spechtDim_mul_prod_rowLen_le
  have hgm_nn : 0 ≤ ∏ r ∈ supp, (z r) ^ (w r) :=
    Finset.prod_nonneg fun r _ => Real.rpow_nonneg
      (div_nonneg (hR_re_pos r).le (Real.sqrt_nonneg _)) _
  have hpow_le := pow_le_pow_left₀ hgm_nn hgm_le (2 * n)
  have hlhs_pow : (∏ r ∈ supp, (z r) ^ (w r)) ^ (2 * n) *
        ∏ r : Fin d, (w r) ^ (partRowLen μ r) =
      ∏ r : Fin d, ((R r r).re ^ 2) ^ (partRowLen μ r) := by
    have hpow_supp : (∏ r ∈ supp, (z r) ^ (w r)) ^ (2 * n) =
        ∏ r ∈ supp, ((R r r).re ^ 2 / w r) ^ (partRowLen μ r) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hw_pos : 0 < w r := div_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hr).2)
        (Nat.cast_pos.mpr (by omega))
      have hz_nn : 0 ≤ z r := div_nonneg (hR_re_pos r).le (Real.sqrt_nonneg _)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz_nn]
      have hexp : w r * ((2 * n : ℕ) : ℝ) = ((2 * partRowLen μ r : ℕ) : ℝ) := by
        dsimp only [w]
        push_cast
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_ne]
      rw [hexp, Real.rpow_natCast, pow_mul]
      congr 1
      dsimp only [z]
      rw [div_pow, Real.sq_sqrt hw_pos.le]
    have hprod_w_supp : ∏ r : Fin d, (w r) ^ (partRowLen μ r) =
        ∏ r ∈ supp, (w r) ^ (partRowLen μ r) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ supp) fun r _ hr => ?_
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hr
      simp [hr]
    have hprod_R_supp : ∏ r : Fin d, ((R r r).re ^ 2) ^ (partRowLen μ r) =
        ∏ r ∈ supp, ((R r r).re ^ 2) ^ (partRowLen μ r) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ supp) fun r _ hr => ?_
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hr
      simp [hr]
    rw [hpow_supp, hprod_w_supp, hprod_R_supp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hw_ne : w r ≠ 0 := (div_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hr).2)
      (Nat.cast_pos.mpr (by omega))).ne'
    rw [← mul_pow, div_mul_cancel₀ _ hw_ne]
  have hprod_w_nn : 0 ≤ ∏ r : Fin d, (w r) ^ (partRowLen μ r) :=
    Finset.prod_nonneg fun r _ => pow_nonneg (hw_nn r) _
  have hR_prod_le : ∏ r : Fin d, ((R r r).re ^ 2) ^ (partRowLen μ r) ≤
      (∏ r : Fin d,
        (w r) ^ (partRowLen μ r)) * (rootFidelity (keylStateEst n d μ U) ρ) ^ (2 * n) := by
    rw [← hlhs_pow, mul_comm (∏ r : Fin d, (w r) ^ (partRowLen μ r))]
    exact mul_le_mul_of_nonneg_right hpow_le hprod_w_nn
  have hspecht := spechtDim_mul_prod_rowLen_le n d hn μ hμ
  rw [htr_eq]
  calc (spechtDim μ : ℝ) * (weylDim d μ : ℝ) * ∏ r : Fin d, ((R r r).re ^ 2) ^ (partRowLen μ r)
      ≤ (spechtDim μ : ℝ) * (weylDim d μ : ℝ) *
          ((∏ r : Fin d, (w r) ^ (partRowLen μ r)) *
            (rootFidelity (keylStateEst n d μ U) ρ) ^ (2 * n)) := by
        gcongr
    _ = ((spechtDim μ : ℝ) * ∏ r : Fin d, (w r) ^ (partRowLen μ r)) *
          ((weylDim d μ : ℝ) * (rootFidelity (keylStateEst n d μ U) ρ) ^ (2 * n)) := by ring
    _ ≤ 1 * ((weylDim d μ : ℝ) * (rootFidelity (keylStateEst n d μ U) ρ) ^ (2 * n)) := by
        gcongr
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (rootFidelity_nonneg _ _) _)
    _ = (weylDim d μ : ℝ) * (rootFidelity (keylStateEst n d μ U) ρ) ^ (2 * n) := one_mul _

/-- **Keyl overlap bound for arbitrary density matrices** (rank-deficient included, proved by
perturbation `ρ_k = (1 - t_k) ρ + t_k (I / d)` and Bures triangle inequality):
`Re Tr(K_μ(U) ρ^{⊗ n}) ≤ weylDim d μ · F(σ̂(μ, U), ρ)^{2 n}`. -/
theorem trace_keylDensity_mul_tensorPowerState_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (μ : n.Partition) (hμ : μ.parts.card ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    (keylDensity n d μ hμ U * tensorPowerState n ρ).trace.re ≤
      (weylDim d μ : ℝ) * (rootFidelity (keylStateEst n d μ U) ρ) ^ (2 * n) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  let mm : Matrix (Fin d) (Fin d) ℂ := ((1 : ℝ) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hmm : IsDensityMatrix mm := by
    refine ⟨(Matrix.PosSemidef.one (n := Fin d) (R := ℂ)).smul (by positivity), ?_⟩
    simp only [mm, trace_smul, trace_one, Fintype.card_fin, Complex.real_smul]
    push_cast
    exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
  let ρk : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k =>
    (1 - t k) • ρ + t k • mm
  have ht_pos : ∀ k, 0 < t k := fun k => by positivity
  have ht_lt1 : ∀ k, t k < 1 := fun k => by
    dsimp only [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hρk_d : ∀ k, IsDensityMatrix (ρk k) := fun k => by
    refine ⟨(hρ.posSemidef.smul (by linarith [ht_lt1 k])).add
      (hmm.posSemidef.smul (ht_pos k).le), ?_⟩
    simp only [ρk, trace_add, trace_smul, hρ.trace_eq_one, hmm.trace_eq_one, Complex.real_smul,
      mul_one]
    push_cast; ring
  have hρk_pd : ∀ k, (ρk k).PosDef := fun k => by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(hρk_d k).posSemidef.isHermitian, fun x hx => ?_⟩
    have h1 : 0 ≤ star x ⬝ᵥ (((1 - t k) • ρ) *ᵥ x) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (hρ.posSemidef.smul (by linarith [ht_lt1 k]))).2 x
    have h2 : 0 < star x ⬝ᵥ ((t k • mm) *ᵥ x) := by
      have heq : t k • mm =
          (((t k / (d : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j; simp [mm, Complex.real_smul, div_eq_mul_inv]; ring
      rw [heq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hdot : 0 < star x ⬝ᵥ x := by
        have hpos_sum : 0 < ∑ i : Fin d, ‖x i‖ ^ 2 := by
          obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
            by_contra hall; push Not at hall; exact hx (funext hall)
          exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i,
            sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
        have hsum_eq : star x ⬝ᵥ x = ((∑ i : Fin d, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        rw [hsum_eq]; exact_mod_cast hpos_sum
      have hcoeff : (0 : ℂ) < ((t k / (d : ℝ) : ℝ) : ℂ) := by
        exact_mod_cast div_pos (ht_pos k) (Nat.cast_pos.mpr hd)
      exact mul_pos hcoeff hdot
    have hadd : star x ⬝ᵥ (ρk k *ᵥ x) =
        star x ⬝ᵥ (((1 - t k) • ρ) *ᵥ x) +
        star x ⬝ᵥ ((t k • mm) *ᵥ x) := by
      simp only [ρk, Matrix.add_mulVec, dotProduct_add]
    rw [hadd]
    exact lt_of_lt_of_le h2 (le_add_of_nonneg_left h1)
  have hfid_pert : ∀ k,
      rootFidelity (keylStateEst n d μ U) (ρk k) ≤
        rootFidelity (keylStateEst n d μ U) ρ + 3 * Real.sqrt (t k) := by
    intro k
    have hσ := isDensityMatrix_keylStateEst hn μ hμ U
    have htri := sqrt_one_sub_rootFidelity_triangle hσ (hρk_d k) hρ
    have hF_close : 1 - rootFidelity (ρk k) ρ ≤ t k := by
      have hdiff : ρk k - ρ = t k • (mm - ρ) := by
        ext i j; simp only [ρk, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul]; push_cast; ring
      have htn_mm : (mm - ρ).traceNorm ≤ 2 := by
        have htri_n : (mm - ρ).traceNorm ≤ mm.traceNorm + ρ.traceNorm := by
          rw [sub_eq_add_neg]
          exact (Matrix.traceNorm_add_le _ _).trans_eq (by rw [Matrix.traceNorm_neg])
        have h1 : mm.traceNorm = 1 := by
          unfold Matrix.traceNorm
          rw [hmm.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hmm.posSemidef.nonneg,
            hmm.trace_eq_one, Complex.one_re]
        have h2 : ρ.traceNorm = 1 := by
          unfold Matrix.traceNorm
          rw [hρ.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hρ.posSemidef.nonneg,
            hρ.trace_eq_one, Complex.one_re]
        linarith
      have htn_k : (ρk k - ρ).traceNorm ≤ 2 * t k := by
        rw [hdiff]
        have hsmul : (t k • (mm - ρ)).traceNorm = t k * (mm - ρ).traceNorm := by
          have hc : t k • (mm - ρ) = ((t k : ℂ)) • (mm - ρ) := by
            ext i j; simp [Complex.real_smul]
          rw [hc, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (ht_pos k)]
        rw [hsmul]; nlinarith [ht_pos k]
      have hfg := lemma_2_1_a (hρk_d k) hρ
      linarith
    have ha_le1 : Real.sqrt (1 - rootFidelity (keylStateEst n d μ U) (ρk k)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith [rootFidelity_nonneg (keylStateEst n d μ U) (ρk k)]
    have hsq : 1 - rootFidelity (keylStateEst n d μ U) ρ ≤
        (Real.sqrt (1 - rootFidelity (keylStateEst n d μ U) (ρk k)) + Real.sqrt (t k)) ^ 2 := by
      have hle_sum : Real.sqrt (1 - rootFidelity (keylStateEst n d μ U) ρ) ≤
          Real.sqrt (1 - rootFidelity (keylStateEst n d μ U) (ρk k)) + Real.sqrt (t k) :=
        htri.trans (by gcongr)
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sum 2
      rwa [Real.sq_sqrt (by linarith [rootFidelity_le_one hσ hρ])] at h1
    rw [add_sq, Real.sq_sqrt (by linarith [rootFidelity_le_one hσ (hρk_d k)]),
      Real.sq_sqrt (ht_pos k).le] at hsq
    have htk_le : t k ≤ Real.sqrt (t k) := by
      have h1 : Real.sqrt (t k) ≤ 1 := Real.sqrt_le_one.mpr (ht_lt1 k).le
      nlinarith [Real.sq_sqrt (ht_pos k).le, Real.sqrt_nonneg (t k)]
    nlinarith [Real.sqrt_nonneg (t k)]
  have hle_k : ∀ k,
      (keylDensity n d μ hμ U * tensorPowerState n (ρk k)).trace.re ≤
        (weylDim d μ : ℝ) * (rootFidelity (keylStateEst n d μ U) ρ + 3 * Real.sqrt (t k)) ^
          (2 * n) := fun k => by
    have h1 := trace_keylDensity_mul_tensorPowerState_le_posDef hn μ hμ U (hρk_pd k)
    refine h1.trans ?_
    gcongr
    · exact rootFidelity_nonneg _ _
    · exact hfid_pert k
  -- Pass to limit k → ∞
  have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have h2 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa only [t, one_div] using h2
  have hlhs_lim : Filter.Tendsto
      (fun k => (keylDensity n d μ hμ U * tensorPowerState n (ρk k)).trace.re)
      Filter.atTop (nhds (keylDensity n d μ hμ U * tensorPowerState n ρ).trace.re) := by
    let g : ℝ → ℝ := fun s =>
      (keylDensity n d μ hμ U * tensorPowerState n ((1 - s) • ρ + s • mm)).trace.re
    have hg_cont : Continuous g := by
      have hmat : ∀ i j : Fin d, Continuous fun s : ℝ =>
          (((1 - s) • ρ + s • mm) i j : ℂ) := fun i j => by
        have heq : (fun s : ℝ => (((1 - s) • ρ + s • mm) i j : ℂ)) =
            fun s : ℝ => (((1 - s : ℝ) : ℂ) * ρ i j + ((s : ℝ) : ℂ) * mm i j) :=
          funext fun s => by simp [Complex.real_smul]
        rw [heq]
        exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
          continuous_const).add (Complex.continuous_ofReal.mul continuous_const)
      have htp : ∀ x y : Fin n → Fin d, Continuous fun s : ℝ =>
          tensorPowerState n ((1 - s) • ρ + s • mm) x y := fun x y => by
        have heq : (fun s : ℝ => tensorPowerState n ((1 - s) • ρ + s • mm) x y) =
            fun s => ∏ i : Fin n, ((1 - s) • ρ + s • mm) (x i) (y i) :=
          funext fun s => tensorPowerState_apply n _ x y
        rw [heq]
        exact continuous_finsetProd _ fun i _ => hmat (x i) (y i)
      have htr : Continuous fun s : ℝ =>
          (keylDensity n d μ hμ U * tensorPowerState n ((1 - s) • ρ + s • mm)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
          continuous_const.mul (htp y x)
      exact Complex.continuous_re.comp htr
    have hg0 : g 0 = (keylDensity n d μ hμ U * tensorPowerState n ρ).trace.re := by
      simp [g]
    rw [← hg0]
    exact (hg_cont.tendsto 0).comp ht_lim
  have hrhs_lim : Filter.Tendsto
      (fun k => (weylDim d μ : ℝ) *
        (rootFidelity (keylStateEst n d μ U) ρ + 3 * Real.sqrt (t k)) ^ (2 * n))
      Filter.atTop
      (nhds ((weylDim d μ : ℝ) * (rootFidelity (keylStateEst n d μ U) ρ) ^ (2 * n))) := by
    have hsq : Filter.Tendsto (fun k => Real.sqrt (t k)) Filter.atTop (nhds 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp ht_lim
      rwa [Real.sqrt_zero] at h1
    have hbase : Filter.Tendsto
        (fun k => rootFidelity (keylStateEst n d μ U) ρ + 3 * Real.sqrt (t k))
        Filter.atTop (nhds (rootFidelity (keylStateEst n d μ U) ρ + 3 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hsq)
    simpa using tendsto_const_nhds.mul (hbase.pow (2 * n))
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.Eventually.of_forall hle_k)

end KeylOverlap

/-! ### Discretized Keyl POVM over a finite `η`-net of `U(d)` -/

section DiscretizedKeyl

/-- Continuity of `U ↦ hilbertSchmidtNorm ((U : Matrix ...) - A)`. -/
private theorem continuous_hilbertSchmidtNorm_sub (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      hilbertSchmidtNorm ((U : Matrix (Fin d) (Fin d) ℂ) - A) := by
  have heq : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        hilbertSchmidtNorm ((U : Matrix (Fin d) (Fin d) ℂ) - A)) =
      fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(U : Matrix (Fin d) (Fin d) ℂ) i j -
          A i j‖ ^ 2) := by
    funext U
    have hsq := hilbertSchmidtNorm_sq_eq_sum ((U : Matrix (Fin d) (Fin d) ℂ) - A)
    have hnn := hilbertSchmidtNorm_nonneg ((U : Matrix (Fin d) (Fin d) ℂ) - A)
    rw [← Real.sqrt_sq hnn, hsq]
    simp only [Matrix.sub_apply]
  rw [heq]
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      ((((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_subtype_val : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
          (U : Matrix (Fin d) (Fin d) ℂ)))).sub continuous_const).norm).pow 2)

/-- Disjoint Borel partition of `U(d)` into `m` cells of Hilbert–Schmidt radius `< η`. -/
theorem exists_unitary_borel_partition (d : ℕ) {η : ℝ} (hη : 0 < η) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    ∃ (m : ℕ) (centers : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
      (cells : Fin m → Set (Matrix.unitaryGroup (Fin d) ℂ)),
      (∀ k, MeasurableSet (cells k)) ∧
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) cells ∧
      (⋃ k ∈ (Finset.univ : Finset (Fin m)), cells k) = Set.univ ∧
      (∀ k V, V ∈ cells k →
        hilbertSchmidtNorm ((V : Matrix (Fin d) (Fin d) ℂ) -
          (centers k : Matrix (Fin d) (Fin d) ℂ)) < η) := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  let ball : Matrix.unitaryGroup (Fin d) ℂ → Set (Matrix.unitaryGroup (Fin d) ℂ) := fun U =>
    {V | hilbertSchmidtNorm ((V : Matrix (Fin d) (Fin d) ℂ) -
      (U : Matrix (Fin d) (Fin d) ℂ)) < η}
  have hopen : ∀ U, IsOpen (ball U) := fun U =>
    isOpen_lt (continuous_hilbertSchmidtNorm_sub d U) continuous_const
  have hcov : (Set.univ : Set (Matrix.unitaryGroup (Fin d) ℂ)) ⊆ ⋃ U, ball U := by
    intro U _
    refine Set.mem_iUnion.mpr ⟨U, ?_⟩
    simp [ball, sub_self, hilbertSchmidtNorm_zero, hη]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover ball hopen hcov
  let m := t.card
  let e : Fin m ≃ t := ((Fintype.equivFin t).trans (finCongr (Fintype.card_coe t))).symm
  let centers : Fin m → Matrix.unitaryGroup (Fin d) ℂ := fun k => (e k).1
  let B : Fin m → Set (Matrix.unitaryGroup (Fin d) ℂ) := fun k => ball (centers k)
  let cells : Fin m → Set (Matrix.unitaryGroup (Fin d) ℂ) := fun k =>
    B k \ ⋃ j ∈ Finset.univ.filter (fun j : Fin m => j < k), B j
  refine ⟨m, centers, cells, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (hopen (centers k)).measurableSet.diff
      (Finset.measurableSet_biUnion _ fun j _ => (hopen (centers j)).measurableSet)
  · intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro V h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) h1.1)
    · exact h1.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) h2.1)
  · ext V
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_univ, iff_true]
    have hV : ∃ k : ℕ, ∃ hk : k < m, V ∈ B ⟨k, hk⟩ := by
      rcases Set.mem_iUnion₂.mp (ht (Set.mem_univ V)) with ⟨U, hUt, hVU⟩
      exact ⟨(e.symm ⟨U, hUt⟩).1, (e.symm ⟨U, hUt⟩).2, by simpa [B, centers] using hVU⟩
    classical
    let k0 := Nat.find hV
    obtain ⟨hk0, hVk0⟩ := Nat.find_spec hV
    refine ⟨⟨k0, hk0⟩, hVk0, ?_⟩
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨j, hj, hVj⟩
    have hjlt : j.1 < k0 := (Finset.mem_filter.mp hj).2
    exact Nat.find_min hV hjlt ⟨j.2, hVj⟩
  · intro k V hV
    exact hV.1

/-- Discretized Keyl POVM on `Fin n → Fin d` obtained by integrating `keylDensity` over a finite
disjoint Borel partition `cells : Fin m → Set U(d)`. -/
noncomputable def keylPartitionPOVM (n d m : ℕ)
    (cells : Fin m → Set (Matrix.unitaryGroup (Fin d) ℂ))
    (hmeas : let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
      ∀ k, MeasurableSet (cells k))
    (hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) cells)
    (hcover : (⋃ k ∈ (Finset.univ : Finset (Fin m)), cells k) = Set.univ) :
    POVM ({μ : n.Partition // μ.parts.card ≤ d} × Fin m) (Fin n → Fin d) :=
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  have hmeas_eq := unitaryHaarProb_eq d
  { effect := fun p =>
      Matrix.of fun x y =>
        ∫ V in cells p.2, keylDensity n d p.1.1 p.1.2 V x y ∂(unitaryHaarProb d)
    posSemidef := fun ⟨μ, k⟩ => by
      have hint_xy : ∀ x y, IntegrableOn (fun V => keylDensity n d μ.1 μ.2 V x y)
          (cells k) (unitaryHaarProb d) := fun x y => by
        rw [hmeas_eq]
        exact (((continuous_apply y).comp ((continuous_apply x).comp
          (continuous_keylDensity n d μ.1 μ.2))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext x y
        simp only [conjTranspose_apply, of_apply]
        have hconj := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hint_xy y x)).symm
        change (Complex.conjCLE.toContinuousLinearMap _) = _
        rw [hconj]
        refine MeasureTheory.setIntegral_congr_fun (hmeas k) fun V _ => ?_
        have hH := (posSemidef_keylDensity n d μ.1 μ.2 V).isHermitian
        simpa [Complex.star_def] using congrFun (congrFun hH.eq x) y
      · have hdot : star v ⬝ᵥ
            (Matrix.of fun x y => ∫ V in cells k,
              keylDensity n d μ.1 μ.2 V x y ∂(unitaryHaarProb d)) *ᵥ v =
            ∫ V in cells k, star v ⬝ᵥ keylDensity n d μ.1 μ.2 V *ᵥ v ∂(unitaryHaarProb d) := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, of_apply, Finset.mul_sum]
          have hint_t : ∀ x y, IntegrableOn (fun V => star (v x) *
              (keylDensity n d μ.1 μ.2 V x y * v y)) (cells k) (unitaryHaarProb d) := fun x y =>
            ((hint_xy x y).mul_const (v y)).const_mul (star (v x))
          rw [MeasureTheory.integral_finsetSum _ fun x _ =>
            MeasureTheory.integrable_finsetSum _ fun y _ => hint_t x y]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [MeasureTheory.integral_finsetSum _ fun y _ => hint_t x y]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
        have hint_dot : IntegrableOn (fun V => star v ⬝ᵥ keylDensity n d μ.1 μ.2 V *ᵥ v)
            (cells k) (unitaryHaarProb d) := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
          exact MeasureTheory.integrable_finsetSum _ fun x _ =>
            MeasureTheory.integrable_finsetSum _ fun y _ =>
              ((hint_xy x y).mul_const (v y)).const_mul (star (v x))
        rw [hdot, Complex.nonneg_iff]
        have hre : (∫ V in cells k, star v ⬝ᵥ keylDensity n d μ.1 μ.2 V *ᵥ v
              ∂(unitaryHaarProb d)).re =
            ∫ V in cells k, (star v ⬝ᵥ keylDensity n d μ.1 μ.2 V *ᵥ v).re
              ∂(unitaryHaarProb d) := by
          simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint_dot).symm
        have him : (∫ V in cells k, star v ⬝ᵥ keylDensity n d μ.1 μ.2 V *ᵥ v
              ∂(unitaryHaarProb d)).im =
            ∫ V in cells k, (star v ⬝ᵥ keylDensity n d μ.1 μ.2 V *ᵥ v).im
              ∂(unitaryHaarProb d) := by
          simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm hint_dot).symm
        constructor
        · rw [hre]
          exact MeasureTheory.setIntegral_nonneg (hmeas k) fun V _ =>
            (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
              (posSemidef_keylDensity n d μ.1 μ.2 V)).2 v)).1
        · symm; rw [him]
          have h0 : ∀ V ∈ cells k, (star v ⬝ᵥ keylDensity n d μ.1 μ.2 V *ᵥ v).im = 0 := fun V _ =>
            (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
              (posSemidef_keylDensity n d μ.1 μ.2 V)).2 v)).2.symm
          rw [MeasureTheory.setIntegral_congr_fun (hmeas k) h0, MeasureTheory.integral_zero]
    sum_effect := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
          ∑ k : Fin m, (Matrix.of fun x y =>
            ∫ V in cells k, keylDensity n d μ.1 μ.2 V x y ∂(unitaryHaarProb d)) =
          youngProj n d μ.1 := by
        intro μ
        rw [← keylOp_eq_youngProj n d μ.1 μ.2]
        ext x y
        simp only [Matrix.sum_apply, of_apply, keylOp_apply]
        have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin m)),
            IntegrableOn (fun V => keylDensity n d μ.1 μ.2 V x y)
              (cells k) (unitaryHaarProb d) := fun k _ => by
          rw [hmeas_eq]
          exact (((continuous_apply y).comp ((continuous_apply x).comp
            (continuous_keylDensity n d μ.1 μ.2))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn
        rw [← MeasureTheory.integral_biUnion_finset Finset.univ (fun k _ => hmeas k) hdisj hint_k,
          hcover, MeasureTheory.setIntegral_univ]
      simp_rw [hinner]
      exact sum_youngProj_subtype_eq_one n d }

/-- Density probability of an outcome `(μ, k)` of `keylPartitionPOVM` equals the set integral of
`Re Tr(K_μ(V) ρ^{⊗ n})` over `cells k`. -/
theorem keylPartitionPOVM_densityProb (n d m : ℕ)
    (cells : Fin m → Set (Matrix.unitaryGroup (Fin d) ℂ))
    (hmeas : let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
      ∀ k, MeasurableSet (cells k))
    (hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) cells)
    (hcover : (⋃ k ∈ (Finset.univ : Finset (Fin m)), cells k) = Set.univ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (μ : {μ : n.Partition // μ.parts.card ≤ d}) (k : Fin m) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    (keylPartitionPOVM n d m cells hmeas hdisj hcover).densityProb (tensorPowerState n ρ) (μ, k) =
      ∫ V in cells k,
        (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d) := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  have hmeas_eq := unitaryHaarProb_eq d
  have hint_xy : ∀ x y, IntegrableOn (fun V => keylDensity n d μ.1 μ.2 V x y)
      (cells k) (unitaryHaarProb d) := fun x y => by
    rw [hmeas_eq]
    exact (((continuous_apply y).comp ((continuous_apply x).comp
      (continuous_keylDensity n d μ.1 μ.2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  change ((Matrix.of fun x y =>
      ∫ V in cells k, keylDensity n d μ.1 μ.2 V x y ∂(unitaryHaarProb d)) *
      tensorPowerState n ρ).trace.re = _
  have hcomp : ((Matrix.of fun x y =>
        ∫ V in cells k, keylDensity n d μ.1 μ.2 V x y ∂(unitaryHaarProb d)) *
        tensorPowerState n ρ).trace =
      ∫ V in cells k,
        (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace ∂(unitaryHaarProb d) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, of_apply]
    rw [MeasureTheory.integral_finsetSum _ fun x _ =>
      MeasureTheory.integrable_finsetSum _ fun y _ => (hint_xy x y).mul_const _]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun y _ => (hint_xy x y).mul_const _]
    refine Finset.sum_congr rfl fun y _ => (MeasureTheory.integral_mul_const _ _).symm
  have hint_tr : IntegrableOn (fun V => (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace)
      (cells k) (unitaryHaarProb d) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact MeasureTheory.integrable_finsetSum _ fun x _ =>
      MeasureTheory.integrable_finsetSum _ fun y _ => (hint_xy x y).mul_const _
  rw [hcomp]
  simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint_tr).symm

/-- Lipschitz stability of unitary conjugation `U ↦ U D Uᴴ` in Hilbert–Schmidt norm:
`‖U D Uᴴ - V D Vᴴ‖₂ ≤ 2 ‖D‖₂ ‖U - V‖₂`. -/
theorem hilbertSchmidtNorm_unitary_conj_sub_le {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℂ) (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    hilbertSchmidtNorm ((U : Matrix (Fin d) (Fin d) ℂ) * D * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ -
      (V : Matrix (Fin d) (Fin d) ℂ) * D * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ) ≤
      2 * hilbertSchmidtNorm D *
        hilbertSchmidtNorm ((U : Matrix (Fin d) (Fin d) ℂ) - (V : Matrix (Fin d) (Fin d) ℂ)) := by
  set U₀ : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
  set V₀ : Matrix (Fin d) (Fin d) ℂ := (V : Matrix (Fin d) (Fin d) ℂ)
  have hsplit : U₀ * D * U₀ᴴ - V₀ * D * V₀ᴴ =
      (U₀ - V₀) * D * U₀ᴴ + V₀ * D * (U₀ - V₀)ᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hsplit]
  have h1 : hilbertSchmidtNorm ((U₀ - V₀) * D * U₀ᴴ) ≤
      hilbertSchmidtNorm D * hilbertSchmidtNorm (U₀ - V₀) := by
    have hUh : U₀ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := U⁻¹.2
    rw [hilbertSchmidtNorm_mul_unitary hUh]
    exact (hilbertSchmidtNorm_mul_le (U₀ - V₀) D).trans_eq (mul_comm _ _)
  have h2 : hilbertSchmidtNorm (V₀ * D * (U₀ - V₀)ᴴ) ≤
      hilbertSchmidtNorm D * hilbertSchmidtNorm (U₀ - V₀) := by
    rw [Matrix.mul_assoc]
    have hV : V₀ᴴ * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
    rw [hilbertSchmidtNorm_isometry_mul hV]
    exact (hilbertSchmidtNorm_mul_le D (U₀ -
      V₀)ᴴ).trans_eq (by rw [hilbertSchmidtNorm_conjTranspose])
  have htri := hilbertSchmidtNorm_add_le ((U₀ - V₀) * D * U₀ᴴ) (V₀ * D * (U₀ - V₀)ᴴ)
  linarith

end DiscretizedKeyl

/-! ### Lemma 2.2 (HHJ 2016) upper bound -/

section HHJUpper

/-- **Lemma 2.2 (HHJ 2016, exponential tail bound)** (`main.tex` L464–471):
for every `n : ℕ` and `1 ≤ d`, there exists a single tomography protocol `P` on `n` copies
(independent of `δ`) such that for every density matrix `ρ` on `Fin d` and every `δ > 0`,
`Pr[F(ρ̂, ρ) ≥ 1 - δ] ≥ 1 - (n + 1)^{3 d²} e^{-2 n δ}`. -/
theorem lemma_2_2_hhj_upper_exp (n d : ℕ) (hd : 1 ≤ d) :
    ∃ P : TomographyProtocol (Fin d) n,
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
      ∀ {δ : ℝ}, 0 < δ →
        1 - ((n + 1 : ℝ) ^ (3 * d ^ 2)) * Real.exp (-2 * (n : ℝ) * δ) ≤
          P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- For n = 0, RHS is 1 - 1 * 1 = 0 ≤ successProb!
    refine ⟨{
      Outcome := Unit
      fintypeOutcome := inferInstance
      povm := {
        effect := fun _ => (1 : Matrix (Fin 0 → Fin d) (Fin 0 → Fin d) ℂ)
        posSemidef := fun _ => Matrix.PosSemidef.one
        sum_effect := by simp }
      estimate := fun _ => maximallyMixed (Fin d)
      estimate_isDensity := fun _ => isDensityMatrix_maximallyMixed (Fin d) }, ?_⟩
    intro ρ hρ δ _
    simp only [Nat.cast_zero, zero_add, one_pow, mul_zero, zero_mul, Real.exp_zero, mul_one,
      sub_self]
    classical
    rw [TomographyProtocol.successProb_eq]
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    · exact POVM.densityProb_nonneg _ (isDensityMatrix_tensorPowerState 0 hρ).posSemidef a
    · exact le_rfl
  · -- For n ≥ 1, build the discretized Keyl protocol with η = (log 2 / (4 n))² / √d
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
    have hmeas_eq := unitaryHaarProb_eq d
    let η : ℝ := (Real.log 2 / (4 * (n : ℝ))) ^ 2 / Real.sqrt (d : ℝ)
    have hη_pos : 0 < η := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    obtain ⟨m, centers, cells, hmeas, hdisj, hcover, hrad⟩ :=
      exists_unitary_borel_partition d hη_pos
    let M := keylPartitionPOVM n d m cells hmeas hdisj hcover
    let P : TomographyProtocol (Fin d) n :=
      { Outcome := {μ : n.Partition // μ.parts.card ≤ d} × Fin m
        fintypeOutcome := inferInstance
        povm := M
        estimate := fun p => keylStateEst n d p.1.1 (centers p.2)
        estimate_isDensity := fun p => isDensityMatrix_keylStateEst hn p.1.1 p.1.2 (centers p.2) }
    refine ⟨P, ?_⟩
    intro ρ hρ δ hδ
    let γ : ℝ := Real.log 2 / (4 * (n : ℝ))
    have hγ_pos : 0 < γ := div_pos (Real.log_pos (by norm_num)) (by positivity)
    -- Success probability = 1 - failure probability
    have hsum_all : ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
        M.densityProb (tensorPowerState n ρ) p = 1 := by
      rw [M.sum_densityProb (tensorPowerState n ρ),
        (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]
    have hsucc_eq : P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) =
        1 - ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
          if rootFidelity (keylStateEst n d p.1.1 (centers p.2)) ρ < 1 - δ then
            M.densityProb (tensorPowerState n ρ) p else 0 := by
      classical
      rw [TomographyProtocol.successProb_eq]
      dsimp only [P]
      have hpart : ∀ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
          (if 1 - δ ≤ rootFidelity (keylStateEst n d p.1.1 (centers p.2)) ρ then
              M.densityProb (tensorPowerState n ρ) p else 0) +
            (if rootFidelity (keylStateEst n d p.1.1 (centers p.2)) ρ < 1 - δ then
              M.densityProb (tensorPowerState n ρ) p else 0) =
            M.densityProb (tensorPowerState n ρ) p := fun p => by
        by_cases h : 1 - δ ≤ rootFidelity (keylStateEst n d p.1.1 (centers p.2)) ρ
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      have htot : (∑ p, if 1 - δ ≤ rootFidelity (keylStateEst n d p.1.1 (centers p.2)) ρ then
              M.densityProb (tensorPowerState n ρ) p else 0) +
            (∑ p, if rootFidelity (keylStateEst n d p.1.1 (centers p.2)) ρ < 1 - δ then
              M.densityProb (tensorPowerState n ρ) p else 0) = 1 := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun p _ => hpart p, hsum_all]
      linarith
    rw [hsucc_eq]
    suffices hfail : ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
          (if rootFidelity (keylStateEst n d p.1.1 (centers p.2)) ρ < 1 - δ then
            M.densityProb (tensorPowerState n ρ) p else 0) ≤
        ((n + 1 : ℝ) ^ (3 * d ^ 2)) * Real.exp (-2 * (n : ℝ) * δ) by linarith
    -- Case split: if δ ≤ γ², then 2 * exp(-2 n δ) ≥ 1, so bound is trivial!
    by_cases hsmall : δ ≤ γ ^ 2
    · have hfail_le1 : ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
          (if rootFidelity (keylStateEst n d p.1.1 (centers p.2)) ρ < 1 - δ then
            M.densityProb (tensorPowerState n ρ) p else 0) ≤ 1 := by
        rw [← hsum_all]
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs
        · exact le_rfl
        · exact POVM.densityProb_nonneg M (isDensityMatrix_tensorPowerState n hρ).posSemidef p
      have h2nδ : 2 * (n : ℝ) * δ ≤ Real.log 2 := by
        have hlog2_lt1 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h1 : 2 * (n : ℝ) * γ ^ 2 = Real.log 2 ^ 2 / (8 * (n : ℝ)) := by
          dsimp only [γ]; field_simp [(show (n : ℝ) ≠ 0 by positivity)]; ring
        have h2 : Real.log 2 ^ 2 / (8 * (n : ℝ)) ≤ Real.log 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        nlinarith [hsmall]
      have hexp_ge : 1 / 2 ≤ Real.exp (-2 * (n : ℝ) * δ) := by
        have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-2 * (n : ℝ) * δ) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
        simpa [one_div] using h1
      have hpow_ge2 : (2 : ℝ) ≤ (n + 1 : ℝ) ^ (3 * d ^ 2) := by
        have hbase : (2 : ℝ) ≤ (n : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hexp1 : 1 ≤ 3 * d ^ 2 := by nlinarith
        calc (2 : ℝ) ≤ (n + 1 : ℝ) ^ 1 := by simpa using hbase
          _ ≤ (n + 1 : ℝ) ^ (3 * d ^ 2) := pow_le_pow_right₀ (by linarith) hexp1
      nlinarith
    · -- Main regime: γ² < δ
      push Not at hsmall
      -- Pointwise cell bound: if F(σ̂(centers k), ρ) < 1 - δ and V ∈ cells k,
      -- then Re Tr(K_μ(V) ρ^{⊗ n}) ≤ weylDim d μ * (2 * exp(-2 n δ))
      have hcell_pt : ∀ (μ : {μ : n.Partition // μ.parts.card ≤ d}) (k : Fin m),
          rootFidelity (keylStateEst n d μ.1 (centers k)) ρ < 1 - δ →
          ∀ V ∈ cells k,
            (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re ≤
              (weylDim d μ.1 : ℝ) * (2 * Real.exp (-2 * (n : ℝ) * δ)) := by
        intro μ k hfar V hVk
        have hD_hs : hilbertSchmidtNorm (Matrix.diagonal fun r : Fin d =>
            (((partRowLen μ.1 r : ℝ) / (n : ℝ) : ℝ) : ℂ)) ≤ 1 := by
          have hsq : hilbertSchmidtNorm (Matrix.diagonal fun r : Fin d =>
              (((partRowLen μ.1 r : ℝ) / (n : ℝ) : ℝ) : ℂ)) ^ 2 ≤ 1 := by
            rw [hilbertSchmidtNorm_sq_eq_sum]
            have hdiag : ∀ i : Fin d, ∑ j : Fin d,
                ‖(Matrix.diagonal fun r : Fin d =>
                  (((partRowLen μ.1 r : ℝ) / (n : ℝ) : ℝ) : ℂ)) i j‖ ^ 2 =
                ((partRowLen μ.1 i : ℝ) / (n : ℝ)) ^ 2 := fun i => by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Ne.symm hji]
              · simp
            simp_rw [hdiag]
            have hsum_w : ∑ i : Fin d, (partRowLen μ.1 i : ℝ) / (n : ℝ) = 1 := by
              rw [← Finset.sum_div, ← Nat.cast_sum, sum_partRowLen_eq μ.1 μ.2,
                div_self (Nat.cast_ne_zero.mpr (by omega))]
            have hle_lin : ∀ i : Fin d, ((partRowLen μ.1 i : ℝ) / (n : ℝ)) ^ 2 ≤
                (partRowLen μ.1 i : ℝ) / (n : ℝ) := fun i => by
              have hnn : 0 ≤ (partRowLen μ.1 i : ℝ) / (n : ℝ) := by positivity
              have hle1 : (partRowLen μ.1 i : ℝ) / (n : ℝ) ≤ 1 := by
                rw [← hsum_w]
                exact Finset.single_le_sum (f := fun r : Fin d => (partRowLen μ.1 r : ℝ) / (n : ℝ))
                  (fun _ _ => by positivity) (Finset.mem_univ i)
              nlinarith
            exact (Finset.sum_le_sum fun i _ => hle_lin i).trans_eq hsum_w
          nlinarith [hilbertSchmidtNorm_nonneg (Matrix.diagonal fun r : Fin d =>
            (((partRowLen μ.1 r : ℝ) / (n : ℝ) : ℝ) : ℂ))]
        have hhs_est : hilbertSchmidtNorm (keylStateEst n d μ.1 V -
            keylStateEst n d μ.1 (centers k)) ≤ 2 * η := by
          have h1 := hilbertSchmidtNorm_unitary_conj_sub_le
            (Matrix.diagonal fun r : Fin d => (((partRowLen μ.1 r : ℝ) / (n : ℝ) : ℝ) : ℂ))
            V (centers k)
          have h2 : hilbertSchmidtNorm ((V : Matrix (Fin d) (Fin d) ℂ) -
              (centers k : Matrix (Fin d) (Fin d) ℂ)) < η := hrad k V hVk
          change hilbertSchmidtNorm (keylStateEst n d μ.1 V -
            keylStateEst n d μ.1 (centers k)) ≤ _ at h1
          nlinarith [hilbertSchmidtNorm_nonneg ((V : Matrix (Fin d) (Fin d) ℂ) -
            (centers k : Matrix (Fin d) (Fin d) ℂ))]
        have h1mF_est : 1 - rootFidelity (keylStateEst n d μ.1 V)
            (keylStateEst n d μ.1 (centers k)) ≤ γ ^ 2 := by
          have hfg := lemma_2_1_a (isDensityMatrix_keylStateEst hn μ.1 μ.2 V)
            (isDensityMatrix_keylStateEst hn μ.1 μ.2 (centers k))
          have htr := traceNorm_le_sqrt_card_mul_hilbertSchmidtNorm
            (keylStateEst n d μ.1 V - keylStateEst n d μ.1 (centers k))
          simp only [Fintype.card_fin] at htr
          have hprod_eq : Real.sqrt (d : ℝ) * η = γ ^ 2 := by
            dsimp only [η, γ]
            exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
          nlinarith [Real.sqrt_nonneg (d : ℝ)]
        have htri := sqrt_one_sub_rootFidelity_triangle
          (isDensityMatrix_keylStateEst hn μ.1 μ.2 (centers k))
          (isDensityMatrix_keylStateEst hn μ.1 μ.2 V) hρ
        have hγ_step : Real.sqrt (1 - rootFidelity (keylStateEst n d μ.1 (centers k))
            (keylStateEst n d μ.1 V)) ≤ γ := by
          rw [rootFidelity_comm]
          exact (Real.sqrt_le_sqrt h1mF_est).trans_eq (Real.sqrt_sq hγ_pos.le)
        set a := Real.sqrt (1 - rootFidelity (keylStateEst n d μ.1 (centers k)) ρ)
        set b := Real.sqrt (1 - rootFidelity (keylStateEst n d μ.1 V) ρ)
        have ha_gt : γ < a := by
          have h1 : γ ^ 2 < 1 - rootFidelity (keylStateEst n d μ.1 (centers k)) ρ := by linarith
          rw [← Real.sqrt_sq hγ_pos.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg γ) h1
        have ha_le1 : a ≤ 1 := by
          rw [Real.sqrt_le_one]
          linarith [rootFidelity_nonneg (keylStateEst n d μ.1 (centers k)) ρ]
        have hb_ge : a - γ ≤ b := by linarith
        have hF_V_le : rootFidelity (keylStateEst n d μ.1 V) ρ ≤ 1 - δ + 2 * γ := by
          have hsq : (a - γ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hb_ge 2
          have hle_ck :=
            rootFidelity_le_one (isDensityMatrix_keylStateEst hn μ.1 μ.2 (centers k)) hρ
          have hle_v := rootFidelity_le_one (isDensityMatrix_keylStateEst hn μ.1 μ.2 V) hρ
          have ha2 : a ^ 2 = 1 - rootFidelity (keylStateEst n d μ.1 (centers k)) ρ :=
            Real.sq_sqrt (by linarith)
          have hb2 : b ^ 2 = 1 - rootFidelity (keylStateEst n d μ.1 V) ρ :=
            Real.sq_sqrt (by linarith)
          nlinarith [sq_nonneg γ]
        have hpow_exp : (rootFidelity (keylStateEst n d μ.1 V) ρ) ^ (2 * n) ≤
            2 * Real.exp (-2 * (n : ℝ) * δ) := by
          have h1 : rootFidelity (keylStateEst n d μ.1 V) ρ ≤ Real.exp (-(δ - 2 * γ)) :=
            hF_V_le.trans (by linarith [Real.add_one_le_exp (-(δ - 2 * γ))])
          have h2 := pow_le_pow_left₀ (rootFidelity_nonneg _ _) h1 (2 * n)
          rw [← Real.exp_nat_mul] at h2
          have hexp_eq : ((2 * n : ℕ) : ℝ) * -(δ - 2 * γ) =
              Real.log 2 + (-2 * (n : ℝ) * δ) := by
            dsimp only [γ]; push_cast
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn_ne]; ring
          rw [hexp_eq, Real.exp_add, Real.exp_log (by norm_num)] at h2
          exact h2
        calc (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re
            ≤ (weylDim d μ.1 : ℝ) * (rootFidelity (keylStateEst n d μ.1 V) ρ) ^ (2 * n) :=
              trace_keylDensity_mul_tensorPowerState_le hn hd μ.1 μ.2 V hρ
          _ ≤ (weylDim d μ.1 : ℝ) * (2 * Real.exp (-2 * (n : ℝ) * δ)) := by gcongr
      -- Integrate over cells k and sum over (μ, k)
      have hterm_le : ∀ (μ : {μ : n.Partition // μ.parts.card ≤ d}) (k : Fin m),
          (if rootFidelity (keylStateEst n d μ.1 (centers k)) ρ < 1 - δ then
              M.densityProb (tensorPowerState n ρ) (μ, k) else 0) ≤
            ∫ _V in cells k, (weylDim d μ.1 : ℝ) * (2 * Real.exp (-2 * (n : ℝ) * δ))
              ∂(unitaryHaarProb d) := by
        intro μ k
        by_cases hfar : rootFidelity (keylStateEst n d μ.1 (centers k)) ρ < 1 - δ
        · simp only [hfar, ↓reduceIte]
          rw [keylPartitionPOVM_densityProb]
          have hint_L : IntegrableOn
              (fun V => (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re)
              (cells k) (unitaryHaarProb d) := by
            rw [hmeas_eq]
            have hc : Continuous fun V =>
                (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re :=
              Complex.continuous_re.comp (continuous_finsetSum _ fun x _ =>
                continuous_finsetSum _ fun y _ =>
                  ((continuous_apply y).comp ((continuous_apply x).comp
                    (continuous_keylDensity n d μ.1 μ.2))).mul continuous_const)
            exact (hc.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
          have hint_R : IntegrableOn
              (fun _ : Matrix.unitaryGroup (Fin d) ℂ =>
                (weylDim d μ.1 : ℝ) * (2 * Real.exp (-2 * (n : ℝ) * δ)))
              (cells k) (unitaryHaarProb d) := by
            rw [hmeas_eq]; exact integrableOn_const
          exact MeasureTheory.setIntegral_mono_on hint_L hint_R (hmeas k) (hcell_pt μ k hfar)
        · simp only [hfar, ↓reduceIte]
          exact MeasureTheory.setIntegral_nonneg (hmeas k) fun _ _ => by positivity
      calc ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
              (if rootFidelity (keylStateEst n d p.1.1 (centers p.2)) ρ < 1 - δ then
                M.densityProb (tensorPowerState n ρ) p else 0)
          = ∑ μ : {μ : n.Partition // μ.parts.card ≤ d}, ∑ k : Fin m,
              (if rootFidelity (keylStateEst n d μ.1 (centers k)) ρ < 1 - δ then
                M.densityProb (tensorPowerState n ρ) (μ, k) else 0) := Fintype.sum_prod_type _
        _ ≤ ∑ μ : {μ : n.Partition // μ.parts.card ≤ d}, ∑ k : Fin m,
              ∫ _V in cells k, (weylDim d μ.1 : ℝ) * (2 * Real.exp (-2 * (n : ℝ) * δ))
                ∂(unitaryHaarProb d) :=
            Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun k _ => hterm_le μ k
        _ = ∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
              (weylDim d μ.1 : ℝ) * (2 * Real.exp (-2 * (n : ℝ) * δ)) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            have hint_c : ∀ k ∈ (Finset.univ : Finset (Fin m)),
                IntegrableOn (fun _ : Matrix.unitaryGroup (Fin d) ℂ =>
                  (weylDim d μ.1 : ℝ) * (2 * Real.exp (-2 * (n : ℝ) * δ)))
                  (cells k) (unitaryHaarProb d) := fun k _ => by
              rw [hmeas_eq]; exact integrableOn_const
            rw [← MeasureTheory.integral_biUnion_finset Finset.univ (fun k _ => hmeas k) hdisj
              hint_c, hcover, MeasureTheory.setIntegral_univ, hmeas_eq,
                MeasureTheory.integral_const,
              MeasureTheory.probReal_univ, one_smul]
        _ = (∑ μ : {μ : n.Partition // μ.parts.card ≤ d}, (weylDim d μ.1 : ℝ)) *
              (2 * Real.exp (-2 * (n : ℝ) * δ)) := (Finset.sum_mul ..).symm
        _ ≤ ((n + 1 : ℝ) ^ (d * d)) * (2 * Real.exp (-2 * (n : ℝ) * δ)) := by
            gcongr
            exact_mod_cast sum_weylDim_le n d
        _ ≤ ((n + 1 : ℝ) ^ (3 * d ^ 2)) * Real.exp (-2 * (n : ℝ) * δ) := by
            have h2_le : (2 : ℝ) ≤ (n + 1 : ℝ) ^ (2 * d ^ 2) := by
              have hbase : (2 : ℝ) ≤ (n : ℝ) + 1 := by
                have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith
              calc (2 : ℝ) ≤ (n + 1 : ℝ) ^ 1 := by simpa using hbase
                _ ≤ (n + 1 : ℝ) ^ (2 * d ^ 2) := pow_le_pow_right₀ (by linarith) (by nlinarith)
            have hexp_eq : ((n + 1 : ℝ) ^ (d * d)) * (n + 1 : ℝ) ^ (2 * d ^ 2) =
                (n + 1 : ℝ) ^ (3 * d ^ 2) := by
              rw [← pow_add]; congr 1; ring
            calc ((n + 1 : ℝ) ^ (d * d)) * (2 * Real.exp (-2 * (n : ℝ) * δ))
                = ((n + 1 : ℝ) ^ (d * d) * 2) * Real.exp (-2 * (n : ℝ) * δ) := by ring
              _ ≤ ((n + 1 : ℝ) ^ (d * d) * (n + 1 : ℝ) ^ (2 * d ^ 2)) *
                    Real.exp (-2 * (n : ℝ) * δ) := by gcongr
              _ = (n + 1 : ℝ) ^ (3 * d ^ 2) * Real.exp (-2 * (n : ℝ) * δ) := by rw [hexp_eq]

/-- **Lemma 2.2 (HHJ 2016, high-probability sample complexity)** (`main.tex` L472):
for ALL `1 ≤ d`, `1 ≤ k`, `0 < δ`, and `n ≥ 100 k d² log(d / δ) / δ`, there exists a tomography
protocol on `n` copies achieving `F(ρ̂, ρ) ≥ 1 - δ` with probability at least
`1 - exp(-k d² log(d / δ))`. -/
theorem lemma_2_2_hhj_upper (n d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hn : 100 * (k : ℝ) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ) / δ ≤ (n : ℝ)) :
    ∃ P : TomographyProtocol (Fin d) n,
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        1 - Real.exp (-(k : ℝ) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ)) ≤
          P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
  obtain ⟨P, hP⟩ := lemma_2_2_hhj_upper_exp n d hd
  refine ⟨P, fun {ρ} hρ => ?_⟩
  -- Degenerate cases d = 1 or δ ≥ 1: every density matrix has F(σ, ρ) ≥ 1 - δ, so successProb = 1!
  by_cases hdeg : d = 1 ∨ 1 ≤ δ
  · have hall : ∀ a : P.Outcome, 1 - δ ≤ rootFidelity (P.estimate a) ρ := by
      intro a
      rcases hdeg with rfl | hδ1
      · have heq : P.estimate a = ρ := by
          ext i j
          fin_cases i; fin_cases j
          have h1 := (P.estimate_isDensity a).trace_eq_one
          have h2 := hρ.trace_eq_one
          simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one] at h1 h2
          exact h1.trans h2.symm
        rw [heq, rootFidelity_self hρ]; linarith
      · exact (by linarith : 1 - δ ≤ 0).trans (rootFidelity_nonneg _ _)
    have hprob1 : P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) = 1 := by
      classical
      rw [TomographyProtocol.successProb_eq]
      let _ := P.fintypeOutcome
      rw [Finset.sum_congr rfl fun a _ => ite_eq_left (hall a),
        P.povm.sum_densityProb (tensorPowerState n ρ),
        (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]
    rw [hprob1]
    linarith [Real.exp_pos (-(k : ℝ) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ))]
  · push Not at hdeg
    rcases hdeg with ⟨hd_ne1, hδ_lt1⟩
    have hd2 : 2 ≤ d := by omega
    have hdd : (2 : ℝ) ≤ (d : ℝ) / δ := by
      rw [le_div_iff₀ hδ]
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      nlinarith
    set L : ℝ := Real.log ((d : ℝ) / δ)
    have hL_ge : (1 / 2 : ℝ) ≤ L := by
      have hexp : Real.exp (1 / 2) ≤ 2 := by
        have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h2 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hlog := Real.log_le_log (Real.exp_pos _) (hexp.trans hdd)
      rwa [Real.log_exp] at hlog
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hn_ge100 : (100 : ℝ) ≤ (n : ℝ) := by
      have h1 : 100 * (k : ℝ) * (d : ℝ) ^ 2 * L / δ ≥ 100 * 1 * 2 ^ 2 * (1 / 2) / 1 := by
        have hd2_ge4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        have hkd2 : (4 : ℝ) ≤ (k : ℝ) * (d : ℝ) ^ 2 := by nlinarith
        have hnum : 100 * (1 : ℝ) * 2 ^ 2 * (1 / 2) ≤ 100 * (k : ℝ) * (d : ℝ) ^ 2 * L := by
          nlinarith
        calc 100 * (1 : ℝ) * 2 ^ 2 * (1 / 2) / 1
            = 100 * (1 : ℝ) * 2 ^ 2 * (1 / 2) := div_one _
          _ ≤ 100 * (k : ℝ) * (d : ℝ) ^ 2 * L := hnum
          _ ≤ 100 * (k : ℝ) * (d : ℝ) ^ 2 * L / δ := by
              rw [le_div_iff₀ hδ]; nlinarith [show (0 : ℝ) ≤ 100 * (k : ℝ) * (d : ℝ) ^ 2 * L by
                positivity]
      linarith
    -- Show (n + 1)^{3 d²} e^{-2 n δ} ≤ e^{-k d² L}, i.e., 3 d² log(n + 1) + k d² L ≤ 2 n δ
    have hlog_bound : 3 * (d : ℝ) ^ 2 * Real.log ((n : ℝ) + 1) + (k : ℝ) * (d : ℝ) ^ 2 * L ≤
        2 * (n : ℝ) * δ := by
      -- Use log(n + 1) = log((n+1)*c) + log(1/c) ≤ (n+1)*c + log(1/c) with c = δ / (12 d²)
      set c : ℝ := δ / (12 * (d : ℝ) ^ 2)
      have hc_pos : 0 < c := by positivity
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlog_split : Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * c + Real.log (1 / c) := by
        have hmul : (n : ℝ) + 1 = (((n : ℝ) + 1) * c) * (1 / c) := by
          field_simp [hc_pos.ne']
        conv_lhs => rw [hmul]
        rw [Real.log_mul (by positivity) (by positivity)]
        have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) * c by positivity)
        linarith
      have hlog_inv_c : Real.log (1 / c) ≤ 6 * L := by
        have h1 : 1 / c = 12 * (d : ℝ) ^ 2 / δ := by
          dsimp only [c]; field_simp [hδ.ne', (show (d : ℝ) ≠ 0 by positivity)]
        have h2 : 12 * (d : ℝ) ^ 2 / δ ≤ ((d : ℝ) / δ) ^ 6 := by
          have hx_ge : (2 : ℝ) ≤ (d : ℝ) / δ := hdd
          have h12 : (12 : ℝ) ≤ ((d : ℝ) / δ) ^ 4 := by
            have hsq : (4 : ℝ) ≤ ((d : ℝ) / δ) ^ 2 := by nlinarith
            have h4 : ((d : ℝ) / δ) ^ 4 = (((d : ℝ) / δ) ^ 2) ^ 2 := by ring
            nlinarith
          have hd2_le : (d : ℝ) ^ 2 / δ ≤ ((d : ℝ) / δ) ^ 2 := by
            rw [div_pow, div_le_div_iff₀ hδ (sq_pos_of_pos hδ)]
            have hδ2 : δ ^ 2 ≤ δ := by nlinarith
            nlinarith [sq_nonneg (d : ℝ)]
          calc 12 * (d : ℝ) ^ 2 / δ
              = 12 * ((d : ℝ) ^ 2 / δ) := by ring
            _ ≤ ((d : ℝ) / δ) ^ 4 * ((d : ℝ) / δ) ^ 2 := by gcongr
            _ = ((d : ℝ) / δ) ^ 6 := by ring
        rw [h1]
        calc Real.log (12 * (d : ℝ) ^ 2 / δ)
            ≤ Real.log (((d : ℝ) / δ) ^ 6) := Real.log_le_log (by positivity) h2
          _ = 6 * L := by rw [Real.log_pow]; simp [L]
      have h3c : 3 * (d : ℝ) ^ 2 * (((n : ℝ) + 1) * c) = ((n : ℝ) + 1) * δ / 4 := by
        dsimp only [c]; field_simp [(show (d : ℝ) ≠ 0 by positivity)]; ring
      have hkdL : (k : ℝ) * (d : ℝ) ^ 2 * L ≤ (n : ℝ) * δ / 100 := by
        rw [div_le_iff₀ hδ] at hn; linarith
      have hdL : (d : ℝ) ^ 2 * L ≤ (n : ℝ) * δ / 100 := by
        have : (d : ℝ) ^ 2 * L ≤ (k : ℝ) * (d : ℝ) ^ 2 * L := by
          nlinarith [show (0 : ℝ) ≤ (d : ℝ) ^ 2 * L by positivity]
        linarith
      nlinarith [hlog_split, hlog_inv_c, h3c, hkdL, hdL]
    have htail : ((n + 1 : ℝ) ^ (3 * d ^ 2)) * Real.exp (-2 * (n : ℝ) * δ) ≤
        Real.exp (-(k : ℝ) * (d : ℝ) ^ 2 * L) := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hrew : ((n + 1 : ℝ) ^ (3 * d ^ 2)) * Real.exp (-2 * (n : ℝ) * δ) =
          Real.exp (3 * (d : ℝ) ^ 2 * Real.log ((n : ℝ) + 1) - 2 * (n : ℝ) * δ) := by
        rw [sub_eq_add_neg, Real.exp_add, mul_comm (3 * (d : ℝ) ^ 2),
          ← Real.rpow_def_of_pos hpos,
          show (3 * (d : ℝ) ^ 2 : ℝ) = ((3 * d ^ 2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        ring_nf
      rw [hrew]
      exact Real.exp_le_exp.mpr (by linarith)
    exact (by linarith : 1 - Real.exp (-(k : ℝ) * (d : ℝ) ^ 2 * L) ≤
      1 - ((n + 1 : ℝ) ^ (3 * d ^ 2)) * Real.exp (-2 * (n : ℝ) * δ)).trans (hP hρ hδ)

end HHJUpper

end

end Papers.arxiv_2209_02240
