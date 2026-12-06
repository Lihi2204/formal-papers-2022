/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03075.AsymptoticNormalityLin

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Asymptotic Normality of SPSA1-A

Formalization of Proposition 2 of Shiru Li, Yong Xia, and Zi Xu, *Simultaneous
perturbation stochastic approximation: towards one-measurement per iteration* (`arXiv:2203.03075v1`,
Section 2.2 and Appendix D).

## Main declarations

* `Papers.arxiv_2203_03075.beta_pos_of_isSpsa1AGainSchedule`: automatic positivity `α - 2 γ > 0`
  from `∑ (a_k / c_k)² < ∞` and `∑ a_k = ∞`.
* `Papers.arxiv_2203_03075.spsa1A_tendstoInDistribution`: convergence in distribution
  `k ^ ((α - 2 * γ) / 2) • (x̂_k - x*) → 𝒩(spsaProp2Mean, spsaProp2Cov)` under Assumptions 1,
  2', 3, 4, 5, uniform `C³` regularity, equicontinuous conditional noise variance,
  `3 γ - α / 2 ≥ 0`, orthogonal Hessian diagonalization `P H(x*) Pᵀ = a₀⁻¹ diag(λ)`, and
  `2 λ_i > β_+` (`β = α - 2 γ > 0` follows automatically via `beta_pos_of_isSpsa1AGainSchedule`).

## Source correspondence

*  (`SPSA1-A-arxiv.tex`, L345–363) and Appendix D (, L646–724).

## Formalization Notes

* Uses Assumption 2' (`HasBoundedSpsaNoiseMoment`) rather than the inverted Assumption 2 text at
  L346, uses the repaired covariance `Pᵀ M P` (`spsaProp2Cov`) rather than `P M Pᵀ` at L351, and
  enforces `spsaBetaPlus α γ < 2 * lam i` (covering `0 < lam i` when `α < 1`); see
  `README.md#formalization-notes` and `Papers/arxiv_2203_03075/ErrataCounterexamples.lean`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2203_03075

/-- Under `IsSpsa1AGainSchedule a c` with `a k = a₀ / k ^ α` and `c k = c₀ / k ^ γ` (`k ≥ 1`,
`a₀ ≠ 0`, `c₀ ≠ 0`), `¬ Summable a` and `Summable (fun k ↦ (a k / c k) ^ 2)` automatically force
`0 < α - 2 * γ`. -/
theorem beta_pos_of_isSpsa1AGainSchedule {a c : ℕ → ℝ} {a₀ c₀ α γ : ℝ}
    (ha₀ : a₀ ≠ 0) (hc₀ : c₀ ≠ 0) (ha_eq : ∀ k ≥ 1, a k = a₀ / (k : ℝ) ^ α)
    (hc_eq : ∀ k ≥ 1, c k = c₀ / (k : ℝ) ^ γ) (h_gain : IsSpsa1AGainSchedule a c) :
    0 < α - 2 * γ := by
  have hα_le : α ≤ 1 := alpha_le_one_of_isSpsa1AGainSchedule ha_eq h_gain
  have hsum_tail : Summable (fun k : ℕ ↦ (a (k + 1) / c (k + 1)) ^ 2) :=
    (summable_nat_add_iff 1).mpr h_gain.2.2.2.2.2
  have hconst_ne : (a₀ / c₀) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero ha₀ hc₀)
  have hsum_rpow : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 * (α - γ))) := by
    have h1 := hsum_tail.mul_left ((a₀ / c₀) ^ 2)⁻¹
    refine h1.congr fun k ↦ ?_
    have hk1 : 1 ≤ k + 1 := by omega
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
    rw [ha_eq (k + 1) hk1, hc_eq (k + 1) hk1]
    have hpow : (((k + 1 : ℕ) : ℝ) ^ γ / ((k + 1 : ℕ) : ℝ) ^ α) ^ 2 =
        ((k + 1 : ℕ) : ℝ) ^ (-2 * (α - γ)) := by
      rw [← Real.rpow_sub hk_pos, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le]
      congr 1; ring
    have hdiv : ((a₀ / ((k + 1 : ℕ) : ℝ) ^ α) / (c₀ / ((k + 1 : ℕ) : ℝ) ^ γ)) ^ 2 =
        (a₀ / c₀) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ γ / ((k + 1 : ℕ) : ℝ) ^ α) ^ 2 := by
      field_simp [hc₀, (Real.rpow_pos_of_pos hk_pos α).ne',
        (Real.rpow_pos_of_pos hk_pos γ).ne']
    rw [hdiv, hpow, ← mul_assoc, inv_mul_cancel₀ hconst_ne, one_mul]
  have hsum_inv : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 * (α - γ)))⁻¹) := by
    refine (summable_nat_add_iff 1).mp (hsum_rpow.congr fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show -2 * (α - γ) = -(2 * (α - γ)) by ring, Real.rpow_neg hk_pos.le]
  have hgt1 : 1 < 2 * (α - γ) := Real.summable_nat_rpow_inv.mp hsum_inv
  linarith

private lemma measurable_spsaDetGradAvg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : Measurable f) (c : ℝ) :
    Measurable (spsaDetGradAvg f c) := by
  refine Measurable.const_smul
    (Finset.measurable_sum (M := EuclideanSpace ℝ (Fin n)) (signVectors n) fun d _ ↦ ?_)
    ((2 ^ n : ℝ)⁻¹)
  refine Measurable.smul_const ?_ _
  exact ((hf_meas.comp ((measurable_id (α := EuclideanSpace ℝ (Fin n))).add
      (measurable_const (a := c • WithLp.toLp 2 d)))).sub
    (hf_meas.comp ((measurable_id (α := EuclideanSpace ℝ (Fin n))).sub
      (measurable_const (a := c • WithLp.toLp 2 d))))).div_const _

private lemma spsaScaledNoise_memLp_and_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c₀ γ : ℝ} (hγ : 0 < γ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_eq : ∀ k ≥ 1, c k = c₀ / (k : ℝ) ^ γ)
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (h_noise : HasBoundedSpsaNoise P f c xHat ξ εPlus εMinus) :
    (∀ k, MemLp (spsaScaledNoise P γ xHat gHat ξHat k) 2 P) ∧
      ∃ C_V : ℝ, ∀ k, ∫ ω, ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 ∂P ≤ C_V := by
  obtain ⟨he_L2, C_e, hC_e_nn, he_int_le⟩ := integral_norm_spsaNoise_sq_le hc_pos hx_meas
    hg_meas hξ_meas hξ_law hg_eq hξHat_meas hξHat_supp h_noise
  refine ⟨fun k ↦ (he_L2 k).const_smul ((k : ℝ) ^ (-γ)),
    C_e * (1 + c₀⁻¹ ^ 2), fun k ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · have hz : ((0 : ℕ) : ℝ) ^ (-γ) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hγ.ne')]
    have hV0 : ∀ ω, spsaScaledNoise P γ xHat gHat ξHat 0 ω = 0 := fun ω ↦ by
      rw [spsaScaledNoise_def, hz, zero_smul]
    simp_rw [hV0, norm_zero, zero_pow two_ne_zero, integral_zero]
    positivity
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hsq : ∀ ω, ‖spsaScaledNoise P γ xHat gHat ξHat k ω‖ ^ 2 =
        ((k : ℝ) ^ (-γ)) ^ 2 * ‖spsaNoise P xHat gHat ξHat k ω‖ ^ 2 := fun ω ↦ by
      rw [spsaScaledNoise_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
        mul_pow]
    simp_rw [hsq]
    rw [integral_const_mul]
    have hpow_le1 : ((k : ℝ) ^ (-γ)) ^ 2 ≤ 1 := by
      have h1 : (k : ℝ) ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 (by linarith)
      nlinarith [Real.rpow_nonneg hk_pos.le (-γ)]
    have hprod_ck : ((k : ℝ) ^ (-γ)) ^ 2 * (c k)⁻¹ ^ 2 = c₀⁻¹ ^ 2 := by
      have hc₀_ne : c₀ ≠ 0 := fun h ↦ by
        have hp := hc_pos 1
        rw [hc_eq 1 le_rfl, h, zero_div] at hp
        exact lt_irrefl 0 hp
      rw [← mul_pow, hc_eq k hk1, inv_div, Real.rpow_neg hk_pos.le]
      field_simp [(Real.rpow_pos_of_pos hk_pos γ).ne', hc₀_ne]
    calc ((k : ℝ) ^ (-γ)) ^ 2 * ∫ ω, ‖spsaNoise P xHat gHat ξHat k ω‖ ^ 2 ∂P
        ≤ ((k : ℝ) ^ (-γ)) ^ 2 * (C_e * (1 + (c k)⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left (he_int_le k) (sq_nonneg _)
      _ = C_e * (((k : ℝ) ^ (-γ)) ^ 2 + ((k : ℝ) ^ (-γ)) ^ 2 * (c k)⁻¹ ^ 2) := by ring
      _ ≤ C_e * (1 + c₀⁻¹ ^ 2) := by rw [hprod_ck]; gcongr

private lemma stronglyMeasurable_biasTrunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {xStar : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}
    [∀ x, Decidable (x ∈ Metric.ball xStar r₀)]
    (hf_ball : ContDiffOn ℝ 3 f (Metric.ball xStar r₀))
    (c : ℕ → ℝ) (xHat : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k)) :
    let gradTrunc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      (Metric.ball xStar r₀).piecewise (gradient f) 0
    let B_trunc : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
      (Metric.ball xStar r₀).piecewise (fun z ↦ spsaDetGradAvg f (c k) z - gradTrunc z) 0
        (xHat k ω)
    (∀ k, StronglyMeasurable[ℱ k] (B_trunc k)) ∧
      (∀ k ω, xHat k ω ∈ Metric.ball xStar r₀ →
        B_trunc k ω = spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω)) := by
  intro gradTrunc B_trunc
  have hgrad_cont : ContinuousOn (gradient f) (Metric.ball xStar r₀) := by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball xStar r₀) :=
      (hf_ball.fderivWithin Metric.isOpen_ball.uniqueDiffOn (m := 1) (by norm_num)).congr
        fun z hz ↦ (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      hf1).continuousOn
  have hgradTrunc_meas : Measurable gradTrunc :=
    hgrad_cont.measurable_piecewise (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin n))))
      Metric.isOpen_ball.measurableSet
  refine ⟨fun k ↦ ?_, fun k ω hx_mem ↦ ?_⟩
  · have hpiece_meas : Measurable (fun z ↦ (Metric.ball xStar r₀).piecewise
        (fun z ↦ spsaDetGradAvg f (c k) z - gradTrunc z) 0 z) :=
      Measurable.piecewise Metric.isOpen_ball.measurableSet
        ((measurable_spsaDetGradAvg hf_meas (c k)).sub hgradTrunc_meas) measurable_const
    exact (hpiece_meas.comp (hx_meas k).measurable).stronglyMeasurable
  · dsimp only [B_trunc, gradTrunc]
    rw [Set.piecewise_eq_of_mem _ _ _ hx_mem, Set.piecewise_eq_of_mem _ _ _ hx_mem]

private lemma spsa_z_linear_recursion_of_mem_ball {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}
    (hf_ball : ContDiffOn ℝ 3 f (Metric.ball xStar r₀))
    (hgrad0 : gradient f xStar = 0)
    {P_orth : Matrix (Fin n) (Fin n) ℝ} (hP_orth : P_orth * P_orthᵀ = 1)
    {lam : Fin n → ℝ} {a₀ α γ : ℝ} {a c : ℕ → ℝ}
    (ha_eq : ∀ k ≥ 1, a k = a₀ / (k : ℝ) ^ α)
    {xHat gHat ξHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (k : ℕ) (hk : 1 ≤ k) (ω : Ω)
    (hx_mem : xHat k ω ∈ Metric.ball xStar r₀)
    (hx_step : xHat (k + 1) ω = spsa1AStep (xHat k ω) (gHat k ω) (ξHat k ω) (a k))
    (hbias : spsaBias f P xHat gHat ξHat k ω =
      spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω)) :
    let β := α - 2 * γ
    let r_k : ℝ := ((k + 1 : ℕ) : ℝ) ^ (β / 2) / (k : ℝ) ^ (β / 2)
    let δ_r : ℝ := (k : ℝ) ^ α * (r_k - 1) - spsaBetaPlus α γ / 2
    let Z : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun m ↦ (m : ℝ) ^ (β / 2) • P_orth.toEuclideanLin (xHat m ω - xStar)
    let μ : Fin n → ℝ := fun i ↦ lam i - spsaBetaPlus α γ / 2
    let Hbar : Matrix (Fin n) (Fin n) ℝ := spsaTruncAvgHessian f xStar r₀ (xHat k ω)
    let Γ_err : Matrix (Fin n) (Fin n) ℝ :=
      δ_r • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (Matrix.diagonal lam - (r_k * a₀) • (P_orth * Hbar * P_orthᵀ))
    let Φ₀ : Matrix (Fin n) (Fin n) ℝ := (-a₀) • P_orth
    let Φ_err : Matrix (Fin n) (Fin n) ℝ := ((1 - r_k) * a₀) • P_orth
    let V_k : EuclideanSpace ℝ (Fin n) := spsaScaledNoise P γ xHat gHat ξHat k ω
    let B_k : EuclideanSpace ℝ (Fin n) := spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω)
    let T_tot : EuclideanSpace ℝ (Fin n) :=
      (-(r_k * a₀ * (k : ℝ) ^ (β / 2))) • P_orth.toEuclideanLin B_k
    ∀ i : Fin n, Z (k + 1) i =
      (1 - (k : ℝ) ^ (-α) * μ i) * Z k i + (k : ℝ) ^ (-α) * (Γ_err *ᵥ (Z k).ofLp) i +
        (k : ℝ) ^ (-α / 2) * ((Φ₀ + Φ_err) *ᵥ V_k.ofLp) i + (k : ℝ) ^ (-α) * T_tot i := by
  intro β r_k δ_r Z μ Hbar Γ_err Φ₀ Φ_err V_k B_k T_tot i
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_pow_pos : 0 < (k : ℝ) ^ (β / 2) := Real.rpow_pos_of_pos hk_pos (β / 2)
  have hPtP : P_orthᵀ * P_orth = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hP_orth
  have hgrad_eq : gradient f (xHat k ω) = Hbar.toEuclideanLin (xHat k ω - xStar) := by
    have hsub := gradient_sub_eq_spsaAvgHessian_mulVec (hf_ball.of_le (by norm_num)) hx_mem
    rwa [hgrad0, sub_zero, ← spsaTruncAvgHessian_of_mem_ball hx_mem] at hsub
  have hlin_H : P_orth.toEuclideanLin (Hbar.toEuclideanLin (xHat k ω - xStar)) =
      (P_orth * Hbar * P_orthᵀ).toEuclideanLin (P_orth.toEuclideanLin (xHat k ω - xStar)) := by
    have hid : xHat k ω - xStar =
        P_orthᵀ.toEuclideanLin (P_orth.toEuclideanLin (xHat k ω - xStar)) := by
      ext j
      have hmv : P_orthᵀ *ᵥ (P_orth *ᵥ (xHat k ω - xStar).ofLp) = (xHat k ω - xStar).ofLp := by
        rw [Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using (congrFun hmv j).symm
    conv_lhs => rw [hid]
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hV_eq : spsaNoise P xHat gHat ξHat k ω = (k : ℝ) ^ γ • V_k := by
    dsimp only [V_k]
    rw [spsaScaledNoise_def, smul_smul, Real.rpow_neg hk_pos.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hk_pos γ).ne', one_smul]
  have hstep_sub : xHat (k + 1) ω - xStar =
      (xHat k ω - xStar) - a k • (Hbar.toEuclideanLin (xHat k ω - xStar) + B_k +
        (k : ℝ) ^ γ • V_k) := by
    rw [hx_step, spsa1AStep_decomposition, hgrad_eq, hbias, hV_eq]
    dsimp only [B_k]
    abel
  have hZ_next : Z (k + 1) = r_k • Z k - (r_k * a k * (k : ℝ) ^ (β / 2)) •
      (P_orth * Hbar * P_orthᵀ).toEuclideanLin (P_orth.toEuclideanLin (xHat k ω - xStar)) -
      (r_k * a k * (k : ℝ) ^ (β / 2)) • P_orth.toEuclideanLin B_k -
      (r_k * a k * (k : ℝ) ^ (β / 2) * (k : ℝ) ^ γ) • P_orth.toEuclideanLin V_k := by
    dsimp only [Z]
    rw [hstep_sub, map_sub, map_smul, map_add, map_add, map_smul, hlin_H, smul_sub,
      smul_smul, smul_add, smul_add, smul_smul]
    have hr_mul : ((k + 1 : ℕ) : ℝ) ^ (β / 2) = r_k * (k : ℝ) ^ (β / 2) := by
      dsimp only [r_k]; field_simp [hk_pow_pos.ne']
    rw [hr_mul, ← smul_smul r_k ((k : ℝ) ^ (β / 2)) (P_orth.toEuclideanLin (xHat k ω - xStar))]
    simp only [smul_smul, mul_right_comm r_k ((k : ℝ) ^ (β / 2)) (a k)]
    abel
  have hZ_i := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hZ_next
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hZ_i
  have hak : a k = (k : ℝ) ^ (-α) * a₀ := by
    rw [ha_eq k hk, div_eq_mul_inv, Real.rpow_neg hk_pos.le, mul_comm]
  have hr_split : r_k = (1 - (k : ℝ) ^ (-α) * μ i) + (k : ℝ) ^ (-α) * (δ_r + lam i) := by
    have hka : (k : ℝ) ^ (-α) * (k : ℝ) ^ α = 1 := by
      rw [Real.rpow_neg hk_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hk_pos α).ne']
    dsimp only [μ, δ_r]
    calc r_k = 1 + (r_k - 1) := by ring
      _ = 1 + ((k : ℝ) ^ (-α) * (k : ℝ) ^ α) * (r_k - 1) := by rw [hka, one_mul]
      _ = (1 - (k : ℝ) ^ (-α) * (lam i - spsaBetaPlus α γ / 2)) +
            (k : ℝ) ^ (-α) * ((k : ℝ) ^ α * (r_k - 1) - spsaBetaPlus α γ / 2 + lam i) := by
          ring
  have hhess_eq : (P_orth * Hbar * P_orthᵀ).toEuclideanLin
        (P_orth.toEuclideanLin (xHat k ω - xStar)) i * (k : ℝ) ^ (β / 2) =
      ((P_orth * Hbar * P_orthᵀ) *ᵥ (Z k).ofLp) i := by
    have hsm : (k : ℝ) ^ (β / 2) • (P_orth * Hbar * P_orthᵀ).toEuclideanLin
          (P_orth.toEuclideanLin (xHat k ω - xStar)) =
        (P_orth * Hbar * P_orthᵀ).toEuclideanLin (Z k) := by
      rw [← map_smul]
    have hsm_i := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hsm
    change ((k : ℝ) ^ (β / 2) • (P_orth * Hbar * P_orthᵀ).toEuclideanLin
        (P_orth.toEuclideanLin (xHat k ω - xStar))) i =
      ((P_orth * Hbar * P_orthᵀ) *ᵥ (Z k).ofLp) i at hsm_i
    simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm] using hsm_i
  have hΓ_i : (Γ_err *ᵥ (Z k).ofLp) i =
      (δ_r + lam i) * Z k i - (r_k * a₀) * ((P_orth * Hbar * P_orthᵀ) *ᵥ (Z k).ofLp) i := by
    dsimp only [Γ_err]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hΦ_i : ((Φ₀ + Φ_err) *ᵥ V_k.ofLp) i = (-(r_k * a₀)) * P_orth.toEuclideanLin V_k i := by
    have hmat : Φ₀ + Φ_err = (-(r_k * a₀)) • P_orth := by
      dsimp only [Φ₀, Φ_err]; rw [← add_smul]; congr 1; ring
    rw [hmat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rfl
  have hpow_noise : (k : ℝ) ^ (β / 2) * (k : ℝ) ^ (-α) * (k : ℝ) ^ γ = (k : ℝ) ^ (-α / 2) := by
    rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
    congr 1; dsimp only [β]; ring
  rw [hZ_i, hak]
  have hT_i : T_tot i = (-(r_k * a₀ * (k : ℝ) ^ (β / 2))) * P_orth.toEuclideanLin B_k i := by
    dsimp only [T_tot]; simp [PiLp.smul_apply, smul_eq_mul]
  rw [hT_i, hΓ_i, hΦ_i]
  calc r_k * Z k i -
        r_k * ((k : ℝ) ^ (-α) * a₀) * (k : ℝ) ^ (β / 2) *
          ((P_orth * Hbar * P_orthᵀ).toEuclideanLin
            (P_orth.toEuclideanLin (xHat k ω - xStar))) i -
        r_k * ((k : ℝ) ^ (-α) * a₀) * (k : ℝ) ^ (β / 2) * P_orth.toEuclideanLin B_k i -
        r_k * ((k : ℝ) ^ (-α) * a₀) * (k : ℝ) ^ (β / 2) * (k : ℝ) ^ γ *
          P_orth.toEuclideanLin V_k i
      = ((1 - (k : ℝ) ^ (-α) * μ i) + (k : ℝ) ^ (-α) * (δ_r + lam i)) * Z k i -
          (k : ℝ) ^ (-α) * (r_k * a₀) *
            ((P_orth * Hbar * P_orthᵀ).toEuclideanLin
              (P_orth.toEuclideanLin (xHat k ω - xStar)) i * (k : ℝ) ^ (β / 2)) -
          (k : ℝ) ^ (-α) * (r_k * a₀ * (k : ℝ) ^ (β / 2) * P_orth.toEuclideanLin B_k i) -
          (r_k * a₀) * ((k : ℝ) ^ (β / 2) * (k : ℝ) ^ (-α) * (k : ℝ) ^ γ) *
            P_orth.toEuclideanLin V_k i := by
        rw [hr_split]; ring
    _ = _ := by
        rw [hhess_eq, hpow_noise]; ring

private lemma ae_tendsto_spsa_err_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hf_c3 : ContDiffAt ℝ 3 f xStar)
    {a₀ α γ : ℝ} (ha₀ : 0 < a₀) {c₀ : ℝ}
    (hα_le : α ≤ 1) (hγ_pos : 0 < γ) (hγ_bias : 0 ≤ 3 * γ - α / 2)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_eq : ∀ k ≥ 1, c k = c₀ / (k : ℝ) ^ γ)
    {P_orth : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hH_diag : P_orth * Optimization.hessianMatrix f xStar * P_orthᵀ = a₀⁻¹ • Matrix.diagonal lam)
    {xHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hx_conv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ xHat k ω) atTop (𝓝 xStar))
    {B_trunc : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hB_mem : ∀ k ω, xHat k ω ∈ Metric.ball xStar r₀ →
      B_trunc k ω = spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω)) :
    let β := α - 2 * γ
    let r_k : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (β / 2) / (k : ℝ) ^ (β / 2)
    let δ_r : ℕ → ℝ := fun k ↦ (k : ℝ) ^ α * (r_k k - 1) - spsaBetaPlus α γ / 2
    let Γ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ := fun k ω ↦
      δ_r k • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (Matrix.diagonal lam - (r_k k * a₀) • (P_orth *
          spsaTruncAvgHessian f xStar r₀ (xHat k ω) * P_orthᵀ))
    let Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ := fun k _ ↦ ((1 - r_k k) * a₀) • P_orth
    let T₀ : EuclideanSpace ℝ (Fin n) :=
      if 3 * γ - α / 2 > 0 then 0 else
        (-(a₀ * c₀ ^ 2)) • P_orth.toEuclideanLin (spsaCubicBiasLimit f xStar)
    let T_err : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
      (-(r_k k * a₀ * (k : ℝ) ^ (β / 2))) • P_orth.toEuclideanLin (B_trunc k ω) - T₀
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ Φ_err k ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ T_err k ω) atTop (𝓝 0)) := by
  intro β r_k δ_r Γ_err Φ_err T₀ T_err
  have hr_lim : Tendsto r_k atTop (𝓝 1) := ratio_rpow_tendsto_one (β / 2)
  have hδ_lim : Tendsto δ_r atTop (𝓝 0) := by
    have h := (rpow_alpha_mul_ratio_sub_one_tendsto hα_le (γ := γ)).sub
      (tendsto_const_nhds (x := spsaBetaPlus α γ / 2))
    simpa only [sub_self] using h
  have hc_zero : Tendsto c atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ c₀ * (k : ℝ) ^ (-γ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (((tendsto_rpow_neg_atTop hγ_pos).comp tendsto_natCast_atTop_atTop).const_mul c₀)
    refine h0.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    rw [hc_eq k hk, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg k)]
  have hΦ_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Φ_err k ω) atTop (𝓝 0) := ae_of_all P fun _ ↦ by
    have h0 : Tendsto (fun k ↦ (1 - r_k k) * a₀) atTop (𝓝 0) := by
      simpa only [sub_self, zero_mul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hr_lim).mul_const a₀
    simpa only [zero_smul] using h0.smul_const P_orth
  have hΓ_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0) := by
    filter_upwards [hx_conv] with ω hxω
    have havg := tendsto_spsaAvgHessian (hf_c3.of_le (by norm_num)) hxω
    have htrunc : Tendsto (fun k ↦ spsaTruncAvgHessian f xStar r₀ (xHat k ω)) atTop
        (𝓝 (Optimization.hessianMatrix f xStar)) :=
      havg.congr' ((hxω.eventually (Metric.ball_mem_nhds xStar hr₀)).mono fun k hk ↦
        (spsaTruncAvgHessian_of_mem_ball hk).symm)
    have hconj : Tendsto (fun k ↦
        P_orth * spsaTruncAvgHessian f xStar r₀ (xHat k ω) * P_orthᵀ) atTop
        (𝓝 (a₀⁻¹ • Matrix.diagonal lam)) := by
      rw [← hH_diag]
      exact (tendsto_const_nhds.mul htrunc).mul tendsto_const_nhds
    have hterm2 : Tendsto (fun k ↦ (r_k k * a₀) •
        (P_orth * spsaTruncAvgHessian f xStar r₀ (xHat k ω) * P_orthᵀ)) atTop
        (𝓝 (Matrix.diagonal lam)) := by
      have h := (hr_lim.mul_const a₀).smul hconj
      simpa only [one_mul, smul_smul, mul_inv_cancel₀ ha₀.ne', one_smul] using h
    have h1 : Tendsto (fun k ↦ δ_r k • (1 : Matrix (Fin n) (Fin n) ℝ)) atTop (𝓝 0) := by
      simpa only [zero_smul] using hδ_lim.smul_const (1 : Matrix (Fin n) (Fin n) ℝ)
    have h2 : Tendsto (fun k ↦ Matrix.diagonal lam - (r_k k * a₀) •
        (P_orth * spsaTruncAvgHessian f xStar r₀ (xHat k ω) * P_orthᵀ)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := Matrix.diagonal lam)).sub hterm2
    simpa only [add_zero] using h1.add h2
  have hT_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ T_err k ω) atTop (𝓝 0) := by
    filter_upwards [hx_conv] with ω hxω
    have hcubic := tendsto_inv_sq_smul_spsaDetGradAvg_sub_grad hf_c3 hxω hc_zero
      (Eventually.of_forall fun k ↦ (hc_pos k).ne')
    have hlin : Tendsto (fun k ↦ P_orth.toEuclideanLin
        (((c k) ^ 2)⁻¹ • B_trunc k ω)) atTop
        (𝓝 (P_orth.toEuclideanLin (spsaCubicBiasLimit f xStar))) := by
      refine ((P_orth.toEuclideanLin.toContinuousLinearMap).continuous.continuousAt.tendsto.comp
        hcubic).congr' ((hxω.eventually (Metric.ball_mem_nhds xStar hr₀)).mono fun k hk ↦ ?_)
      dsimp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
      rw [hB_mem k ω hk]
    have hrew : ∀ k ≥ 1, (-(r_k k * a₀ * (k : ℝ) ^ (β / 2))) • P_orth.toEuclideanLin (B_trunc k ω) =
        (-(r_k k * a₀ * c₀ ^ 2 * (k : ℝ) ^ (-(3 * γ - α / 2)))) •
          P_orth.toEuclideanLin (((c k) ^ 2)⁻¹ • B_trunc k ω) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hck_sq : (c k) ^ 2 = c₀ ^ 2 * (k : ℝ) ^ (-2 * γ) := by
        rw [hc_eq k hk, div_pow, div_eq_mul_inv, ← Real.rpow_natCast ((k : ℝ) ^ γ) 2,
          ← Real.rpow_mul hk_pos.le, ← Real.rpow_neg hk_pos.le]
        congr 2; ring
      have hpow_eq : (k : ℝ) ^ (β / 2) * (c k) ^ 2 = c₀ ^ 2 * (k : ℝ) ^ (-(3 * γ - α / 2)) := by
        rw [hck_sq, ← mul_assoc, mul_comm ((k : ℝ) ^ (β / 2)) (c₀ ^ 2), mul_assoc,
          ← Real.rpow_add hk_pos]
        congr 2; dsimp only [β]; ring
      rw [map_smul, smul_smul]
      congr 1
      calc -(r_k k * a₀ * (k : ℝ) ^ (β / 2))
          = -(r_k k * a₀ * ((k : ℝ) ^ (β / 2) * (c k) ^ 2)) * ((c k) ^ 2)⁻¹ := by
            field_simp [(hc_pos k).ne']
        _ = -(r_k k * a₀ * c₀ ^ 2 * (k : ℝ) ^ (-(3 * γ - α / 2))) * ((c k) ^ 2)⁻¹ := by
            rw [hpow_eq]; ring
    have hT_tot : Tendsto (fun k ↦ (-(r_k k * a₀ * (k : ℝ) ^ (β / 2))) •
        P_orth.toEuclideanLin (B_trunc k ω)) atTop (𝓝 T₀) := by
      dsimp only [T₀]
      split_ifs with hgt
      · have hpow0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(3 * γ - α / 2))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop hgt).comp tendsto_natCast_atTop_atTop
        have hsc0 : Tendsto (fun k : ℕ ↦
            -(r_k k * a₀ * c₀ ^ 2 * (k : ℝ) ^ (-(3 * γ - α / 2)))) atTop (𝓝 0) := by
          simpa only [mul_zero, neg_zero] using
            ((((hr_lim.mul_const a₀).mul_const (c₀ ^ 2)).mul hpow0).neg)
        have hprod := hsc0.smul hlin
        rw [zero_smul] at hprod
        exact hprod.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ (hrew k hk).symm)
      · have heq0 : 3 * γ - α / 2 = 0 := by linarith
        have hsc1 : Tendsto (fun k : ℕ ↦
            -(r_k k * a₀ * c₀ ^ 2 * (k : ℝ) ^ (-(3 * γ - α / 2)))) atTop
            (𝓝 (-(a₀ * c₀ ^ 2))) := by
          have h0 : Tendsto (fun k : ℕ ↦ -(r_k k * a₀ * c₀ ^ 2 * 1)) atTop
              (𝓝 (-(a₀ * c₀ ^ 2))) := by
            simpa only [one_mul, mul_one] using ((hr_lim.mul_const a₀).mul_const (c₀ ^ 2)).mul_const
              (1 : ℝ) |>.neg
          exact h0.congr fun k ↦ by rw [heq0, neg_zero, Real.rpow_zero]
        exact (hsc1.smul hlin).congr' ((eventually_ge_atTop 1).mono fun k hk ↦ (hrew k hk).symm)
    simpa only [sub_self] using hT_tot.sub (tendsto_const_nhds (x := T₀))
  exact ⟨hΓ_lim, hΦ_lim, hT_lim⟩

/-- **Proposition 2** of Li, Xia, and Xu (`arXiv:2203.03075v1`):
under Assumptions 1, 2' (`HasBoundedSpsaNoiseMoment`), 3, 4, 5, uniform `C³` regularity,
conditional variance convergence `E[(ε_k^+ - ε_k^-)² | ℱ_k] → σ²` a.s., equicontinuous
conditional variance (`HasEquicontinuousSpsaCondVar`), `3 γ - α / 2 ≥ 0` (while `β = α - 2 γ > 0`
holds automatically by `beta_pos_of_isSpsa1AGainSchedule`), orthogonal diagonalization
`P H(x*) Pᵀ = a₀⁻¹ diag(λ)`, and `2 λ_i > β_+`, the normalized iterates `k ^ (β / 2) • (x̂_k - x*)`
converge in distribution to
`multivariateGaussian (spsaProp2Mean f xStar a₀ c₀ α γ) (spsaProp2Cov P_orth lam a₀ c₀ σSq α γ)`. -/
theorem spsa1A_tendstoInDistribution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {a₀ c₀ α γ σSq : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) (hα_pos : 0 < α) (hγ_pos : 0 < γ)
    {a c : ℕ → ℝ} (ha_eq : ∀ k ≥ 1, a k = a₀ / (k : ℝ) ^ α)
    (hc_eq : ∀ k ≥ 1, c k = c₀ / (k : ℝ) ^ γ) (hγ_bias : 0 ≤ 3 * γ - α / 2)
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hε_plus_meas : ∀ k, Measurable (εPlus k))
    (hε_minus_meas : ∀ k, Measurable (εMinus k))
    (hε_cond : ∀ k, P[fun ω ↦ εPlus k ω - εMinus k ω |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ k, ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0)
    (hx_step : ∀ k, ∀ᵐ ω ∂P, xHat (k + 1) ω = spsa1AStep (xHat k ω) (gHat k ω) (ξHat k ω) (a k))
    (h_gain : IsSpsa1AGainSchedule a c)
    (h_mom : HasBoundedSpsaNoiseMoment P f c xHat ξ εPlus εMinus)
    (h_c3 : HasUniformThirdDerivAlongIterates P f xHat)
    (h_stab : IsAsymptoticallyStableEquilibrium f φ xStar)
    (h_basin : IsBoundedAndVisitsBasinIO P φ xStar xHat)
    (hσ_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) atTop (𝓝 σSq))
    (h_condVar : HasEquicontinuousSpsaCondVar P ℱ c ξ εPlus εMinus)
    {P_orth : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hP_orth : P_orth * P_orthᵀ = 1)
    (hH_diag : P_orth * Optimization.hessianMatrix f xStar * P_orthᵀ = a₀⁻¹ • Matrix.diagonal lam)
    (hlam : ∀ i, spsaBetaPlus α γ < 2 * lam i) :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦ (k : ℝ) ^ ((α - 2 * γ) / 2) • (xHat k ω - xStar))
      atTop id (fun _ ↦ P)
      (multivariateGaussian (spsaProp2Mean f xStar a₀ c₀ α γ)
        (spsaProp2Cov P_orth lam a₀ c₀ σSq α γ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun k ↦ ?_, aemeasurable_id, tendsto_const_nhds.congr fun k ↦ ?_⟩
    · exact (((hx_meas k).mono (ℱ.le k)).aemeasurable.sub aemeasurable_const).const_smul
        ((k : ℝ) ^ ((α - 2 * γ) / 2))
    · exact Subtype.ext (Measure.ext fun s _ ↦ Subsingleton.set_cases (by simp) (by simp) s)
  have hα_le : α ≤ 1 := alpha_le_one_of_isSpsa1AGainSchedule ha_eq h_gain
  have h_noise : HasBoundedSpsaNoise P f c xHat ξ εPlus εMinus :=
    h_mom.hasBoundedSpsaNoise hf_meas hx_meas hξ_meas hε_plus_meas hε_minus_meas
  have hx_conv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ xHat k ω) atTop (𝓝 xStar) :=
    spsa1A_tendsto_ae hf_meas hx_meas hg_meas hξ_meas hξ_indep hξ_law hε_plus_meas
      hε_minus_meas hε_cond hg_eq hξHat_meas hξHat_supp hξHat_cond hx_step h_gain h_noise h_c3
      h_stab h_basin
  obtain ⟨hf_c3, r₀, hr₀_pos, hf_ball⟩ := contDiffAt_three_of_hasUniformThirdDeriv h_c3 hx_conv
  have hgrad0 : gradient f xStar = 0 := gradient_eq_zero_of_isAsymptoticallyStableEquilibrium h_stab
  have hσ_nn : 0 ≤ σSq := sigmaSq_nonneg_of_condExp_sq_tendsto hσ_lim
  have ⟨_, _, _, _, hbdd⟩ := h_noise
  have hf_plus_int : ∀ k, Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) P := fun k ↦
    ((memLp_two_iff_integrable_sq ((hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.add
      ((hξ_meas k).const_smul (c k)))).aestronglyMeasurable)).mpr
      (hbdd k).2.2.1).integrable one_le_two
  have hf_minus_int : ∀ k, Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) P := fun k ↦
    ((memLp_two_iff_integrable_sq ((hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.sub
      ((hξ_meas k).const_smul (c k)))).aestronglyMeasurable)).mpr
      (hbdd k).2.2.2.1).integrable one_le_two
  have hε_plus_int : ∀ k, Integrable (εPlus k) P := fun k ↦
    ((memLp_two_iff_integrable_sq
      (hε_plus_meas k).aestronglyMeasurable).mpr (hbdd k).1).integrable one_le_two
  have hε_minus_int : ∀ k, Integrable (εMinus k) P := fun k ↦
    ((memLp_two_iff_integrable_sq
      (hε_minus_meas k).aestronglyMeasurable).mpr (hbdd k).2.1).integrable one_le_two
  have hmd := isMartingaleDifference_spsaNoise hf_meas hx_meas hg_meas hξ_meas hξ_indep hξ_law
    hf_plus_int hf_minus_int hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond
  let V := spsaScaledNoise P γ xHat gHat ξHat
  have hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k) := fun k ↦
    ((isMartingaleDifference_iff.mp hmd).1 k).const_smul ((k : ℝ) ^ (-γ))
  have hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    have hp := condExp_smul ((k : ℝ) ^ (-γ)) (spsaNoise P xHat gHat ξHat k) (ℱ k) (μ := P)
    filter_upwards [hp, (isMartingaleDifference_iff.mp hmd).2.2 k] with ω h1 h2
    change P[(k : ℝ) ^ (-γ) • spsaNoise P xHat gHat ξHat k | ℱ k] ω = 0
    rw [h1]
    change (k : ℝ) ^ (-γ) • P[spsaNoise P xHat gHat ξHat k | ℱ k] ω = 0
    rw [h2, Pi.zero_apply, smul_zero]
  obtain ⟨hV_L2, hV_bdd⟩ := spsaScaledNoise_memLp_and_bdd hγ_pos h_gain.2.1 hc_eq
    hx_meas hg_meas hξ_meas hξ_law hg_eq hξHat_meas hξHat_supp h_noise
  have hV_cov := condExp_spsaScaledNoise_mul_tendsto hf_meas hc₀ hγ_pos h_gain.2.1 hc_eq hx_meas
    hg_meas hξ_meas hξ_indep hξ_law hε_plus_meas hε_minus_meas hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond h_mom hσ_lim h_condVar hx_conv hf_c3
  have hV_lind := spsaScaledNoise_lindeberg hc₀ hα_pos hγ_pos h_gain.2.1 hc_eq hx_meas
    hg_meas hξ_meas hξ_law hg_eq hξHat_meas hξHat_supp h_mom
  let β : ℝ := α - 2 * γ
  let r_k : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (β / 2) / (k : ℝ) ^ (β / 2)
  let δ_r : ℕ → ℝ := fun k ↦ (k : ℝ) ^ α * (r_k k - 1) - spsaBetaPlus α γ / 2
  let μ : Fin n → ℝ := fun i ↦ lam i - spsaBetaPlus α γ / 2
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ by dsimp only [μ]; linarith [hlam i]
  let Φ₀ : Matrix (Fin n) (Fin n) ℝ := (-a₀) • P_orth
  let T₀ : EuclideanSpace ℝ (Fin n) :=
    if 3 * γ - α / 2 > 0 then 0 else
      (-(a₀ * c₀ ^ 2)) • P_orth.toEuclideanLin (spsaCubicBiasLimit f xStar)
  let SigmaV : Matrix (Fin n) (Fin n) ℝ :=
    ((1 / 4 : ℝ) * c₀ ^ (-2 : ℤ) * σSq) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hSigmaV : SigmaV.PosSemidef := by
    have hscal : 0 ≤ (1 / 4 : ℝ) * c₀ ^ (-2 : ℤ) * σSq := by
      have hz : 0 ≤ c₀ ^ (-2 : ℤ) := by
        rw [_root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
        exact inv_nonneg.mpr (sq_nonneg c₀)
      positivity
    exact Matrix.PosSemidef.one.smul hscal
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k ω ↦ (k : ℝ) ^ (β / 2) • P_orth.toEuclideanLin (xHat k ω - xStar)
  have hZ_meas : ∀ k, StronglyMeasurable[ℱ k] (Z k) := fun k ↦
    ((P_orth.toEuclideanLin.toContinuousLinearMap.continuous.comp_stronglyMeasurable
      ((hx_meas k).sub stronglyMeasurable_const)).const_smul ((k : ℝ) ^ (β / 2)))
  let gradTrunc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (Metric.ball xStar r₀).piecewise (gradient f) 0
  let B_trunc : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    (Metric.ball xStar r₀).piecewise (fun z ↦ spsaDetGradAvg f (c k) z - gradTrunc z) 0
      (xHat k ω)
  obtain ⟨hB_meas, hB_mem⟩ := stronglyMeasurable_biasTrunc hf_meas hf_ball c xHat hx_meas
  let Hbar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun k ω ↦ spsaTruncAvgHessian f xStar r₀ (xHat k ω)
  have hHbar_meas : ∀ k, StronglyMeasurable[ℱ k] (Hbar k) := fun k ↦ by
    have hm : Measurable[ℱ k] (fun ω (i j : Fin n) ↦ Hbar k ω i j) :=
      (@measurable_pi_iff _ _ _ (ℱ k) _).mpr fun i ↦
        (@measurable_pi_iff _ _ _ (ℱ k) _).mpr fun j ↦
          (Matrix.measurable_apply (i := i) (j := j)).comp
            ((measurable_spsaTruncAvgHessian (hf_ball.of_le (by norm_num))).comp
              (hx_meas k).measurable)
    exact (Continuous.matrixOf continuous_id).comp_stronglyMeasurable hm.stronglyMeasurable
  let Γ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ := fun k ω ↦
    δ_r k • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (Matrix.diagonal lam - (r_k k * a₀) • (P_orth * Hbar k ω * P_orthᵀ))
  let Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ := fun k _ ↦ ((1 - r_k k) * a₀) • P_orth
  let T_err : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    (-(r_k k * a₀ * (k : ℝ) ^ (β / 2))) • P_orth.toEuclideanLin (B_trunc k ω) - T₀
  have hΓ_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Γ_err k) := fun k _ ↦ by
    have hconj : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ P_orth * A * P_orthᵀ) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact stronglyMeasurable_const.add (stronglyMeasurable_const.sub
      ((hconj.comp_stronglyMeasurable (hHbar_meas k)).const_smul (r_k k * a₀)))
  have hΦ_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Φ_err k) := fun _ _ ↦ stronglyMeasurable_const
  have hT_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (T_err k) := fun k _ ↦
    ((P_orth.toEuclideanLin.toContinuousLinearMap.continuous.comp_stronglyMeasurable
      (hB_meas k)).const_smul (-(r_k k * a₀ * (k : ℝ) ^ (β / 2)))).sub
      (stronglyMeasurable_const (b := T₀))
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    Nat.rec (fun _ ↦ 0) fun k prev ω ↦
      if k < 1 then Z 1 ω
      else WithLp.toLp 2 fun i ↦
        (1 - (k : ℝ) ^ (-α) * μ i) * prev ω i + (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (prev ω).ofLp) i +
          (k : ℝ) ^ (-α / 2) * ((Φ₀ + Φ_err k ω) *ᵥ (V k ω).ofLp) i +
          (k : ℝ) ^ (-α) * (T₀ i + T_err k ω i)
  have hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      change StronglyMeasurable[ℱ 1] (fun ω ↦ if (0 : ℕ) < 1 then Z 1 ω else _)
      simpa only [zero_lt_one, ↓reduceIte] using hZ_meas 1
    | succ k hle ih =>
      have heq : Y (k + 1) = fun ω ↦ WithLp.toLp 2 fun i ↦
          (1 - (k : ℝ) ^ (-α) * μ i) * Y k ω i +
            (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (Y k ω).ofLp) i +
            (k : ℝ) ^ (-α / 2) * ((Φ₀ + Φ_err k ω) *ᵥ (V k ω).ofLp) i +
            (k : ℝ) ^ (-α) * (T₀ i + T_err k ω i) :=
        funext fun ω ↦ by dsimp only [Y]; rw [ite_eq_right (not_lt.mpr hle)]
      rw [heq, @stronglyMeasurable_iff_measurable _ _ _ (ℱ (k + 1))]
      refine (PiLp.continuous_toLp 2 _).measurable.comp
        ((@measurable_pi_iff _ _ _ (ℱ (k + 1)) _).mpr fun i ↦ ?_)
      have hY_k := (ih.mono (ℱ.mono (Nat.le_succ k))).measurable
      have hHbar_k : Measurable[ℱ (k + 1)] (Hbar k) :=
        (measurable_spsaTruncAvgHessian (hf_ball.of_le (by norm_num))).comp
          ((hx_meas k).mono (ℱ.mono (Nat.le_succ k))).measurable
      have hΓ_entry : ∀ r c : Fin n, Measurable[ℱ (k + 1)] (fun ω ↦ Γ_err k ω r c) := fun r c ↦ by
        have hconj_rc : Measurable[ℱ (k + 1)]
            (fun ω ↦ (P_orth * Hbar k ω * P_orthᵀ) r c) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          refine Finset.measurable_sum _ fun s _ ↦ (Finset.measurable_sum _ fun t _ ↦ ?_).mul
            measurable_const
          exact measurable_const.mul ((Matrix.measurable_apply (i := t) (j := s)).comp hHbar_k)
        exact measurable_const.add (measurable_const.sub (hconj_rc.const_mul (r_k k * a₀)))
      have hT_k := ((hT_meas k hle).mono (ℱ.mono (Nat.le_succ k))).measurable
      have hV_k := (hV_meas k).measurable
      have h1 : Measurable[ℱ (k + 1)] (fun ω ↦ (1 - (k : ℝ) ^ (-α) * μ i) * Y k ω i) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hY_k).const_mul _
      have h2 : Measurable[ℱ (k + 1)] (fun ω ↦ (Γ_err k ω *ᵥ (Y k ω).ofLp) i) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum _ fun j _ ↦ ?_
        exact (hΓ_entry i j).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hY_k)
      have h3 : Measurable[ℱ (k + 1)] (fun ω ↦ ((Φ₀ + Φ_err k ω) *ᵥ (V k ω).ofLp) i) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum _ fun j _ ↦ ?_
        exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hV_k).const_mul
          ((Φ₀ + (((1 - r_k k) * a₀) • P_orth)) i j)
      have h4 : Measurable[ℱ (k + 1)] (fun ω ↦ T₀ i + T_err k ω i) :=
        measurable_const.add ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hT_k)
      exact ((h1.add (h2.const_mul _)).add (h3.const_mul _)).add (h4.const_mul _)
  have hY_aemeas : ∀ k, AEMeasurable (Y k) P := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact aemeasurable_const
    · exact ((hY_meas k (Nat.one_le_iff_ne_zero.mpr hk0)).mono (ℱ.le k)).aemeasurable
  have hY_rec : ∀ k ≥ 1, ∀ ω i, Y (k + 1) ω i =
      (1 - (k : ℝ) ^ (-α) * μ i) * Y k ω i + (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (Y k ω).ofLp) i +
        (k : ℝ) ^ (-α / 2) * ((Φ₀ + Φ_err k ω) *ᵥ (V k ω).ofLp) i +
        (k : ℝ) ^ (-α) * (T₀ i + T_err k ω i) := fun k hk ω i ↦ by
    change (if k < 1 then Z 1 ω else WithLp.toLp 2 fun j ↦ _) i = _
    rw [ite_eq_right (not_lt.mpr hk)]
  obtain ⟨hΓ_ae, hΦ_ae, hT_ae⟩ := ae_tendsto_spsa_err_zero hr₀_pos hf_c3 ha₀ hα_le
    hγ_pos hγ_bias h_gain.2.1 hc_eq hH_diag hx_conv hB_mem
  have hY_clt := ProbabilityTheory.fabian_linearized_tendstoInDistribution hα_pos hα_le hμ_pos Φ₀ T₀
    hY_meas hY_aemeas hΓ_meas hΦ_meas hT_meas hV_meas hV_L2 hV_cond hV_bdd hSigmaV hV_cov hV_lind
    hY_rec hΓ_ae hΦ_ae hT_ae
  have hbias_ae : ∀ k, spsaBias f P xHat gHat ξHat k =ᵐ[P]
      fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω) := fun k ↦ by
    have hg_m := ((hg_meas k).mono (ℱ.le (k + 1))).measurable
    have hg_int := integrable_spsaGradEst k hg_m
      (ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k))
      (hf_plus_int k) (hf_minus_int k) (hε_plus_int k) (hε_minus_int k) (hg_eq k)
    exact spsaBias_ae_eq_detGradAvg hf_meas k (hx_meas k) hg_m hg_int (hξ_meas k) (hξ_indep k)
      (hξ_law k) (hf_plus_int k) (hf_minus_int k) (hε_plus_int k) (hε_minus_int k) (hε_cond k)
      (hg_eq k) ((hξHat_meas k).mono (ℱ.le (k + 1))) (hξHat_supp k) (hξHat_cond k)
  have hZY_zero : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z k ω - Y k ω) atTop (𝓝 0) := by
    filter_upwards [hx_conv, ae_all_iff.mpr hx_step, ae_all_iff.mpr hbias_ae, hΓ_ae]
      with ω hxω hstepω hbiasω hΓω
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hxω.eventually (Metric.ball_mem_nhds xStar hr₀_pos))
    have : NeZero n := ⟨hn.ne'⟩
    change Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0) at hΓω
    refine fabian_error_contraction_tendsto_zero hα_pos hα_le hμ_pos (K₀ := max K₀ 1)
      (Γ := fun k ↦ Γ_err k ω) (fun k hk i ↦ ?_) hΓω
    have hkK : K₀ ≤ k := (le_max_left K₀ 1).trans hk
    have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk
    have hZ_i := spsa_z_linear_recursion_of_mem_ball hf_ball hgrad0 hP_orth
      (lam := lam) (γ := γ) ha_eq k hk1 ω (hK₀ k hkK) (hstepω k) (hbiasω k) i
    have hY_i := hY_rec k hk1 ω i
    have hT_tot_eq : (-(r_k k * a₀ * (k : ℝ) ^ (β / 2))) • P_orth.toEuclideanLin
          (spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω)) = T₀ + T_err k ω := by
      dsimp only [T_err, B_trunc, gradTrunc]
      rw [Set.piecewise_eq_of_mem _ _ _ (hK₀ k hkK), Set.piecewise_eq_of_mem _ _ _ (hK₀ k hkK)]
      abel
    have hT_tot_i := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hT_tot_eq
    simp only [PiLp.add_apply] at hT_tot_i
    change Z (k + 1) ω i =
      (1 - (k : ℝ) ^ (-α) * μ i) * Z k ω i + (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (Z k ω).ofLp) i +
        (k : ℝ) ^ (-α / 2) * ((Φ₀ + Φ_err k ω) *ᵥ (V k ω).ofLp) i +
        (k : ℝ) ^ (-α) *
          (-(r_k k * a₀ * (k : ℝ) ^ (β / 2)) • P_orth.toEuclideanLin
            (spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω))) i at hZ_i
    rw [hT_tot_i] at hZ_i
    have hsub_i : (Z (k + 1) ω - Y (k + 1) ω) i = Z (k + 1) ω i - Y (k + 1) ω i := rfl
    have hΓ_sub : (Γ_err k ω *ᵥ (Z k ω - Y k ω).ofLp) i =
        (Γ_err k ω *ᵥ (Z k ω).ofLp) i - (Γ_err k ω *ᵥ (Y k ω).ofLp) i := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
    rw [hsub_i, hZ_i, hY_i, hΓ_sub]
    simp only [PiLp.sub_apply]
    ring
  have hZ_aemeas : ∀ k, AEMeasurable (Z k) P := fun k ↦
    ((hZ_meas k).mono (ℱ.le k)).aemeasurable
  have hZ_clt : TendstoInDistribution Z atTop id (fun _ ↦ P)
      (multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)
        (ProbabilityTheory.cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)) := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hY_clt hZ_aemeas
      fun ε hε ↦ ?_
    simpa only [dist_eq_norm, sub_zero, Pi.sub_apply] using
      MeasureTheory.tendsto_measureReal_dist_ge_of_tendsto_ae
        (fun k ↦ (hZ_aemeas k).sub (hY_aemeas k)) hZY_zero hε
  have hcomp := hZ_clt.continuous_comp (g := fun y ↦ P_orthᵀ.toEuclideanLin y)
    P_orthᵀ.toEuclideanLin.toContinuousLinearMap.continuous
  have hPtP : P_orthᵀ * P_orth = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hP_orth
  have hX_eq : (fun k ↦ (fun y ↦ P_orthᵀ.toEuclideanLin y) ∘ Z k) =
      fun (k : ℕ) ω ↦ (k : ℝ) ^ ((α - 2 * γ) / 2) • (xHat k ω - xStar) := by
    funext k ω
    dsimp only [Function.comp_apply, Z, β]
    rw [map_smul]
    congr 1
    ext i
    have hmv : P_orthᵀ *ᵥ (P_orth *ᵥ (xHat k ω - xStar).ofLp) = (xHat k ω - xStar).ofLp := by
      rw [Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hmv i
  have hS_psd : (ProbabilityTheory.cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ).PosSemidef := by
    refine ProbabilityTheory.posSemidef_cauchyWeightedMatrix ?_ hμ_pos
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigmaV.mul_mul_conjTranspose_same Φ₀
  have hgauss_eq : (multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)
        (ProbabilityTheory.cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)).map
        (fun y ↦ P_orthᵀ.toEuclideanLin y) =
      multivariateGaussian (spsaProp2Mean f xStar a₀ c₀ α γ)
        (spsaProp2Cov P_orth lam a₀ c₀ σSq α γ) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i) hS_psd P_orthᵀ 0
    simp only [add_zero, Matrix.transpose_transpose] at haff
    rw [haff, spsaProp2Mean_eq_diag_inv ha₀.ne' hP_orth hH_diag hlam,
      spsaProp2Cov_eq_cauchyWeighted P_orth lam a₀ c₀ σSq α γ hP_orth]
  have hpm : (⟨(multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)
        (ProbabilityTheory.cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)).map
        ((fun y ↦ P_orthᵀ.toEuclideanLin y) ∘ id), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) =
      ⟨(multivariateGaussian (spsaProp2Mean f xStar a₀ c₀ α γ)
        (spsaProp2Cov P_orth lam a₀ c₀ σSq α γ)).map id, inferInstance⟩ := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    change (multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)
        (ProbabilityTheory.cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)).map
        ((fun y ↦ P_orthᵀ.toEuclideanLin y) ∘ id) =
      (multivariateGaussian (spsaProp2Mean f xStar a₀ c₀ α γ)
        (spsaProp2Cov P_orth lam a₀ c₀ σSq α γ)).map id
    rw [Function.comp_id, Measure.map_id]
    exact hgauss_eq
  refine ⟨fun k ↦ ?_, aemeasurable_id, ?_⟩
  · have hm := hcomp.forall_aemeasurable k
    rwa [congrFun hX_eq k] at hm
  · have ht := hcomp.tendsto
    rw [hpm] at ht
    refine ht.congr' (Eventually.of_forall fun k ↦ ?_)
    refine ProbabilityMeasure.toMeasure_injective ?_
    change Measure.map ((fun y ↦ P_orthᵀ.toEuclideanLin y) ∘ Z k) P =
      Measure.map (fun ω ↦ (k : ℝ) ^ ((α - 2 * γ) / 2) • (xHat k ω - xStar)) P
    rw [congrFun hX_eq k]

end Papers.arxiv_2203_03075
