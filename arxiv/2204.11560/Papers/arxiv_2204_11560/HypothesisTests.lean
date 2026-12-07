module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayanaswamy Balakrishnan, Elena Castilla,
   María Jaenada, Leandro Pardo, "Robust inference for non-destructive one-shot device testing
   under step-stress model with exponential lifetimes", arXiv:2204.11560 (v1),
   https://arxiv.org/abs/2204.11560v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.SalicruTest
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Papers.arxiv_2204_11560.Defs
public import Papers.arxiv_2204_11560.EstimatingEquationsAndInformation
public import Papers.arxiv_2204_11560.MultinomialCLT

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Robust Linear Hypothesis Tests, Influence Functions, Contiguous Power, and Fraser Consistency

Formalizes Section 6 (`sec:robusttest`) and the appendix proofs of Results 11, 13, and 14 of
`arXiv:2204.11560v1` (`ssalt_exponential_paper.tex`: `eq:null`, `eq:Ztypest`, `thm:asymptoticstat`,
`eq:criticalregionZtest`, `eq:contiguous`; see `README.md#formalization-notes`):

## Main declarations

1. **Scalar linear tests**: $\mathcal{N}(0, 1)$ limit (`tendstoInDistribution_zTypeStat_null`) and
   level-`α` calibration (`tendsto_zTypeStat_level_null`) of `zTypeStat`.
2. **Multivariate linear tests**: `posDef_conj_asympCov`, `tendstoInDistribution_genZTypeStat_null`,
   `tendstoInDistribution_whitened_linear_null`, `tendsto_genZTypeStat_level_null`, and
   `genZTypeStat_fin_one_eq_sq_zTypeStat`.
3. **Z-test influence function**: `zTestFunctional`, `hasDerivAt_zTestFunctional`,
   `hasDerivAt_zTestFunctional_mdpde`, and `abs_zTestInfluence_le`.
4. **Contiguous alternatives**: `eventually_contiguous_first_pos`, `inner_contiguous_sub_eq`,
   `sqrt_mul_inner_contiguous_sub_eq`, `tendstoInDistribution_zTypeStat_sub_contiguous`,
   `tendstoInDistribution_zTypeStat_contiguous`, `tendsto_zTypeStat_power_contiguous`,
   `contiguousPower_mem_Ico`, `tendsto_contiguousPower_comap_abs_inner_atTop`, and
   `counterexample_contiguous_power_simpleStepStressPlan`.
5. **Fixed alternatives and joint witness**: `tendsto_zTypeStat_power_fixed_alt`,
   `tendsto_zTypeStat_power_approx_sub_zero`, `tendsto_sSup_abs_zTestFunctional_power_sub_zero`,
   `counterexample_fixed_alt_power_simpleStepStressPlan`, and
   `exists_joint_hypothesisTests_witness_twoStepElevenPlan`.

## Source correspondence

Formalizes Section 6 (`sec:robusttest`) and the Appendix Proofs of Results 11, 13, and 14 of
`arXiv:2204.11560v1` (`ssalt_exponential_paper.tex`): Definition 10 (`eq:Ztypest`), Result 11
(`thm:asymptoticstat`), critical region `eq:criticalregionZtest`, Remark 12, Z-test IF, and
Results 13–14 (`eq:contiguous`).

## Formalization Notes

In Remark 12 and Results 13–14 (`ssalt_exponential_paper.tex`, L696–L759, L1963–L1996): Remark 12
writes $r \times 2$ for $2 \times r$ matrices and $L \to \infty$ for $N \to \infty$; Result 13 puts
$\widehat{\boldsymbol{\theta}}^\beta$ in the limiting mean and writes $2[1 - \Phi(z_{\alpha/2} -
\sqrt{N}\mu)]$ (`counterexample_contiguous_power_simpleStepStressPlan`); Result 14 uses $1$ for
$z_{1-\alpha/2}$ and $2[1 - \Phi(1 - \mu_N)]$
(`counterexample_fixed_alt_power_simpleStepStressPlan`). See `README.md#formalization-notes`.
-/

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2204_11560

private lemma measureReal_eq_zero_of_forall_notMem {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (h : ∀ x, x ∉ s) : μ.real s = 0 := by
  rw [Set.eq_empty_of_forall_notMem h, measureReal_empty]

private lemma measurable_asympCov {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) :
    Measurable (fun θ ↦ asympCov plan β θ) := by
  have hp (i : Fin (L + 1)) (γ : ℝ) : Measurable (fun θ ↦ cellProb plan θ i ^ γ) :=
    ((continuous_apply i).comp (continuous_cellProb plan)).measurable.pow_const γ
  have hW : Measurable (fun θ ↦ jacobianW plan θ) := (continuous_jacobianW plan).measurable
  have hWT : Measurable (fun θ ↦ (jacobianW plan θ)ᵀ) :=
    Measurable.of_eval_matrix _ fun r j ↦ (Matrix.measurable_apply (i := j) (j := r)).comp hW
  have hdiag (γ : ℝ) : Measurable (fun θ ↦ diagProbPow plan γ θ) :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [diagProbPow_def, Matrix.diagonal_apply]
      split_ifs <;> [exact hp i γ; exact measurable_const]
  have hJ : Measurable (fun θ ↦ infoJ plan β θ) := by
    rw [funext (infoJ_def plan β)]; exact TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hWT.prodMk (hdiag (β - 1)))).prodMk hW)
  have hmid : Measurable (fun θ ↦ diagProbPow plan (2 * β - 1) θ -
      Matrix.vecMulVec (fun j ↦ cellProb plan θ j ^ β) (fun j ↦ cellProb plan θ j ^ β)) :=
    Measurable.of_eval_matrix _ fun i j ↦ (Matrix.measurable_apply.comp (hdiag (2 * β - 1))).sub
      ((hp i β).mul (hp j β))
  have hK : Measurable (fun θ ↦ infoK plan β θ) := by
    rw [funext (infoK_def plan β)]; exact TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hWT.prodMk hmid)).prodMk hW)
  rw [funext (asympCov_def plan β)]; exact ((hJ.inv).mul hK).mul hJ.inv

private lemma measurable_quadVar {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : Measurable (fun θ ↦ quadVar plan β θ v) := by
  rw [show (fun θ ↦ quadVar plan β θ v) =
    fun θ ↦ ∑ r : Fin 2, v r * ∑ s : Fin 2, asympCov plan β θ r s * v s by
      ext θ; simp only [quadVar_def, dotProduct, Matrix.mulVec]]
  exact Finset.measurable_sum _ fun r _ ↦ measurable_const.mul <| Finset.measurable_sum _ fun s _ ↦
    (Matrix.measurable_apply.comp (measurable_asympCov plan β)).mul measurable_const

private lemma measurable_zTypeStat {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (m : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (N : ℕ) : Measurable (zTypeStat plan β m d N) := by
  rw [funext (zTypeStat_def plan β m d N)]
  exact (measurable_const.mul (Real.continuous_sqrt.measurable.comp
    (measurable_quadVar plan β m)).inv).mul
    (((innerSL ℝ m).continuous.sub continuous_const).measurable)

private lemma tendsto_measureReal_abs_sub_comp_of_continuousAt
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsFiniteMeasure (P N)] {Y : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖Y N ω - θ₀‖}) atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousAt f θ₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ |f (Y N ω) - f θ₀|}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
    (hY δ hδ_pos)
  by_contra hge; have hf_lt := hδ (by simpa [dist_eq_norm] using not_le.mp hge)
  rw [Real.dist_eq] at hf_lt; exact not_le_of_gt hf_lt hω

private lemma inv_infoJ_transpose {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : (infoJ plan β θ)⁻¹ᵀ = (infoJ plan β θ)⁻¹ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_eq_transpose_of_trivial, show (infoJ plan β θ)ᵀ = infoJ plan β θ by
      rw [infoJ_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        diagProbPow_def, Matrix.diagonal_transpose, Matrix.mul_assoc]]

private lemma isHermitian_conj_asympCov {k L r : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (M : Matrix (Fin 2) (Fin r) ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    (Mᵀ * asympCov plan β θ * M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hK : (infoK plan β θ)ᵀ = infoK plan β θ := by
    rw [infoK_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sub, diagProbPow_def, Matrix.diagonal_transpose, Matrix.mul_assoc]
    congr 2; congr 1; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    show (asympCov plan β θ)ᵀ = asympCov plan β θ by
      rw [asympCov_def, Matrix.transpose_mul, Matrix.transpose_mul, inv_infoJ_transpose, hK,
        Matrix.mul_assoc], Matrix.mul_assoc]

private lemma continuousAt_conj_asympCov {k L r : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β : ℝ) (M : Matrix (Fin 2) (Fin r) ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    ContinuousAt (fun θ ↦ Mᵀ * asympCov plan β θ * M) θ₀ := by
  have hcov := continuousAt_asympCov plan hk β hθ₀
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  rw [show (fun θ ↦ (Mᵀ * asympCov plan β θ * M) i j) =
    fun θ ↦ ∑ a : Fin 2, M a i * ∑ b : Fin 2, asympCov plan β θ a b * M b j by
      ext θ; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact tendsto_finsetSum _ fun a _ ↦ continuousAt_const.mul <| tendsto_finsetSum _ fun b _ ↦
    ((continuous_apply b).continuousAt.comp ((continuous_apply a).continuousAt.comp hcov)).mul
      continuousAt_const

private lemma measurable_conj_asympCov {k L r : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (M : Matrix (Fin 2) (Fin r) ℝ) : Measurable (fun θ ↦ Mᵀ * asympCov plan β θ * M) :=
  TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
    (measurable_const.prodMk (measurable_asympCov plan β))).prodMk measurable_const)

private lemma quadVar_nonneg_of_first_pos {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ quadVar plan β θ v := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hz : ∀ j, zVec plan θ j = 0 := fun j ↦ by
      ext r; fin_cases r <;> simp [zVec_apply_zero, zVec_apply_one]
    have hcg : ∀ j, cellGrad plan θ j = 0 := fun j ↦
      Fin.lastCases (by simp [hz]) (fun m ↦ by simp [hz]) j
    have hW : jacobianW plan θ = 0 := by ext j r; simp [jacobianW_apply, hcg]
    rw [quadVar_def, asympCov_def, infoK_def, hW, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec, dotProduct_zero]
  · have hK_psd : (infoK plan β θ).PosSemidef := by
      rw [infoK_eq_conj_multinomialCov plan hk β hθ]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, multinomialCovMatrix_def,
        cellSimplex_weights_apply] using (multinomialCovMatrix_posSemidef
          (cellSimplex plan hk hθ)).mul_mul_conjTranspose_same
          ((jacobianW plan θ)ᵀ * diagProbPow plan (β - 1) θ)
    have hJinv := inv_infoJ_transpose plan β θ
    have hcov_psd : (asympCov plan β θ).PosSemidef := by
      rw [asympCov_def, ← hJinv]; nth_rw 1 [hJinv]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hK_psd.mul_mul_conjTranspose_same (infoJ plan β θ)⁻¹
    rw [quadVar_def]; simpa only [star_trivial] using hcov_psd.dotProduct_mulVec_nonneg v.ofLp

private lemma tendstoInDistribution_inner_div_scale {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {m θ₀ : EuclideanSpace ℝ (Fin 2)} (hm : m ≠ 0) (hθ₀ : 0 < θ₀ 0)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)} {cSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    {s : (N : ℕ) → Ω N → ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - cSeq N)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')
    (hW : HasLaw W (gaussianReal 0 1) P'') (hs_aem : ∀ N, AEMeasurable (s N) (P N))
    (hs_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ (P N).real {ω | ε ≤ |s N ω - √(quadVar plan β θ₀ m)|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (√(N : ℝ) * (⟪m, θ_hat N ω⟫ - ⟪m, cSeq N⟫)) / s N ω) atTop W P P'' := by
  have hq_pos : 0 < quadVar plan β θ₀ m := quadVar_pos plan hk β hθ₀ hm
  let σ₀ : ℝ := √(quadVar plan β θ₀ m)
  have hnum : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (⟪m, θ_hat N ω⟫ - ⟪m, cSeq N⟫))
      atTop (fun ω' ↦ ⟪m, Z ω'⟫) P P' := by
    rw [show (fun (N : ℕ) ω ↦ √(N : ℝ) * (⟪m, θ_hat N ω⟫ - ⟪m, cSeq N⟫)) =
      fun (N : ℕ) ω ↦ (innerSL ℝ m) (√(N : ℝ) • (θ_hat N ω - cSeq N)) by
        ext N ω; simp only [innerSL_apply_apply, real_inner_smul_right, inner_sub_right]]
    exact hCLT.continuous_comp (innerSL ℝ m).continuous
  have hS : (asympCov plan β θ₀).PosSemidef := (asympCov_posDef plan hk β hθ₀).posSemidef
  have hv_eq : (⟨m.ofLp ⬝ᵥ (asympCov plan β θ₀).mulVec m.ofLp,
      hS.dotProduct_mulVec_nonneg m.ofLp⟩ : ℝ≥0) = ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ :=
    NNReal.eq ((quadVar_def plan β θ₀ m).symm.trans (Real.sq_sqrt hq_pos.le).symm)
  have hZ_inner : HasLaw (fun ω' ↦ ⟪m, Z ω'⟫) (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P' := by
    have h0 := hasLaw_inner_right_multivariateGaussian hS hZ m
    rwa [show (fun ω' ↦ ⟪Z ω', m⟫) = fun ω' ↦ ⟪m, Z ω'⟫ from funext fun _ ↦ real_inner_comm _ _,
      inner_zero_left, hv_eq] at h0
  exact tendstoInDistribution_div_gaussianReal_std (Real.sqrt_pos.mpr hq_pos) hnum hZ_inner hW
    hs_aem hs_prob

private lemma tendsto_norm_sub_theta_zero_of_contiguous
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θ₀ ℓ : EuclideanSpace ℝ (Fin 2)}
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - (θ₀ + ((√(N : ℝ))⁻¹) • ℓ))) atTop Z P P')
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0) := by
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let Y : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2) := fun N ω ↦ θ_hat N ω - ((√(N : ℝ))⁻¹) • ℓ
  have hY_clt : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (Y N ω - θ₀)) atTop Z P P' := by
    rwa [show (fun (N : ℕ) ω ↦ √(N : ℝ) • (Y N ω - θ₀)) =
      fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - (θ₀ + ((√(N : ℝ))⁻¹) • ℓ)) by
        ext N ω i; dsimp only [Y]; simp [sub_eq_add_neg, add_comm, add_left_comm]]
  have h1 := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hY_clt (half_pos hδ)
  have hshift : Tendsto (fun N : ℕ ↦ ‖((√(N : ℝ))⁻¹) • ℓ‖) atTop (𝓝 0) := by
    simpa [norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)] using
      (tendsto_inv_atTop_zero.comp hr).mul (tendsto_const_nhds (x := ‖ℓ‖))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h1
  filter_upwards [hshift.eventually (gt_mem_nhds (half_pos hδ))] with N hN
  refine measureReal_mono fun ω (hω : δ ≤ ‖θ_hat N ω - θ₀‖) ↦ ?_
  have htri : ‖θ_hat N ω - θ₀‖ ≤ ‖Y N ω - θ₀‖ + ‖((√(N : ℝ))⁻¹) • ℓ‖ := by
    rw [show θ_hat N ω - θ₀ = (Y N ω - θ₀) + ((√(N : ℝ))⁻¹) • ℓ by dsimp only [Y]; abel]
    exact norm_add_le _ _
  change δ / 2 ≤ ‖Y N ω - θ₀‖; linarith

private lemma tendstoInDistribution_add_inv_sqrt_smul
    (S : Matrix (Fin 2) (Fin 2) ℝ) (θSeq : ℕ → EuclideanSpace ℝ (Fin 2)) :
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S
    TendstoInDistribution (fun (N : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) ↦
      √(N : ℝ) • ((θSeq N + ((√(N : ℝ))⁻¹) • ω) - θSeq N))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P₀) P₀ := by
  have hmeas (N : ℕ) : Measurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      √(N : ℝ) • ((θSeq N + ((√(N : ℝ))⁻¹) • ω) - θSeq N)) :=
    (((measurable_id.const_smul (√(N : ℝ))⁻¹).const_add (θSeq N)).sub_const
      (θSeq N)).const_smul (√(N : ℝ))
  refine ⟨fun N ↦ (hmeas N).aemeasurable, aemeasurable_id, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  apply ProbabilityMeasure.toMeasure_injective; simp only [ProbabilityMeasure.coe_mk]
  have hpos : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  rw [show (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      √(N : ℝ) • ((θSeq N + ((√(N : ℝ))⁻¹) • ω) - θSeq N)) = id by
    ext ω i; simp [smul_smul, mul_inv_cancel₀ hpos]]

public section

/-! ### 1. Scalar Linear Hypothesis Test Under the Null -/

/-- **Asymptotic standard normality of `zTypeStat` under the linear null hypothesis**: if
$\langle \boldsymbol{m}, \boldsymbol{\theta}_0 \rangle = d$ ($\boldsymbol{m} \neq \boldsymbol{0}$,
$k \ge 2$, $\theta_{0,0} > 0$) and $\sqrt{N}(\widehat{\boldsymbol{\theta}}_N -
\boldsymbol{\theta}_0) \xrightarrow{d} \mathcal{N}(\boldsymbol{0},
\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}_0))$, `zTypeStat` converges to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_zTypeStat_null {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β : ℝ) {m θ₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hm : m ≠ 0) (hθ₀ : 0 < θ₀ 0)
    (hd : ⟪m, θ₀⟫ = d) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')
    (hW : HasLaw W (gaussianReal 0 1) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ zTypeStat plan β m d N (θ_hat N ω)) atTop W P P'' := by
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖})
      atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hCLT hδ
  have hσ_aem : ∀ N, AEMeasurable (fun ω ↦ √(quadVar plan β (θ_hat N ω) m)) (P N) := fun N ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((measurable_quadVar plan β m).comp_aemeasurable (hθ_meas N))
  have hσ_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ |√(quadVar plan β (θ_hat N ω) m) - √(quadVar plan β θ₀ m)|}) atTop (𝓝 0) :=
    fun _ hε ↦ tendsto_measureReal_abs_sub_comp_of_continuousAt hcons
      (continuousAt_quadVar plan hk β hθ₀ m).sqrt hε
  have hstd := tendstoInDistribution_inner_div_scale plan hk β hm hθ₀ (cSeq := fun _ ↦ θ₀)
    hCLT hZ hW hσ_aem hσ_prob
  rwa [show (fun (N : ℕ) ω ↦
      (√(N : ℝ) * (⟪m, θ_hat N ω⟫ - ⟪m, θ₀⟫)) / √(quadVar plan β (θ_hat N ω) m)) =
      fun (N : ℕ) ω ↦ zTypeStat plan β m d N (θ_hat N ω) by ext N ω; rw [zTypeStat_def, hd]; ring]
    at hstd

/-- **Asymptotic level-`α` calibration of `zTypeStat` under the null hypothesis**: for
$\alpha \in (0, 1)$ and $\langle \boldsymbol{m}, \boldsymbol{\theta}_0 \rangle = d$,
$\mathbb{P}_N(|Z_N(\widehat{\boldsymbol{\theta}}_N)| > z_{1-\alpha/2}) \to \alpha$. -/
theorem tendsto_zTypeStat_level_null {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {m θ₀ : EuclideanSpace ℝ (Fin 2)} {d α : ℝ} (hm : m ≠ 0) (hθ₀ : 0 < θ₀ 0) (hd : ⟪m, θ₀⟫ = d)
    (hα : α ∈ Set.Ioo 0 1) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    Tendsto (fun N ↦ (P N).real
      {ω | stdNormQuantile (1 - α / 2) < |zTypeStat plan β m d N (θ_hat N ω)|}) atTop (𝓝 α) := by
  have hz : 0 ≤ stdNormQuantile (1 - α / 2) :=
    (stdNormQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])).le
  have ht := tendsto_measureReal_abs_gt_of_tendstoInDistribution_gaussianReal hz
    (tendstoInDistribution_zTypeStat_null (P'' := gaussianReal 0 1) plan hk β hm hθ₀ hd hθ_meas
      hCLT hZ HasLaw.id) HasLaw.id
  rwa [sub_zero, add_zero, stdNormCdf_stdNormQuantile ⟨by linarith [hα.2], by linarith [hα.1]⟩,
    show 2 - (1 - α / 2) - (1 - α / 2) = α by ring] at ht

/-! ### 2. Generalized Multivariate Linear Hypothesis `Mᵀ θ = d` -/

/-- For injective `M.mulVec`, $k \ge 2$, and $\theta_{0,0} > 0$, `Mᵀ * asympCov plan β θ₀ * M` is
symmetric positive definite. -/
theorem posDef_conj_asympCov {k L r : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {M : Matrix (Fin 2) (Fin r) ℝ} (hM : Function.Injective M.mulVec)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    (Mᵀ * asympCov plan β θ₀ * M).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (asympCov_posDef plan hk β hθ₀).conjTranspose_mul_mul_same hM

/-- **Asymptotic standard normal whitening under the multivariate null `Mᵀ θ₀ = d`**: if `M` has
injective `mulVec`, $k \ge 2$, $\theta_{0,0} > 0$, and $\sqrt{N}(\widehat{\boldsymbol{\theta}}_N -
\boldsymbol{\theta}_0) \xrightarrow{d} \mathcal{N}(\boldsymbol{0},
\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}_0))$, the whitened contrast converges to
$\mathcal{N}(\boldsymbol{0}, \boldsymbol{I}_r)$. -/
theorem tendstoInDistribution_whitened_linear_null {k L r : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {M : Matrix (Fin 2) (Fin r) ℝ} (hM : Function.Injective M.mulVec)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} {d : EuclideanSpace ℝ (Fin r)} (hθ₀ : 0 < θ₀ 0)
    (hd : Mᵀ.toEuclideanLin θ₀ = d) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {Ω' Ω'' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {Y : Ω'' → EuclideanSpace ℝ (Fin r)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')
    (hY : HasLaw Y (multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) •
      ((CFC.sqrt (Mᵀ * asympCov plan β (θ_hat N ω) * M))⁻¹).toEuclideanLin
        (Mᵀ.toEuclideanLin (θ_hat N ω) - d)) atTop Y P P'' := by
  let S_hat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin r) (Fin r) ℝ :=
    fun θ ↦ Mᵀ * asympCov plan β θ * M
  let S₀ : Matrix (Fin r) (Fin r) ℝ := S_hat θ₀
  have hS₀ : S₀.PosDef := posDef_conj_asympCov plan hk β hM hθ₀
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖})
      atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hCLT hδ
  let LM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    Mᵀ.toEuclideanLin.toContinuousLinearMap
  have hU : TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • (Mᵀ.toEuclideanLin (θ_hat N ω) - d))
      atTop (fun ω' ↦ Mᵀ.toEuclideanLin (Z ω')) P P' := by
    rw [show (fun (N : ℕ) ω ↦ √(N : ℝ) • (Mᵀ.toEuclideanLin (θ_hat N ω) - d)) =
      fun (N : ℕ) ω ↦ LM (√(N : ℝ) • (θ_hat N ω - θ₀)) by
        ext N ω i; dsimp only [LM]; rw [LinearMap.coe_toContinuousLinearMap', ← hd, ← map_sub,
          ← map_smul]]
    exact hCLT.continuous_comp LM.continuous
  have hA_cont : ContinuousAt (fun θ ↦ (CFC.sqrt (S_hat θ))⁻¹) θ₀ :=
    hS₀.tendsto_inv_cfc_sqrt_of_isHermitian (continuousAt_conj_asympCov plan hk β M hθ₀)
      (Eventually.of_forall (isHermitian_conj_asympCov plan β M))
  have hA_meas : Measurable (fun θ ↦ (CFC.sqrt (S_hat θ))⁻¹) := by
    open scoped Matrix.Norms.L2Operator in
    exact (TauCeti.measurable_matrix_inv.comp CFC.measurable_sqrt).comp
      (measurable_conj_asympCov plan β M)
  have hA_aem : ∀ N, AEMeasurable (fun ω ↦ (CFC.sqrt (S_hat (θ_hat N ω)))⁻¹) (P N) :=
    fun N ↦ hA_meas.comp_aemeasurable (hθ_meas N)
  have hA_prob : ∀ i j : Fin r, ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ |(CFC.sqrt (S_hat (θ_hat N ω)))⁻¹ i j - (CFC.sqrt S₀)⁻¹ i j|}) atTop (𝓝 0) :=
    fun i j _ hε ↦ tendsto_measureReal_abs_sub_comp_of_continuousAt hcons
      ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hA_cont)) hε
  have hwhitened := hU.matrix_toEuclideanLin_of_tendsto_measure_entrywise hA_aem hA_prob
  have hMZ_law : HasLaw (fun ω' ↦ Mᵀ.toEuclideanLin (Z ω')) (multivariateGaussian 0 S₀) P' := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian 0
      (asympCov_posDef plan hk β hθ₀).posSemidef Mᵀ 0
    simp only [map_zero, add_zero, Matrix.transpose_transpose] at hmap
    exact (HasLaw.mk LM.continuous.measurable.aemeasurable hmap).fun_comp hZ
  have hlim_law : HasLaw (fun ω' ↦ ((CFC.sqrt S₀)⁻¹).toEuclideanLin (Mᵀ.toEuclideanLin (Z ω')))
      (multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)) P' := by
    simpa only [map_zero] using hasLaw_inv_cfcSqrt_multivariateGaussian hS₀ hMZ_law
  rw [show (fun (N : ℕ) ω ↦ ((CFC.sqrt (S_hat (θ_hat N ω)))⁻¹).toEuclideanLin
      (√(N : ℝ) • (Mᵀ.toEuclideanLin (θ_hat N ω) - d))) =
      fun (N : ℕ) ω ↦ √(N : ℝ) • ((CFC.sqrt (S_hat (θ_hat N ω)))⁻¹).toEuclideanLin
        (Mᵀ.toEuclideanLin (θ_hat N ω) - d) by ext N ω i; rw [map_smul]] at hwhitened
  exact (tendstoInDistribution_congr_target_law hlim_law.aemeasurable hY.aemeasurable
    (hlim_law.map_eq.trans hY.map_eq.symm)).mp hwhitened

/-- **Asymptotic $\chi^2_r$ distribution of `genZTypeStat` under `Mᵀ θ₀ = d`**: under the
hypotheses of `tendstoInDistribution_whitened_linear_null`, `genZTypeStat` converges to
`TauCeti.Probability.chiSquaredMeasure r`. -/
theorem tendstoInDistribution_genZTypeStat_null {k L r : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {M : Matrix (Fin 2) (Fin r) ℝ} (hM : Function.Injective M.mulVec)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} {d : EuclideanSpace ℝ (Fin r)} (hθ₀ : 0 < θ₀ 0)
    (hd : Mᵀ.toEuclideanLin θ₀ = d) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {Ω' Ω'' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {Q : Ω'' → ℝ}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')
    (hQ : HasLaw Q (TauCeti.Probability.chiSquaredMeasure r) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ genZTypeStat plan β M d N (θ_hat N ω))
      atTop Q P P'' := by
  let S_hat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin r) (Fin r) ℝ :=
    fun θ ↦ Mᵀ * asympCov plan β θ * M
  let μI : Measure (EuclideanSpace ℝ (Fin r)) :=
    multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)
  have hsq := (tendstoInDistribution_whitened_linear_null (P'' := μI)
    plan hk β hM hθ₀ hd hθ_meas hCLT hZ HasLaw.id).continuous_comp (continuous_norm.pow 2)
  have hnorm_law : HasLaw (fun y : EuclideanSpace ℝ (Fin r) ↦ ‖y‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure r) μI := by
    simpa only [mahalanobisForm_one, Fintype.card_fin, id_eq] using
      hasLaw_mahalanobisForm_multivariateGaussian_zero Matrix.PosDef.one (HasLaw.id (μ := μI))
  have hS₀ : (S_hat θ₀).PosDef := posDef_conj_asympCov plan hk β hM hθ₀
  obtain ⟨δ, hδ_pos, hδ_pd⟩ := Metric.eventually_nhds_iff.mp
    (hS₀.eventually_posDef_of_isHermitian (continuousAt_conj_asympCov plan hk β M hθ₀)
      (Eventually.of_forall (isHermitian_conj_asympCov plan β M)))
  have hcons := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hCLT hδ_pos
  have hgen_meas : ∀ N, AEMeasurable (fun ω ↦ genZTypeStat plan β M d N (θ_hat N ω)) (P N) := by
    intro N
    rw [show genZTypeStat plan β M d N = fun θ ↦ (N : ℝ) * ∑ i : Fin r,
      (∑ j : Fin r, (S_hat θ)⁻¹ i j * (Mᵀ.toEuclideanLin θ - d) j) *
        (Mᵀ.toEuclideanLin θ - d) i by
      ext θ; rw [genZTypeStat_def, mahalanobisForm_def]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, S_hat]]
    have hlin : Measurable (fun θ ↦ Mᵀ.toEuclideanLin θ - d) :=
      (Mᵀ.toEuclideanLin.toContinuousLinearMap.continuous.sub continuous_const).measurable
    have hSinv : Measurable (fun θ ↦ (S_hat θ)⁻¹) := (measurable_conj_asympCov plan β M).inv
    refine (measurable_const.mul <| Finset.measurable_sum _ fun i _ ↦
      (Finset.measurable_sum _ fun j _ ↦ (Matrix.measurable_apply.comp hSinv).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp hlin)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hlin)).comp_aemeasurable (hθ_meas N)
  have hgen_lim := tendstoInDistribution_of_tendsto_measure_dist_ge hsq hgen_meas fun ε hε ↦ by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_) hcons
    by_contra hlt
    have hpd : (S_hat (θ_hat N ω)).PosDef :=
      hδ_pd (by simpa only [dist_eq_norm] using not_le.mp hlt)
    have heq_val : genZTypeStat plan β M d N (θ_hat N ω) =
        ‖√(N : ℝ) • ((CFC.sqrt (S_hat (θ_hat N ω)))⁻¹).toEuclideanLin
          (Mᵀ.toEuclideanLin (θ_hat N ω) - d)‖ ^ 2 := by
      rw [genZTypeStat_def, mahalanobisForm_eq_norm_sq_inv_cfcSqrt hpd, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hω' : ε ≤ dist (genZTypeStat plan β M d N (θ_hat N ω))
        (‖√(N : ℝ) • ((CFC.sqrt (S_hat (θ_hat N ω)))⁻¹).toEuclideanLin
          (Mᵀ.toEuclideanLin (θ_hat N ω) - d)‖ ^ 2) := hω
    rw [heq_val, dist_self] at hω'; exact not_le_of_gt hε hω'
  exact (tendstoInDistribution_congr_target_law hnorm_law.aemeasurable hQ.aemeasurable
    (hnorm_law.map_eq.trans hQ.map_eq.symm)).mp hgen_lim

/-- **Asymptotic level-`α` calibration of `genZTypeStat` under `Mᵀ θ₀ = d`**: for $r > 0$ and
$\alpha \in (0, 1)$, $\mathbb{P}_N(Z_N^\ast(\widehat{\boldsymbol{\theta}}_N) >
\chi^2_{r, 1-\alpha}) \to \alpha$. -/
theorem tendsto_genZTypeStat_level_null {k L r : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (hr : 0 < r) (β : ℝ) {M : Matrix (Fin 2) (Fin r) ℝ} (hM : Function.Injective M.mulVec)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} {d : EuclideanSpace ℝ (Fin r)} (hθ₀ : 0 < θ₀ 0)
    (hd : Mᵀ.toEuclideanLin θ₀ = d) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    Tendsto (fun N ↦ (P N).real
      {ω | (TauCeti.Probability.chiSquaredMeasure r).quantile (1 - α) <
        genZTypeStat plan β M d N (θ_hat N ω)}) atTop (𝓝 α) := by
  let μI : Measure (EuclideanSpace ℝ (Fin r)) :=
    multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)
  have hnorm_law : HasLaw (fun y : EuclideanSpace ℝ (Fin r) ↦ ‖y‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure r) μI := by
    simpa only [mahalanobisForm_one, Fintype.card_fin, id_eq] using
      hasLaw_mahalanobisForm_multivariateGaussian_zero Matrix.PosDef.one (HasLaw.id (μ := μI))
  exact tendsto_measureReal_gt_chiSquaredQuantile (Nat.cast_pos.mpr hr) hα.1 hα.2
    (tendstoInDistribution_genZTypeStat_null (P'' := μI) plan hk β hM hθ₀ hd hθ_meas hCLT hZ
      hnorm_law) hnorm_law

/-- **Rank-one specialization `r = 1`**: for $\widehat{\theta}_0 > 0$, `genZTypeStat` equals
`(zTypeStat plan β (WithLp.toLp 2 (fun i ↦ M i 0)) (d 0) N θ_hat) ^ 2`. -/
theorem genZTypeStat_fin_one_eq_sq_zTypeStat {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (M : Matrix (Fin 2) (Fin 1) ℝ) (d : EuclideanSpace ℝ (Fin 1)) (N : ℕ)
    {θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ_hat : 0 < θ_hat 0) :
    genZTypeStat plan β M d N θ_hat =
      (zTypeStat plan β (WithLp.toLp 2 (fun i ↦ M i 0)) (d 0) N θ_hat) ^ 2 := by
  rw [genZTypeStat_def, zTypeStat_def, mahalanobisForm_def]
  set m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ M i 0)
  set S : Matrix (Fin 1) (Fin 1) ℝ := Mᵀ * asympCov plan β θ_hat * M
  have hS00 : S 0 0 = quadVar plan β θ_hat m := by
    simp only [S, m, quadVar_def, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two]; ring
  have hSinv : S⁻¹ 0 0 = (S 0 0)⁻¹ := by simp [Ring.inverse_eq_inv']
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), inv_pow,
    Real.sq_sqrt (quadVar_nonneg_of_first_pos plan β hθ_hat m)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, Fin.sum_univ_two,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, WithLp.ofLp_sub,
    Pi.sub_apply, hSinv, hS00, m]; ring

/-! ### 3. Gateaux Influence Function of the Z-Type Test Functional -/

/-- Population-standardized Z-test functional $\sqrt{N / \mathrm{quadVar}} (\langle \boldsymbol{m},
\boldsymbol{\theta} \rangle - d)$. -/
noncomputable def zTestFunctional {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ m : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √((N : ℝ) / quadVar plan β θ₀ m) * (⟪m, θ⟫ - d)

lemma zTestFunctional_def {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ m : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    zTestFunctional plan β θ₀ m d N θ =
      √((N : ℝ) / quadVar plan β θ₀ m) * (⟪m, θ⟫ - d) := by rfl

/-- **Gateaux derivative (influence function) of `zTestFunctional`** along `T` at `ε = 0`. -/
theorem hasDerivAt_zTestFunctional {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ m : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (N : ℕ)
    {T : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} (hT : HasDerivAt T v 0) :
    HasDerivAt (fun ε ↦ zTestFunctional plan β θ₀ m d N (T ε))
      (√((N : ℝ) / quadVar plan β θ₀ m) * ⟪m, v⟫) 0 := by
  have h1 : HasDerivAt (fun ε ↦ ⟪m, T ε⟫) ⟪m, v⟫ 0 := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ m).hasFDerivAt.comp_hasDerivAt 0 hT
  exact ((h1.sub_const d).const_mul _).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ zTestFunctional_def plan β θ₀ m d N (T ε))

/-- **MDPDE Z-test influence function** at contamination mass `δ`. -/
theorem hasDerivAt_zTestFunctional_mdpde {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ m : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (N : ℕ) (δ : Fin (L + 1) → ℝ)
    {T : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hT : HasDerivAt T (((infoJ plan β θ₀)⁻¹).toEuclideanLin (dpdEstimatingVec plan β δ θ₀)) 0) :
    HasDerivAt (fun ε ↦ zTestFunctional plan β θ₀ m d N (T ε))
      (√((N : ℝ) / quadVar plan β θ₀ m) *
        ⟪m, ((infoJ plan β θ₀)⁻¹).toEuclideanLin (dpdEstimatingVec plan β δ θ₀)⟫) 0 :=
  hasDerivAt_zTestFunctional plan β θ₀ m d N hT

/-- **Cauchy–Schwarz bound** on the Z-test influence function. -/
theorem abs_zTestInfluence_le {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ m v : EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    |√((N : ℝ) / quadVar plan β θ₀ m) * ⟪m, v⟫| ≤
      √((N : ℝ) / quadVar plan β θ₀ m) * ‖m‖ * ‖v‖ := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg ((N : ℝ) / quadVar plan β θ₀ m)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm m v) (Real.sqrt_nonneg _)

/-! ### 4. Contiguous Alternatives, Repaired Power, and Asymmetric Counterexample -/

/-- Eventual interiority: if $\theta_{0,0} > 0$, eventually $(\boldsymbol{\theta}_0 + N^{-1/2}
\boldsymbol{\ell})_0 > 0$. -/
theorem eventually_contiguous_first_pos {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (ℓ : EuclideanSpace ℝ (Fin 2)) : ∀ᶠ N : ℕ in atTop, 0 < (θ₀ + ((√(N : ℝ))⁻¹) • ℓ) 0 := by
  have hinv : Tendsto (fun N : ℕ ↦ (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun N : ℕ ↦ (θ₀ + ((√(N : ℝ))⁻¹) • ℓ) 0) atTop (𝓝 (θ₀ 0)) := by
    rw [show (fun N : ℕ ↦ (θ₀ + ((√(N : ℝ))⁻¹) • ℓ) 0) =
      fun (N : ℕ) ↦ θ₀ 0 + (√(N : ℝ))⁻¹ * ℓ 0 by ext N; simp [smul_eq_mul]]
    simpa using tendsto_const_nhds.add (hinv.mul tendsto_const_nhds)
  exact hlim.eventually (lt_mem_nhds hθ₀)

/-- Linear shift identity $\langle \boldsymbol{m}, \boldsymbol{\theta}_0 + N^{-1/2}\boldsymbol{\ell}
\rangle - d = \langle \boldsymbol{m}, \boldsymbol{\ell} \rangle / \sqrt{N}$. -/
theorem inner_contiguous_sub_eq {m θ₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : ⟪m, θ₀⟫ = d)
    (ℓ : EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    ⟪m, θ₀ + ((√(N : ℝ))⁻¹) • ℓ⟫ - d = ⟪m, ℓ⟫ / √(N : ℝ) := by
  rw [inner_add_right, real_inner_smul_right, hd, div_eq_inv_mul]; ring

/-- Scaled linear shift identity for $N \ge 1$: $\sqrt{N}(\langle \boldsymbol{m},
\boldsymbol{\theta}_0 + N^{-1/2}\boldsymbol{\ell} \rangle - d) = \langle \boldsymbol{m},
\boldsymbol{\ell} \rangle$. -/
theorem sqrt_mul_inner_contiguous_sub_eq {m θ₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : ⟪m, θ₀⟫ = d) (ℓ : EuclideanSpace ℝ (Fin 2)) {N : ℕ} (hN : 1 ≤ N) :
    √(N : ℝ) * (⟪m, θ₀ + ((√(N : ℝ))⁻¹) • ℓ⟫ - d) = ⟪m, ℓ⟫ := by
  have hpos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [inner_contiguous_sub_eq hd ℓ N, mul_div_cancel₀ _ hpos.ne']

/-- **Centered contiguous asymptotic normality**: under contiguous alternatives
$\boldsymbol{\theta}_N = \boldsymbol{\theta}_0 + N^{-1/2}\boldsymbol{\ell}$ with $\langle
\boldsymbol{m}, \boldsymbol{\theta}_0 \rangle = d$, `zTypeStat plan β m d N (θ_hat N ω) -
⟪m, ℓ⟫ / √(quadVar plan β (θ_hat N ω) m)` converges in distribution to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_zTypeStat_sub_contiguous {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {m θ₀ ℓ : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hm : m ≠ 0) (hθ₀ : 0 < θ₀ 0)
    (hd : ⟪m, θ₀⟫ = d) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {Ω' Ω'' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hCLT : TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - (θ₀ + ((√(N : ℝ))⁻¹) • ℓ))) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')
    (hW : HasLaw W (gaussianReal 0 1) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ zTypeStat plan β m d N (θ_hat N ω) -
      ⟪m, ℓ⟫ / √(quadVar plan β (θ_hat N ω) m)) atTop W P P'' := by
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖})
      atTop (𝓝 0) := fun _ hδ ↦ tendsto_norm_sub_theta_zero_of_contiguous hCLT hδ
  have hσ_aem : ∀ N, AEMeasurable (fun ω ↦ √(quadVar plan β (θ_hat N ω) m)) (P N) := fun N ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((measurable_quadVar plan β m).comp_aemeasurable (hθ_meas N))
  have hσ_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ |√(quadVar plan β (θ_hat N ω) m) - √(quadVar plan β θ₀ m)|}) atTop (𝓝 0) :=
    fun _ hε ↦ tendsto_measureReal_abs_sub_comp_of_continuousAt hcons
      (continuousAt_quadVar plan hk β hθ₀ m).sqrt hε
  have hstd := tendstoInDistribution_inner_div_scale plan hk β hm hθ₀
    (cSeq := fun N ↦ θ₀ + ((√(N : ℝ))⁻¹) • ℓ) hCLT hZ hW hσ_aem hσ_prob
  have hY_aem : ∀ N, AEMeasurable (fun ω ↦ zTypeStat plan β m d N (θ_hat N ω) -
      ⟪m, ℓ⟫ / √(quadVar plan β (θ_hat N ω) m)) (P N) := fun N ↦
    ((measurable_zTypeStat plan β m d N).comp_aemeasurable (hθ_meas N)).sub
      (aemeasurable_const.div (hσ_aem N))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hstd hY_aem fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpt : ∀ ω, zTypeStat plan β m d N (θ_hat N ω) -
      ⟪m, ℓ⟫ / √(quadVar plan β (θ_hat N ω) m) =
      (√(N : ℝ) * (⟪m, θ_hat N ω⟫ - ⟪m, θ₀ + ((√(N : ℝ))⁻¹) • ℓ⟫)) /
        √(quadVar plan β (θ_hat N ω) m) := fun ω ↦ by
    have hid := sqrt_mul_inner_contiguous_sub_eq hd ℓ hN
    rw [zTypeStat_def, show √(N : ℝ) * (√(quadVar plan β (θ_hat N ω) m))⁻¹ *
        (⟪m, θ_hat N ω⟫ - d) =
        (√(N : ℝ) * (⟪m, θ_hat N ω⟫ - d)) / √(quadVar plan β (θ_hat N ω) m) by ring, ← sub_div]
    congr 1; linarith
  exact (measureReal_eq_zero_of_forall_notMem (P N) fun ω hge ↦ by
    have hge' : ε ≤ dist _ _ := hge
    rw [hpt ω, dist_self] at hge'; exact not_le_of_gt hε hge').symm

/-- **Contiguous non-central Gaussian limit of `zTypeStat`**: under contiguous alternatives
$\boldsymbol{\theta}_N = \boldsymbol{\theta}_0 + N^{-1/2}\boldsymbol{\ell}$ with $\langle
\boldsymbol{m}, \boldsymbol{\theta}_0 \rangle = d$, `zTypeStat` converges in distribution to
$\mathcal{N}(\langle \boldsymbol{m}, \boldsymbol{\ell} \rangle /
\sqrt{\mathrm{quadVar}(\beta, \boldsymbol{\theta}_0, \boldsymbol{m})}, 1)$. -/
theorem tendstoInDistribution_zTypeStat_contiguous {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {m θ₀ ℓ : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hm : m ≠ 0) (hθ₀ : 0 < θ₀ 0)
    (hd : ⟪m, θ₀⟫ = d) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {Ω' Ω'' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)} {W : Ω'' → ℝ}
    (hCLT : TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - (θ₀ + ((√(N : ℝ))⁻¹) • ℓ))) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')
    (hW : HasLaw W (gaussianReal (⟪m, ℓ⟫ / √(quadVar plan β θ₀ m)) 1) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ zTypeStat plan β m d N (θ_hat N ω)) atTop W P P'' := by
  let σ₀ : ℝ := √(quadVar plan β θ₀ m); let μ : ℝ := ⟪m, ℓ⟫ / σ₀
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr (quadVar_pos plan hk β hθ₀ hm)
  have hsub := tendstoInDistribution_zTypeStat_sub_contiguous (P'' := gaussianReal 0 1)
    plan hk β hm hθ₀ hd hθ_meas hCLT hZ HasLaw.id
  have hadd_cont : Continuous (fun x : ℝ ↦ μ + x) := continuous_const.add continuous_id
  have hshift := hsub.continuous_comp hadd_cont
  have hshift_law : HasLaw (fun x : ℝ ↦ μ + x) (gaussianReal μ 1) (gaussianReal 0 1) :=
    HasLaw.mk hadd_cont.measurable.aemeasurable
      (by simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := 1) μ)
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖})
      atTop (𝓝 0) := fun _ hδ ↦ tendsto_norm_sub_theta_zero_of_contiguous hCLT hδ
  have hdiff_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ |⟪m, ℓ⟫ / √(quadVar plan β (θ_hat N ω) m) - μ|}) atTop (𝓝 0) :=
    fun _ hε ↦ tendsto_measureReal_abs_sub_comp_of_continuousAt hcons
      (continuousAt_const.div (continuousAt_quadVar plan hk β hθ₀ m).sqrt hσ₀_pos.ne') hε
  have hz_meas : ∀ N, AEMeasurable (fun ω ↦ zTypeStat plan β m d N (θ_hat N ω)) (P N) :=
    fun N ↦ (measurable_zTypeStat plan β m d N).comp_aemeasurable (hθ_meas N)
  have hz_lim := tendstoInDistribution_of_tendsto_measure_dist_ge hshift hz_meas fun ε hε ↦ by
    refine (hdiff_prob ε hε).congr fun N ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, Real.dist_eq]
    rw [show zTypeStat plan β m d N (θ_hat N ω) -
        (μ + (zTypeStat plan β m d N (θ_hat N ω) - ⟪m, ℓ⟫ / √(quadVar plan β (θ_hat N ω) m))) =
        ⟪m, ℓ⟫ / √(quadVar plan β (θ_hat N ω) m) - μ by ring]
  exact (tendstoInDistribution_congr_target_law hshift_law.aemeasurable hW.aemeasurable
    (hshift_law.map_eq.trans hW.map_eq.symm)).mp hz_lim

/-- **Exact limiting two-sided power under contiguous alternatives**: for $\alpha \in (0, 1)$,
$\mathbb{P}_N(|Z_N(\widehat{\boldsymbol{\theta}}_N)| > z_{1-\alpha/2}) \to 2 -
\Phi(z_{1-\alpha/2} - \mu) - \Phi(z_{1-\alpha/2} + \mu)$ with
$\mu = \langle \boldsymbol{m}, \boldsymbol{\ell} \rangle /
\sqrt{\mathrm{quadVar}(\beta, \boldsymbol{\theta}_0, \boldsymbol{m})}$. -/
theorem tendsto_zTypeStat_power_contiguous {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β : ℝ) {m θ₀ ℓ : EuclideanSpace ℝ (Fin 2)} {d α : ℝ} (hm : m ≠ 0) (hθ₀ : 0 < θ₀ 0)
    (hd : ⟪m, θ₀⟫ = d) (hα : α ∈ Set.Ioo 0 1) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - (θ₀ + ((√(N : ℝ))⁻¹) • ℓ))) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    let z := stdNormQuantile (1 - α / 2)
    let μ := ⟪m, ℓ⟫ / √(quadVar plan β θ₀ m)
    Tendsto (fun N ↦ (P N).real {ω | z < |zTypeStat plan β m d N (θ_hat N ω)|})
      atTop (𝓝 (2 - stdNormCdf (z - μ) - stdNormCdf (z + μ))) := by
  dsimp only; let μ := ⟪m, ℓ⟫ / √(quadVar plan β θ₀ m)
  exact tendsto_measureReal_abs_gt_of_tendstoInDistribution_gaussianReal
    (stdNormQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])).le
    (tendstoInDistribution_zTypeStat_contiguous (P'' := gaussianReal μ 1)
      plan hk β hm hθ₀ hd hθ_meas hCLT hZ HasLaw.id) HasLaw.id

/-- For every contiguous direction $\boldsymbol{\ell} \in \mathbb{R}^2$ and significance level
$\alpha \in (0, 1)$, the limiting contiguous power lies strictly in $[\alpha, 1)$. -/
theorem contiguousPower_mem_Ico {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ₀ m ℓ : EuclideanSpace ℝ (Fin 2)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let z := stdNormQuantile (1 - α / 2)
    let μ := ⟪m, ℓ⟫ / √(quadVar plan β θ₀ m)
    2 - stdNormCdf (z - μ) - stdNormCdf (z + μ) ∈ Set.Ico α 1 :=
  ⟨twoSidedNormalPower_ge hα.1 hα.2 _, twoSidedNormalPower_lt_one hα.1 hα.2 _⟩

/-- For $\boldsymbol{m} \neq \boldsymbol{0}$, the large-signal filter
`Filter.comap (fun ℓ ↦ |⟪m, ℓ⟫|) atTop` on $\mathbb{R}^2$ is non-trivial (`NeBot`). -/
theorem neBot_comap_abs_inner_atTop {m : EuclideanSpace ℝ (Fin 2)} (hm : m ≠ 0) :
    (Filter.comap (fun ℓ : EuclideanSpace ℝ (Fin 2) ↦ |⟪m, ℓ⟫|) atTop).NeBot := by
  refine comap_neBot fun S hS ↦ ?_
  obtain ⟨B, hB⟩ := mem_atTop_sets.mp hS
  have hm_sq : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm)
  let t : ℝ := max B 0 + 1
  refine ⟨(t / ‖m‖ ^ 2) • m, hB _ ?_⟩
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hm_sq.ne',
    abs_of_pos (by positivity : 0 < t)]; linarith [le_max_left B 0]

/-- As $|\langle \boldsymbol{m}, \boldsymbol{\ell} \rangle| \to \infty$, the limiting contiguous
two-sided power converges to $1$. -/
theorem tendsto_contiguousPower_comap_abs_inner_atTop {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {m θ₀ : EuclideanSpace ℝ (Fin 2)} (hm : m ≠ 0) (hθ₀ : 0 < θ₀ 0) (α : ℝ) :
    let z := stdNormQuantile (1 - α / 2)
    Tendsto (fun ℓ : EuclideanSpace ℝ (Fin 2) ↦
      2 - stdNormCdf (z - ⟪m, ℓ⟫ / √(quadVar plan β θ₀ m)) -
        stdNormCdf (z + ⟪m, ℓ⟫ / √(quadVar plan β θ₀ m)))
      (Filter.comap (fun ℓ ↦ |⟪m, ℓ⟫|) atTop) (𝓝 1) := by
  dsimp only; set z := stdNormQuantile (1 - α / 2); set σ₀ := √(quadVar plan β θ₀ m)
  have hσ₀ : 0 < σ₀ := Real.sqrt_pos.mpr (quadVar_pos plan hk β hθ₀ hm)
  have heven : (fun ℓ : EuclideanSpace ℝ (Fin 2) ↦
      2 - stdNormCdf (z - ⟪m, ℓ⟫ / σ₀) - stdNormCdf (z + ⟪m, ℓ⟫ / σ₀)) =
      (fun u : ℝ ↦ 2 - stdNormCdf (z - u) - stdNormCdf (z + u)) ∘ fun ℓ ↦ |⟪m, ℓ⟫| / σ₀ := by
    ext ℓ; dsimp only [Function.comp_apply]
    rw [show |⟪m, ℓ⟫| / σ₀ = |⟪m, ℓ⟫ / σ₀| by rw [abs_div, abs_of_pos hσ₀]]
    rcases le_total 0 (⟪m, ℓ⟫ / σ₀) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, show z - -(⟪m, ℓ⟫ / σ₀) = z + ⟪m, ℓ⟫ / σ₀ by ring,
        show z + -(⟪m, ℓ⟫ / σ₀) = z - ⟪m, ℓ⟫ / σ₀ by ring]; ring
  rw [heven]
  exact (tendsto_twoSidedNormalPower_atTop z).comp
    ((tendsto_id.atTop_mul_const (inv_pos.mpr hσ₀)).comp tendsto_comap)

/-- **Concrete contiguous-power counterexample on `simpleStepStressPlan`**: at
$\boldsymbol{\theta}_0 = (1, 0)$, $\boldsymbol{m} = (0, 1)$, $d = 0$, $\boldsymbol{\ell} = (0, 1)$,
$\alpha = 1/20$, and $\beta = 1/2$, $2(1 - \Phi(z_{1-\alpha/2} - \sqrt{N}\mu)) \to 2$ (eventually
$> 1$), whereas the true contiguous limiting power lies strictly in $(\alpha, 1)$. -/
theorem counterexample_contiguous_power_simpleStepStressPlan :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let ℓ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let z : ℝ := stdNormQuantile (1 - (1 / 20 : ℝ) / 2)
    let μ : ℝ := ⟪m, ℓ⟫ / √(quadVar simpleStepStressPlan (1 / 2) θ₀ m)
    ⟪m, θ₀⟫ = 0 ∧ 1 / 20 < 2 - stdNormCdf (z - μ) - stdNormCdf (z + μ) ∧
      2 - stdNormCdf (z - μ) - stdNormCdf (z + μ) < 1 ∧
      Tendsto (fun N : ℕ ↦ 2 * (1 - stdNormCdf (z - √(N : ℝ) * μ))) atTop (𝓝 2) ∧
      (∀ᶠ N : ℕ in atTop, 1 < 2 * (1 - stdNormCdf (z - √(N : ℝ) * μ))) := by
  intro θ₀ m ℓ z μ
  have hm : m ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0; simp [m] at h1
  have hml : ⟪m, ℓ⟫ = 1 := by
    simp only [m, ℓ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; norm_num
  have hμ_pos : 0 < μ := by
    dsimp only [μ]; rw [hml]; exact div_pos one_pos (Real.sqrt_pos.mpr
      (quadVar_pos simpleStepStressPlan le_rfl (1 / 2) (by simp [θ₀]) hm))
  have ht2 : Tendsto (fun N : ℕ ↦ 2 * (1 - stdNormCdf (z - √(N : ℝ) * μ))) atTop (𝓝 2) :=
    (tendsto_two_mul_one_sub_stdNormCdf_atTop z).comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hμ_pos)
  exact ⟨by simp [m, θ₀, PiLp.inner_apply, Fin.sum_univ_two],
    twoSidedNormalPower_gt_of_ne_zero (by norm_num) (by norm_num) hμ_pos.ne',
    twoSidedNormalPower_lt_one (by norm_num) (by norm_num) μ, ht2,
    ht2.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2))⟩

/-! ### 5. Fixed Alternatives, Fraser Consistency, Uniform Pólya Power, and Joint Non-Vacuity -/

/-- **Fraser consistency of `zTypeStat` under fixed alternatives**: if $\langle \boldsymbol{m},
\boldsymbol{\theta}^\ast \rangle \neq d$ ($\boldsymbol{m} \neq \boldsymbol{0}$, $k \ge 2$,
$\theta^\ast_0 > 0$), $\alpha \in (0, 1)$, and $\sqrt{N}(\widehat{\boldsymbol{\theta}}_N -
\boldsymbol{\theta}^\ast) \xrightarrow{d} \mathcal{N}(\boldsymbol{0},
\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}^\ast))$, then
$\mathbb{P}_N(|Z_N(\widehat{\boldsymbol{\theta}}_N)| > z_{1-\alpha/2}) \to 1$. -/
theorem tendsto_zTypeStat_power_fixed_alt {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β : ℝ) {m θStar : EuclideanSpace ℝ (Fin 2)} {d α : ℝ} (hm : m ≠ 0) (hθStar : 0 < θStar 0)
    (hne : ⟪m, θStar⟫ ≠ d) (hα : α ∈ Set.Ioo 0 1) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θStar)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θStar)) P') :
    Tendsto (fun N ↦ (P N).real
      {ω | stdNormQuantile (1 - α / 2) < |zTypeStat plan β m d N (θ_hat N ω)|}) atTop (𝓝 1) := by
  let z := stdNormQuantile (1 - α / 2); let Δ : ℝ := ⟪m, θStar⟫ - d
  have hz : 0 < z := stdNormQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  let σ_hat : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ √(quadVar plan β θ m)
  let σStar : ℝ := σ_hat θStar; have hΔ_pos : 0 < |Δ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hσ_pos : 0 < σStar := Real.sqrt_pos.mpr (quadVar_pos plan hk β hθStar hm)
  have hT₀ := tendstoInDistribution_zTypeStat_null (P'' := gaussianReal 0 1)
    plan hk β hm hθStar (d := ⟪m, θStar⟫) rfl hθ_meas hCLT hZ HasLaw.id
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θStar‖})
      atTop (𝓝 0) := fun _ hδ ↦
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hCLT hδ
  have hσ_prob := tendsto_measureReal_abs_sub_comp_of_continuousAt hcons
    (continuousAt_quadVar plan hk β hθStar m).sqrt (half_pos hσ_pos)
  suffices hle0 : Tendsto (fun N ↦ (P N).real
      {ω | |zTypeStat plan β m d N (θ_hat N ω)| ≤ z}) atTop (𝓝 0) by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hle0; rw [sub_zero] at hsub
    refine hsub.congr fun N ↦ ?_
    have hae : AEMeasurable (fun ω ↦ |zTypeStat plan β m d N (θ_hat N ω)|) (P N) :=
      continuous_abs.measurable.comp_aemeasurable
        ((measurable_zTypeStat plan β m d N).comp_aemeasurable (hθ_meas N))
    have h1 := Measure.measureReal_Ioi_eq_one_sub_cdf
      ((P N).map (fun ω ↦ |zTypeStat plan β m d N (θ_hat N ω)|)) z
    rw [Measure.cdf_map (P N) _ hae z,
      map_measureReal_apply_of_aemeasurable hae measurableSet_Ioi] at h1; exact h1.symm
  rw [Metric.tendsto_nhds]; intro η hη
  have htail_lim : Tendsto (fun c : ℝ ↦ 2 - stdNormCdf (c - 0) - stdNormCdf (c + 0))
      atTop (𝓝 0) := by
    have hc : Tendsto stdNormCdf atTop (𝓝 1) := by
      rw [funext stdNormCdf_def]; exact tendsto_cdf_atTop (gaussianReal 0 1)
    convert ((tendsto_const_nhds (x := (2 : ℝ))).sub hc).sub hc using 2 <;> norm_num
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (half_pos hη)))
  let R : ℝ := max R₀ z
  have hevR : ∀ᶠ N in atTop,
      (P N).real {ω | R < |zTypeStat plan β m ⟪m, θStar⟫ N (θ_hat N ω)|} < η / 2 :=
    (tendsto_measureReal_abs_gt_of_tendstoInDistribution_gaussianReal
      (lt_of_lt_of_le hz (le_max_right R₀ z)).le hT₀ HasLaw.id).eventually
      (gt_mem_nhds (hR₀ R (le_max_left R₀ z)))
  have hdiv_atTop : Tendsto (fun N : ℕ ↦ √(N : ℝ) * |Δ| / (2 * σStar)) atTop atTop :=
    (hr.atTop_mul_const hΔ_pos).atTop_mul_const (inv_pos.mpr (by positivity))
  filter_upwards [hevR, hσ_prob.eventually (gt_mem_nhds (half_pos hη)),
    hdiv_atTop.eventually (eventually_gt_atTop (z + R))] with N hNR hNσ hNbig
  have hsub : {ω : Ω N | |zTypeStat plan β m d N (θ_hat N ω)| ≤ z} ⊆
      {ω : Ω N | R < |zTypeStat plan β m ⟪m, θStar⟫ N (θ_hat N ω)|} ∪
        {ω : Ω N | σStar / 2 ≤ |σ_hat (θ_hat N ω) - σStar|} := fun ω hω ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
    rcases hnot with ⟨hT_le, hσ_lt⟩; have hσ_bounds := abs_lt.mp hσ_lt
    have hσ_hat_pos : 0 < σ_hat (θ_hat N ω) := by linarith [hσ_bounds.1]
    have hdecomp : zTypeStat plan β m d N (θ_hat N ω) =
        zTypeStat plan β m ⟪m, θStar⟫ N (θ_hat N ω) + √(N : ℝ) * Δ / σ_hat (θ_hat N ω) := by
      rw [zTypeStat_def, zTypeStat_def]; dsimp only [σ_hat, Δ]; field_simp [hσ_hat_pos.ne']; ring
    have hshift_big : z + R < |√(N : ℝ) * Δ / σ_hat (θ_hat N ω)| := by
      rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hσ_hat_pos]
      exact hNbig.trans_le (div_le_div_of_nonneg_left
        (mul_nonneg (Real.sqrt_nonneg _) hΔ_pos.le) hσ_hat_pos (by linarith [hσ_bounds.2]))
    have htri : |√(N : ℝ) * Δ / σ_hat (θ_hat N ω)| ≤
        |zTypeStat plan β m d N (θ_hat N ω)| + |zTypeStat plan β m ⟪m, θStar⟫ N (θ_hat N ω)| := by
      simpa [hdecomp, add_comm] using abs_add_le
        (zTypeStat plan β m d N (θ_hat N ω)) (-zTypeStat plan β m ⟪m, θStar⟫ N (θ_hat N ω))
    linarith [show |zTypeStat plan β m d N (θ_hat N ω)| ≤ z from hω]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith [(measureReal_mono (μ := P N) hsub).trans (measureReal_union_le _ _)]

/-- **Asymptotic two-sided power approximation under fixed alternatives**: for $\langle
\boldsymbol{m}, \boldsymbol{\theta}^\ast \rangle \neq d$ and $\alpha \in (0, 1)$, the difference
between $\mathbb{P}_N(|Z_N(\widehat{\boldsymbol{\theta}}_N)| > z_{1-\alpha/2})$ and
$2 - \Phi(z_{1-\alpha/2} - \mu_N) - \Phi(z_{1-\alpha/2} + \mu_N)$ converges to $0$. -/
theorem tendsto_zTypeStat_power_approx_sub_zero {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β : ℝ) {m θStar : EuclideanSpace ℝ (Fin 2)} {d α : ℝ} (hm : m ≠ 0) (hθStar : 0 < θStar 0)
    (hne : ⟪m, θStar⟫ ≠ d) (hα : α ∈ Set.Ioo 0 1) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θStar)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θStar)) P') :
    let z := stdNormQuantile (1 - α / 2)
    let μ_N := fun N : ℕ ↦ √(N : ℝ) * (⟪m, θStar⟫ - d) / √(quadVar plan β θStar m)
    Tendsto (fun N ↦ (P N).real {ω | z < |zTypeStat plan β m d N (θ_hat N ω)|} -
      (2 - stdNormCdf (z - μ_N N) - stdNormCdf (z + μ_N N))) atTop (𝓝 0) := by
  dsimp only; set z := stdNormQuantile (1 - α / 2); set σStar := √(quadVar plan β θStar m)
  let μ_N : ℕ → ℝ := fun N ↦ √(N : ℝ) * (⟪m, θStar⟫ - d) / σStar
  have hσ_pos : 0 < σStar := Real.sqrt_pos.mpr (quadVar_pos plan hk β hθStar hm)
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have happrox1 : Tendsto (fun N ↦ 2 - stdNormCdf (z - μ_N N) - stdNormCdf (z + μ_N N))
      atTop (𝓝 1) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < (d - ⟪m, θStar⟫) / σStar := div_pos (sub_pos.mpr hlt) hσ_pos
      have heq : μ_N = fun (N : ℕ) ↦ -(√(N : ℝ) * ((d - ⟪m, θStar⟫) / σStar)) := by
        ext N; dsimp only [μ_N]; ring
      exact (tendsto_twoSidedNormalPower_atBot z).comp
        (heq ▸ tendsto_neg_atTop_atBot.comp (hr.atTop_mul_const hpos))
    · exact (tendsto_twoSidedNormalPower_atTop z).comp
        ((hr.atTop_mul_const (sub_pos.mpr hgt)).atTop_mul_const (inv_pos.mpr hσ_pos))
  simpa only [sub_self] using
    (tendsto_zTypeStat_power_fixed_alt plan hk β hm hθStar hne hα hθ_meas hCLT hZ).sub happrox1

/-- **Uniform-in-`d` Pólya power approximation for `zTestFunctional`**: when
$\sqrt{N}(\widehat{\boldsymbol{\theta}}_N - \boldsymbol{\theta}^\ast) \xrightarrow{d}
\mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}^\ast))$ ($k \ge 2$,
$\theta^\ast_0 > 0$, $\boldsymbol{m} \neq \boldsymbol{0}$, $\alpha \in (0, 1)$), the supremum over
$d \in \mathbb{R}$ of the error against $2 - \Phi(z_{1-\alpha/2} - \mu_N(d)) -
\Phi(z_{1-\alpha/2} + \mu_N(d))$ converges to $0$. -/
theorem tendsto_sSup_abs_zTestFunctional_power_sub_zero {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {m θStar : EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hm : m ≠ 0)
    (hθStar : 0 < θStar 0) (hα : α ∈ Set.Ioo 0 1) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θStar)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θStar)) P') :
    let z := stdNormQuantile (1 - α / 2)
    let σStar := √(quadVar plan β θStar m)
    Tendsto (fun N ↦ sSup (Set.range fun d : ℝ ↦
      |(P N).real {ω | z < |zTestFunctional plan β θStar m d N (θ_hat N ω)|} -
        (2 - stdNormCdf (z - √(N : ℝ) * (⟪m, θStar⟫ - d) / σStar) -
          stdNormCdf (z + √(N : ℝ) * (⟪m, θStar⟫ - d) / σStar))|)) atTop (𝓝 0) := by
  dsimp only; set z := stdNormQuantile (1 - α / 2); set σStar := √(quadVar plan β θStar m)
  have hz : 0 < z := stdNormQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  let U₀ : (N : ℕ) → Ω N → ℝ :=
    fun N ω ↦ (√(N : ℝ) * (⟪m, θ_hat N ω⟫ - ⟪m, θStar⟫)) / √(quadVar plan β θStar m)
  have hU₀_aem : ∀ N, AEMeasurable (U₀ N) (P N) := fun N ↦
    ((measurable_const.mul (((innerSL ℝ m).continuous.sub continuous_const).measurable)).div
      measurable_const).comp_aemeasurable (hθ_meas N)
  have hU₀_clt : TendstoInDistribution U₀ atTop (id : ℝ → ℝ) P (gaussianReal 0 1) :=
    tendstoInDistribution_inner_div_scale plan hk β hm hθStar (cSeq := fun _ ↦ θStar)
      (s := fun _ _ ↦ √(quadVar plan β θStar m)) hCLT hZ HasLaw.id (fun _ ↦ aemeasurable_const)
      fun ε hε ↦ tendsto_const_nhds.congr fun N ↦
        (measureReal_eq_zero_of_forall_notMem (P N) fun _ hge ↦
          not_le_of_gt hε (by simpa using hge)).symm
  let D : ℕ → ℝ := fun N ↦ sSup (Set.range fun x : ℝ ↦
    |(P N).real {ω | U₀ N ω ≤ x} - cdf (gaussianReal 0 1) x|)
  have hD_lim : Tendsto D atTop (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero hU₀_aem
      HasLaw.id).mp hU₀_clt
  refine squeeze_zero (fun _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _))
    (fun N ↦ csSup_le (Set.range_nonempty _) ?_) (by simpa using hD_lim.const_mul (2 : ℝ))
  rintro _ ⟨d, rfl⟩; dsimp only; set μ : ℝ := √(N : ℝ) * (⟪m, θStar⟫ - d) / σStar
  let Q : Measure ℝ := (P N).map (U₀ N)
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hU₀_aem N)).mpr inferInstance
  have hQ_cdf (x : ℝ) : cdf Q x = (P N).real {ω | U₀ N ω ≤ x} :=
    Measure.cdf_map (P N) (U₀ N) (hU₀_aem N) x
  have hD_bdd : BddAbove (Set.range fun x : ℝ ↦
      |(P N).real {ω | U₀ N ω ≤ x} - cdf (gaussianReal 0 1) x|) := by
    obtain ⟨M, hM⟩ := bddAbove_range_abs_cdf_sub Q (gaussianReal 0 1)
    exact ⟨M, by rintro _ ⟨x, rfl⟩; simpa only [← hQ_cdf x] using hM ⟨x, rfl⟩⟩
  have hcdf_bd (x : ℝ) : |(P N).real {ω | U₀ N ω ≤ x} - stdNormCdf x| ≤ D N := by
    rw [stdNormCdf_def]; exact le_csSup hD_bdd ⟨x, rfl⟩
  have hfunc_eq (ω : Ω N) : zTestFunctional plan β θStar m d N (θ_hat N ω) = U₀ N ω + μ := by
    rw [zTestFunctional_def, Real.sqrt_div (Nat.cast_nonneg N)]; dsimp only [U₀, σStar, μ]; ring
  have hprob_eq : (P N).real {ω | z < |zTestFunctional plan β θStar m d N (θ_hat N ω)|} =
      1 - Q.real (Set.Icc (-z - μ) (z - μ)) := by
    simp_rw [hfunc_eq]
    have hpre : {ω : Ω N | z < |U₀ N ω + μ|} = (U₀ N) ⁻¹' (Set.Icc (-z - μ) (z - μ))ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Icc, not_and_or, not_le,
        Set.mem_ofPred_eq, lt_abs]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
        fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩
    rw [hpre, ← map_measureReal_apply_of_aemeasurable (hU₀_aem N) measurableSet_Icc.compl,
      probReal_compl_eq_one_sub measurableSet_Icc]
  have hnorm_sym : 2 - stdNormCdf (z - μ) - stdNormCdf (z + μ) =
      1 - (stdNormCdf (z - μ) - stdNormCdf (-z - μ)) := by
    rw [show -z - μ = -(z + μ) by ring, stdNormCdf_neg]; ring
  rw [hprob_eq, hnorm_sym, show (1 - Q.real (Set.Icc (-z - μ) (z - μ))) -
      (1 - (stdNormCdf (z - μ) - stdNormCdf (-z - μ))) =
      (stdNormCdf (z - μ) - stdNormCdf (-z - μ)) - Q.real (Set.Icc (-z - μ) (z - μ)) by ring,
    abs_sub_comm]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hlo : stdNormCdf (z - μ) - stdNormCdf (-z - μ) - 2 * D N ≤
      Q.real (Set.Icc (-z - μ) (z - μ)) := by
    have h1 := measureReal_mono (μ := Q) (Set.Ioc_subset_Icc_self (a := -z - μ) (b := z - μ))
    rw [Q.measureReal_Ioc_eq_cdf_sub (by linarith), hQ_cdf, hQ_cdf] at h1
    linarith [(abs_le.mp (hcdf_bd (z - μ))).1, (abs_le.mp (hcdf_bd (-z - μ))).2]
  have hhi : Q.real (Set.Icc (-z - μ) (z - μ)) ≤
      stdNormCdf (z - μ) - stdNormCdf (-z - μ) + 2 * D N + η := by
    have h1 : Q.real (Set.Icc (-z - μ) (z - μ)) ≤ Q.real (Set.Ioc (-z - μ - η) (z - μ)) :=
      measureReal_mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    rw [Q.measureReal_Ioc_eq_cdf_sub (by linarith), hQ_cdf, hQ_cdf] at h1
    have hlip := abs_cdf_gaussianReal_sub_le 0 (v := 1) one_ne_zero (-z - μ) (-z - μ - η)
    have hinv_le : (√(2 * Real.pi * (1 : ℝ)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi]))
    have h2 : |stdNormCdf (-z - μ) - stdNormCdf (-z - μ - η)| ≤
        (√(2 * Real.pi * (1 : ℝ)))⁻¹ * η := by
      simpa only [stdNormCdf_def, NNReal.coe_one, sub_sub_cancel, abs_of_pos hη] using hlip
    linarith [(abs_le.mp (hcdf_bd (z - μ))).2, (abs_le.mp (hcdf_bd (-z - μ - η))).1,
      (le_abs_self _).trans h2, mul_le_of_le_one_left hη.le hinv_le]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Concrete fixed-alternative counterexample on `simpleStepStressPlan`**: for $\boldsymbol{m} =
(0, 1)$, $d = 0$, $\alpha = 1/20$, and $\beta = 1/2$, at $\boldsymbol{\theta}^\ast_+ = (1, 1)$ both
$2(1 - \Phi(1 - \mu_N))$ and $2(1 - \Phi(z_{1-\alpha/2} - \mu_N))$ converge to $2$ (exceeding $1$),
while at $\boldsymbol{\theta}^\ast_- = (1, -1)$ both converge to $0$. -/
theorem counterexample_fixed_alt_power_simpleStepStressPlan :
    let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let θPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let θNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let z : ℝ := stdNormQuantile (1 - (1 / 20 : ℝ) / 2)
    let μPos := fun N : ℕ ↦ √(N : ℝ) * ⟪m, θPos⟫ / √(quadVar simpleStepStressPlan (1 / 2) θPos m)
    let μNeg := fun N : ℕ ↦ √(N : ℝ) * ⟪m, θNeg⟫ / √(quadVar simpleStepStressPlan (1 / 2) θNeg m)
    Tendsto (fun N ↦ 2 * (1 - stdNormCdf (1 - μPos N))) atTop (𝓝 2) ∧
      Tendsto (fun N ↦ 2 * (1 - stdNormCdf (z - μPos N))) atTop (𝓝 2) ∧
      (∀ᶠ N in atTop, 1 < 2 * (1 - stdNormCdf (1 - μPos N))) ∧
      Tendsto (fun N ↦ 2 * (1 - stdNormCdf (1 - μNeg N))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ 2 * (1 - stdNormCdf (z - μNeg N))) atTop (𝓝 0) := by
  intro m θPos θNeg z μPos μNeg
  have hm : m ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0; simp [m] at h1
  have hmPos : ⟪m, θPos⟫ = 1 := by simp [m, θPos, PiLp.inner_apply, Fin.sum_univ_two]
  have hmNeg : ⟪m, θNeg⟫ = -1 := by simp [m, θNeg, PiLp.inner_apply, Fin.sum_univ_two]
  have hσPos : 0 < √(quadVar simpleStepStressPlan (1 / 2) θPos m) :=
    Real.sqrt_pos.mpr (quadVar_pos simpleStepStressPlan le_rfl (1 / 2) (by simp [θPos]) hm)
  have hσNeg : 0 < √(quadVar simpleStepStressPlan (1 / 2) θNeg m) :=
    Real.sqrt_pos.mpr (quadVar_pos simpleStepStressPlan le_rfl (1 / 2) (by simp [θNeg]) hm)
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hμPos_top : Tendsto μPos atTop atTop := by
    dsimp only [μPos]; simp_rw [hmPos, mul_one]; exact hr.atTop_mul_const (inv_pos.mpr hσPos)
  have hμNeg_bot : Tendsto μNeg atTop atBot := by
    rw [show μNeg = fun (N : ℕ) ↦ -(√(N : ℝ) * (√(quadVar simpleStepStressPlan (1 / 2) θNeg m))⁻¹)
      by ext N; dsimp only [μNeg]; rw [hmNeg]; ring]
    exact tendsto_neg_atTop_atBot.comp (hr.atTop_mul_const (inv_pos.mpr hσNeg))
  have ht1 := (tendsto_two_mul_one_sub_stdNormCdf_atTop 1).comp hμPos_top
  exact ⟨ht1, (tendsto_two_mul_one_sub_stdNormCdf_atTop z).comp hμPos_top,
    ht1.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    (tendsto_two_mul_one_sub_stdNormCdf_atBot 1).comp hμNeg_bot,
    (tendsto_two_mul_one_sub_stdNormCdf_atBot z).comp hμNeg_bot⟩

/-- **Joint non-vacuity witness on `twoStepElevenPlan`**: concrete Gaussian probability measures and
asymptotically normal estimator sequences on `twoStepElevenPlan` ($\beta = 1/2$, $\alpha = 1/20$,
$\boldsymbol{\theta}_0 = (1, 0)$, $\boldsymbol{m} = (0, 1)$, $d = 0$, $\boldsymbol{M} =
\boldsymbol{I}_2$, $\boldsymbol{\ell} = (0, 1)$, $\boldsymbol{\theta}^\ast = (1, 1)$)
simultaneously witnessing scalar null level $\alpha$, rank-$2$ chi-squared null level $\alpha$,
contiguous power strictly in $(\alpha, 1)$, and fixed-alternative Fraser power $1$. -/
theorem exists_joint_hypothesisTests_witness_twoStepElevenPlan :
    let plan := twoStepElevenPlan; let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 (asympCov plan (1 / 2) θ₀)
    let PStar : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 (asympCov plan (1 / 2) θStar)
    let z : ℝ := stdNormQuantile (1 - (1 / 20 : ℝ) / 2)
    let χ : ℝ := (TauCeti.Probability.chiSquaredMeasure (2 : ℕ)).quantile (1 - 1 / 20)
    ∃ (θ_null θ_cont θ_alt : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (c_cont : ℝ), 1 / 20 < c_cont ∧ c_cont < 1 ∧
      Tendsto (fun N ↦ P₀.real {ω | z < |zTypeStat plan (1 / 2) m 0 N (θ_null N ω)|})
        atTop (𝓝 (1 / 20)) ∧
      Tendsto (fun N ↦ P₀.real {ω | χ < genZTypeStat plan (1 / 2) M θ₀ N (θ_null N ω)})
        atTop (𝓝 (1 / 20)) ∧
      Tendsto (fun N ↦ P₀.real {ω | z < |zTypeStat plan (1 / 2) m 0 N (θ_cont N ω)|})
        atTop (𝓝 c_cont) ∧
      Tendsto (fun N ↦ PStar.real {ω | z < |zTypeStat plan (1 / 2) m 0 N (θ_alt N ω)|})
        atTop (𝓝 1) := by
  intro plan M θ₀ θStar m P₀ PStar z χ
  let ℓ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hθ₀ : 0 < θ₀ 0 := by simp [θ₀]
  have hθStar : 0 < θStar 0 := by simp [θStar]
  have hm : m ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0; simp [m] at h1
  have hnull : ⟪m, θ₀⟫ = 0 := by simp [m, θ₀, PiLp.inner_apply, Fin.sum_univ_two]
  have halt : ⟪m, θStar⟫ ≠ 0 := by simp [m, θStar, PiLp.inner_apply, Fin.sum_univ_two]
  have hml : ⟪m, ℓ⟫ = 1 := by
    simp only [m, ℓ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; norm_num
  have hα : (1 / 20 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hM_inj : Function.Injective M.mulVec := fun u v huv ↦ by simpa [M] using huv
  have hM_null : Mᵀ.toEuclideanLin θ₀ = θ₀ := by ext i; simp [M]
  have hmeas (c : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
      Measurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦ c N + ((√(N : ℝ))⁻¹) • ω) :=
    (measurable_id.const_smul (√(N : ℝ))⁻¹).const_add (c N)
  have hclt_null := tendstoInDistribution_add_inv_sqrt_smul (asympCov plan (1 / 2) θ₀) (fun _ ↦ θ₀)
  have hclt_cont := tendstoInDistribution_add_inv_sqrt_smul (asympCov plan (1 / 2) θ₀)
    (fun N ↦ θ₀ + ((√(N : ℝ))⁻¹) • ℓ)
  have hclt_alt := tendstoInDistribution_add_inv_sqrt_smul (asympCov plan (1 / 2) θStar)
    (fun _ ↦ θStar)
  let μ : ℝ := ⟪m, ℓ⟫ / √(quadVar plan (1 / 2) θ₀ m)
  have hμ_pos : 0 < μ := by
    dsimp only [μ]; rw [hml]
    exact div_pos one_pos (Real.sqrt_pos.mpr (quadVar_pos plan le_rfl (1 / 2) hθ₀ hm))
  exact ⟨fun (N : ℕ) ω ↦ θ₀ + ((√(N : ℝ))⁻¹) • ω,
    fun (N : ℕ) ω ↦ (θ₀ + ((√(N : ℝ))⁻¹) • ℓ) + ((√(N : ℝ))⁻¹) • ω,
    fun (N : ℕ) ω ↦ θStar + ((√(N : ℝ))⁻¹) • ω, 2 - stdNormCdf (z - μ) - stdNormCdf (z + μ),
    twoSidedNormalPower_gt_of_ne_zero hα.1 hα.2 hμ_pos.ne',
    twoSidedNormalPower_lt_one hα.1 hα.2 μ,
    tendsto_zTypeStat_level_null plan le_rfl (1 / 2) hm hθ₀ hnull hα
      (fun N ↦ (hmeas (fun _ ↦ θ₀) N).aemeasurable) hclt_null HasLaw.id,
    tendsto_genZTypeStat_level_null plan le_rfl Nat.zero_lt_two (1 / 2) hM_inj hθ₀ hM_null hα
      (fun N ↦ (hmeas (fun _ ↦ θ₀) N).aemeasurable) hclt_null HasLaw.id,
    tendsto_zTypeStat_power_contiguous plan le_rfl (1 / 2) hm hθ₀ hnull hα
      (fun N ↦ (hmeas (fun N ↦ θ₀ + ((√(N : ℝ))⁻¹) • ℓ) N).aemeasurable) hclt_cont HasLaw.id,
    tendsto_zTypeStat_power_fixed_alt plan le_rfl (1 / 2) hm hθStar halt hα
      (fun N ↦ (hmeas (fun _ ↦ θStar) N).aemeasurable) hclt_alt HasLaw.id⟩

end
end Papers.arxiv_2204_11560
