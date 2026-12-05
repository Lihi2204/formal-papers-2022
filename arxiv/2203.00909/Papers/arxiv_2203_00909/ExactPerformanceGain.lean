module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Joint Envelope and Coherent Detection", arXiv:2203.00909 (v1),
   https://arxiv.org/abs/2203.00909. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00909.ExactAsymptotics
public import Papers.arxiv_2203_00909.PerformanceGain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Exact Asymptotic Optimality and Performance Gain (Propositions 1–2 & Appendix B Eq. (B.3))

This module proves the exact high-SNR optimality of the closed-form splitting ratio $\rho^*$ and
the exact high-SNR limits of the mutual information performance gain $G_{\mathrm{MI}}$ and
relative performance gain $G_{\mathrm{MI}}\%$ (Proposition 2, Equations (10)–(11), and Appendix B
Equation (B.3)) of Yanyan Wang, Wanchun Liu, and Xiangyun Zhou, *"Splitting Receiver with Joint
Envelope and Coherent Detection"* (`arXiv:2203.00909v1`):

1. **Small-$\rho$ Tail Bound and Exact Asymptotic Optimality over $(0, 1]$**:
   - `splittingMutualInfoBits_le_upperBound` and `bddAbove_splittingMutualInfoBits_Ioc`.
   - `exists_small_rho_lt_cdMutualInfo`: uniform small-$\rho$ domination by CD ($\rho = 1$).
   - `tendsto_sSup_splittingMutualInfoBits_sub_optimal_atTop`: asymptotic optimality of
     `optimalSplittingRatio` over all $\rho \in (0, 1]$.
2. **Exact Proposition 2 (Equations (10)–(11)) and Appendix B Equation (B.3)**:
   - `exactPerformanceGain`, `exactPerformanceGainAtOptimal`, `exactRelativePerformanceGain`,
     `exactRelativePerformanceGainAtOptimal`.
   - `eventually_exactPerformanceGain_eq_sub_one`: eventual reduction to Appendix B Eq. (B.3).
   - `tendsto_exactPerformanceGain_atTop` and `tendsto_exactPerformanceGainAtOptimal_atTop`
     (Equation (10)), and `tendsto_exactRelativePerformanceGain_atTop` and
     `tendsto_exactRelativePerformanceGainAtOptimal_atTop` (Equation (11)).

All results are proved under standard Lean axioms.
-/

public section

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Small-`ρ` Tail Bound and Exact Asymptotic Optimality over `(0, 1]` -/

/-- **Uniform finite-SNR upper bound on `splittingMutualInfoBits` for all $\rho \in [0, 1]$ and
$P \ge 0$**: derived from `splittingMutualInfoBits_eq_entropy_decomposition`,
`envCondEntropy1D_le_gaussian_upper`, and `log_le_jointCondEntropy3D`. -/
theorem splittingMutualInfoBits_le_upperBound
    {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hP : 0 ≤ P)
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    let vV := P * ‖h‖ ^ 2 + σ_A_sq
    splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq ≤
      (Real.log (Real.pi * Real.exp 1 * (ρ * vV + σ_cov_sq)) +
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          ((1 - ρ) * (vV * σ_cov_sq / (ρ * vV + σ_cov_sq)) + σ_rec_sq)) -
        Real.log (Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq))) / Real.log 2 := by
  intro vV
  set vY₁ := ρ * vV + σ_cov_sq
  set vPost := vV * σ_cov_sq / vY₁
  set radScale := Real.sqrt ρ * vV / Real.sqrt vY₁
  have hvV : 0 < vV := by dsimp only [vV]; positivity
  have hvY₁ : 0 < vY₁ := by
    have h1 : 0 ≤ ρ * vV := mul_nonneg hρ.1 hvV.le
    dsimp only [vY₁]; linarith
  have hvPost : 0 < vPost := by dsimp only [vPost]; positivity
  have hdecomp := splittingMutualInfoBits_eq_entropy_decomposition h hρ hP hA hcov hrec
  dsimp only at hdecomp
  have hg_int : Integrable (complexGaussianPDF 0 1) volume :=
    integrable_complexGaussianPDF 0 zero_lt_one
  have hg_one : ∫ z : ℂ, complexGaussianPDF 0 1 z = 1 :=
    integral_complexGaussianPDF_eq_one 0 zero_lt_one
  obtain ⟨B1, _, hB1⟩ := exists_abs_envCondEntropy1D_le hvPost hrec
  have hint1_int : Integrable (fun z : ℂ ↦
      complexGaussianPDF 0 1 z * envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖)) volume := by
    refine (hg_int.const_mul B1).mono'
      ((continuous_complexGaussianPDF 0 1).aestronglyMeasurable.mul
        (stronglyMeasurable_envCondEntropy1D_comp ρ vPost σ_rec_sq radScale).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (complexGaussianPDF_nonneg 0 zero_le_one z)]
    linarith [mul_le_mul_of_nonneg_left
      (hB1 ρ hρ vPost ⟨hvPost, le_rfl⟩ (radScale * ‖z‖) (by positivity))
      (complexGaussianPDF_nonneg 0 zero_le_one z)]
  have hint1_le :
      (∫ z : ℂ, complexGaussianPDF 0 1 z *
          envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖)) ≤
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((1 - ρ) * vPost + σ_rec_sq)) := by
    calc
      (∫ z : ℂ, complexGaussianPDF 0 1 z *
          envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖))
        ≤ ∫ z : ℂ, complexGaussianPDF 0 1 z *
            (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((1 - ρ) * vPost + σ_rec_sq))) := by
          refine integral_mono hint1_int (hg_int.mul_const _) fun z ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (envCondEntropy1D_le_gaussian_upper hρ hvPost hrec (by positivity))
            (complexGaussianPDF_nonneg 0 zero_le_one z)
      _ = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((1 - ρ) * vPost + σ_rec_sq)) := by
          rw [integral_mul_const, hg_one, one_mul]
  obtain ⟨B2, _, hB2⟩ := exists_abs_jointCondEntropy3D_le hA hcov hrec
  have hint2_int : Integrable (fun x : ℂ ↦
      complexGaussianPDF 0 1 x *
        jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)) volume := by
    refine (hg_int.const_mul B2).mono'
      ((continuous_complexGaussianPDF 0 1).aestronglyMeasurable.mul
        (stronglyMeasurable_jointCondEntropy3D_comp ρ σ_A_sq σ_cov_sq σ_rec_sq
          (Real.sqrt P * ‖h‖)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (complexGaussianPDF_nonneg 0 zero_le_one x)]
    linarith [mul_le_mul_of_nonneg_left
      (hB2 ρ hρ (Real.sqrt P * ‖h‖ * ‖x‖) (by positivity))
      (complexGaussianPDF_nonneg 0 zero_le_one x)]
  have hint2_ge :
      Real.log (Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq)) ≤
        ∫ x : ℂ, complexGaussianPDF 0 1 x *
          jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖) := by
    calc
      Real.log (Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq))
        = ∫ x : ℂ, complexGaussianPDF 0 1 x *
            Real.log (Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq)) := by
          rw [integral_mul_const, hg_one, one_mul]
      _ ≤ ∫ x : ℂ, complexGaussianPDF 0 1 x *
            jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖) := by
          refine integral_mono (hg_int.mul_const _) hint2_int fun x ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (log_le_jointCondEntropy3D hρ.1 hρ.2 hA hcov hrec (by positivity))
            (complexGaussianPDF_nonneg 0 zero_le_one x)
  rw [hdecomp]
  have hdiv :
      (Real.log (Real.pi * Real.exp 1 * vY₁) +
          ∫ z : ℂ, complexGaussianPDF 0 1 z *
            envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖)) / Real.log 2 -
        (∫ x : ℂ, complexGaussianPDF 0 1 x *
          jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq
            (Real.sqrt P * ‖h‖ * ‖x‖)) / Real.log 2 =
      (Real.log (Real.pi * Real.exp 1 * vY₁) +
          (∫ z : ℂ, complexGaussianPDF 0 1 z *
            envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖)) -
          ∫ x : ℂ, complexGaussianPDF 0 1 x *
            jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq
              (Real.sqrt P * ‖h‖ * ‖x‖)) / Real.log 2 := by ring
  rw [hdiv]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le

/-- Boundedness above of $\rho \mapsto \mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)$ over
$\rho \in (0, 1]$ for every $P \ge 0$ and positive noise variances. -/
theorem bddAbove_splittingMutualInfoBits_Ioc
    {P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hP : 0 ≤ P) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    BddAbove ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) '' Ioc 0 1) := by
  let vV := P * ‖h‖ ^ 2 + σ_A_sq
  have hvV : 0 < vV := by dsimp only [vV]; positivity
  refine ⟨(Real.log (Real.pi * Real.exp 1 * (vV + σ_cov_sq)) +
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (vV + σ_rec_sq)) -
      Real.log (Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq))) / Real.log 2, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  have hρ01 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  have hub := splittingMutualInfoBits_le_upperBound h hρ01 hP hA hcov hrec
  dsimp only at hub
  have hvY₁ : 0 < ρ * vV + σ_cov_sq := by nlinarith [hρ.1]
  have h1 : ρ * vV + σ_cov_sq ≤ vV + σ_cov_sq := by nlinarith [hρ.2]
  have h2 : (1 - ρ) * (vV * σ_cov_sq / (ρ * vV + σ_cov_sq)) + σ_rec_sq ≤ vV + σ_rec_sq := by
    have hvPost_le : vV * σ_cov_sq / (ρ * vV + σ_cov_sq) ≤ vV := by
      rw [div_le_iff₀ hvY₁]
      nlinarith [hρ.1, mul_pos hvV hvV]
    have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
    have hmul : (1 - ρ) * (vV * σ_cov_sq / (ρ * vV + σ_cov_sq)) ≤ (1 - ρ) * vV :=
      mul_le_mul_of_nonneg_left hvPost_le h1mρ
    nlinarith [hρ.1]
  have hlog1 : Real.log (Real.pi * Real.exp 1 * (ρ * vV + σ_cov_sq)) ≤
      Real.log (Real.pi * Real.exp 1 * (vV + σ_cov_sq)) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hlog2 : Real.log (2 * Real.pi * Real.exp 1 *
        ((1 - ρ) * (vV * σ_cov_sq / (ρ * vV + σ_cov_sq)) + σ_rec_sq)) ≤
      Real.log (2 * Real.pi * Real.exp 1 * (vV + σ_rec_sq)) :=
    Real.log_le_log (by
      have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
      have hnn : 0 ≤ (1 - ρ) * (vV * σ_cov_sq / (ρ * vV + σ_cov_sq)) := by positivity
      have hpos : 0 < (1 - ρ) * (vV * σ_cov_sq / (ρ * vV + σ_cov_sq)) + σ_rec_sq := by linarith
      positivity)
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact le_trans hub (div_le_div_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le)

/-- **Uniform small-$\rho$ domination by coherent detection ($\rho = 1$)**:
for $\tilde{h} \neq 0$ and positive noise variances, there exists
$\delta \in (0, \rho^*)$ such that for all sufficiently large transmit powers $P$ and every
$\rho \in [0, \delta]$,
$\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)|_{\rho} <
\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)|_{\rho = 1}$. -/
theorem exists_small_rho_lt_cdMutualInfo
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    ∃ δ ∈ Ioo (0 : ℝ) (optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq),
      ∀ᶠ P : ℝ in atTop, ∀ ρ ∈ Icc (0 : ℝ) δ,
        splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq <
          splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq := by
  have hh_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  obtain ⟨hρs0, hρs1⟩ := optimalSplittingRatio_mem_Ioc hA hrec σ_cov_sq
  let ρs := optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq
  let C := 4 * Real.exp 3 * (σ_cov_sq + σ_rec_sq) * (σ_A_sq + σ_cov_sq) ^ 2 /
    (σ_cov_sq ^ 2 * σ_rec_sq)
  have hC : 0 < C := by dsimp only [C]; positivity
  let δ := min (ρs / 2) (1 / C)
  have hδ0 : 0 < δ := lt_min (half_pos hρs0) (one_div_pos.mpr hC)
  have hδ_lt : δ < ρs := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρs0)
  have hδ1 : δ ≤ 1 := le_trans hδ_lt.le hρs1
  have hCδ : C * δ ≤ 1 := by
    calc
      C * δ ≤ C * (1 / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = 1 := mul_one_div_cancel hC.ne'
  refine ⟨δ, ⟨hδ0, hδ_lt⟩, ?_⟩
  have hP1 : ∀ᶠ P : ℝ in atTop, σ_cov_sq ≤ δ * (P * ‖h‖ ^ 2 + σ_A_sq) :=
    ((tendsto_atTop_add_const_right atTop σ_A_sq
      (tendsto_id.atTop_mul_const hh_sq)).const_mul_atTop hδ0).eventually_ge_atTop σ_cov_sq
  have hP2 : ∀ᶠ P : ℝ in atTop, σ_rec_sq * σ_cov_sq ≤ (σ_cov_sq + σ_rec_sq) *
      (P * ‖h‖ ^ 2 + σ_A_sq) :=
    ((tendsto_atTop_add_const_right atTop σ_A_sq
      (tendsto_id.atTop_mul_const hh_sq)).const_mul_atTop (add_pos hcov hrec)).eventually_ge_atTop
      (σ_rec_sq * σ_cov_sq)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hP1, hP2] with P hP h1 h2 ρ hρ
  rw [splittingMutualInfoBits_one_eq_cdMutualInfo hP hA hcov, cdMutualInfo_def]
  have hρ01 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1, le_trans hρ.2 hδ1⟩
  have hub := splittingMutualInfoBits_le_upperBound h hρ01 hP hA hcov hrec
  dsimp only at hub
  set vV := P * ‖h‖ ^ 2 + σ_A_sq
  set vY₁ := ρ * vV + σ_cov_sq
  have hvV : 0 < vV := by dsimp only [vV]; positivity
  have hvY₁ : 0 < vY₁ := by
    have hnn : 0 ≤ ρ * vV := mul_nonneg hρ.1 hvV.le
    dsimp only [vY₁]; linarith
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ01.2
  have hfac_eq :
      (Real.log (Real.pi * Real.exp 1 * vY₁) +
          2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
            ((1 - ρ) * (vV * σ_cov_sq / vY₁) + σ_rec_sq)) -
          Real.log (Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq))) =
        2⁻¹ * Real.log (Real.exp 3 * vY₁ *
          ((1 - ρ) * vV * σ_cov_sq + σ_rec_sq * vY₁) / (σ_cov_sq ^ 2 * σ_rec_sq)) := by
    have hA_pos : 0 < (1 - ρ) * (vV * σ_cov_sq / vY₁) + σ_rec_sq := by
      have hnn : 0 ≤ (1 - ρ) * (vV * σ_cov_sq / vY₁) := by positivity
      linarith
    have hB_pos : 0 < (1 - ρ) * vV * σ_cov_sq + σ_rec_sq * vY₁ := by
      have hnn : 0 ≤ (1 - ρ) * vV * σ_cov_sq := by positivity
      have hp : 0 < σ_rec_sq * vY₁ := mul_pos hrec hvY₁
      linarith
    have hl1 : Real.log (Real.pi * Real.exp 1 * vY₁) =
        2⁻¹ * Real.log ((Real.pi * Real.exp 1 * vY₁) ^ 2) := by
      rw [Real.log_pow, Nat.cast_ofNat]; ring
    have hl3 : Real.log (Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq)) =
        2⁻¹ * Real.log ((Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq)) ^ 2) := by
      rw [Real.log_pow, Nat.cast_ofNat]; ring
    rw [hl1, hl3]
    have hcomb :
        2⁻¹ * Real.log ((Real.pi * Real.exp 1 * vY₁) ^ 2) +
            2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
              ((1 - ρ) * (vV * σ_cov_sq / vY₁) + σ_rec_sq)) -
            2⁻¹ * Real.log ((Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq)) ^ 2) =
          2⁻¹ * Real.log ((Real.pi * Real.exp 1 * vY₁) ^ 2 *
            (2 * Real.pi * Real.exp 1 * ((1 - ρ) * (vV * σ_cov_sq / vY₁) + σ_rec_sq)) /
            (Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq)) ^ 2) := by
      rw [Real.log_div (by positivity) (by positivity)]
      have hlm :
          Real.log ((Real.pi * Real.exp 1 * vY₁) ^ 2 *
            (2 * Real.pi * Real.exp 1 * ((1 - ρ) * (vV * σ_cov_sq / vY₁) + σ_rec_sq))) =
          Real.log ((Real.pi * Real.exp 1 * vY₁) ^ 2) +
            Real.log (2 * Real.pi * Real.exp 1 *
              ((1 - ρ) * (vV * σ_cov_sq / vY₁) + σ_rec_sq)) :=
        Real.log_mul (by positivity) (by positivity)
      rw [hlm]
      ring
    rw [hcomb]
    congr 2
    have hsq_r : (Real.sqrt (2 * Real.pi * σ_rec_sq)) ^ 2 = 2 * Real.pi * σ_rec_sq :=
      Real.sq_sqrt (by positivity)
    have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hden_sq : (Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq)) ^ 2 =
        2 * Real.pi ^ 3 * σ_cov_sq ^ 2 * σ_rec_sq := by
      calc
        (Real.pi * σ_cov_sq * Real.sqrt (2 * Real.pi * σ_rec_sq)) ^ 2
          = Real.pi ^ 2 * σ_cov_sq ^ 2 * (Real.sqrt (2 * Real.pi * σ_rec_sq)) ^ 2 := by ring
        _ = Real.pi ^ 2 * σ_cov_sq ^ 2 * (2 * Real.pi * σ_rec_sq) := by rw [hsq_r]
        _ = 2 * Real.pi ^ 3 * σ_cov_sq ^ 2 * σ_rec_sq := by ring
    rw [hden_sq]
    field_simp [Real.pi_pos.ne', hcov.ne', hrec.ne', hvY₁.ne']
    nlinarith [hexp3]
  have harg_lt :
      Real.exp 3 * vY₁ * ((1 - ρ) * vV * σ_cov_sq + σ_rec_sq * vY₁) /
          (σ_cov_sq ^ 2 * σ_rec_sq) <
        (1 + P * ‖h‖ ^ 2 / (σ_A_sq + σ_cov_sq)) ^ 2 := by
    have hvY₁_le : vY₁ ≤ 2 * δ * vV := by
      dsimp only [vY₁]
      nlinarith [hρ.2]
    have hsec_le : (1 - ρ) * vV * σ_cov_sq + σ_rec_sq * vY₁ ≤ 2 * (σ_cov_sq + σ_rec_sq) * vV := by
      have hvY₁_le' : vY₁ ≤ vV + σ_cov_sq := by dsimp only [vY₁]; nlinarith [hρ01.2]
      have h1_le : (1 - ρ) * vV * σ_cov_sq ≤ vV * σ_cov_sq := by nlinarith [hρ.1, mul_pos hvV hcov]
      nlinarith [h2]
    have hstep1 :
        Real.exp 3 * vY₁ * ((1 - ρ) * vV * σ_cov_sq + σ_rec_sq * vY₁) /
            (σ_cov_sq ^ 2 * σ_rec_sq) ≤
          C * δ * (vV / (σ_A_sq + σ_cov_sq)) ^ 2 := by
      have hnum_le :
          Real.exp 3 * vY₁ * ((1 - ρ) * vV * σ_cov_sq + σ_rec_sq * vY₁) ≤
            Real.exp 3 * (2 * δ * vV) * (2 * (σ_cov_sq + σ_rec_sq) * vV) := by
        have hpos1 : 0 ≤ Real.exp 3 * vY₁ := by positivity
        have hpos2 : 0 ≤ (1 - ρ) * vV * σ_cov_sq + σ_rec_sq * vY₁ := by
          have ha : 0 ≤ (1 - ρ) * vV * σ_cov_sq := by positivity
          have hb : 0 ≤ σ_rec_sq * vY₁ := by positivity
          linarith
        calc
          Real.exp 3 * vY₁ * ((1 - ρ) * vV * σ_cov_sq + σ_rec_sq * vY₁)
            ≤ Real.exp 3 * (2 * δ * vV) * ((1 - ρ) * vV * σ_cov_sq + σ_rec_sq * vY₁) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvY₁_le (by positivity)) hpos2
          _ ≤ Real.exp 3 * (2 * δ * vV) * (2 * (σ_cov_sq + σ_rec_sq) * vV) :=
              mul_le_mul_of_nonneg_left hsec_le (by positivity)
      have hrhs_eq :
          Real.exp 3 * (2 * δ * vV) * (2 * (σ_cov_sq + σ_rec_sq) * vV) /
              (σ_cov_sq ^ 2 * σ_rec_sq) =
            C * δ * (vV / (σ_A_sq + σ_cov_sq)) ^ 2 := by
        dsimp only [C]
        field_simp [hcov.ne', hrec.ne', (add_pos hA hcov).ne']
        ring
      rw [← hrhs_eq]
      exact div_le_div_of_nonneg_right hnum_le (by positivity)
    have hstep2 : C * δ * (vV / (σ_A_sq + σ_cov_sq)) ^ 2 ≤ (vV / (σ_A_sq + σ_cov_sq)) ^ 2 := by
      have hsq : 0 ≤ (vV / (σ_A_sq + σ_cov_sq)) ^ 2 := by positivity
      nlinarith
    have hstep3 : vV / (σ_A_sq + σ_cov_sq) < 1 + P * ‖h‖ ^ 2 / (σ_A_sq + σ_cov_sq) := by
      rw [one_add_div (add_pos hA hcov).ne']
      refine div_lt_div_of_pos_right ?_ (add_pos hA hcov)
      dsimp only [vV]; linarith
    have hstep4 : (vV / (σ_A_sq + σ_cov_sq)) ^ 2 < (1 + P * ‖h‖ ^ 2 / (σ_A_sq + σ_cov_sq)) ^ 2 :=
      pow_lt_pow_left₀ hstep3 (by positivity) two_ne_zero
    linarith
  have hcd_eq :
      Real.logb 2 (1 + P * ‖h‖ ^ 2 / (σ_A_sq + σ_cov_sq)) =
        (2⁻¹ * Real.log ((1 + P * ‖h‖ ^ 2 / (σ_A_sq + σ_cov_sq)) ^ 2)) / Real.log 2 := by
    simp only [Real.logb, Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hcd_eq]
  refine lt_of_le_of_lt hub ?_
  rw [hfac_eq]
  refine div_lt_div_of_pos_right ?_ (Real.log_pos one_lt_two)
  refine mul_lt_mul_of_pos_left (Real.log_lt_log ?_ harg_lt) (by norm_num)
  have ha : 0 ≤ (1 - ρ) * vV * σ_cov_sq := by positivity
  have hb : 0 < σ_rec_sq * vY₁ := mul_pos hrec hvY₁
  have hc : 0 < (1 - ρ) * vV * σ_cov_sq + σ_rec_sq * vY₁ := by linarith
  positivity

private lemma half_logb_asymptoticObjective_optimalSplittingRatio
    {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    2⁻¹ * Real.logb 2 ((σ_A_sq + σ_cov_sq) ^ 2 *
        asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq
          (optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq)) =
      asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq := by
  by_cases h4 : 4 * σ_rec_sq < σ_cov_sq
  · rw [optimalSplittingRatio_of_gt h4, asymptoticMIGain_of_gt h4,
      gainBeta_eq_half_logb_asymptoticObjective hA hrec h4]
  · have hle : σ_cov_sq ≤ 4 * σ_rec_sq := not_lt.mp h4
    rw [optimalSplittingRatio_of_le hle, asymptoticMIGain_of_le hle,
      asymptoticObjective_one hrec.ne',
      mul_inv_cancel₀ (sq_pos_of_pos (add_pos hA hcov)).ne',
      Real.logb_one, mul_zero]

private lemma tendstoUniformlyOn_finiteSNRPerformanceGainAt
    {h_sq σ_A_sq σ_cov_sq σ_rec_sq δ : ℝ}
    (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hδ : 0 < δ) :
    TendstoUniformlyOn
      (fun P ρ ↦ finiteSNRPerformanceGainAt P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ)
      (fun ρ ↦ 2⁻¹ * Real.logb 2 ((σ_A_sq + σ_cov_sq) ^ 2 *
        asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ))
      atTop (Icc δ 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht1 : ∀ᶠ P : ℝ in atTop,
      2⁻¹ * Real.logb 2 (1 + σ_cov_sq * σ_A_sq / (2 * δ * σ_rec_sq * (P * h_sq))) < ε / 2 := by
    have hdiv : Tendsto (fun P : ℝ ↦ σ_cov_sq * σ_A_sq / (2 * δ * σ_rec_sq * (P * h_sq)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_id.atTop_mul_const hh).const_mul_atTop (by positivity))
    have hadd : Tendsto (fun P : ℝ ↦ 1 + σ_cov_sq * σ_A_sq / (2 * δ * σ_rec_sq * (P * h_sq)))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hdiv
    have hlog : Tendsto (fun P : ℝ ↦
        2⁻¹ * Real.logb 2 (1 + σ_cov_sq * σ_A_sq / (2 * δ * σ_rec_sq * (P * h_sq))))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul (hadd.logb (b := 2) one_ne_zero)
    exact hlog.eventually (gt_mem_nhds (half_pos hε))
  have ht2 : ∀ᶠ P : ℝ in atTop,
      |Real.logb 2 (1 - σ_cov_sq / (P * h_sq + σ_A_sq + σ_cov_sq))| < ε / 2 := by
    have hdiv : Tendsto (fun P : ℝ ↦ σ_cov_sq / (P * h_sq + σ_A_sq + σ_cov_sq)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_right atTop (σ_A_sq + σ_cov_sq)
          (tendsto_id.atTop_mul_const hh)).congr fun P ↦ by simp; ring)
    have hsub : Tendsto (fun P : ℝ ↦ 1 - σ_cov_sq / (P * h_sq + σ_A_sq + σ_cov_sq))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hdiv
    have hlog : Tendsto (fun P : ℝ ↦ Real.logb 2 (1 - σ_cov_sq / (P * h_sq + σ_A_sq + σ_cov_sq)))
        atTop (𝓝 0) := by simpa using hsub.logb (b := 2) one_ne_zero
    filter_upwards [hlog.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with P hdist
    simpa [Metric.mem_ball, Real.dist_eq] using hdist
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht1, ht2] with P hP h1 h2 ρ hρ
  rw [Real.dist_eq, abs_sub_comm]
  have hPh : 0 < P * h_sq := mul_pos hP hh
  have hρ0 : 0 < ρ := lt_of_lt_of_le hδ hρ.1
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hAcov : 0 < σ_A_sq + σ_cov_sq := add_pos hA hcov
  have hPhA : 0 < P * h_sq + σ_A_sq := add_pos hPh hA
  have hPhAcov : 0 < P * h_sq + σ_A_sq + σ_cov_sq := add_pos hPhA hcov
  have hden1 : 0 < ρ * σ_A_sq + σ_cov_sq := by positivity
  have hden2 : 0 < 2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
      2 * σ_rec_sq * σ_cov_sq := by positivity
  have hnum_inf : 0 < σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hobj_pos : 0 < (σ_A_sq + σ_cov_sq) ^ 2 *
      asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ := by
    rw [asymptoticObjective_def]; positivity
  have hsub_pos : 0 < 1 - σ_cov_sq / (P * h_sq + σ_A_sq + σ_cov_sq) := by
    rw [sub_pos, div_lt_one hPhAcov]; linarith
  have hdiff_eq :
      finiteSNRPerformanceGainAt P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ -
          2⁻¹ * Real.logb 2 ((σ_A_sq + σ_cov_sq) ^ 2 *
            asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ) =
        2⁻¹ * Real.logb 2 (1 + σ_cov_sq * (1 - ρ) * σ_A_sq /
            ((σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) * (P * h_sq))) +
          Real.logb 2 (1 - σ_cov_sq / (P * h_sq + σ_A_sq + σ_cov_sq)) := by
    rw [finiteSNRPerformanceGainAt_eq_eqB4RHS hP hh hA hcov σ_rec_sq hρ0 hρ.2, eqB4RHS_def]
    have hnum1_eq :
        2 * P * h_sq * ρ * σ_rec_sq - (ρ - 1) * σ_cov_sq * (P * h_sq + σ_A_sq) =
          σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * (P * h_sq) := by ring
    have hden2_eq :
        σ_A_sq * (-ρ * σ_cov_sq + 2 * ρ * σ_rec_sq + σ_cov_sq) + 2 * σ_cov_sq * σ_rec_sq =
          2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
            2 * σ_rec_sq * σ_cov_sq := by ring
    rw [hnum1_eq, hden2_eq]
    have ha1 : 0 < (σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * (P * h_sq)) /
        (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq) := by
      have ha : 0 ≤ σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) := by positivity
      have hb : 0 < 2 * ρ * σ_rec_sq * (P * h_sq) := by positivity
      exact div_pos (by linarith) hden2
    have ha2 : 0 < (P * h_sq + σ_A_sq) ^ 2 * ρ * (σ_A_sq + σ_cov_sq) ^ 2 /
        (P * h_sq * (ρ * σ_A_sq + σ_cov_sq) * (P * h_sq + σ_A_sq + σ_cov_sq) ^ 2) := by positivity
    have hsq_log : Real.logb 2 (1 - σ_cov_sq / (P * h_sq + σ_A_sq + σ_cov_sq)) =
        2⁻¹ * Real.logb 2 ((1 - σ_cov_sq / (P * h_sq + σ_A_sq + σ_cov_sq)) ^ 2) := by
      rw [Real.logb_pow, Nat.cast_ofNat]; ring
    rw [hsq_log, ← mul_add, ← mul_sub, ← mul_add,
      ← Real.logb_mul ha1.ne' ha2.ne', ← Real.logb_div (mul_pos ha1 ha2).ne' hobj_pos.ne',
      ← Real.logb_mul (by positivity) (sq_pos_of_pos hsub_pos).ne']
    congr 2
    rw [asymptoticObjective_def]
    field_simp [hPh.ne', hPhAcov.ne', hden1.ne', hden2.ne', hnum_inf.ne', hAcov.ne', hρ0.ne']
    ring
  rw [hdiff_eq]
  have hterm1_bd :
      |2⁻¹ * Real.logb 2 (1 + σ_cov_sq * (1 - ρ) * σ_A_sq /
        ((σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) * (P * h_sq)))| < ε / 2 := by
    have hfrac_nn : 0 ≤ σ_cov_sq * (1 - ρ) * σ_A_sq /
        ((σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) * (P * h_sq)) := by positivity
    have hnn : 0 ≤ 2⁻¹ * Real.logb 2 (1 + σ_cov_sq * (1 - ρ) * σ_A_sq /
        ((σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) * (P * h_sq))) :=
      mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by linarith))
    rw [abs_of_nonneg hnn]
    have hfrac_le :
        σ_cov_sq * (1 - ρ) * σ_A_sq /
            ((σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) * (P * h_sq)) ≤
          σ_cov_sq * σ_A_sq / (2 * δ * σ_rec_sq * (P * h_sq)) := by
      rw [div_le_div_iff₀ (mul_pos hnum_inf hPh) (by positivity)]
      have hnum_le : σ_cov_sq * (1 - ρ) * σ_A_sq ≤ σ_cov_sq * σ_A_sq := by
        nlinarith [mul_pos hcov hA, hρ0]
      have hden_ge : 2 * δ * σ_rec_sq * (P * h_sq) ≤
          (σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) * (P * h_sq) := by
        have h1' : 2 * δ * σ_rec_sq ≤ σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq := by
          have ha : 0 ≤ σ_cov_sq * (1 - ρ) := by positivity
          nlinarith [hρ.1]
        exact mul_le_mul_of_nonneg_right h1' hPh.le
      exact mul_le_mul hnum_le hden_ge (by positivity) (by positivity)
    have hlog_le :
        2⁻¹ * Real.logb 2 (1 + σ_cov_sq * (1 - ρ) * σ_A_sq /
            ((σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) * (P * h_sq))) ≤
          2⁻¹ * Real.logb 2 (1 + σ_cov_sq * σ_A_sq / (2 * δ * σ_rec_sq * (P * h_sq))) :=
      mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)) (by norm_num)
    exact lt_of_le_of_lt hlog_le h1
  linarith [abs_add_le
    (2⁻¹ * Real.logb 2 (1 + σ_cov_sq * (1 - ρ) * σ_A_sq /
      ((σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) * (P * h_sq))))
    (Real.logb 2 (1 - σ_cov_sq / (P * h_sq + σ_A_sq + σ_cov_sq)))]

private lemma tendsto_sSup_splittingMutualInfoBits_sub_cdMutualInfo_atTop
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Tendsto
      (fun P : ℝ ↦
        sSup ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) '' Ioc 0 1) -
          cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq)
      atTop (𝓝 (asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq)) := by
  have hh_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  obtain ⟨hρs0, hρs1⟩ := optimalSplittingRatio_mem_Ioc hA hrec σ_cov_sq
  obtain ⟨δ, ⟨hδ0, hδ_lt⟩, hsmall⟩ := exists_small_rho_lt_cdMutualInfo hh hA hcov hrec
  have hδ1 : δ ≤ 1 := le_trans hδ_lt.le hρs1
  let ρs := optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq
  let g : ℝ → ℝ := fun ρ ↦
    2⁻¹ * Real.logb 2 ((σ_A_sq + σ_cov_sq) ^ 2 *
      asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ)
  have hg_opt : g ρs = asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq :=
    half_logb_asymptoticObjective_optimalSplittingRatio hA hcov hrec
  have hg_le : ∀ ρ ∈ Icc δ 1, g ρ ≤ g ρs := by
    intro ρ hρ
    have hρ01 : ρ ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hδ0 hρ.1, hρ.2⟩
    have hmax := isMaxOn_asymptoticObjective_optimalSplittingRatio hA hcov hrec hρ01
    have hobj_pos : 0 < asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ := by
      rw [asymptoticObjective_def]
      have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
      have hnum : 0 < σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq :=
        add_pos_of_nonneg_of_pos (by positivity) (mul_pos (mul_pos two_pos hρ01.1) hrec)
      have hden1 : 0 < ρ * σ_A_sq + σ_cov_sq := add_pos (mul_pos hρ01.1 hA) hcov
      have hρpos : 0 < ρ := hρ01.1
      have hden2 : 0 < 2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
          2 * σ_rec_sq * σ_cov_sq := by positivity
      exact div_pos (mul_pos hρ01.1 hnum) (mul_pos hden1 hden2)
    refine mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le one_lt_two (by positivity)
        (mul_le_mul_of_nonneg_left hmax (by positivity))) (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu1 := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_splittingMutualInfoBits_sub_highSNRMutualInfo
      hh hA hcov hrec hδ0 hδ1) (ε / 4) (by positivity)
  have hu2 := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_finiteSNRPerformanceGainAt hh_sq hA hcov hrec hδ0)
    (ε / 4) (by positivity)
  have hev : ∀ᶠ P : ℝ in atTop,
      dist (sSup ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) '' Ioc 0 1) -
        cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq)
          (asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq) < ε := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hsmall, hu1, hu2] with P hP hsm h1 h2
    rw [← hg_opt, Real.dist_eq]
    have hbdd : BddAbove ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) ''
        Ioc 0 1) := bddAbove_splittingMutualInfoBits_Ioc h hP hA hcov hrec
    have hunif : ∀ ρ ∈ Icc δ 1,
        |(splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq -
          cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq) - g ρ| < ε / 2 := by
      intro ρ hρ
      have ha := h1 ρ hρ
      have hb := h2 ρ hρ
      rw [Real.dist_eq, zero_sub, abs_neg] at ha
      rw [Real.dist_eq, abs_sub_comm, finiteSNRPerformanceGainAt_def] at hb
      have hrew : (splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq -
            cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq) - g ρ =
          (splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq -
            highSNRMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq σ_rec_sq ρ) +
          (highSNRMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq σ_rec_sq ρ -
            cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq - g ρ) := by ring
      rw [hrew]
      have htri := abs_add_le
        (splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq -
          highSNRMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq σ_rec_sq ρ)
        (highSNRMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq σ_rec_sq ρ -
          cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq - g ρ)
      dsimp only [g] at htri ⊢
      linarith
    have hlow : g ρs - ε / 2 <
        sSup ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) '' Ioc 0 1) -
          cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq := by
      have hρs_mem : ρs ∈ Icc δ 1 := ⟨hδ_lt.le, hρs1⟩
      have hle_sup : splittingMutualInfoBits ρs P h σ_A_sq σ_cov_sq σ_rec_sq ≤
          sSup ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) '' Ioc 0 1) :=
        le_csSup hbdd ⟨ρs, ⟨hρs0, hρs1⟩, rfl⟩
      have hopt_near := (abs_lt.mp (hunif ρs hρs_mem)).1
      linarith
    have hhigh :
        sSup ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) '' Ioc 0 1) -
          cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq ≤ g ρs + ε / 2 := by
      have hne : ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) ''
          Ioc 0 1).Nonempty := ⟨_, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩
      have hsup_le : sSup ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) ''
          Ioc 0 1) ≤ cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq + g ρs + ε / 2 := by
        refine csSup_le hne ?_
        rintro _ ⟨ρ, hρ, rfl⟩
        by_cases hδρ : δ ≤ ρ
        · have hρIcc : ρ ∈ Icc δ 1 := ⟨hδρ, hρ.2⟩
          have hnear := (abs_lt.mp (hunif ρ hρIcc)).2
          linarith [hg_le ρ hρIcc]
        · have hρsmall : ρ ∈ Icc (0 : ℝ) δ := ⟨hρ.1.le, (not_le.mp hδρ).le⟩
          have hlt1 := hsm ρ hρsmall
          have h1_mem : (1 : ℝ) ∈ Icc δ 1 := ⟨hδ1, le_rfl⟩
          have hnear1 := (abs_lt.mp (hunif 1 h1_mem)).2
          linarith [hg_le 1 h1_mem]
      linarith
    rw [abs_lt]
    constructor <;> linarith
  exact Filter.eventually_atTop.mp hev

/-- **Exact asymptotic optimality of `optimalSplittingRatio` over $(0, 1]$**:
for $\tilde{h} \neq 0$ and positive noise variances, the gap between the exact supremum
$\sup_{\rho \in (0, 1]} \mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)$ and the exact mutual information
evaluated at the closed-form optimal ratio $\rho^*$ converges to $0$ as $P \to \infty$. -/
theorem tendsto_sSup_splittingMutualInfoBits_sub_optimal_atTop
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Tendsto
      (fun P : ℝ ↦
        sSup ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) '' Ioc 0 1) -
          splittingMutualInfoBits (optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq)
            P h σ_A_sq σ_cov_sq σ_rec_sq)
      atTop (𝓝 0) := by
  have hh_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  obtain ⟨hρs0, hρs1⟩ := optimalSplittingRatio_mem_Ioc hA hrec σ_cov_sq
  have h1 := tendsto_sSup_splittingMutualInfoBits_sub_cdMutualInfo_atTop hh hA hcov hrec
  have h2a := tendsto_splittingMutualInfoBits_sub_highSNRMutualInfo_atTop
    hh hA hcov hrec ⟨hρs0, hρs1⟩
  have h2b := tendsto_finiteSNRPerformanceGain_atTop hh_sq hA hcov hrec
  have h2 :
      Tendsto
        (fun P : ℝ ↦
          splittingMutualInfoBits (optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq)
              P h σ_A_sq σ_cov_sq σ_rec_sq -
            cdMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq)
        atTop (𝓝 (asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq)) := by
    have hadd := h2a.add h2b
    rw [zero_add] at hadd
    refine hadd.congr fun P ↦ ?_
    rw [finiteSNRPerformanceGain_def, finiteSNRPerformanceGainAt_def]
    ring
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  refine hsub.congr fun P ↦ ?_
  ring

/-! ### 2. Exact Proposition 2 (Equations (10)–(11)) and Appendix B Equation (B.3) -/

/-- Exact finite-SNR mutual information performance gain of the splitting receiver over the best
traditional benchmark ($\max\{\mathcal{I}|_{\rho=1}, \mathcal{I}|_{\rho=0}\}$), matching Section
III (line 297) and Appendix B Equation (B.3). -/
noncomputable def exactPerformanceGain
    (P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  sSup ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) '' Ioc 0 1) -
    max (splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq)
      (splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq)

/-- Definitional unfolding of `exactPerformanceGain`. -/
theorem exactPerformanceGain_def (P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    exactPerformanceGain P h σ_A_sq σ_cov_sq σ_rec_sq =
      sSup ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) '' Ioc 0 1) -
        max (splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq)
          (splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq) := by rfl

/-- Exact finite-SNR mutual information performance gain evaluated at the closed-form optimal
splitting ratio $\rho^*$. -/
noncomputable def exactPerformanceGainAtOptimal
    (P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  splittingMutualInfoBits (optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq)
      P h σ_A_sq σ_cov_sq σ_rec_sq -
    max (splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq)
      (splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq)

/-- Definitional unfolding of `exactPerformanceGainAtOptimal`. -/
theorem exactPerformanceGainAtOptimal_def (P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    exactPerformanceGainAtOptimal P h σ_A_sq σ_cov_sq σ_rec_sq =
      splittingMutualInfoBits (optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq)
          P h σ_A_sq σ_cov_sq σ_rec_sq -
        max (splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq)
          (splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq) := by rfl

/-- Exact relative mutual information performance gain $G_{\mathrm{MI}}\%$ (Section III, line 300,
and Proposition 2 Equation (11)). -/
noncomputable def exactRelativePerformanceGain
    (P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  exactPerformanceGain P h σ_A_sq σ_cov_sq σ_rec_sq /
    max (splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq)
      (splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq)

/-- Definitional unfolding of `exactRelativePerformanceGain`. -/
theorem exactRelativePerformanceGain_def (P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    exactRelativePerformanceGain P h σ_A_sq σ_cov_sq σ_rec_sq =
      exactPerformanceGain P h σ_A_sq σ_cov_sq σ_rec_sq /
        max (splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq)
          (splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq) := by rfl

/-- Exact relative mutual information performance gain evaluated at the closed-form optimal
splitting ratio $\rho^*$. -/
noncomputable def exactRelativePerformanceGainAtOptimal
    (P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  exactPerformanceGainAtOptimal P h σ_A_sq σ_cov_sq σ_rec_sq /
    max (splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq)
      (splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq)

/-- Definitional unfolding of `exactRelativePerformanceGainAtOptimal`. -/
theorem exactRelativePerformanceGainAtOptimal_def
    (P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    exactRelativePerformanceGainAtOptimal P h σ_A_sq σ_cov_sq σ_rec_sq =
      exactPerformanceGainAtOptimal P h σ_A_sq σ_cov_sq σ_rec_sq /
        max (splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq)
          (splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq) := by rfl

/-- **Eventual reduction to Appendix B Equation (B.3)**:
for $\tilde{h} \neq 0$ and positive noise variances, for all sufficiently large $P$,
`exactPerformanceGain` equals
$\sup_{\rho \in (0, 1]} \mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2) -
\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)|_{\rho = 1}$. -/
theorem eventually_exactPerformanceGain_eq_sub_one
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    ∀ᶠ P : ℝ in atTop,
      exactPerformanceGain P h σ_A_sq σ_cov_sq σ_rec_sq =
        sSup ((fun ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq) '' Ioc 0 1) -
          splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq := by
  filter_upwards [eventually_splittingMutualInfoBits_zero_lt_one hh hA hcov hrec] with P hlt
  rw [exactPerformanceGain_def, max_eq_left hlt.le]

/-- **Exact Proposition 2, Equation (10)**:
as $P \to \infty$, the exact mutual information performance gain `exactPerformanceGain` converges
to `asymptoticMIGain`. -/
theorem tendsto_exactPerformanceGain_atTop
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Tendsto
      (fun P : ℝ ↦ exactPerformanceGain P h σ_A_sq σ_cov_sq σ_rec_sq)
      atTop (𝓝 (asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq)) := by
  refine (tendsto_sSup_splittingMutualInfoBits_sub_cdMutualInfo_atTop hh hA hcov hrec).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_exactPerformanceGain_eq_sub_one hh hA hcov hrec] with P hP heq
  rw [heq, splittingMutualInfoBits_one_eq_cdMutualInfo hP hA hcov]

/-- **Exact Proposition 2, Equation (10) at $\rho^*$**:
as $P \to \infty$, `exactPerformanceGainAtOptimal` converges to `asymptoticMIGain`. -/
theorem tendsto_exactPerformanceGainAtOptimal_atTop
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Tendsto
      (fun P : ℝ ↦ exactPerformanceGainAtOptimal P h σ_A_sq σ_cov_sq σ_rec_sq)
      atTop (𝓝 (asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq)) := by
  have h1 := tendsto_exactPerformanceGain_atTop hh hA hcov hrec
  have h2 := tendsto_sSup_splittingMutualInfoBits_sub_optimal_atTop hh hA hcov hrec
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr fun P ↦ ?_
  rw [exactPerformanceGain_def, exactPerformanceGainAtOptimal_def]
  ring

/-- **Exact Proposition 2, Equation (11)**:
as $P \to \infty$, the exact relative performance gain `exactRelativePerformanceGain` converges to
$0$. -/
theorem tendsto_exactRelativePerformanceGain_atTop
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Tendsto
      (fun P : ℝ ↦ exactRelativePerformanceGain P h σ_A_sq σ_cov_sq σ_rec_sq)
      atTop (𝓝 0) := by
  have hh_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hnum := tendsto_exactPerformanceGain_atTop hh hA hcov hrec
  have hden := tendsto_inv_atTop_zero.comp (tendsto_cdMutualInfo_atTop hh_sq hA hcov)
  have hmul := hnum.mul hden
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_splittingMutualInfoBits_zero_lt_one hh hA hcov hrec] with P hP hlt
  rw [exactRelativePerformanceGain_def, max_eq_left hlt.le,
    splittingMutualInfoBits_one_eq_cdMutualInfo hP hA hcov, div_eq_mul_inv]
  rfl

/-- **Exact Proposition 2, Equation (11) at $\rho^*$**:
as $P \to \infty$, `exactRelativePerformanceGainAtOptimal` converges to $0$. -/
theorem tendsto_exactRelativePerformanceGainAtOptimal_atTop
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Tendsto
      (fun P : ℝ ↦ exactRelativePerformanceGainAtOptimal P h σ_A_sq σ_cov_sq σ_rec_sq)
      atTop (𝓝 0) := by
  have hh_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hnum := tendsto_exactPerformanceGainAtOptimal_atTop hh hA hcov hrec
  have hden := tendsto_inv_atTop_zero.comp (tendsto_cdMutualInfo_atTop hh_sq hA hcov)
  have hmul := hnum.mul hden
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_splittingMutualInfoBits_zero_lt_one hh hA hcov hrec] with P hP hlt
  rw [exactRelativePerformanceGainAtOptimal_def, max_eq_left hlt.le,
    splittingMutualInfoBits_one_eq_cdMutualInfo hP hA hcov, div_eq_mul_inv]
  rfl

end Papers.arxiv_2203_00909
