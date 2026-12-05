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

public import Papers.arxiv_2203_00909.ReceiverBenchmarks

/-!
# Asymptotic Mutual Information Performance Gain (Proposition 2, Table I, Remark 1 & Appendix B)

This module formalizes Proposition 2 (, Equations (10)–(11)), Table I, Remark 1, and Appendix B
(Equations (B.5)–(B.6)) of Yanyan Wang, Wanchun Liu,
and Xiangyun Zhou, *"Splitting Receiver with Joint Envelope and Coherent Detection"*
(`arXiv:2203.00909v1`):

1. **Noise-Variance Quantities $K, M$ and Closed-Form Asymptotic Gain $\beta$ (Proposition 2, line
   320, and Appendix B, Equations (B.5)–(B.6))**:
   - `gainParamK`, `gainParamM` (Equation (B.6), lines 452–457), and `gainBeta` (Equation (B.5),
     , line 448).
   - `upsilonRoot_sq_mul_gainParamK_div_gainParamM`, `gainBeta_eq_half_logb_asymptoticObjective`,
     and `gainBeta_pos` ($\beta > 0$ when $\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$).
2. **Proposition 2 Main Theorems, Table I Regimes, and Remark 1 (Equations (10)–(11))**:
   - `asymptoticMIGain` and `tendsto_finiteSNRPerformanceGain_atTop` (Proposition 2, Equation (10),
     ).
   - `relativePerformanceGain` and `tendsto_relativePerformanceGain_atTop` (Proposition 2, Equation
     (11), ).
   - `asymptoticMIGain_pos_iff`, `asymptoticMIGain_nonneg`,
     `optimalSplittingRatio_and_asymptoticMIGain_of_cov_eq_rec`, and `table1_analytical_regimes`.

## Main declarations

- `Papers.arxiv_2203_00909.gainParamK`, `Papers.arxiv_2203_00909.gainParamM`,
  `Papers.arxiv_2203_00909.gainBeta`,
  `Papers.arxiv_2203_00909.upsilonRoot_sq_mul_gainParamK_div_gainParamM`,
  `Papers.arxiv_2203_00909.gainBeta_pos`
- `Papers.arxiv_2203_00909.asymptoticMIGain`,
  `Papers.arxiv_2203_00909.tendsto_finiteSNRPerformanceGain_atTop`,
  `Papers.arxiv_2203_00909.relativePerformanceGain`,
  `Papers.arxiv_2203_00909.tendsto_relativePerformanceGain_atTop`
- `Papers.arxiv_2203_00909.asymptoticMIGain_pos_iff`,
  `Papers.arxiv_2203_00909.optimalSplittingRatio_and_asymptoticMIGain_of_cov_eq_rec`,
  `Papers.arxiv_2203_00909.table1_analytical_regimes`
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Noise Parameters $K, M$ and Asymptotic Gain $\beta$ (Appendix B, Eqs. (B.5)–(B.6)) -/

/-- **Appendix B, Equation (B.6)** (lines 452–454): noise-variance polynomial $K$ in Proposition 2,
$$K = (\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)^2
(\sigma_{\mathrm{cov}}^4 - 6\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{rec}}^2 +
8\sigma_{\mathrm{rec}}^4)^2
\bigl(2\sigma_{\mathrm{A}}^2\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{rec}}^2 +
2\sigma_{\mathrm{cov}}^4\sigma_{\mathrm{rec}}^2 -
4\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{rec}}^4 - \sqrt{2\Psi}\bigr).$$ -/
noncomputable def gainParamK (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  (σ_A_sq + σ_cov_sq) ^ 2 *
    (σ_cov_sq ^ 2 - 6 * σ_cov_sq * σ_rec_sq + 8 * σ_rec_sq ^ 2) ^ 2 *
    (2 * σ_A_sq * σ_cov_sq * σ_rec_sq + 2 * σ_cov_sq ^ 2 * σ_rec_sq -
      4 * σ_cov_sq * σ_rec_sq ^ 2 -
      Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq))

/-- Definitional unfolding of `gainParamK`. -/
theorem gainParamK_def (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    gainParamK σ_A_sq σ_cov_sq σ_rec_sq =
      (σ_A_sq + σ_cov_sq) ^ 2 *
        (σ_cov_sq ^ 2 - 6 * σ_cov_sq * σ_rec_sq + 8 * σ_rec_sq ^ 2) ^ 2 *
        (2 * σ_A_sq * σ_cov_sq * σ_rec_sq + 2 * σ_cov_sq ^ 2 * σ_rec_sq -
          4 * σ_cov_sq * σ_rec_sq ^ 2 -
          Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) := rfl

/-- **Appendix B, Equation (B.6)** (lines 455–457): noise-variance quantity $M$ in Proposition 2,
$$M = \bigl(\sigma_{\mathrm{A}}^2\sigma_{\mathrm{cov}}^2(\sigma_{\mathrm{cov}}^2 -
2\sigma_{\mathrm{rec}}^2) + \sigma_{\mathrm{cov}}^6 -
4\sigma_{\mathrm{cov}}^4\sigma_{\mathrm{rec}}^2 +
4\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{rec}}^4 - \sqrt{2\Psi}\bigr)
\bigl(4\sigma_{\mathrm{A}}^2\sigma_{\mathrm{rec}}^2(\sigma_{\mathrm{cov}}^2 -
2\sigma_{\mathrm{rec}}^2) + 2\sigma_{\mathrm{cov}}^4\sigma_{\mathrm{rec}}^2 -
4\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{rec}}^4 - \sqrt{2\Psi}\bigr)
\sigma_{\mathrm{cov}}^4(\sigma_{\mathrm{A}}^2 + 2\sigma_{\mathrm{rec}}^2).$$ -/
noncomputable def gainParamM (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  (σ_A_sq * σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) + σ_cov_sq ^ 3 -
      4 * σ_cov_sq ^ 2 * σ_rec_sq + 4 * σ_cov_sq * σ_rec_sq ^ 2 -
      Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) *
    (4 * σ_A_sq * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) + 2 * σ_cov_sq ^ 2 * σ_rec_sq -
      4 * σ_cov_sq * σ_rec_sq ^ 2 -
      Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) *
    σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq)

/-- Definitional unfolding of `gainParamM`. -/
theorem gainParamM_def (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    gainParamM σ_A_sq σ_cov_sq σ_rec_sq =
      (σ_A_sq * σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) + σ_cov_sq ^ 3 -
          4 * σ_cov_sq ^ 2 * σ_rec_sq + 4 * σ_cov_sq * σ_rec_sq ^ 2 -
          Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) *
        (4 * σ_A_sq * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) + 2 * σ_cov_sq ^ 2 * σ_rec_sq -
          4 * σ_cov_sq * σ_rec_sq ^ 2 -
          Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) *
        σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq) := rfl

/-- **Proposition 2 & Appendix B, Equation (B.5)** (, lines 320, 448):
asymptotic high-SNR mutual information performance gain parameter
$$\beta = \log_2(\Upsilon) + \frac{1}{2}\log_2\left(\frac{K}{M}\right).$$ -/
noncomputable def gainBeta (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  Real.logb 2 (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq) +
    2⁻¹ * Real.logb 2
      (gainParamK σ_A_sq σ_cov_sq σ_rec_sq / gainParamM σ_A_sq σ_cov_sq σ_rec_sq)

/-- Definitional unfolding of `gainBeta`. -/
theorem gainBeta_def (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    gainBeta σ_A_sq σ_cov_sq σ_rec_sq =
      Real.logb 2 (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq) +
        2⁻¹ * Real.logb 2
          (gainParamK σ_A_sq σ_cov_sq σ_rec_sq / gainParamM σ_A_sq σ_cov_sq σ_rec_sq) := rfl

/-- Exact algebraic reduction of Appendix B, Equations (B.5)–(B.6): when
$\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$, both $K$ and $M$ are strictly negative,
$K / M > 0$, and
$$\Upsilon^2 \cdot \frac{K}{M} = (\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)^2
f_\infty(\Upsilon).$$ -/
theorem upsilonRoot_sq_mul_gainParamK_div_gainParamM
    {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) (hcov4 : 4 * σ_rec_sq < σ_cov_sq) :
    gainParamK σ_A_sq σ_cov_sq σ_rec_sq < 0 ∧
      gainParamM σ_A_sq σ_cov_sq σ_rec_sq < 0 ∧
      0 < gainParamK σ_A_sq σ_cov_sq σ_rec_sq / gainParamM σ_A_sq σ_cov_sq σ_rec_sq ∧
      upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq ^ 2 *
          (gainParamK σ_A_sq σ_cov_sq σ_rec_sq / gainParamM σ_A_sq σ_cov_sq σ_rec_sq) =
        (σ_A_sq + σ_cov_sq) ^ 2 *
          asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq
            (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq) := by
  have hcov2 : 2 * σ_rec_sq < σ_cov_sq := by linarith
  have h2 : 0 < σ_cov_sq - 2 * σ_rec_sq := sub_pos.mpr hcov2
  have h4 : 0 < σ_cov_sq - 4 * σ_rec_sq := sub_pos.mpr hcov4
  have hcov : 0 < σ_cov_sq := by linarith
  have hAcov : 0 < σ_A_sq + σ_cov_sq := add_pos hA hcov
  have hPsi : 0 < discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq :=
    discriminantPsi_pos_of_two_mul_lt hA hrec hcov2
  obtain ⟨hu0, hu1⟩ := upsilonRoot_mem_Ioo hA hrec hcov4
  have h1mu : 0 < 1 - upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq := sub_pos.mpr hu1
  set Υ := upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq
  set s := Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)
  have hs : s ^ 2 = 2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq :=
    Real.sq_sqrt (by positivity)
  have hD : 0 < σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) := by positivity
  have hΥ_eq :
      σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) * Υ =
        σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) - s :=
    mul_div_cancel₀ _ hD.ne'
  have hnum_factor :
      (σ_cov_sq - 2 * σ_rec_sq) *
          (2 * σ_A_sq * σ_cov_sq * σ_rec_sq + 2 * σ_cov_sq ^ 2 * σ_rec_sq -
            4 * σ_cov_sq * σ_rec_sq ^ 2 - s) =
        -(σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) *
          (σ_cov_sq * (1 - Υ) + 2 * Υ * σ_rec_sq)) := by
    linear_combination -(σ_cov_sq - 2 * σ_rec_sq) * hΥ_eq
  have hnum_pos : 0 < σ_cov_sq * (1 - Υ) + 2 * Υ * σ_rec_sq := by positivity
  have hK3_neg :
      2 * σ_A_sq * σ_cov_sq * σ_rec_sq + 2 * σ_cov_sq ^ 2 * σ_rec_sq -
        4 * σ_cov_sq * σ_rec_sq ^ 2 - s < 0 := by
    have hprod_neg :
        (σ_cov_sq - 2 * σ_rec_sq) *
          (2 * σ_A_sq * σ_cov_sq * σ_rec_sq + 2 * σ_cov_sq ^ 2 * σ_rec_sq -
            4 * σ_cov_sq * σ_rec_sq ^ 2 - s) < 0 := by
      rw [hnum_factor]
      have hpos :
          0 < σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) *
            (σ_cov_sq * (1 - Υ) + 2 * Υ * σ_rec_sq) := mul_pos hD hnum_pos
      linarith
    by_contra! hnonneg
    linarith [mul_nonneg h2.le hnonneg]
  have hK_neg : gainParamK σ_A_sq σ_cov_sq σ_rec_sq < 0 := by
    rw [gainParamK_def]
    have hq_pos : 0 < (σ_cov_sq ^ 2 - 6 * σ_cov_sq * σ_rec_sq + 8 * σ_rec_sq ^ 2) ^ 2 := by
      have hq_eq :
          σ_cov_sq ^ 2 - 6 * σ_cov_sq * σ_rec_sq + 8 * σ_rec_sq ^ 2 =
            (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) := by ring
      rw [hq_eq]
      positivity
    exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hAcov) hq_pos) hK3_neg
  have hM1_eq :
      σ_A_sq * σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) + σ_cov_sq ^ 3 -
          4 * σ_cov_sq ^ 2 * σ_rec_sq + 4 * σ_cov_sq * σ_rec_sq ^ 2 - s =
        (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) * (Υ * σ_A_sq + σ_cov_sq) := by
    linear_combination -hΥ_eq
  have hM23_eq :
      (4 * σ_A_sq * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) + 2 * σ_cov_sq ^ 2 * σ_rec_sq -
          4 * σ_cov_sq * σ_rec_sq ^ 2 - s) *
        σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq) =
      -(σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) ^ 2 * Υ *
        (2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) +
          2 * σ_rec_sq * σ_cov_sq)) := by
    have hstep1 :
        (σ_cov_sq - 4 * σ_rec_sq) *
            (2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) +
              2 * σ_rec_sq * σ_cov_sq) =
          s - 2 * σ_rec_sq * σ_cov_sq * (σ_A_sq + 2 * σ_rec_sq) := by
      have hmul :
          (σ_cov_sq - 2 * σ_rec_sq) *
            ((σ_cov_sq - 4 * σ_rec_sq) *
              (2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) +
                2 * σ_rec_sq * σ_cov_sq) -
              (s - 2 * σ_rec_sq * σ_cov_sq * (σ_A_sq + 2 * σ_rec_sq))) = 0 := by
        linear_combination -(σ_cov_sq - 2 * σ_rec_sq) * hΥ_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2.ne')
    calc
      (4 * σ_A_sq * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) + 2 * σ_cov_sq ^ 2 * σ_rec_sq -
            4 * σ_cov_sq * σ_rec_sq ^ 2 - s) *
          σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq)
        = (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) - s) *
            (2 * σ_rec_sq * σ_cov_sq * (σ_A_sq + 2 * σ_rec_sq) - s) +
            (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq - s ^ 2) := by
          rw [discriminantPsi_def]
          ring
      _ = -(σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) ^ 2 * Υ *
            (2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) +
              2 * σ_rec_sq * σ_cov_sq)) := by
          rw [hs, sub_self, add_zero]
          linear_combination
            -(2 * σ_rec_sq * σ_cov_sq * (σ_A_sq + 2 * σ_rec_sq) - s) * hΥ_eq +
              (σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) * Υ) * hstep1
  have hden1_pos : 0 < Υ * σ_A_sq + σ_cov_sq := by positivity
  have hden2_pos :
      0 < 2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) + 2 * σ_rec_sq * σ_cov_sq := by
    positivity
  have hM_eq :
      gainParamM σ_A_sq σ_cov_sq σ_rec_sq =
        -(σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 * (σ_cov_sq - 4 * σ_rec_sq) ^ 3 * Υ *
          (Υ * σ_A_sq + σ_cov_sq) *
          (2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) +
            2 * σ_rec_sq * σ_cov_sq)) := by
    calc
      gainParamM σ_A_sq σ_cov_sq σ_rec_sq
        = (σ_A_sq * σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) + σ_cov_sq ^ 3 -
              4 * σ_cov_sq ^ 2 * σ_rec_sq + 4 * σ_cov_sq * σ_rec_sq ^ 2 - s) *
            ((4 * σ_A_sq * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) +
                2 * σ_cov_sq ^ 2 * σ_rec_sq - 4 * σ_cov_sq * σ_rec_sq ^ 2 - s) *
              σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq)) := by
          rw [gainParamM_def]
          ring
      _ = -(σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 * (σ_cov_sq - 4 * σ_rec_sq) ^ 3 * Υ *
            (Υ * σ_A_sq + σ_cov_sq) *
            (2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) +
              2 * σ_rec_sq * σ_cov_sq)) := by
          rw [hM1_eq, hM23_eq]
          ring
  have hM_neg : gainParamM σ_A_sq σ_cov_sq σ_rec_sq < 0 := by
    rw [hM_eq]
    have hpos :
        0 < σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 * (σ_cov_sq - 4 * σ_rec_sq) ^ 3 * Υ *
          (Υ * σ_A_sq + σ_cov_sq) *
          (2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) +
            2 * σ_rec_sq * σ_cov_sq) := by positivity
    linarith
  have hK_eq :
      gainParamK σ_A_sq σ_cov_sq σ_rec_sq =
        -((σ_A_sq + σ_cov_sq) ^ 2 * σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 *
          (σ_cov_sq - 4 * σ_rec_sq) ^ 3 * (σ_cov_sq * (1 - Υ) + 2 * Υ * σ_rec_sq)) := by
    have hmul :
        (σ_cov_sq - 2 * σ_rec_sq) * gainParamK σ_A_sq σ_cov_sq σ_rec_sq =
          (σ_cov_sq - 2 * σ_rec_sq) *
            (-((σ_A_sq + σ_cov_sq) ^ 2 * σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 *
              (σ_cov_sq - 4 * σ_rec_sq) ^ 3 * (σ_cov_sq * (1 - Υ) + 2 * Υ * σ_rec_sq))) := by
      calc
        (σ_cov_sq - 2 * σ_rec_sq) * gainParamK σ_A_sq σ_cov_sq σ_rec_sq
          = (σ_A_sq + σ_cov_sq) ^ 2 *
              (σ_cov_sq ^ 2 - 6 * σ_cov_sq * σ_rec_sq + 8 * σ_rec_sq ^ 2) ^ 2 *
              ((σ_cov_sq - 2 * σ_rec_sq) *
                (2 * σ_A_sq * σ_cov_sq * σ_rec_sq + 2 * σ_cov_sq ^ 2 * σ_rec_sq -
                  4 * σ_cov_sq * σ_rec_sq ^ 2 - s)) := by
            rw [gainParamK_def]
            ring
        _ = (σ_cov_sq - 2 * σ_rec_sq) *
              (-((σ_A_sq + σ_cov_sq) ^ 2 * σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 *
                (σ_cov_sq - 4 * σ_rec_sq) ^ 3 * (σ_cov_sq * (1 - Υ) + 2 * Υ * σ_rec_sq))) := by
            rw [hnum_factor]
            ring
    exact mul_left_cancel₀ h2.ne' hmul
  refine ⟨hK_neg, hM_neg, div_pos_of_neg_of_neg hK_neg hM_neg, ?_⟩
  rw [hK_eq, hM_eq, asymptoticObjective_def]
  have hcommon_ne :
      σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 * (σ_cov_sq - 4 * σ_rec_sq) ^ 3 ≠ 0 := by
    positivity
  have hΥ_ne : Υ ≠ 0 := hu0.ne'
  have hden_ne :
      (Υ * σ_A_sq + σ_cov_sq) *
        (2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) +
          2 * σ_rec_sq * σ_cov_sq) ≠ 0 :=
    mul_ne_zero hden1_pos.ne' hden2_pos.ne'
  have hquot :
      -((σ_A_sq + σ_cov_sq) ^ 2 * σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 *
          (σ_cov_sq - 4 * σ_rec_sq) ^ 3 * (σ_cov_sq * (1 - Υ) + 2 * Υ * σ_rec_sq)) /
        -(σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 * (σ_cov_sq - 4 * σ_rec_sq) ^ 3 * Υ *
          (Υ * σ_A_sq + σ_cov_sq) *
          (2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) +
            2 * σ_rec_sq * σ_cov_sq)) =
      ((σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 * (σ_cov_sq - 4 * σ_rec_sq) ^ 3) *
        ((σ_A_sq + σ_cov_sq) ^ 2 * (σ_cov_sq * (1 - Υ) + 2 * Υ * σ_rec_sq))) /
      ((σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) ^ 2 * (σ_cov_sq - 4 * σ_rec_sq) ^ 3) *
        (Υ * ((Υ * σ_A_sq + σ_cov_sq) *
          (2 * σ_rec_sq * σ_A_sq * Υ + σ_cov_sq * σ_A_sq * (1 - Υ) +
            2 * σ_rec_sq * σ_cov_sq)))) := by
    rw [neg_div_neg_eq]
    congr 1 <;> ring
  rw [hquot, mul_div_mul_left _ _ hcommon_ne]
  field_simp [hΥ_ne, hden_ne]

/-- When $\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$, the closed-form gain parameter
$\beta = \log_2(\Upsilon) + \frac{1}{2}\log_2(K / M)$ equals
$\frac{1}{2}\log_2\bigl((\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)^2
f_\infty(\Upsilon)\bigr)$. -/
theorem gainBeta_eq_half_logb_asymptoticObjective
    {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) (hcov4 : 4 * σ_rec_sq < σ_cov_sq) :
    gainBeta σ_A_sq σ_cov_sq σ_rec_sq =
      2⁻¹ * Real.logb 2
        ((σ_A_sq + σ_cov_sq) ^ 2 *
          asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq
            (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq)) := by
  obtain ⟨hu0, _⟩ := upsilonRoot_mem_Ioo hA hrec hcov4
  obtain ⟨_, _, hKM_pos, hKM_eq⟩ :=
    upsilonRoot_sq_mul_gainParamK_div_gainParamM hA hrec hcov4
  rw [gainBeta_def, ← hKM_eq]
  have hlog_sq :
      Real.logb 2 (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq) =
        2⁻¹ * Real.logb 2 (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq ^ 2) := by
    rw [Real.logb_pow, Nat.cast_ofNat]
    ring
  rw [hlog_sq, ← mul_add, ← Real.logb_mul (sq_pos_of_pos hu0).ne' hKM_pos.ne']

/-- **Strict positivity of $\beta$ (Proposition 2, line 320, & Appendix B, lines 464–465)**:
when $\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$, $\beta > 0$. -/
theorem gainBeta_pos {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) (hcov4 : 4 * σ_rec_sq < σ_cov_sq) :
    0 < gainBeta σ_A_sq σ_cov_sq σ_rec_sq := by
  have hcov : 0 < σ_cov_sq := by linarith
  have hAcov : 0 < σ_A_sq + σ_cov_sq := add_pos hA hcov
  obtain ⟨hu0, hu1⟩ := upsilonRoot_mem_Ioo hA hrec hcov4
  have h1_ne : (1 : ℝ) ≠ optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq := by
    rw [optimalSplittingRatio_of_gt hcov4]
    exact hu1.ne'
  have hlt :=
    asymptoticObjective_lt_optimalSplittingRatio hA hcov hrec zero_le_one le_rfl h1_ne
  rw [optimalSplittingRatio_of_gt hcov4, asymptoticObjective_one hrec.ne'] at hlt
  have hone_lt :
      1 < (σ_A_sq + σ_cov_sq) ^ 2 *
        asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq
          (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq) := by
    have hmul := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hAcov)
    rwa [mul_inv_cancel₀ (sq_pos_of_pos hAcov).ne'] at hmul
  rw [gainBeta_eq_half_logb_asymptoticObjective hA hrec hcov4]
  exact mul_pos (by norm_num) (Real.logb_pos one_lt_two hone_lt)

/-! ### 2. Proposition 2 Main Theorems, Table I Regimes, and Remark 1 -/

/-- **Equation (10)** (, Proposition 2, lines 307–311): asymptotic high-SNR
mutual information performance gain of the ED-CD splitting receiver at the optimal splitting ratio,
$$\lim_{P \to \infty} G_{\mathrm{MI}} =
\begin{cases} \beta, & \sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2, \\
0, & \text{else}. \end{cases}$$ -/
noncomputable def asymptoticMIGain (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  if 4 * σ_rec_sq < σ_cov_sq then gainBeta σ_A_sq σ_cov_sq σ_rec_sq else 0

/-- Definitional unfolding of `asymptoticMIGain`. -/
theorem asymptoticMIGain_def (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq =
      if 4 * σ_rec_sq < σ_cov_sq then gainBeta σ_A_sq σ_cov_sq σ_rec_sq else 0 := rfl

/-- When $\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$, `asymptoticMIGain` equals $\beta$.
-/
@[simp, grind =]
theorem asymptoticMIGain_of_gt {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (h : 4 * σ_rec_sq < σ_cov_sq) :
    asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq = gainBeta σ_A_sq σ_cov_sq σ_rec_sq := by
  simp [asymptoticMIGain_def, h]

/-- When $\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2$, `asymptoticMIGain` equals $0$. -/
@[simp, grind =]
theorem asymptoticMIGain_of_le {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (h : σ_cov_sq ≤ 4 * σ_rec_sq) :
    asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq = 0 := by
  simp [asymptoticMIGain_def, not_lt.mpr h]

/-- **Proposition 2, Equation (10)** (, , lines
305–313): as $P \to \infty$, the mutual information performance gain $G_{\mathrm{MI}}(P)$ at the
optimal splitting ratio $\rho^*$ converges to `asymptoticMIGain`. -/
theorem tendsto_finiteSNRPerformanceGain_atTop
    {h_sq σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Tendsto
      (fun P : ℝ ↦ finiteSNRPerformanceGain P h_sq σ_A_sq σ_cov_sq σ_rec_sq)
      atTop
      (𝓝 (asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq)) := by
  obtain ⟨hρ0, hρ1⟩ := optimalSplittingRatio_mem_Ioc hA hrec σ_cov_sq
  have hlim :=
    tendsto_finiteSNRPerformanceGainAt_atTop hh hA hcov hrec hρ0 hρ1
  have hval :
      2⁻¹ * Real.logb 2
          ((σ_A_sq + σ_cov_sq) ^ 2 *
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
  rwa [← hval]

/-- Relative (percentage) mutual information performance gain $G_{\mathrm{MI}}\%$ (Section III,
line 300, and Proposition 2, Equation (11), , line 317), defined as the
ratio $G_{\mathrm{MI}}(P) / \mathcal{I}_{\mathrm{CD}}(P)$. -/
noncomputable def relativePerformanceGain
    (P h_sq σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  finiteSNRPerformanceGain P h_sq σ_A_sq σ_cov_sq σ_rec_sq /
    cdMutualInfo P h_sq σ_A_sq σ_cov_sq

/-- Definitional unfolding of `relativePerformanceGain`. -/
theorem relativePerformanceGain_def
    (P h_sq σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    relativePerformanceGain P h_sq σ_A_sq σ_cov_sq σ_rec_sq =
      finiteSNRPerformanceGain P h_sq σ_A_sq σ_cov_sq σ_rec_sq /
        cdMutualInfo P h_sq σ_A_sq σ_cov_sq := rfl

/-- **Proposition 2, Equation (11)** (, , line
317): in the high-SNR limit $P \to \infty$, the relative performance gain $G_{\mathrm{MI}}\%(P)$
converges to $0$. -/
theorem tendsto_relativePerformanceGain_atTop
    {h_sq σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Tendsto
      (fun P : ℝ ↦ relativePerformanceGain P h_sq σ_A_sq σ_cov_sq σ_rec_sq)
      atTop (𝓝 0) := by
  have hnum := tendsto_finiteSNRPerformanceGain_atTop hh hA hcov hrec
  have hden := tendsto_inv_atTop_zero.comp (tendsto_cdMutualInfo_atTop hh hA hcov)
  have hmul := hnum.mul hden
  rw [mul_zero] at hmul
  refine hmul.congr fun P ↦ ?_
  simp [relativePerformanceGain_def, div_eq_mul_inv]

/-- **Necessary and sufficient condition for positive high-SNR performance gain (Proposition 2 &
Section III, line 331)**:
for $\sigma_{\mathrm{A}}^2 > 0$, $\sigma_{\mathrm{cov}}^2 > 0$, $\sigma_{\mathrm{rec}}^2 > 0$, the
asymptotic performance gain is strictly positive if and only if
$\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$ (equivalently, $\rho^* < 1$). -/
theorem asymptoticMIGain_pos_iff {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) :
    0 < asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq ↔ 4 * σ_rec_sq < σ_cov_sq := by
  constructor
  · intro hpos
    by_contra hnot
    rw [asymptoticMIGain_of_le (not_lt.mp hnot)] at hpos
    exact lt_irrefl 0 hpos
  · intro h4
    rw [asymptoticMIGain_of_gt h4]
    exact gainBeta_pos hA hrec h4

/-- For all positive noise variances, `asymptoticMIGain` is nonnegative. -/
theorem asymptoticMIGain_nonneg {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) :
    0 ≤ asymptoticMIGain σ_A_sq σ_cov_sq σ_rec_sq := by
  by_cases h4 : 4 * σ_rec_sq < σ_cov_sq
  · exact ((asymptoticMIGain_pos_iff hA hrec).mpr h4).le
  · rw [asymptoticMIGain_of_le (not_lt.mp h4)]

/-- **Equal conversion and rectifier noise variances yield $\rho^* = 1$ and zero asymptotic gain**
(Section III, Table I Rows 1 and 5, line 331): when $\sigma_{\mathrm{cov}}^2 =
\sigma_{\mathrm{rec}}^2 > 0$, $\rho^* = 1$ and $\lim_{P \to \infty} G_{\mathrm{MI}} = 0$. -/
theorem optimalSplittingRatio_and_asymptoticMIGain_of_cov_eq_rec
    {σ_A_sq σ_sq : ℝ} (hσ : 0 < σ_sq) :
    optimalSplittingRatio σ_A_sq σ_sq σ_sq = 1 ∧
      asymptoticMIGain σ_A_sq σ_sq σ_sq = 0 := by
  have hle : σ_sq ≤ 4 * σ_sq := by linarith
  exact ⟨optimalSplittingRatio_of_le hle, asymptoticMIGain_of_le hle⟩

/-- **Analytical $P \to \infty$ verification for all eight noise-condition rows of Table I**
(, lines 264–289):
- Rows 1 and 5 ($\sigma_{\mathrm{A}}^2 \in \{0.01, 1\}$, $\sigma_{\mathrm{cov}}^2 = 1$,
  $\sigma_{\mathrm{rec}}^2 = 1$): $\rho^* = 1$ and $G_{\mathrm{MI}} = 0$.
- Rows 2–4 and 6–8 ($\sigma_{\mathrm{A}}^2 \in \{0.01, 1\}$, $\sigma_{\mathrm{cov}}^2 = 1$,
  $\sigma_{\mathrm{rec}}^2 \in \{0.1, 0.01, 0.001\}$): $\rho^* \in (0, 1)$ and
  $G_{\mathrm{MI}} > 0$. -/
theorem table1_analytical_regimes :
    (optimalSplittingRatio (1 / 100) 1 1 = 1 ∧ asymptoticMIGain (1 / 100) 1 1 = 0) ∧
      (optimalSplittingRatio 1 1 1 = 1 ∧ asymptoticMIGain 1 1 1 = 0) ∧
      (∀ σ_A_sq ∈ ({(1 / 100 : ℝ), 1} : Set ℝ),
        ∀ σ_rec_sq ∈ ({(1 / 10 : ℝ), 1 / 100, 1 / 1000} : Set ℝ),
          optimalSplittingRatio σ_A_sq 1 σ_rec_sq ∈ Ioo 0 1 ∧
            0 < asymptoticMIGain σ_A_sq 1 σ_rec_sq) := by
  refine ⟨optimalSplittingRatio_and_asymptoticMIGain_of_cov_eq_rec zero_lt_one,
    optimalSplittingRatio_and_asymptoticMIGain_of_cov_eq_rec zero_lt_one, ?_⟩
  intro σ_A_sq hA_mem σ_rec_sq hrec_mem
  have hA : 0 < σ_A_sq := by
    rcases hA_mem with rfl | rfl <;> norm_num
  have hrec : 0 < σ_rec_sq ∧ 4 * σ_rec_sq < 1 := by
    rcases hrec_mem with rfl | rfl | rfl <;> norm_num
  rw [optimalSplittingRatio_of_gt hrec.2]
  exact ⟨upsilonRoot_mem_Ioo hA hrec.1 hrec.2,
    (asymptoticMIGain_pos_iff hA hrec.1).mpr hrec.2⟩

end Papers.arxiv_2203_00909
