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

public import Mathlib.Analysis.Calculus.MeanValue
public import Papers.arxiv_2203_00909.HighSNRApprox

/-!
# High-SNR Optimal Splitting Ratio $\rho^*$ and Root Analysis (Proposition 1 & Appendix A)

This module formalizes the second part of Proposition 1 (, Equations
(8)–(9)) and Appendix A (Equations (A.6)–(A.7), lines 394–412) of Yanyan Wang, Wanchun Liu, and
Xiangyun Zhou, *"Splitting Receiver with Joint Envelope and Coherent Detection"*
(`arXiv:2203.00909v1`):

1. **Discriminant $\Psi$, Roots $\Upsilon, \Phi$, and Optimal Splitting Ratio $\rho^*$ (Proposition
   1, Equations (8)–(9), and Appendix A, Equations (A.6)–(A.7))**:
   - `discriminantPsi`, `upsilonRoot` (Equation (9) / (A.6)), `phiRoot` (Equation (A.7)), and
     `optimalSplittingRatio` (Equation (8)).
   - Exact root verifications `highSNRNumerator_upsilonRoot` and `highSNRNumerator_phiRoot`.
2. **Complete Regime Classification and Global Optimality on $(0, 1]$ (Appendix A, lines 394–412)**:
   - Bernstein decomposition `normalizedNumeratorQuad_eq_bernstein` and strict positivity on
     $[0, 1)$ whenever $\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2$.
   - Boundary and intermediate regime analysis for
     $\sigma_{\mathrm{cov}}^2 = 4\sigma_{\mathrm{rec}}^2$,
     $\sigma_{\mathrm{cov}}^2 = 2\sigma_{\mathrm{rec}}^2$,
     $\sigma_{\mathrm{cov}}^2 < 2\sigma_{\mathrm{rec}}^2$, and
     $2\sigma_{\mathrm{rec}}^2 < \sigma_{\mathrm{cov}}^2 < 4\sigma_{\mathrm{rec}}^2$.
   - Strict interior root bounds $0 < \Upsilon < 1 < \Phi$ when
     $\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$
     (`upsilonRoot_mem_Ioo_and_one_lt_phiRoot`).
   - `asymptoticObjective`, `hasDerivAt_asymptoticObjective`,
     `asymptoticObjective_lt_optimalSplittingRatio`, and
     `isMaxOn_asymptoticObjective_optimalSplittingRatio`.

## Main declarations

- `Papers.arxiv_2203_00909.discriminantPsi`, `Papers.arxiv_2203_00909.upsilonRoot`,
  `Papers.arxiv_2203_00909.phiRoot`, `Papers.arxiv_2203_00909.optimalSplittingRatio`
- `Papers.arxiv_2203_00909.highSNRNumerator_upsilonRoot`,
  `Papers.arxiv_2203_00909.highSNRNumerator_phiRoot`
- `Papers.arxiv_2203_00909.normalizedNumeratorQuad_eq_bernstein`,
  `Papers.arxiv_2203_00909.normalizedNumeratorQuad_pos_of_le_four_mul`
- `Papers.arxiv_2203_00909.upsilonRoot_mem_Ioo_and_one_lt_phiRoot`,
  `Papers.arxiv_2203_00909.upsilonRoot_mem_Ioo`,
  `Papers.arxiv_2203_00909.optimalSplittingRatio_mem_Ioc`
- `Papers.arxiv_2203_00909.asymptoticObjective`,
  `Papers.arxiv_2203_00909.asymptoticObjective_lt_optimalSplittingRatio`,
  `Papers.arxiv_2203_00909.isMaxOn_asymptoticObjective_optimalSplittingRatio`
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Discriminant $\Psi$, Roots $\Upsilon, \Phi$, and Optimal Splitting Ratio $\rho^*$ -/

/-- Discriminant quantity $\Psi$ in Proposition 1 (line 239) and Appendix A (line 408):
$$\Psi = \sigma_{\mathrm{cov}}^4(\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
(\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
\sigma_{\mathrm{rec}}^2(\sigma_{\mathrm{A}}^2 + 2\sigma_{\mathrm{rec}}^2).$$ -/
def discriminantPsi (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  σ_cov_sq ^ 2 * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + σ_cov_sq - 2 * σ_rec_sq) *
    σ_rec_sq * (σ_A_sq + 2 * σ_rec_sq)

/-- Definitional unfolding of `discriminantPsi`. -/
theorem discriminantPsi_def (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq =
      σ_cov_sq ^ 2 * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + σ_cov_sq - 2 * σ_rec_sq) *
        σ_rec_sq * (σ_A_sq + 2 * σ_rec_sq) := rfl

/-- When $\sigma_{\mathrm{A}}^2 > 0$, $\sigma_{\mathrm{rec}}^2 > 0$, and
$\sigma_{\mathrm{cov}}^2 > 2\sigma_{\mathrm{rec}}^2$, $\Psi > 0$. -/
theorem discriminantPsi_pos_of_two_mul_lt {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) (hcov : 2 * σ_rec_sq < σ_cov_sq) :
    0 < discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq := by
  rw [discriminantPsi_def]
  have h1 : 0 < σ_cov_sq - 2 * σ_rec_sq := sub_pos.mpr hcov
  have h2 : 0 < σ_cov_sq := by linarith
  have h3 : 0 < σ_A_sq + σ_cov_sq - 2 * σ_rec_sq := by linarith
  positivity

/-- **Equation (9) & Equation (A.6)**:
root $\Upsilon$ of the high-SNR stationarity equation $f'_{\mathrm{num}}(\rho) = 0$,
$$\Upsilon = \frac{\sigma_{\mathrm{cov}}^2(\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
(\sigma_{\mathrm{A}}^2 + 2\sigma_{\mathrm{rec}}^2) - \sqrt{2\Psi}}{\sigma_{\mathrm{A}}^2
(\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
(\sigma_{\mathrm{cov}}^2 - 4\sigma_{\mathrm{rec}}^2)}.$$ -/
noncomputable def upsilonRoot (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
      Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) /
    (σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq))

/-- Definitional unfolding of `upsilonRoot`. -/
theorem upsilonRoot_def (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq =
      (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
          Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) /
        (σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq)) := rfl

/-- **Equation (A.7)** (, Appendix A, line 405): companion root $\Phi$ of
$f'_{\mathrm{num}}(\rho) = 0$,
$$\Phi = \frac{\sigma_{\mathrm{cov}}^2(\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
(\sigma_{\mathrm{A}}^2 + 2\sigma_{\mathrm{rec}}^2) + \sqrt{2\Psi}}{\sigma_{\mathrm{A}}^2
(\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
(\sigma_{\mathrm{cov}}^2 - 4\sigma_{\mathrm{rec}}^2)}.$$ -/
noncomputable def phiRoot (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) +
      Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) /
    (σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq))

/-- Definitional unfolding of `phiRoot`. -/
theorem phiRoot_def (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    phiRoot σ_A_sq σ_cov_sq σ_rec_sq =
      (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) +
          Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) /
        (σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq)) := rfl

/-- **Equation (8)** (, Proposition 1, lines 228–232): optimal splitting
ratio $\rho^*$ in the high-SNR regime,
$$\rho^* = \begin{cases} \Upsilon, & \sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2, \\
1, & \text{else}. \end{cases}$$ -/
noncomputable def optimalSplittingRatio (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  if 4 * σ_rec_sq < σ_cov_sq then upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq else 1

/-- Definitional unfolding of `optimalSplittingRatio`. -/
theorem optimalSplittingRatio_def (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq =
      if 4 * σ_rec_sq < σ_cov_sq then upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq else 1 := rfl

/-- When $\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$, $\rho^* = \Upsilon$. -/
@[simp, grind =]
theorem optimalSplittingRatio_of_gt {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (h : 4 * σ_rec_sq < σ_cov_sq) :
    optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq = upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq := by
  simp [optimalSplittingRatio_def, h]

/-- When $\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2$, $\rho^* = 1$. -/
@[simp, grind =]
theorem optimalSplittingRatio_of_le {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (h : σ_cov_sq ≤ 4 * σ_rec_sq) :
    optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq = 1 := by
  simp [optimalSplittingRatio_def, not_lt.mpr h]

private theorem quad_eval_sub_div {D N C s : ℝ} (hD : D ≠ 0) :
    D * ((N - s) / D) ^ 2 - 2 * N * ((N - s) / D) + C =
      (s ^ 2 - (N ^ 2 - C * D)) / D := by
  field_simp [hD]
  ring

private theorem quad_eval_add_div {D N C s : ℝ} (hD : D ≠ 0) :
    D * ((N + s) / D) ^ 2 - 2 * N * ((N + s) / D) + C =
      (s ^ 2 - (N ^ 2 - C * D)) / D := by
  field_simp [hD]
  ring

private theorem quad_factor_div {D N C s ρ : ℝ} (hD : D ≠ 0) :
    D * (ρ - (N - s) / D) * (ρ - (N + s) / D) =
      D * ρ ^ 2 - 2 * N * ρ + C + ((N ^ 2 - C * D) - s ^ 2) / D := by
  field_simp [hD]
  ring

private theorem two_mul_discriminantPsi_eq (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq)) ^ 2 -
        σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq) *
          (σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq)) =
      2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq := by
  rw [discriminantPsi_def]
  ring

/-- **Root verification for $\Upsilon$** (Appendix A, Equation (A.6)):
when $\sigma_{\mathrm{A}}^2 \neq 0$, $(\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
(\sigma_{\mathrm{cov}}^2 - 4\sigma_{\mathrm{rec}}^2) \neq 0$, and $\Psi \ge 0$, $\Upsilon$ is a
root of `normalizedNumeratorQuad` (and hence of $f'_{\mathrm{num}}(\rho) = 0$). -/
theorem normalizedNumeratorQuad_upsilonRoot {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : σ_A_sq ≠ 0)
    (hquad : (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) ≠ 0)
    (hPsi : 0 ≤ discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) :
    normalizedNumeratorQuad σ_A_sq σ_cov_sq σ_rec_sq
        (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq) = 0 := by
  have hden : σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero hA hquad
  have hs :
      Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) ^ 2 =
        2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hPsi)
  rw [normalizedNumeratorQuad_def, upsilonRoot_def]
  have hstep :=
    quad_eval_sub_div (N := σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq))
      (C := σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq))
      (s := Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) hden
  have hlin :
      2 * σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) =
        2 * (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq)) := by ring
  rw [hlin, hstep, two_mul_discriminantPsi_eq, hs, sub_self, zero_div]

/-- $\Upsilon$ is a root of $f'_{\mathrm{num}}(\rho) = 0$ (Appendix A, Equation (A.6)). -/
theorem highSNRNumerator_upsilonRoot (P : ℝ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : σ_A_sq ≠ 0)
    (hquad : (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) ≠ 0)
    (hPsi : 0 ≤ discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) :
    highSNRNumerator P σ_A_sq σ_cov_sq σ_rec_sq
        (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq) = 0 := by
  rw [highSNRNumerator_eq_mul_normalizedNumeratorQuad,
    normalizedNumeratorQuad_upsilonRoot hA hquad hPsi, mul_zero]

/-- **Root verification for $\Phi$** (Appendix A, Equation (A.7)):
when $\sigma_{\mathrm{A}}^2 \neq 0$, $(\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
(\sigma_{\mathrm{cov}}^2 - 4\sigma_{\mathrm{rec}}^2) \neq 0$, and $\Psi \ge 0$, $\Phi$ is a root of
`normalizedNumeratorQuad` (and hence of $f'_{\mathrm{num}}(\rho) = 0$). -/
theorem normalizedNumeratorQuad_phiRoot {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : σ_A_sq ≠ 0)
    (hquad : (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) ≠ 0)
    (hPsi : 0 ≤ discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) :
    normalizedNumeratorQuad σ_A_sq σ_cov_sq σ_rec_sq
        (phiRoot σ_A_sq σ_cov_sq σ_rec_sq) = 0 := by
  have hden : σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero hA hquad
  have hs :
      Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) ^ 2 =
        2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hPsi)
  rw [normalizedNumeratorQuad_def, phiRoot_def]
  have hstep :=
    quad_eval_add_div (N := σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq))
      (C := σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq))
      (s := Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq)) hden
  have hlin :
      2 * σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) =
        2 * (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq)) := by ring
  rw [hlin, hstep, two_mul_discriminantPsi_eq, hs, sub_self, zero_div]

/-- $\Phi$ is a root of $f'_{\mathrm{num}}(\rho) = 0$ (Appendix A, Equation (A.7)). -/
theorem highSNRNumerator_phiRoot (P : ℝ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : σ_A_sq ≠ 0)
    (hquad : (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) ≠ 0)
    (hPsi : 0 ≤ discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) :
    highSNRNumerator P σ_A_sq σ_cov_sq σ_rec_sq
        (phiRoot σ_A_sq σ_cov_sq σ_rec_sq) = 0 := by
  rw [highSNRNumerator_eq_mul_normalizedNumeratorQuad,
    normalizedNumeratorQuad_phiRoot hA hquad hPsi, mul_zero]

/-! ### 2. Complete Regime Classification and Global Optimality on $(0, 1]$ -/

/-- **Bernstein decomposition of `normalizedNumeratorQuad` on $[0, 1]$**:
$$Q(\rho) = (1 - \rho)^2 \sigma_{\mathrm{cov}}^4(\sigma_{\mathrm{A}}^2 + 2\sigma_{\mathrm{rec}}^2)
+ 4\rho(1 - \rho)\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{rec}}^2
(\sigma_{\mathrm{A}}^2 + 2\sigma_{\mathrm{rec}}^2) +
2\rho^2\sigma_{\mathrm{rec}}^2(\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)
(4\sigma_{\mathrm{rec}}^2 - \sigma_{\mathrm{cov}}^2).$$ -/
theorem normalizedNumeratorQuad_eq_bernstein (σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    normalizedNumeratorQuad σ_A_sq σ_cov_sq σ_rec_sq ρ =
      (1 - ρ) ^ 2 * (σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq)) +
        4 * ρ * (1 - ρ) * (σ_cov_sq * σ_rec_sq * (σ_A_sq + 2 * σ_rec_sq)) +
        2 * ρ ^ 2 * σ_rec_sq * (σ_A_sq + σ_cov_sq) * (4 * σ_rec_sq - σ_cov_sq) := by
  rw [normalizedNumeratorQuad_def]
  ring

/-- When $\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2$, `normalizedNumeratorQuad` is
strictly positive for every $\rho \in [0, 1)$. -/
theorem normalizedNumeratorQuad_pos_of_le_four_mul
    {σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hle : σ_cov_sq ≤ 4 * σ_rec_sq) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 < normalizedNumeratorQuad σ_A_sq σ_cov_sq σ_rec_sq ρ := by
  rw [normalizedNumeratorQuad_eq_bernstein]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h4 : 0 ≤ 4 * σ_rec_sq - σ_cov_sq := sub_nonneg.mpr hle
  have hterm1 : 0 < (1 - ρ) ^ 2 * (σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq)) := by positivity
  have hterm2 : 0 ≤ 4 * ρ * (1 - ρ) * (σ_cov_sq * σ_rec_sq * (σ_A_sq + 2 * σ_rec_sq)) := by
    positivity
  have hterm3 : 0 ≤ 2 * ρ ^ 2 * σ_rec_sq * (σ_A_sq + σ_cov_sq) * (4 * σ_rec_sq - σ_cov_sq) := by
    positivity
  linarith

/-- In the boundary case $\sigma_{\mathrm{cov}}^2 = 4\sigma_{\mathrm{rec}}^2$ (Appendix A,
lines 394–396), $Q(\rho) = 0 \iff \rho = 1$. -/
theorem normalizedNumeratorQuad_eq_zero_iff_of_eq_four_mul
    {σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) (hcov : σ_cov_sq = 4 * σ_rec_sq) :
    normalizedNumeratorQuad σ_A_sq σ_cov_sq σ_rec_sq ρ = 0 ↔ ρ = 1 := by
  have hlin :
      normalizedNumeratorQuad σ_A_sq σ_cov_sq σ_rec_sq ρ =
        16 * σ_rec_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq) * (1 - ρ) := by
    rw [normalizedNumeratorQuad_def, hcov]
    ring
  rw [hlin, mul_eq_zero]
  have hpos : 16 * σ_rec_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq) ≠ 0 := by positivity
  constructor
  · rintro (h1 | h2)
    · exact False.elim (hpos h1)
    · linarith
  · intro h
    right
    linarith

/-- **Counterexample to the $\sigma_{\mathrm{cov}}^2 = 2\sigma_{\mathrm{rec}}^2$ subcase of
Appendix A, lines 394–396** (`README.md`, Formalization Notes Item 2):
when $\sigma_{\mathrm{cov}}^2 = 2\sigma_{\mathrm{rec}}^2$, the quadratic coefficient vanishes, and
the linear term in $\rho$ also vanishes, so
$f'_{\mathrm{num}}(\rho) = P\sigma_{\mathrm{cov}}^6(\sigma_{\mathrm{A}}^2 +
2\sigma_{\mathrm{rec}}^2) > 0$ is a nonzero constant with no root (in particular, $\rho = 1$ is
not a root of $f'_{\mathrm{num}}(\rho) = 0$, although $\rho^* = 1$ still maximizes the strictly
increasing objective on $(0, 1]$). -/
theorem highSNRNumerator_ne_zero_of_eq_two_mul
    {P σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hP : 0 < P) (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) (hcov : σ_cov_sq = 2 * σ_rec_sq)
    (ρ : ℝ) :
    highSNRNumerator P σ_A_sq σ_cov_sq σ_rec_sq ρ ≠ 0 := by
  have hval :
      highSNRNumerator P σ_A_sq σ_cov_sq σ_rec_sq ρ =
        8 * P * σ_rec_sq ^ 3 * (σ_A_sq + 2 * σ_rec_sq) := by
    rw [highSNRNumerator_def, hcov]
    ring
  rw [hval]
  positivity

/-- **Counterexample to Appendix A, line 410** (`README.md`, Formalization Notes Item 3):
when $\sigma_{\mathrm{cov}}^2 < 2\sigma_{\mathrm{rec}}^2$ and
$\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2 > 2\sigma_{\mathrm{rec}}^2$ (for example,
$\sigma_{\mathrm{A}}^2 = 2$, $\sigma_{\mathrm{cov}}^2 = 1$, $\sigma_{\mathrm{rec}}^2 = 1$), the
discriminant parameter $\Psi$ is strictly negative ($\Psi = -4 < 0$), so $f'_{\mathrm{num}}(\rho)$
has no real roots rather than two negative roots $\Upsilon < \Phi < 0$ (while
$f'_{\mathrm{num}}(\rho) > 0$ still holds on $[0, 1]$ so $\rho^* = 1$). -/
theorem discriminantPsi_neg_example_lt_two_mul :
    (1 : ℝ) < 2 * (1 : ℝ) ∧ discriminantPsi 2 1 1 = -4 ∧ discriminantPsi 2 1 1 < 0 := by
  rw [discriminantPsi_def]
  norm_num

/-- **Exact root ordering when $2\sigma_{\mathrm{rec}}^2 < \sigma_{\mathrm{cov}}^2 <
4\sigma_{\mathrm{rec}}^2$** (clarifying Appendix A, line 411; `README.md`, Formalization Notes
Item 3): in this regime $\Phi < 0 < 1 < \Upsilon$ (in particular, $\Upsilon > 1$ lies outside
$(0, 1]$, and $f'_{\mathrm{num}}(\rho) > 0$ throughout $[0, 1]$ so $\rho^* = 1$). -/
theorem phiRoot_neg_and_one_lt_upsilonRoot_of_between
    {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq)
    (hcov_gt : 2 * σ_rec_sq < σ_cov_sq) (hcov_lt : σ_cov_sq < 4 * σ_rec_sq) :
    phiRoot σ_A_sq σ_cov_sq σ_rec_sq < 0 ∧ 1 < upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq := by
  have h2 : 0 < σ_cov_sq - 2 * σ_rec_sq := sub_pos.mpr hcov_gt
  have h4 : σ_cov_sq - 4 * σ_rec_sq < 0 := sub_neg.mpr hcov_lt
  have hcov : 0 < σ_cov_sq := by linarith
  have hden_neg : σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hA h2) h4
  have hPsi_pos : 0 < discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq :=
    discriminantPsi_pos_of_two_mul_lt hA hrec hcov_gt
  have hnum_phi :
      0 < σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) +
        Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) := by positivity
  refine ⟨div_neg_of_pos_of_neg hnum_phi hden_neg, ?_⟩
  have hdiff_pos :
      0 < σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
        σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) := by
    have hfact :
        σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
          σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) =
          2 * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) * (2 * σ_A_sq + σ_cov_sq) := by ring
    rw [hfact]
    positivity
  have hsq_lt :
      (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
          σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq)) ^ 2 <
        2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq := by
    have hgap :
        2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq -
          (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
            σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq)) ^ 2 =
          2 * σ_A_sq * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) *
            (4 * σ_rec_sq - σ_cov_sq) ^ 2 * (σ_A_sq + σ_cov_sq) := by
      rw [discriminantPsi_def]
      ring
    have h4' : 0 < 4 * σ_rec_sq - σ_cov_sq := sub_pos.mpr hcov_lt
    have hpos :
        0 < 2 * σ_A_sq * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) *
          (4 * σ_rec_sq - σ_cov_sq) ^ 2 * (σ_A_sq + σ_cov_sq) := by positivity
    linarith
  have hlt_sqrt :
      σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
          σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) <
        Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) := by
    rw [← Real.sqrt_sq hdiff_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  rw [← sub_pos, upsilonRoot_def, div_sub_one hden_neg.ne]
  exact div_pos_of_neg_of_neg (by linarith) hden_neg

/-- **Strict interior bounds $0 < \Upsilon < 1$ and $1 < \Phi$ when
$\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$** (Appendix A, line 412). -/
theorem upsilonRoot_mem_Ioo_and_one_lt_phiRoot
    {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) (hcov4 : 4 * σ_rec_sq < σ_cov_sq) :
    upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq ∈ Ioo 0 1 ∧
      1 < phiRoot σ_A_sq σ_cov_sq σ_rec_sq := by
  have hcov2 : 2 * σ_rec_sq < σ_cov_sq := by linarith
  have h2 : 0 < σ_cov_sq - 2 * σ_rec_sq := sub_pos.mpr hcov2
  have h4 : 0 < σ_cov_sq - 4 * σ_rec_sq := sub_pos.mpr hcov4
  have hcov : 0 < σ_cov_sq := by linarith
  have hden : 0 < σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) := by positivity
  have hPsi : 0 < discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq :=
    discriminantPsi_pos_of_two_mul_lt hA hrec hcov2
  have hB : 0 < σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) := by positivity
  have hsq_lt_B :
      2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq <
        (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq)) ^ 2 := by
    have hgap :
        (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq)) ^ 2 -
          2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq =
          σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq) *
            (σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq)) := by
      rw [discriminantPsi_def]
      ring
    have hpos :
        0 < σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq) *
          (σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq)) := by positivity
    linarith
  have hsqrt_lt_B :
      Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) <
        σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) := by
    rw [← Real.sqrt_sq hB.le]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt_B
  have hdiff_pos :
      0 < σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
        σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) := by
    have hfact :
        σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
          σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) =
          2 * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) * (2 * σ_A_sq + σ_cov_sq) := by ring
    rw [hfact]
    positivity
  have hsq_gt_diff :
      (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
          σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq)) ^ 2 <
        2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq := by
    have hgap :
        2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq -
          (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
            σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq)) ^ 2 =
          2 * σ_A_sq * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) *
            (σ_cov_sq - 4 * σ_rec_sq) ^ 2 * (σ_A_sq + σ_cov_sq) := by
      rw [discriminantPsi_def]
      ring
    have hpos :
        0 < 2 * σ_A_sq * σ_rec_sq * (σ_cov_sq - 2 * σ_rec_sq) *
          (σ_cov_sq - 4 * σ_rec_sq) ^ 2 * (σ_A_sq + σ_cov_sq) := by positivity
    linarith
  have hdiff_lt_sqrt :
      σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) -
          σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) <
        Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) := by
    rw [← Real.sqrt_sq hdiff_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt_diff
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [upsilonRoot_def]
    exact div_pos (sub_pos.mpr hsqrt_lt_B) hden
  · rw [upsilonRoot_def, div_lt_one hden]
    linarith
  · rw [phiRoot_def, one_lt_div hden]
    have hsqrt_pos : 0 < Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) :=
      Real.sqrt_pos.mpr (by positivity)
    linarith

/-- When $\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$, $\Upsilon \in (0, 1)$. -/
theorem upsilonRoot_mem_Ioo {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) (hcov4 : 4 * σ_rec_sq < σ_cov_sq) :
    upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq ∈ Ioo 0 1 :=
  (upsilonRoot_mem_Ioo_and_one_lt_phiRoot hA hrec hcov4).1

/-- For all noise variances $\sigma_{\mathrm{A}}^2 > 0$, $\sigma_{\mathrm{rec}}^2 > 0$, and
$\sigma_{\mathrm{cov}}^2$, the optimal splitting ratio $\rho^*$ lies in $(0, 1]$. -/
theorem optimalSplittingRatio_mem_Ioc {σ_A_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) (σ_cov_sq : ℝ) :
    optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq ∈ Ioc 0 1 := by
  by_cases h4 : 4 * σ_rec_sq < σ_cov_sq
  · rw [optimalSplittingRatio_of_gt h4]
    have hmem := upsilonRoot_mem_Ioo hA hrec h4
    exact ⟨hmem.1, hmem.2.le⟩
  · rw [optimalSplittingRatio_of_le (not_lt.mp h4)]
    exact ⟨zero_lt_one, le_rfl⟩

/-- The asymptotic high-SNR rational objective
$f_\infty(\rho) = \lim_{P \to \infty} \frac{f(\rho)}{P} =
\frac{\rho\bigl(\sigma_{\mathrm{cov}}^2(1 - \rho) + 2\rho\sigma_{\mathrm{rec}}^2\bigr)}
{(\rho\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)
\bigl(2\sigma_{\mathrm{rec}}^2\sigma_{\mathrm{A}}^2\rho +
\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{A}}^2(1 - \rho) +
2\sigma_{\mathrm{rec}}^2\sigma_{\mathrm{cov}}^2\bigr)}$
whose maximization over $\rho \in (0, 1]$ yields $\rho^*$ in Proposition 1. -/
noncomputable def asymptoticObjective (σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) : ℝ :=
  ρ * (σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) /
    ((ρ * σ_A_sq + σ_cov_sq) *
      (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq))

/-- Definitional unfolding of `asymptoticObjective`. -/
theorem asymptoticObjective_def (σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ =
      ρ * (σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) /
        ((ρ * σ_A_sq + σ_cov_sq) *
          (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
            2 * σ_rec_sq * σ_cov_sq)) := rfl

/-- The derivative of `asymptoticObjective` with respect to $\rho$ is
$\frac{\sigma_{\mathrm{cov}}^2\,Q(\rho)}{(\rho\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)^2
\bigl((\rho - 1)\sigma_{\mathrm{A}}^2\sigma_{\mathrm{cov}}^2 -
2\rho\sigma_{\mathrm{A}}^2\sigma_{\mathrm{rec}}^2 -
2\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{rec}}^2\bigr)^2}$. -/
theorem hasDerivAt_asymptoticObjective (σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ)
    (hden1 : ρ * σ_A_sq + σ_cov_sq ≠ 0)
    (hden2 : 2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
      2 * σ_rec_sq * σ_cov_sq ≠ 0) :
    HasDerivAt (asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq)
      (σ_cov_sq * normalizedNumeratorQuad σ_A_sq σ_cov_sq σ_rec_sq ρ /
        ((ρ * σ_A_sq + σ_cov_sq) ^ 2 *
          ((ρ - 1) * σ_A_sq * σ_cov_sq - 2 * ρ * σ_A_sq * σ_rec_sq -
            2 * σ_cov_sq * σ_rec_sq) ^ 2)) ρ := by
  let num : ℝ → ℝ := fun r ↦ r * (σ_cov_sq * (1 - r) + 2 * r * σ_rec_sq)
  let den1 : ℝ → ℝ := fun r ↦ r * σ_A_sq + σ_cov_sq
  let den2 : ℝ → ℝ := fun r ↦
    2 * σ_rec_sq * σ_A_sq * r + σ_cov_sq * σ_A_sq * (1 - r) + 2 * σ_rec_sq * σ_cov_sq
  let den : ℝ → ℝ := fun r ↦ den1 r * den2 r
  have hnum : HasDerivAt num
      ((1 : ℝ) * (σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) +
        ρ * (σ_cov_sq * (0 - 1) + 2 * 1 * σ_rec_sq)) ρ := by
    dsimp [num]
    exact (hasDerivAt_id ρ).mul
      ((((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul σ_cov_sq).add
        (((hasDerivAt_id ρ).const_mul 2).mul_const σ_rec_sq))
  have hden1' : HasDerivAt den1 (1 * σ_A_sq + 0) ρ := by
    dsimp [den1]
    exact ((hasDerivAt_id ρ).mul_const σ_A_sq).add (hasDerivAt_const ρ σ_cov_sq)
  have hden2' : HasDerivAt den2
      (2 * σ_rec_sq * σ_A_sq * 1 + σ_cov_sq * σ_A_sq * (0 - 1) + 0) ρ := by
    dsimp [den2]
    exact ((((hasDerivAt_id ρ).const_mul (2 * σ_rec_sq * σ_A_sq)).add
      (((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul
        (σ_cov_sq * σ_A_sq))).add (hasDerivAt_const ρ (2 * σ_rec_sq * σ_cov_sq)))
  have hden' : HasDerivAt den
      ((1 * σ_A_sq + 0) * den2 ρ +
        den1 ρ * (2 * σ_rec_sq * σ_A_sq * 1 + σ_cov_sq * σ_A_sq * (0 - 1) + 0)) ρ :=
    hden1'.mul hden2'
  have hdiv : HasDerivAt (asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq)
      ((((1 : ℝ) * (σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) +
          ρ * (σ_cov_sq * (0 - 1) + 2 * 1 * σ_rec_sq)) * den ρ -
        num ρ *
          ((1 * σ_A_sq + 0) * den2 ρ +
            den1 ρ * (2 * σ_rec_sq * σ_A_sq * 1 + σ_cov_sq * σ_A_sq * (0 - 1) + 0))) /
        den ρ ^ 2) ρ :=
    hnum.div hden' (mul_ne_zero hden1 hden2)
  refine hdiv.congr_deriv ?_
  rw [normalizedNumeratorQuad_def]
  dsimp [num, den, den1, den2]
  have hsq :
      ((ρ - 1) * σ_A_sq * σ_cov_sq - 2 * ρ * σ_A_sq * σ_rec_sq - 2 * σ_cov_sq * σ_rec_sq) ^ 2 =
        (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
          2 * σ_rec_sq * σ_cov_sq) ^ 2 := by ring
  rw [hsq, ← mul_pow]
  congr 1
  ring

/-- Factorization of `normalizedNumeratorQuad` in terms of its roots $\Upsilon$ and $\Phi$ when
$\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2$:
$$Q(\rho) = \sigma_{\mathrm{A}}^2(\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
(\sigma_{\mathrm{cov}}^2 - 4\sigma_{\mathrm{rec}}^2)(\rho - \Upsilon)(\rho - \Phi).$$ -/
theorem normalizedNumeratorQuad_eq_mul_sub_roots
    {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hrec : 0 < σ_rec_sq) (hcov4 : 4 * σ_rec_sq < σ_cov_sq) (ρ : ℝ) :
    normalizedNumeratorQuad σ_A_sq σ_cov_sq σ_rec_sq ρ =
      σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) *
        (ρ - upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq) *
        (ρ - phiRoot σ_A_sq σ_cov_sq σ_rec_sq) := by
  have hcov2 : 2 * σ_rec_sq < σ_cov_sq := by linarith
  have h2 : 0 < σ_cov_sq - 2 * σ_rec_sq := sub_pos.mpr hcov2
  have h4 : 0 < σ_cov_sq - 4 * σ_rec_sq := sub_pos.mpr hcov4
  have hden : σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) ≠ 0 := by positivity
  have hPsi : 0 ≤ discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq :=
    (discriminantPsi_pos_of_two_mul_lt hA hrec hcov2).le
  have hs :
      Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq) ^ 2 =
        2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hPsi)
  rw [normalizedNumeratorQuad_def, upsilonRoot_def, phiRoot_def]
  have hstep :=
    quad_factor_div (N := σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq))
      (C := σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq))
      (s := Real.sqrt (2 * discriminantPsi σ_A_sq σ_cov_sq σ_rec_sq))
      (ρ := ρ) hden
  have hlin :
      2 * σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) =
        2 * (σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq)) := by ring
  rw [hstep, two_mul_discriminantPsi_eq, hs, sub_self, zero_div, add_zero, hlin]

/-- **Proposition 1 Global Optimality Theorem**:
for any noise variances $\sigma_{\mathrm{A}}^2 > 0$, $\sigma_{\mathrm{cov}}^2 > 0$,
$\sigma_{\mathrm{rec}}^2 > 0$, the optimal splitting ratio
$\rho^* = \mathrm{optimalSplittingRatio}(\sigma_{\mathrm{A}}^2, \sigma_{\mathrm{cov}}^2,
\sigma_{\mathrm{rec}}^2)$ of Equation (8) is the unique global maximizer of `asymptoticObjective`
on $[0, 1]$ (and on $(0, 1]$): for every $\rho \in [0, 1]$ with $\rho \neq \rho^*$,
$f_\infty(\rho) < f_\infty(\rho^*)$. -/
theorem asymptoticObjective_lt_optimalSplittingRatio
    {σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hne : ρ ≠ optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq) :
    asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ <
      asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq
        (optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq) := by
  let f := asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq
  have hden_pos : ∀ r ∈ Icc (0 : ℝ) 1,
      (r * σ_A_sq + σ_cov_sq) ≠ 0 ∧
        (2 * σ_rec_sq * σ_A_sq * r + σ_cov_sq * σ_A_sq * (1 - r) +
          2 * σ_rec_sq * σ_cov_sq) ≠ 0 := by
    intro r ⟨hr0, hr1⟩
    have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    refine ⟨(by positivity : 0 < r * σ_A_sq + σ_cov_sq).ne',
      (by positivity : 0 < 2 * σ_rec_sq * σ_A_sq * r + σ_cov_sq * σ_A_sq * (1 - r) +
        2 * σ_rec_sq * σ_cov_sq).ne'⟩
  have hden_sq_pos : ∀ r ∈ Icc (0 : ℝ) 1,
      0 < (r * σ_A_sq + σ_cov_sq) ^ 2 *
        ((r - 1) * σ_A_sq * σ_cov_sq - 2 * r * σ_A_sq * σ_rec_sq -
          2 * σ_cov_sq * σ_rec_sq) ^ 2 := by
    intro r hr
    obtain ⟨h1, h2⟩ := hden_pos r hr
    have h2' :
        (r - 1) * σ_A_sq * σ_cov_sq - 2 * r * σ_A_sq * σ_rec_sq -
          2 * σ_cov_sq * σ_rec_sq =
        -(2 * σ_rec_sq * σ_A_sq * r + σ_cov_sq * σ_A_sq * (1 - r) +
          2 * σ_rec_sq * σ_cov_sq) := by ring
    rw [h2', neg_sq]
    exact mul_pos (sq_pos_of_ne_zero h1) (sq_pos_of_ne_zero h2)
  by_cases h4 : 4 * σ_rec_sq < σ_cov_sq
  · rw [optimalSplittingRatio_of_gt h4] at hne ⊢
    obtain ⟨⟨hu0, hu1⟩, hphi1⟩ := upsilonRoot_mem_Ioo_and_one_lt_phiRoot hA hrec h4
    have hcov2 : 2 * σ_rec_sq < σ_cov_sq := by linarith
    have ha2 : 0 < σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) :=
      mul_pos (mul_pos hA (sub_pos.mpr hcov2)) (sub_pos.mpr h4)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : StrictMonoOn f (Icc 0 (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
        · intro r hr
          obtain ⟨h1, h2⟩ := hden_pos r ⟨hr.1, hr.2.trans hu1.le⟩
          exact (hasDerivAt_asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq r h1 h2)
            |>.continuousAt.continuousWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans hu1.le⟩
          obtain ⟨h1, h2⟩ := hden_pos r hr_mem
          rw [(hasDerivAt_asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq r h1 h2).deriv]
          refine div_pos (mul_pos hcov ?_) (hden_sq_pos r hr_mem)
          rw [normalizedNumeratorQuad_eq_mul_sub_roots hA hrec h4]
          have hsub1 : r - upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq < 0 := sub_neg.mpr hr.2
          have hsub2 : r - phiRoot σ_A_sq σ_cov_sq σ_rec_sq < 0 :=
            sub_neg.mpr (hr.2.trans (hu1.trans hphi1))
          exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha2 hsub1) hsub2
      exact hmono ⟨hρ0, hlt.le⟩ ⟨hu0.le, le_rfl⟩ hlt
    · have hanti : StrictAntiOn f (Icc (upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq) 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
        · intro r hr
          obtain ⟨h1, h2⟩ := hden_pos r ⟨hu0.le.trans hr.1, hr.2⟩
          exact (hasDerivAt_asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq r h1 h2)
            |>.continuousAt.continuousWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨hu0.le.trans hr.1.le, hr.2.le⟩
          obtain ⟨h1, h2⟩ := hden_pos r hr_mem
          rw [(hasDerivAt_asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq r h1 h2).deriv]
          refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcov ?_) (hden_sq_pos r hr_mem)
          rw [normalizedNumeratorQuad_eq_mul_sub_roots hA hrec h4]
          have hsub1 : 0 < r - upsilonRoot σ_A_sq σ_cov_sq σ_rec_sq := sub_pos.mpr hr.1
          have hsub2 : r - phiRoot σ_A_sq σ_cov_sq σ_rec_sq < 0 :=
            sub_neg.mpr (hr.2.trans hphi1)
          exact mul_neg_of_pos_of_neg (mul_pos ha2 hsub1) hsub2
      exact hanti ⟨le_rfl, hu1.le⟩ ⟨hgt.le, hρ1⟩ hgt
  · have hle : σ_cov_sq ≤ 4 * σ_rec_sq := not_lt.mp h4
    rw [optimalSplittingRatio_of_le hle] at hne ⊢
    have hlt : ρ < 1 := lt_of_le_of_ne hρ1 hne
    have hmono : StrictMonoOn f (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
      · intro r hr
        obtain ⟨h1, h2⟩ := hden_pos r hr
        exact (hasDerivAt_asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq r h1 h2)
          |>.continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
        obtain ⟨h1, h2⟩ := hden_pos r hr_mem
        rw [(hasDerivAt_asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq r h1 h2).deriv]
        exact div_pos
          (mul_pos hcov (normalizedNumeratorQuad_pos_of_le_four_mul hA hcov hrec hle hr.1.le hr.2))
          (hden_sq_pos r hr_mem)
    exact hmono ⟨hρ0, hρ1⟩ ⟨zero_le_one, le_rfl⟩ hlt

/-- **Proposition 1 `IsMaxOn` Corollary**:
$\rho^* = \mathrm{optimalSplittingRatio}(\sigma_{\mathrm{A}}^2, \sigma_{\mathrm{cov}}^2,
\sigma_{\mathrm{rec}}^2)$ maximizes `asymptoticObjective` over $\rho \in (0, 1]$. -/
theorem isMaxOn_asymptoticObjective_optimalSplittingRatio
    {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    IsMaxOn (asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq) (Ioc 0 1)
      (optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq) := by
  intro ρ ⟨hρ0, hρ1⟩
  by_cases hne : ρ = optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq
  · rw [hne]
    exact le_rfl
  · exact (asymptoticObjective_lt_optimalSplittingRatio hA hcov hrec hρ0.le hρ1 hne).le

end Papers.arxiv_2203_00909
