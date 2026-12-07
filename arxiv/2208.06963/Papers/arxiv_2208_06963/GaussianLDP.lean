module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Lee, Guanding Yu, Huaiyu Dai,
   "Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks",
   arXiv:2208.06963 (v2), https://arxiv.org/abs/2208.06963. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability

import PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism

/-!
# Multivariate Isotropic Gaussian Mechanism for Client-Level LDP

This module instantiates the canonical isotropic multivariate Gaussian mechanism of
`PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism` (`Definition 2`,
`Section 2.2` of Lee, Yu, and Dai, *Privacy-Preserving Decentralized Inference with Graph Neural
Networks in Wireless Networks*, `arXiv:2208.06963v2`) under the explicit square-root-logarithm
calibration $\sigma \ge \Delta \sqrt{2 \ln(1.25 / \delta)} / \varepsilon$, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2208_06963.isApproxIndistinguishable_multivariateGaussian_isotropic_sqrtLog`:
  $(\varepsilon, \delta)$-approximate indistinguishability of isotropic multivariate Gaussian
  distributions $\mathcal{N}(\mu_1, \sigma^2 I)$ and $\mathcal{N}(\mu_2, \sigma^2 I)$ under the
  Dwork--Roth square-root-logarithm calibration (`Definition 2`).

## Source correspondence

From `main.tex` (`arXiv:2208.06963v2`):

- `Definition 2` (`Section 2.2`, `main.tex:194-200`):
  `isApproxIndistinguishable_multivariateGaussian_isotropic_sqrtLog`.

## Source notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2208_06963

/-- Explicit Dwork--Roth square-root-logarithm calibration for isotropic multivariate Gaussian
distributions (`Definition 2`, `main.tex:194-200`): for $0 < \varepsilon \le 1$, $0 < \delta \le 1$,
$\|\mu_1 - \mu_2\|_2 \le \Delta$ ($\Delta > 0$), and
$\sigma \ge \Delta \sqrt{2 \ln(1.25 / \delta)} / \varepsilon$, the laws
$\mathcal{N}(\mu_1, \sigma^2 I)$ and $\mathcal{N}(\mu_2, \sigma^2 I)$ are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_multivariateGaussian_isotropic_sqrtLog
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₁ μ₂ : EuclideanSpace ℝ ι} {Δ ε δ σ : ℝ}
    (hμ : ‖μ₁ - μ₂‖ ≤ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hσ : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε ≤ σ) :
    IsApproxIndistinguishable ε δ
      (multivariateGaussian μ₁ (σ ^ 2 • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian μ₂ (σ ^ 2 • (1 : Matrix ι ι ℝ))) := by
  have hratio : 1 < 1.25 / δ := (one_lt_div hδ).mpr (by linarith)
  have hlog_pos : 0 < 2 * Real.log (1.25 / δ) :=
    mul_pos zero_lt_two (Real.log_pos hratio)
  let κ : ℝ := Real.sqrt (2 * Real.log (1.25 / δ))
  have hκ : 0 < κ := Real.sqrt_pos.mpr hlog_pos
  have hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2 :=
    (Real.sq_sqrt hlog_pos.le).ge
  have hσ' : κ * Δ / ε ≤ σ := by
    simpa [κ, mul_comm] using hσ
  exact isApproxIndistinguishable_multivariateGaussian_smul_one
    hμ hΔ hε hε1 hδ hκ hκ2 hσ'

end Papers.arxiv_2208_06963
