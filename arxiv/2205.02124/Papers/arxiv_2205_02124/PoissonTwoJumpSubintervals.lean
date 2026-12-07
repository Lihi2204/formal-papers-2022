module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v3), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02124.PoissonFixedPoints

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Two-Jump Poisson Second-Derivative Decomposition, Thresholds, and Lower Sub-Interval Bounds

Establishes the smooth two-jump normal-game operator decomposition under $\mathrm{Poisson}(\lambda)$
offspring in terms of $\alpha_\lambda(x)$, $\beta_\lambda(x)$, and the eight nonnegative terms
$A_1, \dots, A_8$ (`poissonH2Term1`..`poissonH2Term8`, `poissonH2Bracket`), defines the strictly
ordered threshold points $0 < \delta_\lambda < \gamma_\lambda$ (`deltaPoisson`, `gammaPoisson`)
with implicit-function-theorem $C^\infty$ smoothness and explicit derivative of
$\theta_\lambda = \lambda \gamma_\lambda$, and proves positivity of the second-derivative bracket
`poissonH2Bracket` across the entire lower sub-interval $[0, \gamma_\lambda]$ for all
$\lambda \ge 2$ under standard Lean axioms.

## Main declarations

- **Auxiliary maps & second-derivative bracket**: `alphaPoisson`, `betaPoisson`,
  `alphaPoisson_eq_pgf`, `betaPoisson_eq_pgf`, `jumpNormalMap_two_eq_pgf_sub`,
  `betaPoisson_le_alphaPoisson`, `betaPoisson_lt_alphaPoisson`, `hasDerivAt_alphaPoisson`,
  `hasDerivAt_betaPoisson`, `poissonH2Term1`..`poissonH2Term8`, `poissonH2Bracket`,
  `hasDerivAt_jumpNormalMap_two_poisson`, `deriv_jumpNormalMap_two_poisson_eq`,
  `hasDerivAt_deriv_jumpNormalMap_two_poisson`, `deriv2_jumpNormalMap_two_poisson_eq`.
- **Thresholds $\gamma_\lambda$, $\delta_\lambda$ & implicit smoothness**:
  `existsUnique_extPoissonF_two_eq`, `gammaPoisson`, `deltaPoisson`, `extPoissonF_gammaPoisson`,
  `extPoissonF_deltaPoisson`, `gammaPoisson_pos`, `deltaPoisson_pos`,
  `deltaPoisson_lt_gammaPoisson`, `gammaPoisson_lt_of_cPoisson_lt_inv`,
  `gammaPoisson_lt_cPoisson_one`, `mul_extPoissonF_one_gammaPoisson_eq`,
  `mul_exp_neg_mul_gammaPoisson_eq`, `betaPoisson_gammaPoisson_eq`,
  `mul_betaPoisson_gammaPoisson_eq`, `betaPoisson_deltaPoisson_eq`, `contDiffAt_gammaPoisson`,
  `differentiableAt_gammaPoisson`, `hasDerivAt_mul_gammaPoisson`, `deriv_mul_gammaPoisson_eq`.
- **Sub-interval positivity on $[0, \gamma_\lambda]$**:
  `betaPoisson_strictMonoOn_Icc_gammaPoisson`, `two_mul_beta_mul_gt_one_on_delta_gamma`,
  `convexity_lem_5`, `term4_sub_term6_nonneg_of_le_gamma`, `two_term7_sub_term8_pos_of_le_gamma`,
  `term4_sub_term5_sub_term6_nonneg_of_le_delta`, `term4_sub_term5_sub_term6_pos_of_mem_Ioc_delta`,
  `subinterval_delta_gamma_pos`, `subinterval_zero_delta_pos`,
  `poissonH2Bracket_pos_of_mem_Icc_gammaPoisson`, `poissonTwoJumpSubintervals_nonvacuous`.

## Source correspondence

- `Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v3`):
  `\S 7.1` (`\label{subsec:Poisson_k=2_part_1}`, L779–828, L854–881), Lemma `\ref{convexity_lem_5}`
  (L854–856, proved in Appendix C L1671–1707), sub-interval inequalities `\eqref{convexity_case_2}`,
  `\eqref{convexity_case_3}`, `\eqref{convexity_case_5}`, `\eqref{convexity_case_6}` (L858–880),
  and Appendix C derivative of $\theta_\lambda = \lambda \gamma_\lambda$ (L1517–1521).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02124

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

/-! ### 1. Auxiliary maps $\alpha_\lambda$, $\beta_\lambda$, terms $A_1 \dots A_8$, and
$H'_{2,\lambda}$ / $H''_{2,\lambda}$ -/
section SecondDerivativeDecomposition

/-- Auxiliary smooth map $\alpha_\lambda(x) = \exp(-\lambda F_{2,\lambda}(x))$, agreeing with
$G_\lambda(1 - F_{2,\lambda}(x))$ for all $\lambda \ge 0$ and $x \in \mathbb{R}$. -/
def alphaPoisson (lam x : ℝ) : ℝ := Real.exp (-lam * extPoissonF lam 2 x)
/-- Definitional unfolding of `alphaPoisson`. -/
theorem alphaPoisson_def : alphaPoisson = fun lam x ↦ Real.exp (-lam * extPoissonF lam 2 x) := rfl
@[simp, grind =] theorem alphaPoisson_apply (lam x : ℝ) :
    alphaPoisson lam x = Real.exp (-lam * extPoissonF lam 2 x) := rfl

/-- Auxiliary smooth map $\beta_\lambda(x) = \exp(\lambda F_{1,\lambda}(x) -
\lambda F_{2,\lambda}(x) - \lambda)$, agreeing with
$G_\lambda(F_{1,\lambda}(x) - F_{2,\lambda}(x))$ for all $\lambda \ge 0$ and $x \in \mathbb{R}$. -/
def betaPoisson (lam x : ℝ) : ℝ :=
  Real.exp (lam * extPoissonF lam 1 x - lam * extPoissonF lam 2 x - lam)
/-- Definitional unfolding of `betaPoisson`. -/
theorem betaPoisson_def : betaPoisson = fun lam x ↦
    Real.exp (lam * extPoissonF lam 1 x - lam * extPoissonF lam 2 x - lam) := rfl
@[simp, grind =] theorem betaPoisson_apply (lam x : ℝ) :
    betaPoisson lam x =
      Real.exp (lam * extPoissonF lam 1 x - lam * extPoissonF lam 2 x - lam) := rfl

/-- Strict positivity $0 < \alpha_\lambda(x)$ for all $\lambda, x \in \mathbb{R}$. -/
theorem alphaPoisson_pos (lam x : ℝ) : 0 < alphaPoisson lam x := Real.exp_pos _
/-- Strict positivity $0 < \beta_\lambda(x)$ for all $\lambda, x \in \mathbb{R}$. -/
theorem betaPoisson_pos (lam x : ℝ) : 0 < betaPoisson lam x := Real.exp_pos _
/-- Value $\alpha_\lambda(0) = \exp(-\lambda)$ at $x = 0$. -/
theorem alphaPoisson_zero_right (lam : ℝ) : alphaPoisson lam 0 = Real.exp (-lam) := by
  rw [alphaPoisson_apply, extPoissonF_eval_zero, mul_one]
/-- Value $\beta_\lambda(0) = \exp(-\lambda)$ at $x = 0$. -/
theorem betaPoisson_zero_right (lam : ℝ) : betaPoisson lam 0 = Real.exp (-lam) := by
  rw [betaPoisson_apply, extPoissonF_eval_zero, extPoissonF_eval_zero]; ring_nf
/-- Multiplicative factorization $\beta_\lambda(x) =
\alpha_\lambda(x) \exp(\lambda F_{1,\lambda}(x) - \lambda)$. -/
theorem betaPoisson_eq_alphaPoisson_mul (lam x : ℝ) :
    betaPoisson lam x = alphaPoisson lam x * Real.exp (lam * extPoissonF lam 1 x - lam) := by
  rw [alphaPoisson_apply, betaPoisson_apply, ← Real.exp_add]; congr 1; ring

/-- Identification $\alpha_\lambda(x) = G_\lambda(1 - F_{2,\lambda}(x))$ for $\lambda \ge 0$. -/
theorem alphaPoisson_eq_pgf {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    alphaPoisson lam x = TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
      (1 - jumpF (poissonMeasure lam.toNNReal) 2 x) := by
  rw [alphaPoisson_apply, TauCeti.Probability.pgf_poissonMeasure, Real.coe_toNNReal lam hlam,
    ← extPoissonF_eq_jumpF hlam 2 x]; congr 1; ring
/-- Identification $\beta_\lambda(x) = G_\lambda(F_{1,\lambda}(x) - F_{2,\lambda}(x))$ for
$\lambda \ge 0$. -/
theorem betaPoisson_eq_pgf {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    betaPoisson lam x = TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
      (jumpF (poissonMeasure lam.toNNReal) 1 x - jumpF (poissonMeasure lam.toNNReal) 2 x) := by
  rw [betaPoisson_apply, TauCeti.Probability.pgf_poissonMeasure, Real.coe_toNNReal lam hlam,
    ← extPoissonF_eq_jumpF hlam 1 x, ← extPoissonF_eq_jumpF hlam 2 x]; congr 1; ring
/-- Identification $H_{2,\lambda}(x) = G_\lambda(\alpha_\lambda(x) - \beta_\lambda(x))$ for
$\lambda \ge 0$. -/
theorem jumpNormalMap_two_eq_pgf_alpha_sub_beta {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    jumpNormalMap (poissonMeasure lam.toNNReal) 2 x =
      TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal)
        (alphaPoisson lam x - betaPoisson lam x) := by
  let μ := poissonMeasure lam.toNNReal
  rw [jumpNormalMap_eq_jumpFVec, show (2 : ℕ) = 1 + 1 from rfl,
    jumpNormalComb_jumpFVec_succ μ le_rfl (by omega : 1 < 1 + 1) 0 x,
    jumpNormalComb_one, jumpNormalComb_one, jumpFVec_zero, jumpFVec_zero,
    jumpFVec_one_apply μ (by omega), jumpFVec_one_apply μ (by omega), jumpF_zero,
    show 1 + 1 - 1 = 1 from rfl, ← alphaPoisson_eq_pgf hlam x, ← betaPoisson_eq_pgf hlam x]
/-- Closed-form exponential identity
$H_{2,\lambda}(x) = \exp(\lambda (\alpha_\lambda(x) - \beta_\lambda(x) - 1))$ for
$\lambda \ge 0$ and all $x \in \mathbb{R}$. -/
theorem jumpNormalMap_two_eq_pgf_sub {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    jumpNormalMap (poissonMeasure lam.toNNReal) 2 x =
      Real.exp (lam * (alphaPoisson lam x - betaPoisson lam x - 1)) := by
  rw [jumpNormalMap_two_eq_pgf_alpha_sub_beta hlam x, TauCeti.Probability.pgf_poissonMeasure,
    Real.coe_toNNReal lam hlam]
/-- Strict positivity $0 < H_{2,\lambda}(x)$ for $\lambda \ge 0$ and all $x \in \mathbb{R}$. -/
theorem jumpNormalMap_two_poisson_pos {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    0 < jumpNormalMap (poissonMeasure lam.toNNReal) 2 x := by
  rw [jumpNormalMap_two_eq_pgf_sub hlam x]; exact Real.exp_pos _
/-- Global $C^\infty$ smoothness of $H_{2,\lambda}$ on $\mathbb{R}$ for $\lambda \ge 0$. -/
theorem contDiff_jumpNormalMap_two_poisson {lam : ℝ} (hlam : 0 ≤ lam) :
    ContDiff ℝ ∞ (jumpNormalMap (poissonMeasure lam.toNNReal) 2) := by
  rw [show jumpNormalMap (poissonMeasure lam.toNNReal) 2 =
      fun x ↦ Real.exp (lam * (alphaPoisson lam x - betaPoisson lam x - 1)) from
    funext (jumpNormalMap_two_eq_pgf_sub hlam)]
  have hα : ContDiff ℝ ∞ (alphaPoisson lam) :=
    (contDiff_const.mul (contDiff_extPoissonF_arg lam 2)).exp
  have hβ : ContDiff ℝ ∞ (betaPoisson lam) :=
    (((contDiff_const.mul (contDiff_extPoissonF_arg lam 1)).sub
      (contDiff_const.mul (contDiff_extPoissonF_arg lam 2))).sub contDiff_const).exp
  exact (contDiff_const.mul ((hα.sub hβ).sub contDiff_const)).exp

/-- Fixed-point evaluation $\alpha_\lambda(c_{2,\lambda}) = F_{1,\lambda}(c_{2,\lambda})$ for
$\lambda > 0$. -/
theorem alphaPoisson_cPoisson_two {lam : ℝ} (hlam : 0 < lam) :
    alphaPoisson lam (cPoisson 2 lam) = extPoissonF lam 1 (cPoisson 2 lam) := by
  rw [alphaPoisson_apply, extPoissonF_cPoisson_eq hlam 2, extPoissonF_one, neg_mul]
/-- Fixed-point evaluation $\beta_\lambda(c_{2,\lambda}) = c_{2,\lambda}$ for $\lambda > 0$. -/
theorem betaPoisson_cPoisson_two {lam : ℝ} (hlam : 0 < lam) :
    betaPoisson lam (cPoisson 2 lam) = cPoisson 2 lam := by
  calc betaPoisson lam (cPoisson 2 lam)
      = Real.exp (lam * (extPoissonF lam 1 (cPoisson 2 lam) - cPoisson 2 lam - 1)) := by
          rw [betaPoisson_apply, extPoissonF_cPoisson_eq hlam 2]; congr 1; ring
    _ = extPoissonF lam 2 (cPoisson 2 lam) := rfl
    _ = cPoisson 2 lam := extPoissonF_cPoisson_eq hlam 2
/-- Comparison $\beta_\lambda(x) \le F_{2,\lambda}(x)$ for $\lambda > 0$ and
$x \le c_{2,\lambda}$. -/
theorem betaPoisson_le_extPoissonF_two {lam x : ℝ} (hlam : 0 < lam) (hxc : x ≤ cPoisson 2 lam) :
    betaPoisson lam x ≤ extPoissonF lam 2 x := by
  have hfx : x ≤ extPoissonF lam 2 x := by
    have hanti := extPoissonF_antitone hlam.le 2 hxc
    rw [extPoissonF_cPoisson_eq hlam 2] at hanti; exact hxc.trans hanti
  calc betaPoisson lam x
      = Real.exp (lam * extPoissonF lam 1 x - lam * extPoissonF lam 2 x - lam) := rfl
    _ ≤ Real.exp (lam * (extPoissonF lam 1 x - x - 1)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = extPoissonF lam 2 x := rfl
/-- Inequality $\beta_\lambda(x) \le \alpha_\lambda(x)$ for $\lambda \ge 0$ and $x \ge 0$. -/
theorem betaPoisson_le_alphaPoisson {lam : ℝ} (hlam : 0 ≤ lam) {x : ℝ} (hx : 0 ≤ x) :
    betaPoisson lam x ≤ alphaPoisson lam x := by
  rw [betaPoisson_apply, alphaPoisson_apply, Real.exp_le_exp]
  nlinarith [extPoissonF_le_one hlam 1 hx]
/-- Strict inequality $\beta_\lambda(x) < \alpha_\lambda(x)$ for $\lambda > 0$ and $x > 0$. -/
theorem betaPoisson_lt_alphaPoisson {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) :
    betaPoisson lam x < alphaPoisson lam x := by
  rw [betaPoisson_apply, alphaPoisson_apply, Real.exp_lt_exp]
  nlinarith [extPoissonF_lt_one hlam le_rfl hx]

/-- Explicit derivative $F'_{1,\lambda}(x) = -\lambda F_{1,\lambda}(x)$ on $\mathbb{R}$. -/
theorem hasDerivAt_extPoissonF_one (lam x : ℝ) :
    HasDerivAt (extPoissonF lam 1) (-lam * extPoissonF lam 1 x) x := by
  simpa using hasDerivAt_extPoissonF_eq lam le_rfl x
/-- Explicit derivative $F'_{2,\lambda}(x) =
-\lambda (\lambda F_{1,\lambda}(x) + 1) F_{2,\lambda}(x)$ on $\mathbb{R}$. -/
theorem hasDerivAt_extPoissonF_two (lam x : ℝ) :
    HasDerivAt (extPoissonF lam 2)
      (-lam * (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 2 x) x := by
  simpa [show 2 - 1 = 1 from rfl] using hasDerivAt_extPoissonF_eq lam (by omega : 1 ≤ 2) x
/-- Explicit derivative $\alpha'_\lambda(x) =
\lambda^2 \alpha_\lambda(x) (\lambda F_{1,\lambda}(x) + 1) F_{2,\lambda}(x)$. -/
theorem hasDerivAt_alphaPoisson (lam x : ℝ) :
    HasDerivAt (alphaPoisson lam)
      (lam ^ 2 * alphaPoisson lam x * (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 2 x) x :=
  ((hasDerivAt_extPoissonF_two lam x).const_mul (-lam)).exp.congr_deriv
    (by rw [alphaPoisson_apply]; ring)
/-- Formula for `deriv (alphaPoisson lam) x`. -/
theorem deriv_alphaPoisson_eq (lam x : ℝ) :
    deriv (alphaPoisson lam) x =
      lam ^ 2 * alphaPoisson lam x * (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 2 x :=
  (hasDerivAt_alphaPoisson lam x).deriv
/-- Explicit derivative $\beta'_\lambda(x) =
\lambda^2 \beta_\lambda(x) (-F_{1,\lambda}(x) +
(\lambda F_{1,\lambda}(x) + 1) F_{2,\lambda}(x))$. -/
theorem hasDerivAt_betaPoisson (lam x : ℝ) :
    HasDerivAt (betaPoisson lam)
      (lam ^ 2 * betaPoisson lam x *
        (-extPoissonF lam 1 x + (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 2 x)) x := by
  have harg := (((hasDerivAt_extPoissonF_one lam x).const_mul lam).sub
    ((hasDerivAt_extPoissonF_two lam x).const_mul lam)).sub_const lam
  exact harg.exp.congr_deriv (by simp only [Pi.sub_apply]; rw [betaPoisson_apply]; ring)
/-- Formula for `deriv (betaPoisson lam) x`. -/
theorem deriv_betaPoisson_eq (lam x : ℝ) :
    deriv (betaPoisson lam) x =
      lam ^ 2 * betaPoisson lam x *
        (-extPoissonF lam 1 x + (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 2 x) :=
  (hasDerivAt_betaPoisson lam x).deriv

/-- First term $A_1 = \lambda^2 (\alpha_\lambda(x) - \beta_\lambda(x))^2
(\lambda F_{1,\lambda}(x) + 1)^2 F_{2,\lambda}(x)^2$ in the $H''_{2,\lambda}$ expansion. -/
def poissonH2Term1 (lam x : ℝ) : ℝ :=
  lam ^ 2 * (alphaPoisson lam x - betaPoisson lam x) ^ 2 *
    (lam * extPoissonF lam 1 x + 1) ^ 2 * (extPoissonF lam 2 x) ^ 2
/-- Definitional unfolding of `poissonH2Term1`. -/
theorem poissonH2Term1_def : poissonH2Term1 = fun lam x ↦
    lam ^ 2 * (alphaPoisson lam x - betaPoisson lam x) ^ 2 *
      (lam * extPoissonF lam 1 x + 1) ^ 2 * (extPoissonF lam 2 x) ^ 2 := rfl
@[simp, grind =] theorem poissonH2Term1_apply (lam x : ℝ) : poissonH2Term1 lam x =
    lam ^ 2 * (alphaPoisson lam x - betaPoisson lam x) ^ 2 *
      (lam * extPoissonF lam 1 x + 1) ^ 2 * (extPoissonF lam 2 x) ^ 2 := rfl
/-- Second term $A_2 = \lambda^2 \beta_\lambda(x)^2 F_{1,\lambda}(x)^2$ in the $H''_{2,\lambda}$
expansion. -/
def poissonH2Term2 (lam x : ℝ) : ℝ :=
  lam ^ 2 * (betaPoisson lam x) ^ 2 * (extPoissonF lam 1 x) ^ 2
/-- Definitional unfolding of `poissonH2Term2`. -/
theorem poissonH2Term2_def : poissonH2Term2 = fun lam x ↦
    lam ^ 2 * (betaPoisson lam x) ^ 2 * (extPoissonF lam 1 x) ^ 2 := rfl
@[simp, grind =] theorem poissonH2Term2_apply (lam x : ℝ) :
    poissonH2Term2 lam x = lam ^ 2 * (betaPoisson lam x) ^ 2 * (extPoissonF lam 1 x) ^ 2 := rfl
/-- Third term $A_3 = \lambda^2 \beta_\lambda(x) (\alpha_\lambda(x) - \beta_\lambda(x))
(\lambda F_{1,\lambda}(x) + 1) F_{1,\lambda}(x) F_{2,\lambda}(x)$ in the $H''_{2,\lambda}$
expansion. -/
def poissonH2Term3 (lam x : ℝ) : ℝ :=
  lam ^ 2 * betaPoisson lam x * (alphaPoisson lam x - betaPoisson lam x) *
    (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 1 x * extPoissonF lam 2 x
/-- Definitional unfolding of `poissonH2Term3`. -/
theorem poissonH2Term3_def : poissonH2Term3 = fun lam x ↦
    lam ^ 2 * betaPoisson lam x * (alphaPoisson lam x - betaPoisson lam x) *
      (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 1 x * extPoissonF lam 2 x := rfl
@[simp, grind =] theorem poissonH2Term3_apply (lam x : ℝ) : poissonH2Term3 lam x =
    lam ^ 2 * betaPoisson lam x * (alphaPoisson lam x - betaPoisson lam x) *
      (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 1 x * extPoissonF lam 2 x := rfl
/-- Fourth term $A_4 = \lambda (\alpha_\lambda(x) - \beta_\lambda(x))
(\lambda F_{1,\lambda}(x) + 1)^2 F_{2,\lambda}(x)^2$ in the $H''_{2,\lambda}$ expansion. -/
def poissonH2Term4 (lam x : ℝ) : ℝ :=
  lam * (alphaPoisson lam x - betaPoisson lam x) *
    (lam * extPoissonF lam 1 x + 1) ^ 2 * (extPoissonF lam 2 x) ^ 2
/-- Definitional unfolding of `poissonH2Term4`. -/
theorem poissonH2Term4_def : poissonH2Term4 = fun lam x ↦
    lam * (alphaPoisson lam x - betaPoisson lam x) *
      (lam * extPoissonF lam 1 x + 1) ^ 2 * (extPoissonF lam 2 x) ^ 2 := rfl
@[simp, grind =] theorem poissonH2Term4_apply (lam x : ℝ) : poissonH2Term4 lam x =
    lam * (alphaPoisson lam x - betaPoisson lam x) *
      (lam * extPoissonF lam 1 x + 1) ^ 2 * (extPoissonF lam 2 x) ^ 2 := rfl
/-- Fifth term $A_5 = \lambda (\alpha_\lambda(x) - \beta_\lambda(x))
F_{1,\lambda}(x) F_{2,\lambda}(x)$ in the $H''_{2,\lambda}$ expansion. -/
def poissonH2Term5 (lam x : ℝ) : ℝ :=
  lam * (alphaPoisson lam x - betaPoisson lam x) * extPoissonF lam 1 x * extPoissonF lam 2 x
/-- Definitional unfolding of `poissonH2Term5`. -/
theorem poissonH2Term5_def : poissonH2Term5 = fun lam x ↦
    lam * (alphaPoisson lam x - betaPoisson lam x) * extPoissonF lam 1 x * extPoissonF lam 2 x :=
  rfl
@[simp, grind =] theorem poissonH2Term5_apply (lam x : ℝ) : poissonH2Term5 lam x =
    lam * (alphaPoisson lam x - betaPoisson lam x) * extPoissonF lam 1 x * extPoissonF lam 2 x :=
  rfl
/-- Sixth term $A_6 = (\alpha_\lambda(x) - \beta_\lambda(x))
(\lambda F_{1,\lambda}(x) + 1)^2 F_{2,\lambda}(x)$ in the $H''_{2,\lambda}$ expansion. -/
def poissonH2Term6 (lam x : ℝ) : ℝ :=
  (alphaPoisson lam x - betaPoisson lam x) *
    (lam * extPoissonF lam 1 x + 1) ^ 2 * extPoissonF lam 2 x
/-- Definitional unfolding of `poissonH2Term6`. -/
theorem poissonH2Term6_def : poissonH2Term6 = fun lam x ↦
    (alphaPoisson lam x - betaPoisson lam x) *
      (lam * extPoissonF lam 1 x + 1) ^ 2 * extPoissonF lam 2 x := rfl
@[simp, grind =] theorem poissonH2Term6_apply (lam x : ℝ) : poissonH2Term6 lam x =
    (alphaPoisson lam x - betaPoisson lam x) *
      (lam * extPoissonF lam 1 x + 1) ^ 2 * extPoissonF lam 2 x := rfl
/-- Seventh term $A_7 = \lambda \beta_\lambda(x) (\lambda F_{1,\lambda}(x) + 1)
F_{1,\lambda}(x) F_{2,\lambda}(x)$ in the $H''_{2,\lambda}$ expansion. -/
def poissonH2Term7 (lam x : ℝ) : ℝ :=
  lam * betaPoisson lam x * (lam * extPoissonF lam 1 x + 1) *
    extPoissonF lam 1 x * extPoissonF lam 2 x
/-- Definitional unfolding of `poissonH2Term7`. -/
theorem poissonH2Term7_def : poissonH2Term7 = fun lam x ↦
    lam * betaPoisson lam x * (lam * extPoissonF lam 1 x + 1) *
      extPoissonF lam 1 x * extPoissonF lam 2 x := rfl
@[simp, grind =] theorem poissonH2Term7_apply (lam x : ℝ) : poissonH2Term7 lam x =
    lam * betaPoisson lam x * (lam * extPoissonF lam 1 x + 1) *
      extPoissonF lam 1 x * extPoissonF lam 2 x := rfl
/-- Eighth term $A_8 = \beta_\lambda(x) F_{1,\lambda}(x) (\lambda F_{1,\lambda}(x) + 1)$ in the
$H''_{2,\lambda}$ expansion. -/
def poissonH2Term8 (lam x : ℝ) : ℝ :=
  betaPoisson lam x * extPoissonF lam 1 x * (lam * extPoissonF lam 1 x + 1)
/-- Definitional unfolding of `poissonH2Term8`. -/
theorem poissonH2Term8_def : poissonH2Term8 = fun lam x ↦
    betaPoisson lam x * extPoissonF lam 1 x * (lam * extPoissonF lam 1 x + 1) := rfl
@[simp, grind =] theorem poissonH2Term8_apply (lam x : ℝ) : poissonH2Term8 lam x =
    betaPoisson lam x * extPoissonF lam 1 x * (lam * extPoissonF lam 1 x + 1) := rfl

/-- Bracket sum $A_1 + A_2 + 2 A_3 + A_4 - A_5 - A_6 + 2 A_7 - A_8$ governing the sign of
$H''_{2,\lambda}(x)$. -/
def poissonH2Bracket (lam x : ℝ) : ℝ :=
  poissonH2Term1 lam x + poissonH2Term2 lam x + 2 * poissonH2Term3 lam x +
    poissonH2Term4 lam x - poissonH2Term5 lam x - poissonH2Term6 lam x +
    2 * poissonH2Term7 lam x - poissonH2Term8 lam x
/-- Definitional unfolding of `poissonH2Bracket`. -/
theorem poissonH2Bracket_def : poissonH2Bracket = fun lam x ↦
    poissonH2Term1 lam x + poissonH2Term2 lam x + 2 * poissonH2Term3 lam x +
      poissonH2Term4 lam x - poissonH2Term5 lam x - poissonH2Term6 lam x +
      2 * poissonH2Term7 lam x - poissonH2Term8 lam x := rfl
@[simp, grind =] theorem poissonH2Bracket_apply (lam x : ℝ) : poissonH2Bracket lam x =
    poissonH2Term1 lam x + poissonH2Term2 lam x + 2 * poissonH2Term3 lam x +
      poissonH2Term4 lam x - poissonH2Term5 lam x - poissonH2Term6 lam x +
      2 * poissonH2Term7 lam x - poissonH2Term8 lam x := rfl

/-- Nonnegativity $0 \le A_1$ for all $\lambda, x \in \mathbb{R}$. -/
theorem poissonH2Term1_nonneg (lam x : ℝ) : 0 ≤ poissonH2Term1 lam x := by
  rw [poissonH2Term1_apply]; positivity
/-- Nonnegativity $0 \le A_2$ for all $\lambda, x \in \mathbb{R}$. -/
theorem poissonH2Term2_nonneg (lam x : ℝ) : 0 ≤ poissonH2Term2 lam x := by
  rw [poissonH2Term2_apply]; positivity
/-- Strict positivity $0 < A_2$ whenever $\lambda > 0$. -/
theorem poissonH2Term2_pos {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : 0 < poissonH2Term2 lam x := by
  rw [poissonH2Term2_apply]
  have hb := betaPoisson_pos lam x; have hf := extPoissonF_pos lam 1 x; positivity
/-- Nonnegativity $0 \le A_3$ for $\lambda \ge 0$ and $x \ge 0$. -/
theorem poissonH2Term3_nonneg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    0 ≤ poissonH2Term3 lam x := by
  rw [poissonH2Term3_apply]
  have hb := (betaPoisson_pos lam x).le
  have hsub := sub_nonneg.mpr (betaPoisson_le_alphaPoisson hlam hx)
  have hf1 := (extPoissonF_pos lam 1 x).le; have hf2 := (extPoissonF_pos lam 2 x).le; positivity
/-- Nonnegativity $0 \le A_4$ for $\lambda \ge 0$ and $x \ge 0$. -/
theorem poissonH2Term4_nonneg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    0 ≤ poissonH2Term4 lam x := by
  rw [poissonH2Term4_apply]
  have hsub := sub_nonneg.mpr (betaPoisson_le_alphaPoisson hlam hx); positivity
/-- Nonnegativity $0 \le A_5$ for $\lambda \ge 0$ and $x \ge 0$. -/
theorem poissonH2Term5_nonneg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    0 ≤ poissonH2Term5 lam x := by
  rw [poissonH2Term5_apply]
  have hsub := sub_nonneg.mpr (betaPoisson_le_alphaPoisson hlam hx)
  have hf1 := (extPoissonF_pos lam 1 x).le; have hf2 := (extPoissonF_pos lam 2 x).le; positivity
/-- Nonnegativity $0 \le A_6$ for $\lambda \ge 0$ and $x \ge 0$. -/
theorem poissonH2Term6_nonneg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    0 ≤ poissonH2Term6 lam x := by
  rw [poissonH2Term6_apply]
  have hsub := sub_nonneg.mpr (betaPoisson_le_alphaPoisson hlam hx)
  have hf2 := (extPoissonF_pos lam 2 x).le; positivity
/-- Nonnegativity $0 \le A_7$ for $\lambda \ge 0$ and all $x \in \mathbb{R}$. -/
theorem poissonH2Term7_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) : 0 ≤ poissonH2Term7 lam x := by
  rw [poissonH2Term7_apply]; have hb := (betaPoisson_pos lam x).le
  have hf1 := (extPoissonF_pos lam 1 x).le; have hf2 := (extPoissonF_pos lam 2 x).le; positivity
/-- Nonnegativity $0 \le A_8$ for $\lambda \ge 0$ and all $x \in \mathbb{R}$. -/
theorem poissonH2Term8_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) : 0 ≤ poissonH2Term8 lam x := by
  rw [poissonH2Term8_apply]; have hb := (betaPoisson_pos lam x).le
  have hf1 := (extPoissonF_pos lam 1 x).le; positivity

/-- First-derivative identity (`HasDerivAt`) for $H_{2,\lambda}$ under $\mathrm{Poisson}(\lambda)$
offspring: $H'_{2,\lambda}(x) = \lambda H_{2,\lambda}(x) (\alpha'_\lambda(x) - \beta'_\lambda(x))$
for $\lambda \ge 0$. -/
theorem hasDerivAt_jumpNormalMap_two_poisson {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    HasDerivAt (jumpNormalMap (poissonMeasure lam.toNNReal) 2)
      (lam * jumpNormalMap (poissonMeasure lam.toNNReal) 2 x *
        (deriv (alphaPoisson lam) x - deriv (betaPoisson lam) x)) x := by
  have harg := ((((hasDerivAt_alphaPoisson lam x).sub
    (hasDerivAt_betaPoisson lam x)).sub_const 1).const_mul lam).exp
  refine (harg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp only [Pi.sub_apply, jumpNormalMap_two_eq_pgf_sub hlam t])).congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [jumpNormalMap_two_eq_pgf_sub hlam x, deriv_alphaPoisson_eq, deriv_betaPoisson_eq]; ring
/-- First-derivative formula $H'_{2,\lambda}(x) =
\lambda H_{2,\lambda}(x) (\alpha'_\lambda(x) - \beta'_\lambda(x))$ for $\lambda \ge 0$. -/
theorem deriv_jumpNormalMap_two_poisson_eq {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2) x =
      lam * jumpNormalMap (poissonMeasure lam.toNNReal) 2 x *
        (deriv (alphaPoisson lam) x - deriv (betaPoisson lam) x) :=
  (hasDerivAt_jumpNormalMap_two_poisson hlam x).deriv
/-- Expanded first-derivative formula for $H'_{2,\lambda}(x)$ in terms of $\alpha_\lambda$,
$\beta_\lambda$, $F_{1,\lambda}$, and $F_{2,\lambda}$ for $\lambda \ge 0$. -/
theorem deriv_jumpNormalMap_two_poisson_expanded {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2) x =
      lam ^ 3 * jumpNormalMap (poissonMeasure lam.toNNReal) 2 x *
        ((alphaPoisson lam x - betaPoisson lam x) * (lam * extPoissonF lam 1 x + 1) *
          extPoissonF lam 2 x + betaPoisson lam x * extPoissonF lam 1 x) := by
  rw [deriv_jumpNormalMap_two_poisson_eq hlam x, deriv_alphaPoisson_eq, deriv_betaPoisson_eq]; ring
/-- Second-derivative identity (`HasDerivAt` of `deriv`) for $H_{2,\lambda}$ under
$\mathrm{Poisson}(\lambda)$ offspring for $\lambda \ge 0$. -/
theorem hasDerivAt_deriv_jumpNormalMap_two_poisson {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    HasDerivAt (deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2))
      (lam ^ 4 * jumpNormalMap (poissonMeasure lam.toNNReal) 2 x * poissonH2Bracket lam x) x := by
  have hH := hasDerivAt_jumpNormalMap_two_poisson hlam x
  rw [deriv_alphaPoisson_eq, deriv_betaPoisson_eq] at hH
  have hαβ := (hasDerivAt_alphaPoisson lam x).sub (hasDerivAt_betaPoisson lam x)
  have hf1 := hasDerivAt_extPoissonF_one lam x
  have hf2 := hasDerivAt_extPoissonF_two lam x
  have hlin : HasDerivAt (fun t ↦ lam * extPoissonF lam 1 t + 1)
      (lam * (-lam * extPoissonF lam 1 x)) x := (hf1.const_mul lam).add_const 1
  have hD := ((hαβ.mul hlin).mul hf2).add ((hasDerivAt_betaPoisson lam x).mul hf1)
  have htot := (hH.const_mul (lam ^ 3)).mul hD
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    exact deriv_jumpNormalMap_two_poisson_expanded hlam t)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, poissonH2Bracket_apply,
    poissonH2Term1_apply, poissonH2Term2_apply, poissonH2Term3_apply, poissonH2Term4_apply,
    poissonH2Term5_apply, poissonH2Term6_apply, poissonH2Term7_apply, poissonH2Term8_apply]; ring
/-- Second-derivative formula $H''_{2,\lambda}(x) =
\lambda^4 H_{2,\lambda}(x) \cdot \mathrm{poissonH2Bracket}(\lambda, x)$ for $\lambda \ge 0$ and
all $x \in \mathbb{R}$. -/
theorem deriv2_jumpNormalMap_two_poisson_eq {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    deriv^[2] (jumpNormalMap (poissonMeasure lam.toNNReal) 2) x =
      lam ^ 4 * jumpNormalMap (poissonMeasure lam.toNNReal) 2 x * poissonH2Bracket lam x := by
  change deriv (deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2)) x = _
  exact (hasDerivAt_deriv_jumpNormalMap_two_poisson hlam x).deriv

end SecondDerivativeDecomposition

/-! ### 2. Threshold points $\gamma_\lambda$ and $\delta_\lambda$ and implicit smoothness -/
section ThresholdPoints

/-- Existence and global uniqueness on $\mathbb{R}$ of the preimage $x$ solving
$F_{2,\lambda}(x) = y$ whenever $\lambda > 0$ and $y \in (0, 1)$. -/
theorem existsUnique_extPoissonF_two_eq {lam y : ℝ} (hlam : 0 < lam) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃! x : ℝ, extPoissonF lam 2 x = y := by
  let x_hi : ℝ := -Real.log y / lam
  have hx_hi_pos : 0 < x_hi := div_pos (neg_pos.mpr (Real.log_neg hy.1 hy.2)) hlam
  have hf1 : extPoissonF lam 1 x_hi < 1 := extPoissonF_lt_one hlam le_rfl hx_hi_pos
  have hf_hi : extPoissonF lam 2 x_hi < y := by
    calc extPoissonF lam 2 x_hi
        = Real.exp (lam * (extPoissonF lam 1 x_hi - x_hi - 1)) := rfl
      _ < Real.exp (lam * (-x_hi)) :=
          Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hlam)
      _ = Real.exp (Real.log y) := by congr 1; dsimp [x_hi]; field_simp [hlam.ne']
      _ = y := Real.exp_log hy.1
  have hcont : ContinuousOn (extPoissonF lam 2) (Icc 0 x_hi) :=
    (contDiff_extPoissonF_arg lam 2).continuous.continuousOn
  obtain ⟨x, -, hx_eq⟩ := intermediate_value_Icc' hx_hi_pos.le hcont
    ⟨hf_hi.le, by rw [extPoissonF_eval_zero]; exact hy.2.le⟩
  exact ⟨x, hx_eq, fun z hz ↦
    (extPoissonF_strictAnti hlam (by omega)).injective (hz.trans hx_eq.symm)⟩

/-- Threshold $\gamma_\lambda \in \mathbb{R}$ defined for $\lambda > 1$ as the unique solution to
$F_{2,\lambda}(\gamma_\lambda) = 1 / \lambda$ (and $0$ for $\lambda \le 1$). -/
def gammaPoisson (lam : ℝ) : ℝ := sInf {x : ℝ | 1 < lam ∧ extPoissonF lam 2 x = 1 / lam}
/-- Definitional unfolding of `gammaPoisson`. -/
theorem gammaPoisson_def (lam : ℝ) :
    gammaPoisson lam = sInf {x : ℝ | 1 < lam ∧ extPoissonF lam 2 x = 1 / lam} := rfl
/-- Threshold $\delta_\lambda \in \mathbb{R}$ defined for $\lambda > 5 / 4$ as the unique solution
to $F_{2,\lambda}(\delta_\lambda) = 5 / (4 \lambda)$ (and $0$ for $\lambda \le 5 / 4$). -/
def deltaPoisson (lam : ℝ) : ℝ := sInf {x : ℝ | 5 / 4 < lam ∧ extPoissonF lam 2 x = 5 / (4 * lam)}
/-- Definitional unfolding of `deltaPoisson`. -/
theorem deltaPoisson_def (lam : ℝ) :
    deltaPoisson lam = sInf {x : ℝ | 5 / 4 < lam ∧ extPoissonF lam 2 x = 5 / (4 * lam)} := rfl

/-- Fallback value $\gamma_\lambda = 0$ for $\lambda \le 1$. -/
theorem gammaPoisson_of_le_one {lam : ℝ} (hlam : lam ≤ 1) : gammaPoisson lam = 0 := by
  have hset : {x : ℝ | 1 < lam ∧ extPoissonF lam 2 x = 1 / lam} = ∅ := by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro ⟨h, _⟩; linarith
  rw [gammaPoisson_def, hset, Real.sInf_empty]
/-- Fallback value $\delta_\lambda = 0$ for $\lambda \le 5 / 4$. -/
theorem deltaPoisson_of_le {lam : ℝ} (hlam : lam ≤ 5 / 4) : deltaPoisson lam = 0 := by
  have hset : {x : ℝ | 5 / 4 < lam ∧ extPoissonF lam 2 x = 5 / (4 * lam)} = ∅ := by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro ⟨h, _⟩; linarith
  rw [deltaPoisson_def, hset, Real.sInf_empty]
/-- Defining equation $F_{2,\lambda}(\gamma_\lambda) = 1 / \lambda$ for $\lambda > 1$. -/
theorem extPoissonF_gammaPoisson {lam : ℝ} (hlam : 1 < lam) :
    extPoissonF lam 2 (gammaPoisson lam) = 1 / lam := by
  have hpos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_extPoissonF_two_eq (y := 1 / lam) hpos
    ⟨by positivity, (div_lt_one hpos).mpr hlam⟩
  have hset : {x : ℝ | 1 < lam ∧ extPoissonF lam 2 x = 1 / lam} = {x₀} := by
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ huniq x hx, fun h ↦ ⟨hlam, h ▸ hx₀⟩⟩
  rw [gammaPoisson_def, hset, csInf_singleton, hx₀]
/-- Defining equation $F_{2,\lambda}(\delta_\lambda) = 5 / (4 \lambda)$ for $\lambda > 5 / 4$. -/
theorem extPoissonF_deltaPoisson {lam : ℝ} (hlam : 5 / 4 < lam) :
    extPoissonF lam 2 (deltaPoisson lam) = 5 / (4 * lam) := by
  have hpos : 0 < lam := by linarith
  have h4pos : 0 < 4 * lam := by positivity
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_extPoissonF_two_eq (y := 5 / (4 * lam)) hpos
    ⟨by positivity, (div_lt_one h4pos).mpr (by linarith)⟩
  have hset : {x : ℝ | 5 / 4 < lam ∧ extPoissonF lam 2 x = 5 / (4 * lam)} = {x₀} := by
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ huniq x hx, fun h ↦ ⟨hlam, h ▸ hx₀⟩⟩
  rw [deltaPoisson_def, hset, csInf_singleton, hx₀]

/-- Order characterization $x \le \gamma_\lambda \iff 1 / \lambda \le F_{2,\lambda}(x)$ for
$\lambda > 1$. -/
theorem le_gammaPoisson_iff {lam x : ℝ} (hlam : 1 < lam) :
    x ≤ gammaPoisson lam ↔ 1 / lam ≤ extPoissonF lam 2 x := by
  rw [← extPoissonF_gammaPoisson hlam]
  exact (extPoissonF_strictAnti (by linarith) (by omega)).le_iff_ge.symm
/-- Strict order characterization $\gamma_\lambda < x \iff F_{2,\lambda}(x) < 1 / \lambda$ for
$\lambda > 1$. -/
theorem gammaPoisson_lt_iff {lam x : ℝ} (hlam : 1 < lam) :
    gammaPoisson lam < x ↔ extPoissonF lam 2 x < 1 / lam := by
  rw [← extPoissonF_gammaPoisson hlam]
  exact (extPoissonF_strictAnti (by linarith) (by omega)).lt_iff_gt.symm
/-- Order characterization $x \le \delta_\lambda \iff 5 / (4 \lambda) \le F_{2,\lambda}(x)$ for
$\lambda > 5 / 4$. -/
theorem le_deltaPoisson_iff {lam x : ℝ} (hlam : 5 / 4 < lam) :
    x ≤ deltaPoisson lam ↔ 5 / (4 * lam) ≤ extPoissonF lam 2 x := by
  rw [← extPoissonF_deltaPoisson hlam]
  exact (extPoissonF_strictAnti (by linarith) (by omega)).le_iff_ge.symm
/-- Strict order characterization $\delta_\lambda < x \iff F_{2,\lambda}(x) < 5 / (4 \lambda)$ for
$\lambda > 5 / 4$. -/
theorem deltaPoisson_lt_iff {lam x : ℝ} (hlam : 5 / 4 < lam) :
    deltaPoisson lam < x ↔ extPoissonF lam 2 x < 5 / (4 * lam) := by
  rw [← extPoissonF_deltaPoisson hlam]
  exact (extPoissonF_strictAnti (by linarith) (by omega)).lt_iff_gt.symm

/-- Strict positivity $0 < \gamma_\lambda$ for $\lambda > 1$. -/
theorem gammaPoisson_pos {lam : ℝ} (hlam : 1 < lam) : 0 < gammaPoisson lam := by
  rw [← (extPoissonF_strictAnti (by linarith : 0 < lam) (by omega : 1 ≤ 2)).lt_iff_gt,
    extPoissonF_gammaPoisson hlam, extPoissonF_eval_zero]
  exact (div_lt_one (by linarith)).mpr hlam
/-- Strict positivity $0 < \delta_\lambda$ for $\lambda > 5 / 4$. -/
theorem deltaPoisson_pos {lam : ℝ} (hlam : 5 / 4 < lam) : 0 < deltaPoisson lam := by
  rw [← (extPoissonF_strictAnti (by linarith : 0 < lam) (by omega : 1 ≤ 2)).lt_iff_gt,
    extPoissonF_deltaPoisson hlam, extPoissonF_eval_zero]
  exact (div_lt_one (by linarith)).mpr (by linarith)
/-- Strict ordering $\delta_\lambda < \gamma_\lambda$ for $\lambda > 5 / 4$. -/
theorem deltaPoisson_lt_gammaPoisson {lam : ℝ} (hlam : 5 / 4 < lam) :
    deltaPoisson lam < gammaPoisson lam := by
  have h1 : 1 < lam := by linarith
  have hpos : 0 < lam := by linarith
  rw [← (extPoissonF_strictAnti hpos (by omega : 1 ≤ 2)).lt_iff_gt,
    extPoissonF_gammaPoisson h1, extPoissonF_deltaPoisson hlam,
    div_lt_div_iff₀ hpos (by positivity)]; linarith
/-- Comparison $\gamma_\lambda < c_{2,\lambda}$ whenever $\lambda > 1$ and
$c_{2,\lambda} < 1 / \lambda$. -/
theorem gammaPoisson_lt_of_cPoisson_lt_inv {lam : ℝ} (hlam : 1 < lam)
    (hc : cPoisson 2 lam < 1 / lam) : gammaPoisson lam < cPoisson 2 lam := by
  rwa [gammaPoisson_lt_iff hlam, extPoissonF_cPoisson_eq (by linarith) 2]
/-- Comparison $\gamma_\lambda < c_{1,\lambda}$ for all $\lambda > 1$. -/
theorem gammaPoisson_lt_cPoisson_one {lam : ℝ} (hlam : 1 < lam) :
    gammaPoisson lam < cPoisson 1 lam := by
  have hpos : 0 < lam := by linarith
  rw [gammaPoisson_lt_iff hlam, show (2 : ℕ) = 1 + 1 from rfl, extPoissonF_succ,
    extPoissonF_cPoisson_eq hpos 1, sub_self, zero_sub, mul_neg_one, Real.exp_neg]
  simpa only [one_div] using inv_strictAnti₀ hpos (by linarith [Real.add_one_le_exp lam])

/-- Exact identity $\lambda F_{1,\lambda}(\gamma_\lambda) =
\lambda \gamma_\lambda + \lambda - \log \lambda$ for $\lambda > 1$. -/
theorem mul_extPoissonF_one_gammaPoisson_eq {lam : ℝ} (hlam : 1 < lam) :
    lam * extPoissonF lam 1 (gammaPoisson lam) = lam * gammaPoisson lam + lam - Real.log lam := by
  have hg := extPoissonF_gammaPoisson hlam
  rw [show (2 : ℕ) = 1 + 1 from rfl, extPoissonF_succ] at hg
  have hlog := congrArg Real.log hg
  rw [Real.log_exp, one_div, Real.log_inv] at hlog; linarith
/-- Implicit equation $\lambda \exp(-\lambda \gamma_\lambda) - \lambda \gamma_\lambda =
\lambda - \log \lambda$ for $\theta_\lambda = \lambda \gamma_\lambda$ when $\lambda > 1$. -/
theorem mul_exp_neg_mul_gammaPoisson_eq {lam : ℝ} (hlam : 1 < lam) :
    lam * Real.exp (-(lam * gammaPoisson lam)) - lam * gammaPoisson lam = lam - Real.log lam := by
  have h := mul_extPoissonF_one_gammaPoisson_eq hlam; rw [extPoissonF_one] at h; linarith
/-- Evaluation $\beta_\lambda(\gamma_\lambda) =
\exp(\lambda \exp(-\lambda \gamma_\lambda) - 1 - \lambda)$ for $\lambda > 1$. -/
theorem betaPoisson_gammaPoisson_eq {lam : ℝ} (hlam : 1 < lam) :
    betaPoisson lam (gammaPoisson lam) =
      Real.exp (lam * Real.exp (-(lam * gammaPoisson lam)) - 1 - lam) := by
  rw [betaPoisson_apply, extPoissonF_gammaPoisson hlam, extPoissonF_one,
    mul_one_div_cancel (by linarith)]
/-- Simplified product identity $\lambda \beta_\lambda(\gamma_\lambda) =
\exp(\lambda \gamma_\lambda - 1)$ for $\lambda > 1$. -/
theorem mul_betaPoisson_gammaPoisson_eq {lam : ℝ} (hlam : 1 < lam) :
    lam * betaPoisson lam (gammaPoisson lam) = Real.exp (lam * gammaPoisson lam - 1) := by
  have hpos : 0 < lam := by linarith
  rw [betaPoisson_gammaPoisson_eq hlam]
  have htheta := mul_exp_neg_mul_gammaPoisson_eq hlam
  calc lam * Real.exp (lam * Real.exp (-(lam * gammaPoisson lam)) - 1 - lam)
      = Real.exp (Real.log lam) * Real.exp (lam * gammaPoisson lam - 1 - Real.log lam) := by
          rw [Real.exp_log hpos]; congr 2; linarith
    _ = Real.exp (lam * gammaPoisson lam - 1) := by rw [← Real.exp_add]; congr 1; ring
/-- Evaluation $\beta_\lambda(\delta_\lambda) =
\frac{5}{4\lambda} \exp(\lambda \delta_\lambda - \frac{5}{4})$ for $\lambda > 5 / 4$. -/
theorem betaPoisson_deltaPoisson_eq {lam : ℝ} (hlam : 5 / 4 < lam) :
    betaPoisson lam (deltaPoisson lam) =
      5 / (4 * lam) * Real.exp (lam * deltaPoisson lam - 5 / 4) := by
  have hne : lam ≠ 0 := by linarith
  calc betaPoisson lam (deltaPoisson lam)
      = Real.exp (lam * extPoissonF lam 1 (deltaPoisson lam) - 5 / 4 - lam) := by
          rw [betaPoisson_apply, extPoissonF_deltaPoisson hlam]; congr 1; field_simp [hne]
    _ = Real.exp (lam * (extPoissonF lam 1 (deltaPoisson lam) - deltaPoisson lam - 1) +
          (lam * deltaPoisson lam - 5 / 4)) := by congr 1; ring
    _ = extPoissonF lam 2 (deltaPoisson lam) * Real.exp (lam * deltaPoisson lam - 5 / 4) :=
          Real.exp_add _ _
    _ = 5 / (4 * lam) * Real.exp (lam * deltaPoisson lam - 5 / 4) := by
          rw [extPoissonF_deltaPoisson hlam]

/-- Continuity of $\lambda \mapsto \gamma_\lambda$ at every $\lambda > 1$. -/
theorem continuousAt_gammaPoisson {lam : ℝ} (hlam : 1 < lam) : ContinuousAt gammaPoisson lam := by
  rw [Metric.continuousAt_iff]; intro ε hε; set g₀ := gammaPoisson lam
  have hpos : 0 < lam := by linarith
  have hlt1 : 1 < lam * extPoissonF lam 2 (g₀ - ε) := by
    have hanti := extPoissonF_strictAnti hpos (by omega : 1 ≤ 2) (by linarith : g₀ - ε < g₀)
    rw [extPoissonF_gammaPoisson hlam] at hanti
    have := mul_lt_mul_of_pos_left hanti hpos; rwa [mul_one_div_cancel hpos.ne'] at this
  have hlt2 : lam * extPoissonF lam 2 (g₀ + ε) < 1 := by
    have hanti := extPoissonF_strictAnti hpos (by omega : 1 ≤ 2) (by linarith : g₀ < g₀ + ε)
    rw [extPoissonF_gammaPoisson hlam] at hanti
    have := mul_lt_mul_of_pos_left hanti hpos; rwa [mul_one_div_cancel hpos.ne'] at this
  have hcont : ∀ y : ℝ, Continuous (fun t ↦ t * extPoissonF t 2 y) := fun y ↦
    continuous_id.mul
      ((contDiff_extPoissonF 2).continuous.comp (continuous_id.prodMk continuous_const))
  have hev := Filter.Eventually.and (Ioi_mem_nhds hlam)
    (((hcont (g₀ - ε)).continuousAt.eventually (lt_mem_nhds hlt1)).and
      ((hcont (g₀ + ε)).continuousAt.eventually (gt_mem_nhds hlt2)))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  obtain ⟨ht1_gt, ht_lo, ht_hi⟩ := hδ_prop ht
  have ht0 : 0 < t := by linarith
  have hanti := extPoissonF_antitone ht0.le 2
  have hfix : t * extPoissonF t 2 (gammaPoisson t) = 1 := by
    rw [extPoissonF_gammaPoisson ht1_gt, mul_one_div_cancel ht0.ne']
  have hlow : g₀ - ε < gammaPoisson t := by
    by_contra hle; push Not at hle; linarith [mul_le_mul_of_nonneg_left (hanti hle) ht0.le]
  have hhigh : gammaPoisson t < g₀ + ε := by
    by_contra hle; push Not at hle; linarith [mul_le_mul_of_nonneg_left (hanti hle) ht0.le]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
/-- Local $C^\infty$ smoothness of $\lambda \mapsto \gamma_\lambda$ at every $\lambda > 1$ via the
implicit function theorem. -/
theorem contDiffAt_gammaPoisson {lam : ℝ} (hlam : 1 < lam) :
    ContDiffAt ℝ ∞ gammaPoisson lam := by
  have hpos : 0 < lam := by linarith
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * extPoissonF p.1 2 p.2 - 1
  let g₀ := gammaPoisson lam
  let u : ℝ × ℝ := (lam, g₀)
  have hcf : ContDiffAt ℝ ∞ f u :=
    ((contDiff_fst.mul (contDiff_extPoissonF 2)).sub contDiff_const).contDiffAt
  have hderiv_y : HasDerivAt (fun y ↦ f (lam, y)) (lam * deriv (extPoissonF lam 2) g₀) g₀ :=
    ((differentiable_extPoissonF_arg lam 2 g₀).hasDerivAt.const_mul lam).sub_const 1
  have hfderiv_inr : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      lam * deriv (extPoissonF lam 2) g₀ := by
    have hcomp := ((hcf.differentiableAt (by simp)).hasFDerivAt).comp g₀
      ((hasFDerivAt_const lam g₀).prodMk (hasFDerivAt_id g₀))
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using
      congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M 1) (HasFDerivAt.unique hcomp hderiv_y.hasFDerivAt)
  have hne : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 ≠ 0 := by
    rw [hfderiv_inr]
    exact mul_ne_zero hpos.ne' (deriv_extPoissonF_neg hpos (by omega : 1 ≤ 2) g₀).ne
  let L := fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL : ∀ y : ℝ, L y = y * L 1 := fun y ↦ by simpa [smul_eq_mul] using map_smul L y 1
  have hinv : L.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [hL, mul_comm ((L 1)⁻¹) x, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      nth_rw 2 [hL]; rw [mul_comm x (L 1), inv_mul_cancel_left₀ hne]
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have htend : Tendsto (fun t ↦ (t, gammaPoisson t)) (𝓝 lam) (𝓝 u) :=
    continuousAt_id.prodMk (continuousAt_gammaPoisson hlam)
  have hfu : f u = 0 := by
    simp only [f, u, g₀, extPoissonF_gammaPoisson hlam, mul_one_div_cancel hpos.ne', sub_self]
  have hev_eq : gammaPoisson =ᶠ[𝓝 lam] hcf.implicitFunction hn hinv := by
    filter_upwards [Ioi_mem_nhds hlam,
      htend.eventually (hcf.eventually_apply_eq_iff_implicitFunction hn hinv)] with t ht1 hiff
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hft : f (t, gammaPoisson t) = 0 := by
      simp only [f, extPoissonF_gammaPoisson ht1, mul_one_div_cancel ht0.ne', sub_self]
    exact (hiff.mp (hft.trans hfu.symm)).symm
  exact (hcf.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq hev_eq
/-- Differentiability of $\lambda \mapsto \gamma_\lambda$ at every $\lambda > 1$. -/
theorem differentiableAt_gammaPoisson {lam : ℝ} (hlam : 1 < lam) :
    DifferentiableAt ℝ gammaPoisson lam :=
  (contDiffAt_gammaPoisson hlam).differentiableAt (by simp)
/-- Explicit derivative (`HasDerivAt`) for $\theta_\lambda = \lambda \gamma_\lambda$ at every
$\lambda > 1$:
$\theta'_\lambda = \frac{\exp(-\lambda \gamma_\lambda) - 1 + 1 / \lambda}{\lambda
\exp(-\lambda \gamma_\lambda) + 1}$. -/
theorem hasDerivAt_mul_gammaPoisson {lam : ℝ} (hlam : 1 < lam) :
    HasDerivAt (fun t ↦ t * gammaPoisson t)
      ((Real.exp (-(lam * gammaPoisson lam)) - 1 + 1 / lam) /
        (lam * Real.exp (-(lam * gammaPoisson lam)) + 1)) lam := by
  have hpos : 0 < lam := by linarith
  let θ : ℝ → ℝ := fun t ↦ t * gammaPoisson t
  have hθ : HasDerivAt θ (deriv θ lam) lam :=
    (differentiableAt_id.mul (differentiableAt_gammaPoisson hlam)).hasDerivAt
  have hev : (fun t ↦ t * Real.exp (-θ t) - θ t) =ᶠ[𝓝 lam] fun t ↦ t - Real.log t := by
    filter_upwards [Ioi_mem_nhds hlam] with t ht; exact mul_exp_neg_mul_gammaPoisson_eq ht
  have hlhs : HasDerivAt (fun t ↦ t * Real.exp (-θ t) - θ t)
      (1 * Real.exp (-θ lam) + lam * (Real.exp (-θ lam) * -deriv θ lam) - deriv θ lam) lam :=
    ((hasDerivAt_id lam).mul hθ.neg.exp).sub hθ
  have hrhs : HasDerivAt (fun t ↦ t - Real.log t) (1 - lam⁻¹) lam :=
    (hasDerivAt_id lam).sub (Real.hasDerivAt_log hpos.ne')
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  have hden : 0 < lam * Real.exp (-θ lam) + 1 := by have := Real.exp_pos (-θ lam); positivity
  have hd_eq : deriv θ lam =
      (Real.exp (-θ lam) - 1 + 1 / lam) / (lam * Real.exp (-θ lam) + 1) := by
    rw [eq_div_iff hden.ne', one_div]; linarith
  exact hd_eq ▸ hθ
/-- Formula for `deriv (fun t ↦ t * gammaPoisson t) lam` when $\lambda > 1$. -/
theorem deriv_mul_gammaPoisson_eq {lam : ℝ} (hlam : 1 < lam) :
    deriv (fun t ↦ t * gammaPoisson t) lam =
      (Real.exp (-(lam * gammaPoisson lam)) - 1 + 1 / lam) /
        (lam * Real.exp (-(lam * gammaPoisson lam)) + 1) :=
  (hasDerivAt_mul_gammaPoisson hlam).deriv

end ThresholdPoints

/-! ### 3. Positivity of `poissonH2Bracket` on $[0, \gamma_\lambda]$ for $\lambda \ge 2$ -/
section LowerSubintervalPositivity

/-- Strict monotonicity of $x \mapsto \beta_\lambda(x)$ on $[0, \gamma_\lambda]$ for all
$\lambda > 1$. -/
theorem betaPoisson_strictMonoOn_Icc_gammaPoisson {lam : ℝ} (hlam : 1 < lam) :
    StrictMonoOn (betaPoisson lam) (Icc 0 (gammaPoisson lam)) := by
  have hpos : 0 < lam := by linarith
  have hcont : ContinuousOn (betaPoisson lam) (Icc 0 (gammaPoisson lam)) :=
    (continuous_iff_continuousAt.mpr
      fun x ↦ (hasDerivAt_betaPoisson lam x).continuousAt).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (gammaPoisson lam)) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hf2_ge : 1 / lam ≤ extPoissonF lam 2 x := (le_gammaPoisson_iff hlam).mp hx.2.le
  have hf1_pos := extPoissonF_pos lam 1 x
  have hmul : extPoissonF lam 1 x + 1 / lam ≤
      (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 2 x := by
    calc extPoissonF lam 1 x + 1 / lam
        = (lam * extPoissonF lam 1 x + 1) * (1 / lam) := by field_simp [hpos.ne']
      _ ≤ (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 2 x :=
          mul_le_mul_of_nonneg_left hf2_ge (by positivity)
  have hbr_pos : 0 < -extPoissonF lam 1 x +
      (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 2 x := by
    have : 0 < 1 / lam := by positivity
    linarith
  rw [deriv_betaPoisson_eq]; have hb_pos := betaPoisson_pos lam x; positivity

private lemma sub_log_strictMonoOn_Ici_one :
    StrictMonoOn (fun t : ℝ ↦ t - Real.log t) (Ici 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t - Real.log t) (Ici 1) :=
    continuousOn_id.sub (Real.continuousOn_log.mono fun t ht ↦ by simp; linarith [mem_Ici.mp ht])
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht_pos : 0 < t := by linarith [mem_Ioi.mp ht]
  have hd : HasDerivAt (fun s : ℝ ↦ s - Real.log s) (1 - t⁻¹) t :=
    (hasDerivAt_id t).sub (Real.hasDerivAt_log ht_pos.ne')
  rw [hd.deriv]; linarith [inv_lt_one_of_one_lt₀ ht]

private lemma five_halves_exp_neg_five_fourths_mul_gt_one :
    1 < (5 / 2 : ℝ) * Real.exp (-5 / 4) * (3 - Real.log 2) := by
  have hpow : (11 / 16 : ℝ) ^ 4 ≤ (Real.exp (-5 / 16)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-5 / 16 : ℝ)]) 4
  rw [← Real.exp_nat_mul, show (4 : ℕ) * (-5 / 16 : ℝ) = -5 / 4 by norm_num] at hpow
  have hexp_pos : 0 < Real.exp (-5 / 4) := Real.exp_pos _
  nlinarith [Real.log_two_lt_d9]

/-- Uniform lower bound $1 < 2 \lambda \beta_\lambda(x) (\lambda F_{1,\lambda}(x) + 1)$ for
$\lambda \ge 2$ and $x \in [\delta_\lambda, \gamma_\lambda]$. -/
theorem two_mul_beta_mul_gt_one_on_delta_gamma {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Icc (deltaPoisson lam) (gammaPoisson lam)) :
    1 < 2 * lam * betaPoisson lam x * (lam * extPoissonF lam 1 x + 1) := by
  have h1 : 1 < lam := by linarith
  have h54 : 5 / 4 < lam := by linarith
  have hpos : 0 < lam := by linarith
  have hd_pos := deltaPoisson_pos h54
  have hg_pos := gammaPoisson_pos h1
  have hβ_ge : betaPoisson lam (deltaPoisson lam) ≤ betaPoisson lam x :=
    (betaPoisson_strictMonoOn_Icc_gammaPoisson h1).monotoneOn
      ⟨hd_pos.le, (deltaPoisson_lt_gammaPoisson h54).le⟩ ⟨(hd_pos.trans_le hx.1).le, hx.2⟩ hx.1
  have hf1_ge : extPoissonF lam 1 (gammaPoisson lam) ≤ extPoissonF lam 1 x :=
    extPoissonF_antitone hpos.le 1 hx.2
  have hprod_ge : 2 * lam * betaPoisson lam (deltaPoisson lam) *
        (lam * extPoissonF lam 1 (gammaPoisson lam) + 1) ≤
      2 * lam * betaPoisson lam x * (lam * extPoissonF lam 1 x + 1) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hβ_ge (by positivity)) (by nlinarith) ?_ ?_
    · have := extPoissonF_pos lam 1 (gammaPoisson lam); positivity
    · have := betaPoisson_pos lam x; positivity
  have hlhs_eq : 2 * lam * betaPoisson lam (deltaPoisson lam) *
        (lam * extPoissonF lam 1 (gammaPoisson lam) + 1) =
      5 / 2 * Real.exp (lam * deltaPoisson lam - 5 / 4) *
        (lam * gammaPoisson lam + lam - Real.log lam + 1) := by
    rw [betaPoisson_deltaPoisson_eq h54, mul_extPoissonF_one_gammaPoisson_eq h1]
    field_simp [hpos.ne']; ring
  have hexp_gt : Real.exp (-5 / 4) < Real.exp (lam * deltaPoisson lam - 5 / 4) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hlog_ge : 2 - Real.log 2 ≤ lam - Real.log lam :=
    sub_log_strictMonoOn_Ici_one.monotoneOn (by norm_num : (2 : ℝ) ∈ Ici 1)
      (by simp; linarith) hlam
  have hlin_gt : 3 - Real.log 2 < lam * gammaPoisson lam + lam - Real.log lam + 1 := by nlinarith
  have hlin_pos : 0 < 3 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  have hstrict : (5 / 2 : ℝ) * Real.exp (-5 / 4) * (3 - Real.log 2) <
      5 / 2 * Real.exp (lam * deltaPoisson lam - 5 / 4) *
        (lam * gammaPoisson lam + lam - Real.log lam + 1) := by
    have hexp_pos := Real.exp_pos (-5 / 4); nlinarith
  linarith [five_halves_exp_neg_five_fourths_mul_gt_one, hlhs_eq]

/-- Strict inequality $0 < 2 A_3 - A_5$ for $\lambda \ge 2$ and
$x \in [\delta_\lambda, \gamma_\lambda]$. -/
theorem convexity_lem_5 {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Icc (deltaPoisson lam) (gammaPoisson lam)) :
    0 < 2 * poissonH2Term3 lam x - poissonH2Term5 lam x := by
  have hpos : 0 < lam := by linarith
  have hsub_pos : 0 < alphaPoisson lam x - betaPoisson lam x :=
    sub_pos.mpr (betaPoisson_lt_alphaPoisson hpos ((deltaPoisson_pos (by linarith)).trans_le hx.1))
  have hf1_pos := extPoissonF_pos lam 1 x; have hf2_pos := extPoissonF_pos lam 2 x
  have hmain : 0 < 2 * lam * betaPoisson lam x * (lam * extPoissonF lam 1 x + 1) - 1 :=
    sub_pos.mpr (two_mul_beta_mul_gt_one_on_delta_gamma hlam hx)
  rw [show 2 * poissonH2Term3 lam x - poissonH2Term5 lam x =
      lam * (alphaPoisson lam x - betaPoisson lam x) * extPoissonF lam 1 x * extPoissonF lam 2 x *
        (2 * lam * betaPoisson lam x * (lam * extPoissonF lam 1 x + 1) - 1) by
    rw [poissonH2Term3_apply, poissonH2Term5_apply]; ring]; positivity

/-- Nonnegativity $0 \le A_4 - A_6$ for $\lambda \ge 2$ and $0 \le x \le \gamma_\lambda$. -/
theorem term4_sub_term6_nonneg_of_le_gamma {lam x : ℝ} (hlam : 2 ≤ lam) (hx0 : 0 ≤ x)
    (hxg : x ≤ gammaPoisson lam) : 0 ≤ poissonH2Term4 lam x - poissonH2Term6 lam x := by
  have hpos : 0 < lam := by linarith
  have hf2_ge : 1 / lam ≤ extPoissonF lam 2 x := (le_gammaPoisson_iff (by linarith)).mp hxg
  have hlam_f2 : 0 ≤ lam * extPoissonF lam 2 x - 1 := by
    have := mul_le_mul_of_nonneg_left hf2_ge hpos.le
    rw [mul_one_div_cancel hpos.ne'] at this; linarith
  have hsub_nn : 0 ≤ alphaPoisson lam x - betaPoisson lam x :=
    sub_nonneg.mpr (betaPoisson_le_alphaPoisson hpos.le hx0)
  have hf2_nn := (extPoissonF_pos lam 2 x).le
  rw [show poissonH2Term4 lam x - poissonH2Term6 lam x =
      (alphaPoisson lam x - betaPoisson lam x) * (lam * extPoissonF lam 1 x + 1) ^ 2 *
        extPoissonF lam 2 x * (lam * extPoissonF lam 2 x - 1) by
    rw [poissonH2Term4_apply, poissonH2Term6_apply]; ring]; positivity

/-- Strict positivity $0 < 2 A_7 - A_8$ for $\lambda \ge 2$ and $x \le \gamma_\lambda$. -/
theorem two_term7_sub_term8_pos_of_le_gamma {lam x : ℝ} (hlam : 2 ≤ lam)
    (hxg : x ≤ gammaPoisson lam) : 0 < 2 * poissonH2Term7 lam x - poissonH2Term8 lam x := by
  have hpos : 0 < lam := by linarith
  have hf2_ge : 1 / lam ≤ extPoissonF lam 2 x := (le_gammaPoisson_iff (by linarith)).mp hxg
  have hlam_f2 : 0 < 2 * lam * extPoissonF lam 2 x - 1 := by
    have := mul_le_mul_of_nonneg_left hf2_ge hpos.le
    rw [mul_one_div_cancel hpos.ne'] at this; linarith
  have hb_pos := betaPoisson_pos lam x; have hf1_pos := extPoissonF_pos lam 1 x
  rw [show 2 * poissonH2Term7 lam x - poissonH2Term8 lam x =
      betaPoisson lam x * extPoissonF lam 1 x * (lam * extPoissonF lam 1 x + 1) *
        (2 * lam * extPoissonF lam 2 x - 1) by
    rw [poissonH2Term7_apply, poissonH2Term8_apply]; ring]; positivity

/-- Nonnegativity $0 \le A_4 - A_5 - A_6$ for $\lambda \ge 2$ and $0 \le x \le \delta_\lambda$. -/
theorem term4_sub_term5_sub_term6_nonneg_of_le_delta {lam x : ℝ} (hlam : 2 ≤ lam) (hx0 : 0 ≤ x)
    (hxd : x ≤ deltaPoisson lam) :
    0 ≤ poissonH2Term4 lam x - poissonH2Term5 lam x - poissonH2Term6 lam x := by
  have hpos : 0 < lam := by linarith
  have hf2_ge : 5 / (4 * lam) ≤ extPoissonF lam 2 x :=
    (le_deltaPoisson_iff (by linarith)).mp hxd
  have hlam_f2 : 5 / 4 ≤ lam * extPoissonF lam 2 x := by
    have := mul_le_mul_of_nonneg_left hf2_ge hpos.le
    have hsimp : lam * (5 / (4 * lam)) = 5 / 4 := by field_simp [hpos.ne']
    linarith
  have hsub_nn : 0 ≤ alphaPoisson lam x - betaPoisson lam x :=
    sub_nonneg.mpr (betaPoisson_le_alphaPoisson hpos.le hx0)
  have hf2_nn := (extPoissonF_pos lam 2 x).le
  have hquad : 0 ≤ (lam * extPoissonF lam 2 x - 1) * (lam * extPoissonF lam 1 x + 1) ^ 2 -
      lam * extPoissonF lam 1 x := by
    linarith [sq_nonneg (lam * extPoissonF lam 1 x - 1),
      mul_nonneg (by linarith : 0 ≤ lam * extPoissonF lam 2 x - 5 / 4)
        (sq_nonneg (lam * extPoissonF lam 1 x + 1))]
  rw [show poissonH2Term4 lam x - poissonH2Term5 lam x - poissonH2Term6 lam x =
      (alphaPoisson lam x - betaPoisson lam x) * extPoissonF lam 2 x *
        ((lam * extPoissonF lam 2 x - 1) * (lam * extPoissonF lam 1 x + 1) ^ 2 -
          lam * extPoissonF lam 1 x) by
    rw [poissonH2Term4_apply, poissonH2Term5_apply, poissonH2Term6_apply]; ring]; positivity

/-- Strict positivity $0 < A_4 - A_5 - A_6$ for $\lambda \ge 2$ and
$x \in (0, \delta_\lambda]$. -/
theorem term4_sub_term5_sub_term6_pos_of_mem_Ioc_delta {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Ioc 0 (deltaPoisson lam)) :
    0 < poissonH2Term4 lam x - poissonH2Term5 lam x - poissonH2Term6 lam x := by
  have h1 : 1 < lam := by linarith
  have h54 : 5 / 4 < lam := by linarith
  have hpos : 0 < lam := by linarith
  have hf2_ge : 5 / (4 * lam) ≤ extPoissonF lam 2 x := (le_deltaPoisson_iff h54).mp hx.2
  have hlam_f2 : 5 / 4 ≤ lam * extPoissonF lam 2 x := by
    have := mul_le_mul_of_nonneg_left hf2_ge hpos.le
    have hsimp : lam * (5 / (4 * lam)) = 5 / 4 := by field_simp [hpos.ne']
    linarith
  have hsub_pos : 0 < alphaPoisson lam x - betaPoisson lam x :=
    sub_pos.mpr (betaPoisson_lt_alphaPoisson hpos hx.1)
  have hf2_pos := extPoissonF_pos lam 2 x
  have hf1_ge : extPoissonF lam 1 (gammaPoisson lam) ≤ extPoissonF lam 1 x :=
    extPoissonF_antitone hpos.le 1 (hx.2.trans (deltaPoisson_lt_gammaPoisson h54).le)
  have hlog_ge : 2 - Real.log 2 ≤ lam - Real.log lam :=
    sub_log_strictMonoOn_Ici_one.monotoneOn (by norm_num : (2 : ℝ) ∈ Ici 1)
      (by simp; linarith) hlam
  have hlam_f1_gt : 1 < lam * extPoissonF lam 1 x := by
    have hg_pos := gammaPoisson_pos h1
    have hmul_ge : lam * extPoissonF lam 1 (gammaPoisson lam) ≤ lam * extPoissonF lam 1 x :=
      mul_le_mul_of_nonneg_left hf1_ge hpos.le
    rw [mul_extPoissonF_one_gammaPoisson_eq h1] at hmul_ge
    nlinarith [Real.log_two_lt_d9]
  have hquad_pos : 0 < (lam * extPoissonF lam 2 x - 1) * (lam * extPoissonF lam 1 x + 1) ^ 2 -
      lam * extPoissonF lam 1 x := by
    linarith [sq_pos_of_pos (by linarith : 0 < lam * extPoissonF lam 1 x - 1),
      mul_nonneg (by linarith : 0 ≤ lam * extPoissonF lam 2 x - 5 / 4)
        (sq_nonneg (lam * extPoissonF lam 1 x + 1))]
  rw [show poissonH2Term4 lam x - poissonH2Term5 lam x - poissonH2Term6 lam x =
      (alphaPoisson lam x - betaPoisson lam x) * extPoissonF lam 2 x *
        ((lam * extPoissonF lam 2 x - 1) * (lam * extPoissonF lam 1 x + 1) ^ 2 -
          lam * extPoissonF lam 1 x) by
    rw [poissonH2Term4_apply, poissonH2Term5_apply, poissonH2Term6_apply]; ring]; positivity

/-- Combined positivity $0 < 2 A_3 - A_5 + A_4 - A_6 + 2 A_7 - A_8$ on
$[\delta_\lambda, \gamma_\lambda]$ for $\lambda \ge 2$. -/
theorem subinterval_delta_gamma_pos {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Icc (deltaPoisson lam) (gammaPoisson lam)) :
    0 < 2 * poissonH2Term3 lam x - poissonH2Term5 lam x + poissonH2Term4 lam x -
      poissonH2Term6 lam x + 2 * poissonH2Term7 lam x - poissonH2Term8 lam x := by
  have hx0 : 0 ≤ x := (deltaPoisson_pos (by linarith)).le.trans hx.1
  linarith [convexity_lem_5 hlam hx, term4_sub_term6_nonneg_of_le_gamma hlam hx0 hx.2,
    two_term7_sub_term8_pos_of_le_gamma hlam hx.2]

/-- Combined positivity $0 < 2 A_7 - A_8 + A_4 - A_5 - A_6$ on $[0, \delta_\lambda]$ for
$\lambda \ge 2$. -/
theorem subinterval_zero_delta_pos {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Icc 0 (deltaPoisson lam)) :
    0 < 2 * poissonH2Term7 lam x - poissonH2Term8 lam x + poissonH2Term4 lam x -
      poissonH2Term5 lam x - poissonH2Term6 lam x := by
  have hxg : x ≤ gammaPoisson lam := hx.2.trans (deltaPoisson_lt_gammaPoisson (by linarith)).le
  linarith [two_term7_sub_term8_pos_of_le_gamma hlam hxg,
    term4_sub_term5_sub_term6_nonneg_of_le_delta hlam hx.1 hx.2]

/-- Master lower sub-interval theorem: `0 < poissonH2Bracket lam x` for all $\lambda \ge 2$ and
$x \in [0, \gamma_\lambda]$. -/
theorem poissonH2Bracket_pos_of_mem_Icc_gammaPoisson {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Icc 0 (gammaPoisson lam)) : 0 < poissonH2Bracket lam x := by
  have hpos : 0 < lam := by linarith
  have h1 := poissonH2Term1_nonneg lam x
  have h2 := poissonH2Term2_pos hpos x
  rw [poissonH2Bracket_apply]
  rcases le_or_gt x (deltaPoisson lam) with hxd | hdx
  · linarith [poissonH2Term3_nonneg hpos.le hx.1, subinterval_zero_delta_pos hlam ⟨hx.1, hxd⟩]
  · linarith [subinterval_delta_gamma_pos hlam ⟨hdx.le, hx.2⟩]

/-- Intended-domain non-vacuity witness at $\lambda = 2$: the threshold points satisfy
$0 < \delta_2 < \gamma_2 < c_{1,2}$ and the second derivative $H''_{2,2}(x)$ is strictly positive
across $[0, \gamma_2]$. -/
theorem poissonTwoJumpSubintervals_nonvacuous :
    0 < deltaPoisson 2 ∧ deltaPoisson 2 < gammaPoisson 2 ∧ gammaPoisson 2 < cPoisson 1 2 ∧
      ∀ x ∈ Icc 0 (gammaPoisson 2),
        0 < deriv^[2] (jumpNormalMap (poissonMeasure (2 : ℝ).toNNReal) 2) x := by
  refine ⟨deltaPoisson_pos (by norm_num), deltaPoisson_lt_gammaPoisson (by norm_num),
    gammaPoisson_lt_cPoisson_one (by norm_num), fun x hx ↦ ?_⟩
  rw [deriv2_jumpNormalMap_two_poisson_eq (by norm_num) x]
  have hH := jumpNormalMap_two_poisson_pos (by norm_num : (0 : ℝ) ≤ 2) x
  have hB := poissonH2Bracket_pos_of_mem_Icc_gammaPoisson le_rfl hx
  positivity

end LowerSubintervalPositivity

end Papers.arxiv_2205_02124
