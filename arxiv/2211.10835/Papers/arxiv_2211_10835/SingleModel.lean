module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Gabriel Farcas, Benjamin
   Peherstorfer, Tobias Neckel, Frank Jenko, Hans-Joachim Bungartz, "Context-aware learning of
   hierarchies of low-fidelity models for multi-fidelity uncertainty quantification",
   arXiv:2211.10835v1, https://arxiv.org/abs/2211.10835. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10835.RateFunctions
public import Papers.arxiv_2211_10835.StaticMFMC

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Model Context-Aware Multi-Fidelity Monte Carlo Optimization

This module formalizes the single-low-fidelity-model ($k = 1$) context-aware multi-fidelity Monte
Carlo (CA-MFMC) MSE upper-bound chain, the univariate optimization objective $u_1$, existence and
uniqueness of the optimal training sample allocation $n_1^*$ (Proposition 1 and Remark 1), the
budget-independent upper bound $n_1^* \le \max\{1, \bar{n}_1\}$ (Proposition 2), and the Thermal
Block reduced-basis (RB) single-model numerical instantiation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_10835.caBiFidelityMSE_le_mean_ineq`,
  `Papers.arxiv_2211_10835.caBiFidelityMSE_le_rho`,
  `Papers.arxiv_2211_10835.caBiFidelityMSE_le_general_rates`, and
  `Papers.arxiv_2211_10835.caMFMCMSE_one_le_general_rates`: the three-step upper-bound chain
  for the $k = 1$ CA-MFMC MSE using the arithmetic-geometric mean inequality, $\rho_1^2 \le 1$,
  and general accuracy and evaluation-cost rate bounds.
* `Papers.arxiv_2211_10835.caMFMCObj1D`: the univariate objective
  $u_1(n_1) = \frac{1}{p - n_1}(c_{a,1} r_{a,1}(n_1) + c_{c,1} r_{c,1}(n_1))$ on $[1, p - 1]$,
  together with positivity, continuity, and first and second derivative identities.
* `Papers.arxiv_2211_10835.prop_obj_1D_convexity`: Proposition 1 establishing a unique global
  minimizer $n_1^* \in [1, p - 1]$ of $u_1$ under $c_{a,1} r_{a,1}'' + c_{c,1} r_{c,1}'' > 0$,
  together with the left-boundary, right-boundary, and interior stationary-point characterizations.
* `Papers.arxiv_2211_10835.prop_obj_1D_convexity_of_strictConvexOn` and
  `Papers.arxiv_2211_10835.prop_obj_1D_convexity_of_canonical_rates`: Remark 1 extensions to
  strictly convex accuracy rates paired with convex cost rates and to all canonical algebraic and
  exponential rate pairs.
* `Papers.arxiv_2211_10835.prop_obj_1D_n_star_boundness`,
  `Papers.arxiv_2211_10835.prop_obj_1D_n_star_boundness_algebraic`, and
  `Papers.arxiv_2211_10835.prop_obj_1D_n_star_boundness_exp_algebraic`: Proposition 2 proving
  uniqueness of the positive stationary point $\bar{n}_1$ of $c_{a,1} r_{a,1}' + c_{c,1} r_{c,1}'$
  and the budget-independent bound $n_1^* \le \max\{1, \bar{n}_1\}$.
* `Papers.arxiv_2211_10835.tb_rb_n1_star_existsUnique_le_18`: instantiation of Propositions 1
  and 2 to the Thermal Block RB low-fidelity model ($c_{a,1} = 0.6312$, $\alpha_1 = 0.5754$,
  $c_{c,1} = 9.6233 \times 10^{-5}$, $\beta_1 = 1.0704$), proving $\bar{n}_1 < 18$ and
  $n_1^* \le 18$ for every budget $p \ge 2$.

## Source correspondence

* Eqs. (3.2)–(3.4): `caBiFidelityMSE_le_mean_ineq`,
  `caBiFidelityMSE_le_rho`, `caBiFidelityMSE_le_general_rates`, `caMFMCMSE_one_le_general_rates`.
* Eq. (3.5), Eq. (3.8): `caMFMCObj1D`, `deriv_caMFMCObj1D`,
  `iteratedDeriv_two_caMFMCObj1D`.
* Proposition 1, Eq. (3.6): `prop_obj_1D_convexity`,
  `caMFMCObj1D_isMinOn_left_of_deriv_pos`, `caMFMCObj1D_isMinOn_right_of_deriv_neg`,
  `iteratedDeriv_two_caMFMCObj1D_pos_of_stationary`.
* Remark 1 following Proposition 1: `prop_obj_1D_convexity_of_strictConvexOn`,
  `prop_obj_1D_convexity_of_canonical_rates`.
* Proposition 2, Eq. (3.10): `prop_obj_1D_n_star_boundness`,
  `prop_obj_1D_n_star_boundness_algebraic`, `prop_obj_1D_n_star_boundness_exp_algebraic`.
* Thermal Block RB parameters and single-model bound ($n_1^* \le 18$): `tbRBCa1`, `tbRBAlpha1`,
  `tbRBCc1`, `tbRBBeta1`, `tbRBObjective`, `tb_rb_existsUnique_stationary_lt_18`,
  `tb_rb_n1_star_existsUnique_le_18`.

## Formalization Notes

* In the remark following Proposition 1, strict convexity of $r_{a,1}$ and convexity of $r_{c,1}$
  are stated to yield the strict second-derivative inequality
  $c_{a,1} r_{a,1}''(n_1) + c_{c,1} r_{c,1}''(n_1) > 0$ on $[1, p - 1]$. As shown in
  `counterexample_remark1_strictConvex_secondDeriv_zero` (`RateFunctions.lean`), $r_{a,1}''$ can
  vanish at isolated points for general smooth strictly convex accuracy rates; accordingly,
  `prop_obj_1D_convexity_of_strictConvexOn` establishes unique global minimality directly from
  `StrictConvexOn` and `ConvexOn` via `existsUnique_isMinOn_ratioObjective_of_strictConvexOn`.
-/

public section

namespace Papers.arxiv_2211_10835

/-! ### 1. Single-Model ($k = 1$) CA-MFMC MSE Upper-Bound Chain -/

/-- First step of the 1D CA-MFMC MSE upper-bound chain: applying the arithmetic-geometric mean
inequality $(\sqrt{a} + \sqrt{b})^2 \le 2(a + b)$ yields
$\mathrm{MSE} \le \frac{\sigma_0^2}{p - n_1}(2(1 - \rho_1(n_1)^2) + 2 w_1(n_1)\rho_1(n_1)^2)$. -/
theorem caBiFidelityMSE_le_mean_ineq (σ₀ : ℝ) {p n₁ : ℝ} {w₁ ρ₁ : ℝ → ℝ}
    (hn₁p : n₁ < p) (hw₁ : 0 ≤ w₁ n₁) (hρ₁ : ρ₁ n₁ ^ 2 ≤ 1) :
    caBiFidelityMSE σ₀ p n₁ w₁ ρ₁ ≤
      (σ₀ ^ 2 / (p - n₁)) * (2 * (1 - ρ₁ n₁ ^ 2) + 2 * w₁ n₁ * ρ₁ n₁ ^ 2) := by
  rw [caBiFidelityMSE_apply]
  have hmean :=
    sq_add_sqrt_le_two_mul_add (sub_nonneg.mpr hρ₁) (mul_nonneg hw₁ (sq_nonneg (ρ₁ n₁)))
  have hfac : 0 ≤ σ₀ ^ 2 / (p - n₁) := div_nonneg (sq_nonneg σ₀) (sub_pos.mpr hn₁p).le
  have hmul := mul_le_mul_of_nonneg_left hmean hfac
  linarith [show (σ₀ ^ 2 / (p - n₁)) * (2 * (1 - ρ₁ n₁ ^ 2 + w₁ n₁ * ρ₁ n₁ ^ 2)) =
    (σ₀ ^ 2 / (p - n₁)) * (2 * (1 - ρ₁ n₁ ^ 2) + 2 * w₁ n₁ * ρ₁ n₁ ^ 2) by ring]

/-- Second step of the 1D CA-MFMC MSE upper-bound chain: using $\rho_1(n_1)^2 \le 1$ and
$w_1(n_1) \ge 0$ simplifies the bound to
$\mathrm{MSE} \le \frac{2 \sigma_0^2}{p - n_1}(1 - \rho_1(n_1)^2 + w_1(n_1))$. -/
theorem caBiFidelityMSE_le_rho (σ₀ : ℝ) {p n₁ : ℝ} {w₁ ρ₁ : ℝ → ℝ}
    (hn₁p : n₁ < p) (hw₁ : 0 ≤ w₁ n₁) (hρ₁ : ρ₁ n₁ ^ 2 ≤ 1) :
    caBiFidelityMSE σ₀ p n₁ w₁ ρ₁ ≤ (2 * σ₀ ^ 2 / (p - n₁)) * (1 - ρ₁ n₁ ^ 2 + w₁ n₁) :=
  caBiFidelityMSE_le_two_mul_one_sub_sq_add_cost σ₀ hn₁p hw₁ hρ₁

/-- Third step of the 1D CA-MFMC MSE upper-bound chain under general accuracy and cost rate bounds:
for $0 < n_1 < p$,
$\mathrm{MSE} \le \frac{2\sigma_0^2}{p - n_1}(c_{a,1} r_{a,1}(n_1) + c_{c,1} r_{c,1}(n_1))$. -/
theorem caBiFidelityMSE_le_general_rates (σ₀ : ℝ) {p n₁ c_a₁ c_c₁ : ℝ}
    {w₁ ρ₁ r_a₁ r_c₁ : ℝ → ℝ}
    (hn₁0 : 0 < n₁) (hn₁p : n₁ < p) (hw₁ : 0 ≤ w₁ n₁) (hρ₁ : ρ₁ n₁ ^ 2 ≤ 1)
    (hacc : SatisfiesAccuracyRateBound ρ₁ c_a₁ r_a₁)
    (hcost : SatisfiesCostRateBound w₁ c_c₁ r_c₁) :
    caBiFidelityMSE σ₀ p n₁ w₁ ρ₁ ≤
      (2 * σ₀ ^ 2 / (p - n₁)) * (c_a₁ * r_a₁ n₁ + c_c₁ * r_c₁ n₁) := by
  refine (caBiFidelityMSE_le_rho σ₀ hn₁p hw₁ hρ₁).trans ?_
  have hfac : 0 ≤ 2 * σ₀ ^ 2 / (p - n₁) :=
    div_nonneg (mul_nonneg zero_le_two (sq_nonneg σ₀)) (sub_pos.mpr hn₁p).le
  exact mul_le_mul_of_nonneg_left (add_le_add (hacc.bound hn₁0) (hcost.bound hn₁0)) hfac

/-- General-rate MSE upper bound for `caMFMCMSE` specialized to $k = 1$ via
`caMFMCMSE_one_eq_caBiFidelityMSE`. -/
theorem caMFMCMSE_one_le_general_rates (σ₀ p : ℝ) (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ)
    {c_a₁ c_c₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hw₀ : w 0 (n 0) = 1) (hρ₀ : |ρ 0 (n 0)| = 1) (hρ₂ : ρ 2 (n 2) = 0)
    (hn₁0 : 0 < n 1) (hn₁p : n 1 < p) (hw₁ : 0 ≤ w 1 (n 1)) (hρ₁ : ρ 1 (n 1) ^ 2 ≤ 1)
    (hacc : SatisfiesAccuracyRateBound (ρ 1) c_a₁ r_a₁)
    (hcost : SatisfiesCostRateBound (w 1) c_c₁ r_c₁) :
    caMFMCMSE 1 σ₀ p n w ρ ≤
      (2 * σ₀ ^ 2 / (p - n 1)) * (c_a₁ * r_a₁ (n 1) + c_c₁ * r_c₁ (n 1)) := by
  rw [caMFMCMSE_one_eq_caBiFidelityMSE σ₀ p n w ρ hw₀ hρ₀ hρ₂]
  exact caBiFidelityMSE_le_general_rates σ₀ hn₁0 hn₁p hw₁ hρ₁ hacc hcost

/-! ### 2. Single-Model Optimization Objective $u_1$ -/

/-- Univariate optimization objective
$u_1(n_1) = \frac{1}{p - n_1}(c_{a,1} r_{a,1}(n_1) + c_{c,1} r_{c,1}(n_1))$ for single-model
CA-MFMC training allocation. -/
@[nolint defsWithUnderscore]
noncomputable def caMFMCObj1D (p c_a₁ : ℝ) (r_a₁ : ℝ → ℝ) (c_c₁ : ℝ) (r_c₁ : ℝ → ℝ)
    (n₁ : ℝ) : ℝ :=
  ratioObjective p (fun n ↦ c_a₁ * r_a₁ n + c_c₁ * r_c₁ n) n₁

theorem caMFMCObj1D_def (p c_a₁ : ℝ) (r_a₁ : ℝ → ℝ) (c_c₁ : ℝ) (r_c₁ : ℝ → ℝ) :
    caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁ =
      ratioObjective p (fun n ↦ c_a₁ * r_a₁ n + c_c₁ * r_c₁ n) := by rfl

@[simp, grind =]
theorem caMFMCObj1D_apply (p c_a₁ : ℝ) (r_a₁ : ℝ → ℝ) (c_c₁ : ℝ) (r_c₁ : ℝ → ℝ) (n₁ : ℝ) :
    caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁ n₁ =
      1 / (p - n₁) * (c_a₁ * r_a₁ n₁ + c_c₁ * r_c₁ n₁) := by
  rw [caMFMCObj1D_def, ratioObjective_apply]

/-- Division form of `caMFMCObj1D`. -/
theorem caMFMCObj1D_eq_div (p c_a₁ : ℝ) (r_a₁ : ℝ → ℝ) (c_c₁ : ℝ) (r_c₁ : ℝ → ℝ) (n₁ : ℝ) :
    caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁ n₁ =
      (c_a₁ * r_a₁ n₁ + c_c₁ * r_c₁ n₁) / (p - n₁) := by
  rw [caMFMCObj1D_apply, one_div_mul_eq_div]

/-- Connection between `caBiFidelityMSE` and `caMFMCObj1D`:
$\mathrm{MSE} \le 2\sigma_0^2 \, u_1(n_1)$. -/
theorem caBiFidelityMSE_le_mul_caMFMCObj1D (σ₀ : ℝ) {p n₁ c_a₁ c_c₁ : ℝ}
    {w₁ ρ₁ r_a₁ r_c₁ : ℝ → ℝ}
    (hn₁0 : 0 < n₁) (hn₁p : n₁ < p) (hw₁ : 0 ≤ w₁ n₁) (hρ₁ : ρ₁ n₁ ^ 2 ≤ 1)
    (hacc : SatisfiesAccuracyRateBound ρ₁ c_a₁ r_a₁)
    (hcost : SatisfiesCostRateBound w₁ c_c₁ r_c₁) :
    caBiFidelityMSE σ₀ p n₁ w₁ ρ₁ ≤
      2 * σ₀ ^ 2 * caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁ n₁ := by
  refine (caBiFidelityMSE_le_general_rates σ₀ hn₁0 hn₁p hw₁ hρ₁ hacc hcost).trans_eq ?_
  rw [caMFMCObj1D_eq_div]
  ring

private lemma rateComb_eq_comb_zero (c_a₁ c_c₁ : ℝ) (r_a₁ r_c₁ : ℝ → ℝ) :
    (fun n ↦ c_a₁ * r_a₁ n + c_c₁ * r_c₁ n) =
      fun n ↦ (0 : ℝ) + c_a₁ * r_a₁ n + c_c₁ * r_c₁ n := by
  ext n; ring

private lemma contDiffOn_two_rateComb {c_a₁ c_c₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁) :
    ContDiffOn ℝ 2 (fun n ↦ c_a₁ * r_a₁ n + c_c₁ * r_c₁ n) (Set.Ioi 0) := by
  rw [rateComb_eq_comb_zero]
  exact contDiffOn_two_comb 0 c_a₁ c_c₁ hra.contDiffOn hrc.contDiffOn

/-- Strict positivity of `caMFMCObj1D` on $(0, p)$ when $c_{a,1}, c_{c,1} > 0$ and
$r_{a,1}, r_{c,1}$ are accuracy and cost rate functions. -/
theorem caMFMCObj1D_pos_of_mem_Ioo {p c_a₁ c_c₁ n₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁)
    (hca : 0 < c_a₁) (hcc : 0 < c_c₁) (hn₁0 : 0 < n₁) (hn₁p : n₁ < p) :
    0 < caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁ n₁ := by
  rw [caMFMCObj1D_eq_div]
  have ha := mul_pos hca (hra.pos hn₁0)
  have hc := mul_pos hcc (hrc.pos hn₁0)
  have hden : 0 < p - n₁ := sub_pos.mpr hn₁p
  positivity

/-- Strict positivity of `caMFMCObj1D` on $[1, p - 1]$ when $c_{a,1}, c_{c,1} > 0$ and
$r_{a,1}, r_{c,1}$ are accuracy and cost rate functions. -/
theorem caMFMCObj1D_pos {p c_a₁ c_c₁ n₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁)
    (hca : 0 < c_a₁) (hcc : 0 < c_c₁) (hn₁ : n₁ ∈ Set.Icc 1 (p - 1)) :
    0 < caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁ n₁ :=
  caMFMCObj1D_pos_of_mem_Ioo hra hrc hca hcc
    (lt_of_lt_of_le zero_lt_one hn₁.1) (by linarith [hn₁.2])

/-- Continuity of `caMFMCObj1D` on $[1, p - 1]$. -/
theorem continuousOn_caMFMCObj1D {p c_a₁ c_c₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁) :
    ContinuousOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) := by
  rw [caMFMCObj1D_def]
  exact continuousOn_ratioObjective
    ((contDiffOn_two_rateComb hra hrc).continuousOn.mono fun _ hx ↦
      lt_of_lt_of_le zero_lt_one hx.1)

/-- Differentiability of `caMFMCObj1D` at every $n_1 \in (0, p)$. -/
theorem differentiableAt_caMFMCObj1D {p c_a₁ c_c₁ n₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁)
    (hn₁0 : 0 < n₁) (hn₁p : n₁ < p) :
    DifferentiableAt ℝ (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) n₁ := by
  rw [caMFMCObj1D_def]
  exact differentiableAt_ratioObjective (contDiffOn_two_rateComb hra hrc) hn₁0 hn₁p

/-- First derivative of `caMFMCObj1D` at $n_1 \in (0, p)$:
$u_1'(n_1) = \frac{(p - n_1)(c_{a,1} r_{a,1}'(n_1) + c_{c,1} r_{c,1}'(n_1)) +
(c_{a,1} r_{a,1}(n_1) + c_{c,1} r_{c,1}(n_1))}{(p - n_1)^2}$. -/
theorem deriv_caMFMCObj1D {p c_a₁ c_c₁ n₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁)
    (hn₁0 : 0 < n₁) (hn₁p : n₁ < p) :
    deriv (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) n₁ =
      ((p - n₁) * (c_a₁ * deriv r_a₁ n₁ + c_c₁ * deriv r_c₁ n₁) +
        (c_a₁ * r_a₁ n₁ + c_c₁ * r_c₁ n₁)) / (p - n₁) ^ 2 := by
  rw [caMFMCObj1D_def, deriv_ratioObjective (contDiffOn_two_rateComb hra hrc) hn₁0 hn₁p]
  have hderiv :
      deriv (fun n ↦ c_a₁ * r_a₁ n + c_c₁ * r_c₁ n) n₁ =
        c_a₁ * deriv r_a₁ n₁ + c_c₁ * deriv r_c₁ n₁ := by
    rw [rateComb_eq_comb_zero]
    exact deriv_comb 0 c_a₁ c_c₁ hra.contDiffOn hrc.contDiffOn hn₁0
  rw [hderiv]

/-- Second derivative of `caMFMCObj1D` at $n_1 \in (0, p)$:
$u_1''(n_1) = \frac{c_{a,1} r_{a,1}''(n_1) + c_{c,1} r_{c,1}''(n_1)}{p - n_1} +
\frac{2}{p - n_1} u_1'(n_1)$. -/
theorem iteratedDeriv_two_caMFMCObj1D {p c_a₁ c_c₁ n₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁)
    (hn₁0 : 0 < n₁) (hn₁p : n₁ < p) :
    iteratedDeriv 2 (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) n₁ =
      (c_a₁ * iteratedDeriv 2 r_a₁ n₁ + c_c₁ * iteratedDeriv 2 r_c₁ n₁) / (p - n₁) +
        2 / (p - n₁) * deriv (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) n₁ := by
  rw [caMFMCObj1D_def,
    iteratedDeriv_two_ratioObjective (contDiffOn_two_rateComb hra hrc) hn₁0 hn₁p]
  have hderiv2 :
      iteratedDeriv 2 (fun n ↦ c_a₁ * r_a₁ n + c_c₁ * r_c₁ n) n₁ =
        c_a₁ * iteratedDeriv 2 r_a₁ n₁ + c_c₁ * iteratedDeriv 2 r_c₁ n₁ := by
    rw [rateComb_eq_comb_zero]
    exact iteratedDeriv_two_comb 0 c_a₁ c_c₁ hra.contDiffOn hrc.contDiffOn hn₁0
  rw [hderiv2]

/-! ### 3. Proposition 1: Existence and Uniqueness of the Global Minimizer $n_1^*$ -/

/-- **Proposition 1**: If $p \ge 2$, $r_{a,1}$ is an accuracy rate function, $r_{c,1}$ is a cost
rate function, and $c_{a,1} r_{a,1}''(n_1) + c_{c,1} r_{c,1}''(n_1) > 0$ for all
$n_1 \in [1, p - 1]$, then $u_1$ admits a unique global minimizer $n_1^* \in [1, p - 1]$. -/
theorem prop_obj_1D_convexity {p c_a₁ c_c₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁) (hp : 2 ≤ p)
    (hh2 : ∀ n₁ ∈ Set.Icc 1 (p - 1),
      0 < c_a₁ * iteratedDeriv 2 r_a₁ n₁ + c_c₁ * iteratedDeriv 2 r_c₁ n₁) :
    ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
      IsMinOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) n₁Star := by
  rw [caMFMCObj1D_def]
  refine existsUnique_isMinOn_ratioObjective_of_iteratedDeriv_two_pos hp
    (contDiffOn_two_rateComb hra hrc) fun n₁ hn₁ ↦ ?_
  have hn₁0 : 0 < n₁ := lt_of_lt_of_le zero_lt_one hn₁.1
  rw [rateComb_eq_comb_zero, iteratedDeriv_two_comb 0 c_a₁ c_c₁ hra.contDiffOn hrc.contDiffOn hn₁0]
  exact hh2 n₁ hn₁

/-- Proposition 1, Case 1: if $u_1'(n_1) > 0$ for all $n_1 \in [1, p - 1]$, then $u_1$ is strictly
increasing on $[1, p - 1]$ and attains its unique global minimum at the left boundary
$n_1^* = 1$. -/
theorem caMFMCObj1D_isMinOn_left_of_deriv_pos {p c_a₁ c_c₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁) (hp : 2 ≤ p)
    (hderiv : ∀ n₁ ∈ Set.Icc 1 (p - 1),
      0 < deriv (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) n₁) :
    StrictMonoOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) ∧
      IsMinOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) 1 := by
  have hmono : StrictMonoOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 1 (p - 1)) (continuousOn_caMFMCObj1D hra hrc)
      fun x hx ↦ hderiv x (interior_subset hx)
  refine ⟨hmono, fun y hy ↦ ?_⟩
  exact hmono.monotoneOn (Set.left_mem_Icc.mpr (by linarith)) hy hy.1

/-- Proposition 1, Case 2: if $u_1'(n_1) < 0$ for all $n_1 \in [1, p - 1]$, then $u_1$ is strictly
decreasing on $[1, p - 1]$ and attains its unique global minimum at the right boundary
$n_1^* = p - 1$. -/
theorem caMFMCObj1D_isMinOn_right_of_deriv_neg {p c_a₁ c_c₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁) (hp : 2 ≤ p)
    (hderiv : ∀ n₁ ∈ Set.Icc 1 (p - 1),
      deriv (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) n₁ < 0) :
    StrictAntiOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) ∧
      IsMinOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) (p - 1) := by
  have hanti : StrictAntiOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 1 (p - 1)) (continuousOn_caMFMCObj1D hra hrc)
      fun x hx ↦ hderiv x (interior_subset hx)
  refine ⟨hanti, fun y hy ↦ ?_⟩
  exact hanti.antitoneOn hy (Set.right_mem_Icc.mpr (by linarith)) hy.2

/-- Proposition 1, Case 3: at any stationary point $n_1^* \in (0, p)$ of $u_1$ where
$c_{a,1} r_{a,1}''(n_1^*) + c_{c,1} r_{c,1}''(n_1^*) > 0$, we have $u_1''(n_1^*) > 0$. -/
theorem iteratedDeriv_two_caMFMCObj1D_pos_of_stationary {p c_a₁ c_c₁ n₁Star : ℝ}
    {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁)
    (hn₁0 : 0 < n₁Star) (hn₁p : n₁Star < p)
    (hstat : deriv (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) n₁Star = 0)
    (hh2 : 0 < c_a₁ * iteratedDeriv 2 r_a₁ n₁Star + c_c₁ * iteratedDeriv 2 r_c₁ n₁Star) :
    0 < iteratedDeriv 2 (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) n₁Star := by
  rw [iteratedDeriv_two_caMFMCObj1D hra hrc hn₁0 hn₁p, hstat, mul_zero, add_zero]
  exact div_pos hh2 (sub_pos.mpr hn₁p)

/-! ### 4. Remark 1: Strict Convexity and Canonical Rate Specializations -/

/-- **Remark 1 (general strict-convexity version)**: If $r_{a,1}$ is strictly convex on
$[1, p - 1]$ and $r_{c,1}$ is convex on $[1, p - 1]$, then $u_1$ has a unique global minimizer
$n_1^* \in [1, p - 1]$ for every $p \ge 2$ and $c_{a,1}, c_{c,1} > 0$, even when
$c_{a,1} r_{a,1}'' + c_{c,1} r_{c,1}''$ vanishes at isolated points (cf.
`counterexample_remark1_strictConvex_secondDeriv_zero`). -/
theorem prop_obj_1D_convexity_of_strictConvexOn {p c_a₁ c_c₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁)
    (hca : 0 < c_a₁) (hcc : 0 < c_c₁) (hp : 2 ≤ p)
    (hra_conv : StrictConvexOn ℝ (Set.Icc 1 (p - 1)) r_a₁)
    (hrc_conv : ConvexOn ℝ (Set.Icc 1 (p - 1)) r_c₁) :
    ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
      IsMinOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) n₁Star := by
  rw [caMFMCObj1D_def]
  have hh_cont : ContinuousOn (fun n ↦ c_a₁ * r_a₁ n + c_c₁ * r_c₁ n) (Set.Icc 1 (p - 1)) :=
    (contDiffOn_two_rateComb hra hrc).continuousOn.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  have hh_conv : StrictConvexOn ℝ (Set.Icc 1 (p - 1)) (fun n ↦ c_a₁ * r_a₁ n + c_c₁ * r_c₁ n) := by
    rw [rateComb_eq_comb_zero]
    exact strictConvexOn_comb_of_strictConvexOn_convexOn hca hcc.le hra_conv hrc_conv
  exact existsUnique_isMinOn_ratioObjective_of_strictConvexOn hp hh_cont hh_conv

/-- Remark 1 specialization for algebraic accuracy decay $n^{-\alpha}$ ($\alpha > 0$) and
algebraic cost growth $n^{\beta}$ ($\beta \ge 1$). -/
theorem prop_obj_1D_convexity_algebraic_algebraic {p c_a₁ α c_c₁ β : ℝ}
    (hca : 0 < c_a₁) (hα : 0 < α) (hcc : 0 < c_c₁) (hβ : 1 ≤ β) (hp : 2 ≤ p) :
    ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
      IsMinOn (caMFMCObj1D p c_a₁ (algebraicDecayRate α) c_c₁ (algebraicGrowthRate β))
        (Set.Icc 1 (p - 1)) n₁Star := by
  have hsub : Set.Icc 1 (p - 1) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  exact prop_obj_1D_convexity_of_strictConvexOn
    (isAccuracyRateFunction_algebraicDecayRate hα)
    (isCostRateFunction_algebraicGrowthRate (zero_lt_one.trans_le hβ)) hca hcc hp
    ((strictConvexOn_algebraicDecayRate hα).subset hsub (convex_Icc 1 (p - 1)))
    ((convexOn_algebraicGrowthRate hβ).subset hsub (convex_Icc 1 (p - 1)))

/-- Remark 1 specialization for exponential accuracy decay $e^{-\alpha n}$ ($\alpha > 0$) and
algebraic cost growth $n^{\beta}$ ($\beta \ge 1$). -/
theorem prop_obj_1D_convexity_exp_algebraic {p c_a₁ α c_c₁ β : ℝ}
    (hca : 0 < c_a₁) (hα : 0 < α) (hcc : 0 < c_c₁) (hβ : 1 ≤ β) (hp : 2 ≤ p) :
    ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
      IsMinOn (caMFMCObj1D p c_a₁ (expDecayRate α) c_c₁ (algebraicGrowthRate β))
        (Set.Icc 1 (p - 1)) n₁Star := by
  have hsub : Set.Icc 1 (p - 1) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  exact prop_obj_1D_convexity_of_strictConvexOn
    (isAccuracyRateFunction_expDecayRate hα)
    (isCostRateFunction_algebraicGrowthRate (zero_lt_one.trans_le hβ)) hca hcc hp
    ((strictConvexOn_expDecayRate hα).subset hsub (convex_Icc 1 (p - 1)))
    ((convexOn_algebraicGrowthRate hβ).subset hsub (convex_Icc 1 (p - 1)))

/-- Remark 1 specialization for algebraic accuracy decay $n^{-\alpha}$ ($\alpha > 0$) and
exponential cost growth $e^{\beta n}$ ($\beta > 0$). -/
theorem prop_obj_1D_convexity_algebraic_exp {p c_a₁ α c_c₁ β : ℝ}
    (hca : 0 < c_a₁) (hα : 0 < α) (hcc : 0 < c_c₁) (hβ : 0 < β) (hp : 2 ≤ p) :
    ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
      IsMinOn (caMFMCObj1D p c_a₁ (algebraicDecayRate α) c_c₁ (expGrowthRate β))
        (Set.Icc 1 (p - 1)) n₁Star := by
  have hsub : Set.Icc 1 (p - 1) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  exact prop_obj_1D_convexity_of_strictConvexOn
    (isAccuracyRateFunction_algebraicDecayRate hα)
    (isCostRateFunction_expGrowthRate hβ) hca hcc hp
    ((strictConvexOn_algebraicDecayRate hα).subset hsub (convex_Icc 1 (p - 1)))
    ((strictConvexOn_expGrowthRate hβ).convexOn.subset hsub (convex_Icc 1 (p - 1)))

/-- Remark 1 specialization for exponential accuracy decay $e^{-\alpha n}$ ($\alpha > 0$) and
exponential cost growth $e^{\beta n}$ ($\beta > 0$). -/
theorem prop_obj_1D_convexity_exp_exp {p c_a₁ α c_c₁ β : ℝ}
    (hca : 0 < c_a₁) (hα : 0 < α) (hcc : 0 < c_c₁) (hβ : 0 < β) (hp : 2 ≤ p) :
    ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
      IsMinOn (caMFMCObj1D p c_a₁ (expDecayRate α) c_c₁ (expGrowthRate β))
        (Set.Icc 1 (p - 1)) n₁Star := by
  have hsub : Set.Icc 1 (p - 1) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  exact prop_obj_1D_convexity_of_strictConvexOn
    (isAccuracyRateFunction_expDecayRate hα)
    (isCostRateFunction_expGrowthRate hβ) hca hcc hp
    ((strictConvexOn_expDecayRate hα).subset hsub (convex_Icc 1 (p - 1)))
    ((strictConvexOn_expGrowthRate hβ).convexOn.subset hsub (convex_Icc 1 (p - 1)))

/-- **Remark 1 (canonical rate families)**: For any canonical strict-convex accuracy rate
($r_{a,1}(n) = n^{-\alpha}$ or $r_{a,1}(n) = e^{-\alpha n}$ with $\alpha > 0$) and any canonical
convex cost rate ($r_{c,1}(n) = n^{\beta}$ with $\beta \ge 1$, or $r_{c,1}(n) = e^{\beta n}$ with
$\beta > 0$), the objective $u_1$ admits a unique global minimizer on $[1, p - 1]$ for all
$p \ge 2$ and $c_{a,1}, c_{c,1} > 0$. -/
theorem prop_obj_1D_convexity_of_canonical_rates {p c_a₁ c_c₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hca : 0 < c_a₁) (hcc : 0 < c_c₁) (hp : 2 ≤ p)
    (hra : (∃ α > 0, r_a₁ = algebraicDecayRate α) ∨ (∃ α > 0, r_a₁ = expDecayRate α))
    (hrc : (∃ β ≥ 1, r_c₁ = algebraicGrowthRate β) ∨ (∃ β > 0, r_c₁ = expGrowthRate β)) :
    ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
      IsMinOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) n₁Star := by
  rcases hra with ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩
  · rcases hrc with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩
    · exact prop_obj_1D_convexity_algebraic_algebraic hca hα hcc hβ hp
    · exact prop_obj_1D_convexity_algebraic_exp hca hα hcc hβ hp
  · rcases hrc with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩
    · exact prop_obj_1D_convexity_exp_algebraic hca hα hcc hβ hp
    · exact prop_obj_1D_convexity_exp_exp hca hα hcc hβ hp

/-! ### 5. Proposition 2: Budget-Independent Upper Bound $n_1^* \le \max\{1, \bar{n}_1\}$ -/

/-- **Proposition 2**: If Proposition 1 holds with
$c_{a,1} r_{a,1}''(n_1) + c_{c,1} r_{c,1}''(n_1) > 0$ on all of $(0, \infty)$ and $\bar{n}_1 > 0$
solves $c_{a,1} r_{a,1}'(\bar{n}_1) + c_{c,1} r_{c,1}'(\bar{n}_1) = 0$, then $\bar{n}_1$ is the
unique positive stationary point and the unique global minimizer $n_1^* \in [1, p - 1]$ of $u_1$
satisfies the budget-independent bound $n_1^* \le \max\{1, \bar{n}_1\}$. -/
theorem prop_obj_1D_n_star_boundness {p c_a₁ c_c₁ nBar₁ : ℝ} {r_a₁ r_c₁ : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a₁) (hrc : IsCostRateFunction r_c₁)
    (hca : 0 < c_a₁) (hcc : 0 < c_c₁) (hp : 2 ≤ p)
    (hh2 : ∀ n₁ ∈ Set.Ioi (0 : ℝ),
      0 < c_a₁ * iteratedDeriv 2 r_a₁ n₁ + c_c₁ * iteratedDeriv 2 r_c₁ n₁)
    (hnBar₁ : nBar₁ ∈ Set.Ioi (0 : ℝ))
    (hstat : c_a₁ * deriv r_a₁ nBar₁ + c_c₁ * deriv r_c₁ nBar₁ = 0) :
    (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ c_a₁ * deriv r_a₁ x + c_c₁ * deriv r_c₁ x = 0) ∧
      ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
        IsMinOn (caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁) (Set.Icc 1 (p - 1)) n₁Star ∧
        n₁Star ≤ max 1 nBar₁ := by
  let h : ℝ → ℝ := fun n ↦ (0 : ℝ) + c_a₁ * r_a₁ n + c_c₁ * r_c₁ n
  have hh_c2 : ContDiffOn ℝ 2 h (Set.Ioi 0) :=
    contDiffOn_two_comb 0 c_a₁ c_c₁ hra.contDiffOn hrc.contDiffOn
  have hh_pos : ∀ n ∈ Set.Ioi (0 : ℝ), 0 < h n := fun n hn ↦ by
    have ha := mul_pos hca (hra.pos hn)
    have hc := mul_pos hcc (hrc.pos hn)
    dsimp [h]; linarith
  have hh_d2 : ∀ n ∈ Set.Ioi (0 : ℝ), 0 < iteratedDeriv 2 h n := fun n hn ↦ by
    dsimp [h]
    rw [iteratedDeriv_two_comb 0 c_a₁ c_c₁ hra.contDiffOn hrc.contDiffOn hn]
    exact hh2 n hn
  have hstat_h : deriv h nBar₁ = 0 := by
    dsimp [h]
    rw [deriv_comb 0 c_a₁ c_c₁ hra.contDiffOn hrc.contDiffOn hnBar₁]
    exact hstat
  have hres :=
    existsUnique_isMinOn_ratioObjective_and_le_max_one hp hh_c2 hh_pos hh_d2 hnBar₁ hstat_h
  have heq_u : caMFMCObj1D p c_a₁ r_a₁ c_c₁ r_c₁ = ratioObjective p h := by
    rw [caMFMCObj1D_def, rateComb_eq_comb_zero]
  rw [heq_u]
  refine ⟨?_, hres.2⟩
  obtain ⟨x₀, ⟨hx₀_pos, hx₀_stat⟩, hx₀_uniq⟩ := hres.1
  refine ⟨x₀, ⟨hx₀_pos, ?_⟩, fun y ⟨hy_pos, hy_stat⟩ ↦ hx₀_uniq y ⟨hy_pos, ?_⟩⟩
  · dsimp [h] at hx₀_stat
    rwa [deriv_comb 0 c_a₁ c_c₁ hra.contDiffOn hrc.contDiffOn hx₀_pos] at hx₀_stat
  · dsimp [h]
    rwa [deriv_comb 0 c_a₁ c_c₁ hra.contDiffOn hrc.contDiffOn hy_pos]

/-- Explicit Proposition 2 bound for algebraic accuracy decay $n^{-\alpha}$ ($\alpha > 0$) and
convex algebraic cost growth $n^{\beta}$ ($\beta \ge 1$):
$n_1^* \le \max\{1, (c_{a,1}\alpha / (c_{c,1}\beta))^{1/(\alpha+\beta)}\}$. -/
theorem prop_obj_1D_n_star_boundness_algebraic {p c_a₁ α c_c₁ β : ℝ}
    (hca : 0 < c_a₁) (hα : 0 < α) (hcc : 0 < c_c₁) (hβ : 1 ≤ β) (hp : 2 ≤ p) :
    (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧
      c_a₁ * deriv (algebraicDecayRate α) x + c_c₁ * deriv (algebraicGrowthRate β) x = 0) ∧
      ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
        IsMinOn (caMFMCObj1D p c_a₁ (algebraicDecayRate α) c_c₁ (algebraicGrowthRate β))
          (Set.Icc 1 (p - 1)) n₁Star ∧
        n₁Star ≤ max 1 (algebraicPairStationaryPoint c_a₁ α c_c₁ β) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  exact prop_obj_1D_n_star_boundness
    (isAccuracyRateFunction_algebraicDecayRate hα)
    (isCostRateFunction_algebraicGrowthRate hβ0) hca hcc hp
    (pos_comb_iteratedDeriv_two_of_convexOn (fun _ hx ↦ hx) hca hcc.le
      (contDiffOn_algebraicGrowthRate β) (fun _ hx ↦ iteratedDeriv_two_algebraicDecayRate_pos hα hx)
      (convexOn_algebraicGrowthRate hβ))
    (algebraicPairStationaryPoint_pos hca hα hcc hβ0)
    (stationary_eq_zero_algebraicPairStationaryPoint hca hα hcc hβ0)

/-- Proposition 2 bound for exponential accuracy decay $e^{-\alpha n}$ ($\alpha > 0$) and
superlinear algebraic cost growth $n^{\beta}$ ($\beta > 1$), yielding a budget-independent
positive stationary point $\bar{n}_1$ such that $n_1^* \le \max\{1, \bar{n}_1\}$ uniformly for
all $p \ge 2$. -/
theorem prop_obj_1D_n_star_boundness_exp_algebraic {c_a₁ α c_c₁ β : ℝ}
    (hca : 0 < c_a₁) (hα : 0 < α) (hcc : 0 < c_c₁) (hβ : 1 < β) :
    ∃ nBar₁ ∈ Set.Ioi (0 : ℝ),
      (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧
        c_a₁ * deriv (expDecayRate α) x + c_c₁ * deriv (algebraicGrowthRate β) x = 0) ∧
      c_a₁ * deriv (expDecayRate α) nBar₁ + c_c₁ * deriv (algebraicGrowthRate β) nBar₁ = 0 ∧
      ∀ p : ℝ, 2 ≤ p →
        ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
          IsMinOn (caMFMCObj1D p c_a₁ (expDecayRate α) c_c₁ (algebraicGrowthRate β))
            (Set.Icc 1 (p - 1)) n₁Star ∧
          n₁Star ≤ max 1 nBar₁ := by
  obtain ⟨nBar₁, hnBar₁, hstat⟩ := exists_stationary_expDecay_algebraicGrowth hca hα hcc hβ
  have h2 : ∀ n₁ ∈ Set.Ioi (0 : ℝ),
      0 < c_a₁ * iteratedDeriv 2 (expDecayRate α) n₁ +
        c_c₁ * iteratedDeriv 2 (algebraicGrowthRate β) n₁ :=
    pos_comb_iteratedDeriv_two_of_convexOn (fun _ hx ↦ hx) hca hcc.le
      (contDiffOn_algebraicGrowthRate β) (fun x _ ↦ iteratedDeriv_two_expDecayRate_pos hα x)
      (convexOn_algebraicGrowthRate hβ.le)
  have hbase := fun {p : ℝ} (hp : 2 ≤ p) ↦ prop_obj_1D_n_star_boundness
    (isAccuracyRateFunction_expDecayRate hα)
    (isCostRateFunction_algebraicGrowthRate (zero_lt_one.trans hβ))
    hca hcc hp h2 hnBar₁ hstat
  exact ⟨nBar₁, hnBar₁, (hbase le_rfl).1, hstat, fun p hp ↦ (hbase hp).2⟩

/-! ### 6. Thermal Block Single-Model RB Instantiation ($n_1^* \le 18$) -/

/-- Estimated accuracy rate prefactor $c_{a,1} = 0.6312$ for the Thermal Block RB low-fidelity
model (Table 1). -/
@[nolint defsWithUnderscore]
def tbRBCa1 : ℝ := 0.6312

theorem tbRBCa1_def : tbRBCa1 = 0.6312 := by rfl

@[simp, grind =]
theorem tbRBCa1_eq : tbRBCa1 = 0.6312 := by rfl

/-- Estimated exponential accuracy decay exponent $\alpha_1 = 0.5754$ for the Thermal Block RB
low-fidelity model (Table 1). -/
@[nolint defsWithUnderscore]
def tbRBAlpha1 : ℝ := 0.5754

theorem tbRBAlpha1_def : tbRBAlpha1 = 0.5754 := by rfl

@[simp, grind =]
theorem tbRBAlpha1_eq : tbRBAlpha1 = 0.5754 := by rfl

/-- Estimated evaluation cost rate prefactor $c_{c,1} = 9.6233 \times 10^{-5}$ for the Thermal
Block RB low-fidelity model (Table 1). -/
@[nolint defsWithUnderscore]
def tbRBCc1 : ℝ := 9.6233e-5

theorem tbRBCc1_def : tbRBCc1 = 9.6233e-5 := by rfl

@[simp, grind =]
theorem tbRBCc1_eq : tbRBCc1 = 9.6233e-5 := by rfl

/-- Estimated algebraic evaluation cost growth exponent $\beta_1 = 1.0704$ for the Thermal Block RB
low-fidelity model (Table 1). -/
@[nolint defsWithUnderscore]
def tbRBBeta1 : ℝ := 1.0704

theorem tbRBBeta1_def : tbRBBeta1 = 1.0704 := by rfl

@[simp, grind =]
theorem tbRBBeta1_eq : tbRBBeta1 = 1.0704 := by rfl

/-- Single-model CA-MFMC objective $u_1$ instantiated with the Thermal Block RB rate constants
from Table 1. -/
@[nolint defsWithUnderscore]
noncomputable def tbRBObjective (p : ℝ) : ℝ → ℝ :=
  caMFMCObj1D p tbRBCa1 (expDecayRate tbRBAlpha1) tbRBCc1 (algebraicGrowthRate tbRBBeta1)

theorem tbRBObjective_def (p : ℝ) :
    tbRBObjective p =
      caMFMCObj1D p tbRBCa1 (expDecayRate tbRBAlpha1) tbRBCc1 (algebraicGrowthRate tbRBBeta1) := by
  rfl

@[simp, grind =]
theorem tbRBObjective_apply (p n₁ : ℝ) :
    tbRBObjective p n₁ =
      1 / (p - n₁) * (tbRBCa1 * Real.exp (-tbRBAlpha1 * n₁) + tbRBCc1 * n₁ ^ tbRBBeta1) := by
  rw [tbRBObjective_def, caMFMCObj1D_apply, expDecayRate_apply, algebraicGrowthRate_apply]

/-- The Thermal Block RB accuracy rate $r_{a,1}(n_1) = e^{-0.5754 n_1}$ is a valid accuracy rate
function. -/
theorem tb_rb_isAccuracyRateFunction : IsAccuracyRateFunction (expDecayRate tbRBAlpha1) :=
  isAccuracyRateFunction_expDecayRate (by norm_num [tbRBAlpha1_eq])

/-- The Thermal Block RB evaluation cost rate $r_{c,1}(n_1) = n_1^{1.0704}$ is a valid cost rate
function. -/
theorem tb_rb_isCostRateFunction : IsCostRateFunction (algebraicGrowthRate tbRBBeta1) :=
  isCostRateFunction_algebraicGrowthRate (by norm_num [tbRBBeta1_eq])

/-- Both the Thermal Block RB accuracy rate and evaluation cost rate are strictly convex on
$(0, \infty)$. -/
theorem tb_rb_strictConvexOn :
    StrictConvexOn ℝ (Set.Ioi 0) (expDecayRate tbRBAlpha1) ∧
      StrictConvexOn ℝ (Set.Ioi 0) (algebraicGrowthRate tbRBBeta1) :=
  ⟨strictConvexOn_expDecayRate (by norm_num [tbRBAlpha1_eq]),
    strictConvexOn_algebraicGrowthRate (by norm_num [tbRBBeta1_eq])⟩

/-- Positivity of $c_{a,1} r_{a,1}''(n_1) + c_{c,1} r_{c,1}''(n_1) > 0$ on $(0, \infty)$ for the
Thermal Block RB parameters. -/
theorem tb_rb_iteratedDeriv_two_pos {n₁ : ℝ} (hn₁ : n₁ ∈ Set.Ioi (0 : ℝ)) :
    0 < tbRBCa1 * iteratedDeriv 2 (expDecayRate tbRBAlpha1) n₁ +
      tbRBCc1 * iteratedDeriv 2 (algebraicGrowthRate tbRBBeta1) n₁ := by
  refine pos_comb_iteratedDeriv_two_of_convexOn (fun _ hx ↦ hx)
    (by norm_num [tbRBCa1_eq]) (by norm_num [tbRBCc1_eq])
    (contDiffOn_algebraicGrowthRate tbRBBeta1)
    (fun x _ ↦ iteratedDeriv_two_expDecayRate_pos (by norm_num [tbRBAlpha1_eq]) x)
    (convexOn_algebraicGrowthRate (by norm_num [tbRBBeta1_eq])) n₁ hn₁

private lemma tb_rb_exp_neg_lt : Real.exp (-tbRBAlpha1 * 18) < 1 / 4000 := by
  have hsum : (∑ i ∈ Finset.range 8, (10 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp 10 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 8
  have h4000 : (4000 : ℝ) < Real.exp 10 := by
    have hval : (4000 : ℝ) < ∑ i ∈ Finset.range 8, (10 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp_pos_bound : (4000 : ℝ) < Real.exp (tbRBAlpha1 * 18) :=
    lt_of_lt_of_le h4000 (Real.exp_le_exp.mpr (by norm_num [tbRBAlpha1_eq]))
  have hexp_eq : Real.exp (-tbRBAlpha1 * 18) = (Real.exp (tbRBAlpha1 * 18))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp_eq]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using hexp_pos_bound)

private lemma tb_rb_deriv_at_18_pos :
    0 < tbRBCa1 * deriv (expDecayRate tbRBAlpha1) 18 +
      tbRBCc1 * deriv (algebraicGrowthRate tbRBBeta1) 18 := by
  rw [deriv_expDecayRate tbRBAlpha1 18,
    deriv_algebraicGrowthRate tbRBBeta1 (by norm_num : (0 : ℝ) < 18)]
  have hrpow : (1 : ℝ) < (18 : ℝ) ^ (tbRBBeta1 - 1) :=
    Real.one_lt_rpow (by norm_num) (by norm_num [tbRBBeta1_eq])
  have hexp : Real.exp (-tbRBAlpha1 * 18) < 1 / 4000 := tb_rb_exp_neg_lt
  have hca_pos : 0 < tbRBCa1 := by norm_num [tbRBCa1_eq]
  have ha_pos : 0 < tbRBAlpha1 := by norm_num [tbRBAlpha1_eq]
  have hcc_pos : 0 < tbRBCc1 := by norm_num [tbRBCc1_eq]
  have hb_pos : 0 < tbRBBeta1 := by norm_num [tbRBBeta1_eq]
  have h1 : tbRBCa1 * (-tbRBAlpha1 * (1 / 4000)) <
      tbRBCa1 * (-tbRBAlpha1 * Real.exp (-tbRBAlpha1 * 18)) := by
    refine mul_lt_mul_of_pos_left ?_ hca_pos
    nlinarith
  have h2 : tbRBCc1 * (tbRBBeta1 * 1) <
      tbRBCc1 * (tbRBBeta1 * (18 : ℝ) ^ (tbRBBeta1 - 1)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrpow hb_pos) hcc_pos
  have hnum : (0 : ℝ) < tbRBCa1 * (-tbRBAlpha1 * (1 / 4000)) + tbRBCc1 * (tbRBBeta1 * 1) := by
    norm_num [tbRBCa1_eq, tbRBAlpha1_eq, tbRBCc1_eq, tbRBBeta1_eq]
  linarith

/-- The Thermal Block RB rate combination admits a unique positive stationary point $\bar{n}_1$,
and it satisfies $\bar{n}_1 \in (0, 18)$. -/
theorem tb_rb_existsUnique_stationary_lt_18 :
    ∃ nBar₁ ∈ Set.Ioo (0 : ℝ) 18,
      (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧
        tbRBCa1 * deriv (expDecayRate tbRBAlpha1) x +
          tbRBCc1 * deriv (algebraicGrowthRate tbRBBeta1) x = 0) ∧
      tbRBCa1 * deriv (expDecayRate tbRBAlpha1) nBar₁ +
        tbRBCc1 * deriv (algebraicGrowthRate tbRBBeta1) nBar₁ = 0 := by
  let g : ℝ → ℝ := fun x ↦
    -tbRBCa1 * tbRBAlpha1 * Real.exp (-tbRBAlpha1 * x) +
      tbRBCc1 * tbRBBeta1 * x ^ (tbRBBeta1 - 1)
  have hβ1 : 0 < tbRBBeta1 - 1 := by norm_num [tbRBBeta1_eq]
  have hg_cont : Continuous g :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_rpow_const hβ1.le))
  have hg0 : g 0 < 0 := by
    dsimp [g]
    rw [mul_zero, Real.exp_zero, mul_one, Real.zero_rpow hβ1.ne']
    norm_num [tbRBCa1_eq, tbRBAlpha1_eq, tbRBCc1_eq, tbRBBeta1_eq]
  have hg18 : 0 < g 18 := by
    have h18 := tb_rb_deriv_at_18_pos
    rw [deriv_expDecayRate tbRBAlpha1 18,
      deriv_algebraicGrowthRate tbRBBeta1 (by norm_num : (0 : ℝ) < 18)] at h18
    convert h18 using 1
    dsimp [g]; ring
  obtain ⟨nBar₁, hnBar₁_mem, hnBar₁_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 18) hg_cont.continuousOn ⟨hg0.le, hg18.le⟩
  have hnBar₁_pos : 0 < nBar₁ := lt_of_le_of_ne hnBar₁_mem.1 fun h0 ↦ by
    rw [← h0] at hnBar₁_eq; linarith
  have hnBar₁_lt : nBar₁ < 18 := lt_of_le_of_ne hnBar₁_mem.2 fun h18 ↦ by
    rw [h18] at hnBar₁_eq; linarith
  have hstat :
      tbRBCa1 * deriv (expDecayRate tbRBAlpha1) nBar₁ +
        tbRBCc1 * deriv (algebraicGrowthRate tbRBBeta1) nBar₁ = 0 := by
    rw [deriv_expDecayRate tbRBAlpha1 nBar₁, deriv_algebraicGrowthRate tbRBBeta1 hnBar₁_pos]
    calc
      tbRBCa1 * (-tbRBAlpha1 * Real.exp (-tbRBAlpha1 * nBar₁)) +
          tbRBCc1 * (tbRBBeta1 * nBar₁ ^ (tbRBBeta1 - 1)) = g nBar₁ := by dsimp [g]; ring
      _ = 0 := hnBar₁_eq
  refine ⟨nBar₁, ⟨hnBar₁_pos, hnBar₁_lt⟩, ?_, hstat⟩
  exact (prop_obj_1D_n_star_boundness tb_rb_isAccuracyRateFunction tb_rb_isCostRateFunction
    (by norm_num [tbRBCa1_eq]) (by norm_num [tbRBCc1_eq]) le_rfl
    (fun n hn ↦ tb_rb_iteratedDeriv_two_pos hn) hnBar₁_pos hstat).1

/-- **Thermal Block RB single-model upper bound ($n_1^* \le 18$)**: for every computational budget
$p \ge 2$, the Thermal Block RB objective `tbRBObjective p` admits a unique global minimizer
$n_1^* \in [1, p - 1]$, and it satisfies the budget-independent bound $n_1^* \le 18$. -/
theorem tb_rb_n1_star_existsUnique_le_18 {p : ℝ} (hp : 2 ≤ p) :
    ∃! n₁Star, n₁Star ∈ Set.Icc 1 (p - 1) ∧
      IsMinOn (tbRBObjective p) (Set.Icc 1 (p - 1)) n₁Star ∧ n₁Star ≤ 18 := by
  obtain ⟨nBar₁, hnBar₁, _, hstat⟩ := tb_rb_existsUnique_stationary_lt_18
  obtain ⟨n₁Star, ⟨hn₁_mem, hn₁_min, hn₁_le⟩, _⟩ :=
    (prop_obj_1D_n_star_boundness tb_rb_isAccuracyRateFunction tb_rb_isCostRateFunction
      (by norm_num [tbRBCa1_eq]) (by norm_num [tbRBCc1_eq]) hp
      (fun n hn ↦ tb_rb_iteratedDeriv_two_pos hn) hnBar₁.1 hstat).2
  obtain ⟨_, _, hconv_uniq⟩ :=
    prop_obj_1D_convexity tb_rb_isAccuracyRateFunction tb_rb_isCostRateFunction hp
      (fun n hn ↦ tb_rb_iteratedDeriv_two_pos (lt_of_lt_of_le zero_lt_one hn.1))
  have hmax_le : max 1 nBar₁ ≤ 18 := max_le (by norm_num) hnBar₁.2.le
  refine ⟨n₁Star, ⟨hn₁_mem, hn₁_min, hn₁_le.trans hmax_le⟩, fun y ⟨hy_mem, hy_min, _⟩ ↦ ?_⟩
  exact (hconv_uniq y ⟨hy_mem, hy_min⟩).trans (hconv_uniq n₁Star ⟨hn₁_mem, hn₁_min⟩).symm

end Papers.arxiv_2211_10835
