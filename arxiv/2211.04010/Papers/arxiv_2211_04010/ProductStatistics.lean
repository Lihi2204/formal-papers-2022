module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weslley da Silva Pereira, Ali Lotfi, and Julien Langou, "Numerical analysis of Givens rotation",
arXiv:2211.04010 (v1), https://arxiv.org/abs/2211.04010. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expectation and Variance of Products of Random Variables (`arXiv:2211.04010v1`, §4.2 & App. A)

Formalization of Appendix A (`\label{sec:statisticsProdNumbers}`) and equation
`\label{eq:estimateY}` of Section 4.2 of Weslley da Silva Pereira, Ali Lotfi, and Julien Langou,
*Numerical analysis of Givens rotation* (`arXiv:2211.04010v1`).

## Main declarations

- **Log-normal moment identities (Appendix A)**:
  - `logNormal_mean_eq_exp`, `logNormal_variance_eq_exp`: exact mean
    $\exp(\mu_W + \sigma_W^2 / 2)$ and variance $(\exp(\sigma_W^2) - 1)\exp(2\mu_W + \sigma_W^2)$
    of $Y = \exp(W)$ when $W \sim \mathcal{N}(\mu_W, \sigma_W^2)$, connected directly to
    `TauCeti.Probability.logNormalMeasure`.
  - `logNormal_product_approx_mean`, `logNormal_product_approx_variance`,
    `logNormal_product_approx_std`: substituting $\mu_W = m \mu_Z$ and $\sigma_W^2 = m \sigma_Z^2$
    with the second-order truncated log-moments
    $\mu_Z = \log \mu_X - \tfrac{1}{2}(\sigma_X / \mu_X)^2$ and
    $\sigma_Z = \sigma_X / \mu_X$ yields the exact closed-form estimates of `\label{eq:estimateY}`:
    $\mu_Y = \mu_X^m$, $\mathrm{Var}[Y] = (\mu_X^m)^2 (e^{m (\sigma_X / \mu_X)^2} - 1)$, and
    $\sigma_Y = \mu_X^m \sqrt{e^{m (\sigma_X / \mu_X)^2} - 1}$.
- **Logarithmic Taylor expansion & derivatives (Appendix A)**:
  - `iteratedDeriv_log_eq`: exact $n$-th derivative
    $\log^{(n)}(\mu) = (-1)^{n-1} (n - 1)! / \mu^n$ for all $n \ge 1$ and $\mu > 0$.
  - `abs_log_sub_quad_taylor_le`, `expected_log_second_order_approx`: second-order Taylor
    approximation $\log(x) \approx \log(\mu) + (x - \mu)/\mu - \tfrac{1}{2}((x - \mu)/\mu)^2$
    with explicit cubic remainder bound on $|x - \mu| \le \mu / 2$, and its expectation bound
    connecting $\mathbb{E}[\log X]$ to `approxLogMean`.
  - `variance_linear_log_approx`, `variance_add_eq_variance_add_two_cov`: variance of the
    first-order linear term $\log'(\mu)(X - \mu)$ matching `approxLogVar`, exact bilinear
    variance decomposition
    $\mathrm{Var}[A + B] = \mathrm{Var}[A] + \mathrm{Var}[B] + 2\,\mathrm{Cov}[A, B]$ (noting the
    missing factor of $2$ in the covariance term on line 982 of Appendix A; see
    `README.md#formalization-notes`),
    together with a concrete counterexample showing `Var[A + B] ≠ Var[A] + Var[B] + Cov[A, B]`.
- **Log-product identity and Central Limit Theorem (Appendix A)**:
  - `log_finset_prod_eq_sum_log`: $\log(\prod_{i=0}^{m-1} X_i) = \sum_{i=0}^{m-1} \log(X_i)$ for
    positive random variables.
  - `tendstoInDistribution_log_prod_clt`: Central Limit Theorem for
    $W_m = \log(\prod_{i=0}^{m-1} X_i)$ of i.i.d. positive $X_i$ with $\log(X_0) \in L^2(P)$,
    applying `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`.

## Source correspondence

All references are to `main.tex` (`arXiv:2211.04010v1`):
- Section 4.2 (`\label{eq:estimateY}`, lines 729–736): `logNormal_product_approx_mean`,
  `logNormal_product_approx_std`.
- Appendix A (`\label{sec:statisticsProdNumbers}`, lines 965–1014):
  - Derivatives of $\log$ (lines 972–979): `iteratedDeriv_log_eq`,
    `abs_log_sub_quad_taylor_le`, `expected_log_second_order_approx`.
  - Variance decomposition (lines 980–993): `variance_linear_log_approx`,
    `variance_add_eq_variance_add_two_cov`, `exists_variance_add_ne_add_one_cov`.
  - Log-product & CLT (lines 995–997): `log_finset_prod_eq_sum_log`,
    `tendstoInDistribution_log_prod_clt`.
  - Log-normal mean and variance (lines 998–1013): `logNormal_mean_eq_exp`,
    `logNormal_variance_eq_exp`, `logNormal_product_approx_mean`,
    `logNormal_product_approx_variance`, `logNormal_product_approx_std`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Real
open scoped NNReal Topology

namespace Papers.arxiv_2211_04010

/-! ### Exact log-normal moments and Section 4.2 / Appendix A product approximation -/

section LogNormalMoments

/-- Exact mean of a log-normal distribution with log-mean `μ_W` and log-variance `v_W : ℝ≥0`:
`𝔼[Y] = exp(μ_W + v_W / 2)`. -/
theorem logNormal_mean_eq_exp (μW : ℝ) (vW : ℝ≥0) :
    ∫ y, y ∂(logNormalMeasure μW vW) = Real.exp (μW + (vW : ℝ) / 2) :=
  integral_id_logNormalMeasure μW vW

/-- Exact variance of a log-normal distribution with log-mean `μ_W` and log-variance `v_W : ℝ≥0`:
`Var[Y] = (exp(v_W) - 1) * exp(2 * μ_W + v_W)`. -/
theorem logNormal_variance_eq_exp (μW : ℝ) (vW : ℝ≥0) :
    Var[id; logNormalMeasure μW vW] =
      (Real.exp (vW : ℝ) - 1) * Real.exp (2 * μW + (vW : ℝ)) :=
  variance_id_logNormalMeasure μW vW

/-- Second-order truncated log-mean `μ_Z = log(μ_X) - (1/2) * (σ_X / μ_X)^2` (Appendix A). -/
noncomputable def approxLogMean (μX σX : ℝ) : ℝ :=
  Real.log μX - (1 / 2) * (σX / μX) ^ 2

/-- Definitional expansion of `approxLogMean`. -/
theorem approxLogMean_def (μX σX : ℝ) :
    approxLogMean μX σX = Real.log μX - (1 / 2) * (σX / μX) ^ 2 := by rfl

/-- First-order truncated log-variance `v_Z = (σ_X / μ_X)^2` as a nonnegative real (Appendix A). -/
noncomputable def approxLogVar (μX σX : ℝ) : ℝ≥0 :=
  ⟨(σX / μX) ^ 2, sq_nonneg _⟩

/-- Coercion of `approxLogVar` to `ℝ`. -/
@[simp, grind =] theorem coe_approxLogVar (μX σX : ℝ) :
    ((approxLogVar μX σX : ℝ≥0) : ℝ) = (σX / μX) ^ 2 := by rfl

/-- **Exact mean identity for the Appendix A / equation `\label{eq:estimateY}` log-normal
approximation**: for `μ_X > 0`, `σ_X ∈ ℝ`, and `m : ℕ`, the log-normal distribution with
`μ_W = m * approxLogMean μ_X σ_X` and `v_W = m * approxLogVar μ_X σ_X` has mean exactly
`μ_X ^ m`. -/
theorem logNormal_product_approx_mean {μX : ℝ} (hμ : 0 < μX) (σX : ℝ) (m : ℕ) :
    ∫ y, y ∂(logNormalMeasure ((m : ℝ) * approxLogMean μX σX)
      ((m : ℝ≥0) * approxLogVar μX σX)) = μX ^ m := by
  rw [logNormal_mean_eq_exp, approxLogMean_def, NNReal.coe_mul, NNReal.coe_natCast,
    coe_approxLogVar]
  have hexp_arg : (m : ℝ) * (Real.log μX - 1 / 2 * (σX / μX) ^ 2) +
      (m : ℝ) * (σX / μX) ^ 2 / 2 = (m : ℝ) * Real.log μX := by ring
  rw [hexp_arg, Real.exp_nat_mul, Real.exp_log hμ]

/-- **Exact variance identity for the Appendix A / equation `\label{eq:estimateY}` log-normal
approximation**: for `μ_X > 0`, `σ_X ∈ ℝ`, and `m : ℕ`, the log-normal distribution with
`μ_W = m * approxLogMean μ_X σ_X` and `v_W = m * approxLogVar μ_X σ_X` has variance exactly
`(μ_X ^ m)^2 * (exp(m * (σ_X / μ_X)^2) - 1)`. -/
theorem logNormal_product_approx_variance {μX : ℝ} (hμ : 0 < μX) (σX : ℝ) (m : ℕ) :
    Var[id; logNormalMeasure ((m : ℝ) * approxLogMean μX σX)
      ((m : ℝ≥0) * approxLogVar μX σX)] =
      (μX ^ m) ^ 2 * (Real.exp ((m : ℝ) * (σX / μX) ^ 2) - 1) := by
  rw [logNormal_variance_eq_exp, approxLogMean_def, NNReal.coe_mul, NNReal.coe_natCast,
    coe_approxLogVar]
  have hexp_arg : 2 * ((m : ℝ) * (Real.log μX - 1 / 2 * (σX / μX) ^ 2)) +
      (m : ℝ) * (σX / μX) ^ 2 = ((2 * m : ℕ) : ℝ) * Real.log μX := by
    push_cast; ring
  rw [hexp_arg]
  have hexp_val : Real.exp (((2 * m : ℕ) : ℝ) * Real.log μX) = (μX ^ m) ^ 2 := by
    rw [Real.exp_nat_mul, Real.exp_log hμ, mul_comm 2 m, pow_mul]
  rw [hexp_val, mul_comm]

/-- **Exact standard-deviation identity for equation `\label{eq:estimateY}`**:
`σ_Y = √Var[Y] = μ_X ^ m * √(exp(m * (σ_X / μ_X)^2) - 1)`. -/
theorem logNormal_product_approx_std {μX : ℝ} (hμ : 0 < μX) (σX : ℝ) (m : ℕ) :
    Real.sqrt Var[id; logNormalMeasure ((m : ℝ) * approxLogMean μX σX)
      ((m : ℝ≥0) * approxLogVar μX σX)] =
      μX ^ m * Real.sqrt (Real.exp ((m : ℝ) * (σX / μX) ^ 2) - 1) := by
  rw [logNormal_product_approx_variance hμ σX m, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg hμ.le m)]

end LogNormalMoments

/-! ### Derivatives of `log` and second-order Taylor remainder (Appendix A) -/

section LogTaylor

/-- **Higher derivatives of `Real.log`** (Appendix A, line 979):
for every `n : ℕ` and `x > 0`,
`iteratedDeriv (n + 1) Real.log x = (-1) ^ n * (n ! : ℝ) / x ^ (n + 1)`. -/
theorem iteratedDeriv_log_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (n + 1) Real.log x = (-1 : ℝ) ^ n * (Nat.factorial n : ℝ) / x ^ (n + 1) := by
  induction n generalizing x with
  | zero =>
    simp [iteratedDeriv_succ, Real.deriv_log]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv (k + 1) Real.log =ᶠ[𝓝 x]
        fun t ↦ (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) / t ^ (k + 1) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact ih ht
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) / t ^ (k + 1))
        ((-1 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) / x ^ (k + 2)) x := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
        simpa using hasDerivAt_pow (k + 1) x
      have hdiv := (hasDerivAt_const x ((-1 : ℝ) ^ k * (Nat.factorial k : ℝ))).div hpow
        (pow_ne_zero (k + 1) hx.ne')
      convert hdiv using 1
      rw [Nat.factorial_succ]
      push_cast
      have hxne : x ≠ 0 := hx.ne'
      field_simp [hxne]
      ring
    exact hd.deriv

private lemma hasDerivAt_log_quad (r : ℝ) (hr : 0 < 1 + r) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - (x - 1 / 2 * x ^ 2)) (r ^ 2 / (1 + r)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + r)) r := by
    have := ((hasDerivAt_id' r).const_add 1).log hr.ne'
    simpa only [id_eq] using this
  have h2 : HasDerivAt (fun x : ℝ ↦ x - 1 / 2 * x ^ 2) (1 - r) r := by
    have hp := (hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)
    have hsub := (hasDerivAt_id' r).sub hp
    convert hsub using 1
    ring
  have h3 := h1.sub h2
  convert h3 using 1
  field_simp [hr.ne']
  ring

private lemma hasDerivAt_log_quad_cubic (r : ℝ) (hr : 0 < 1 + r) :
    HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ 3 - (Real.log (1 + x) - (x - 1 / 2 * x ^ 2)))
      (2 * r ^ 2 - r ^ 2 / (1 + r)) r := by
  have h0 : HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ 3) (2 * r ^ 2) r := by
    convert (hasDerivAt_pow 3 r).const_mul (2 / 3 : ℝ) using 1
    ring
  exact h0.sub (hasDerivAt_log_quad r hr)

/-- **Second-order Taylor approximation of `Real.log` with explicit cubic remainder**
(Appendix A): for `μ > 0` and `|x - μ| ≤ μ / 2`,
`|log x - (log μ + (x - μ) / μ - (1/2) * ((x - μ) / μ)^2)| ≤ (2/3) * (|x - μ| / μ)^3`. -/
theorem abs_log_sub_quad_taylor_le {μ x : ℝ} (hμ : 0 < μ) (hx : |x - μ| ≤ μ / 2) :
    |Real.log x - (Real.log μ + (x - μ) / μ - (1 / 2) * ((x - μ) / μ) ^ 2)| ≤
      (2 / 3) * (|x - μ| / μ) ^ 3 := by
  set t : ℝ := (x - μ) / μ
  have ht : |t| ≤ 1 / 2 := by
    simp only [t, abs_div, abs_of_pos hμ]
    rw [div_le_iff₀ hμ]
    linarith
  have hx_pos : 0 < x := by linarith [(abs_le.mp hx).1]
  have h1t : 1 + t = x / μ := by simp only [t]; field_simp [hμ.ne']; ring
  have hlog_eq : Real.log x - Real.log μ = Real.log (1 + t) := by
    rw [h1t, Real.log_div hx_pos.ne' hμ.ne']
  have hgoal_eq : Real.log x - (Real.log μ + t - 1 / 2 * t ^ 2) =
      Real.log (1 + t) - (t - 1 / 2 * t ^ 2) := by linarith
  have habst : |x - μ| / μ = |t| := by simp only [t, abs_div, abs_of_pos hμ]
  rw [hgoal_eq, habst]
  have hmono_g : MonotoneOn (fun r : ℝ ↦ Real.log (1 + r) - (r - 1 / 2 * r ^ 2))
      (Set.Icc (-(1 / 2)) (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-(1 / 2)) (1 / 2))
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine Real.continuousOn_log.comp (by fun_prop) fun r hr ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hr.1]
    · intro r hr
      rw [interior_Icc] at hr
      exact (hasDerivAt_log_quad r (by linarith [hr.1])).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hrpos : 0 < 1 + r := by linarith [hr.1]
      rw [(hasDerivAt_log_quad r hrpos).deriv]
      positivity
  have hmono_h : MonotoneOn
      (fun r : ℝ ↦ (2 / 3 : ℝ) * r ^ 3 - (Real.log (1 + r) - (r - 1 / 2 * r ^ 2)))
      (Set.Icc (-(1 / 2)) (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-(1 / 2)) (1 / 2))
    · refine ContinuousOn.sub (by fun_prop) (ContinuousOn.sub ?_ (by fun_prop))
      refine Real.continuousOn_log.comp (by fun_prop) fun r hr ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hr.1]
    · intro r hr
      rw [interior_Icc] at hr
      exact (hasDerivAt_log_quad_cubic r
        (by linarith [hr.1])).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hrpos : 0 < 1 + r := by linarith [hr.1]
      rw [(hasDerivAt_log_quad_cubic r hrpos).deriv]
      have hle : r ^ 2 / (1 + r) ≤ 2 * r ^ 2 := by
        rw [div_le_iff₀ hrpos]; nlinarith [hr.1]
      linarith
  have ht_mem : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · have hg0 : 0 ≤ Real.log (1 + t) - (t - 1 / 2 * t ^ 2) := by
      simpa using hmono_g h0_mem ht_mem ht0
    have hh0 : 0 ≤ (2 / 3 : ℝ) * t ^ 3 - (Real.log (1 + t) - (t - 1 / 2 * t ^ 2)) := by
      simpa using hmono_h h0_mem ht_mem ht0
    rw [abs_of_nonneg hg0, abs_of_nonneg ht0]
    linarith
  · have hg0 : Real.log (1 + t) - (t - 1 / 2 * t ^ 2) ≤ 0 := by
      simpa using hmono_g ht_mem h0_mem ht0.le
    have hh0 : (2 / 3 : ℝ) * t ^ 3 - (Real.log (1 + t) - (t - 1 / 2 * t ^ 2)) ≤ 0 := by
      simpa using hmono_h ht_mem h0_mem ht0.le
    rw [abs_of_nonpos hg0, abs_of_neg ht0]
    have hcube : (-t) ^ 3 = -(t ^ 3) := by ring
    rw [hcube]
    linarith

/-- **Second-order expectation approximation of `log X`** (Appendix A, lines 971–977 & 993):
for a measurable random variable `X` with `𝔼[X] = μ > 0` satisfying `|X - μ| ≤ μ / 2` almost
surely, `|𝔼[log X] - approxLogMean μ (√Var[X; P])| ≤ (2 / 3) * (𝔼[|X - μ|^3] / μ^3)`. -/
theorem expected_log_second_order_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {μ : ℝ}
    (hXm : AEStronglyMeasurable X P) (hμ : 0 < μ) (hmean : P[X] = μ)
    (hbd : ∀ᵐ ω ∂P, |X ω - μ| ≤ μ / 2) :
    |P[fun ω ↦ Real.log (X ω)] - approxLogMean μ (Real.sqrt Var[X; P])| ≤
      (2 / 3) * (P[fun ω ↦ |X ω - μ| ^ 3] / μ ^ 3) := by
  let Q : Ω → ℝ := fun ω ↦ Real.log μ + (X ω - μ) / μ - (1 / 2) * ((X ω - μ) / μ) ^ 2
  let R : Ω → ℝ := fun ω ↦ (2 / 3) * (|X ω - μ| / μ) ^ 3
  have hX_meas : AEStronglyMeasurable X P := hXm
  have hlog_meas : AEStronglyMeasurable (fun ω ↦ Real.log (X ω)) P :=
    (Real.measurable_log.comp_aemeasurable hX_meas.aemeasurable).aestronglyMeasurable
  have hQ_meas : AEStronglyMeasurable Q P := by fun_prop
  have hX_int : Integrable X P := by
    refine Integrable.of_bound hX_meas (3 * μ / 2) ?_
    filter_upwards [hbd] with ω hω
    rw [Real.norm_eq_abs]
    have h1 := abs_sub_abs_le_abs_sub (X ω) μ
    rw [abs_of_pos hμ] at h1
    linarith [abs_nonneg (X ω)]
  have hsub_int : Integrable (fun ω ↦ (X ω - μ) / μ) P :=
    (hX_int.sub (integrable_const μ)).div_const μ
  have hsq_int : Integrable (fun ω ↦ (X ω - μ) ^ 2) P := by
    refine Integrable.of_bound (by fun_prop) ((μ / 2) ^ 2) ?_
    filter_upwards [hbd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hsq_scaled_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * ((X ω - μ) / μ) ^ 2) P := by
    have hfun : (fun ω ↦ (1 / 2 : ℝ) * ((X ω - μ) / μ) ^ 2) =
        fun ω ↦ ((1 / 2 : ℝ) / μ ^ 2) * (X ω - μ) ^ 2 := by
      ext ω; ring
    rw [hfun]
    exact hsq_int.const_mul _
  have hadd_int : Integrable (fun ω ↦ Real.log μ + (X ω - μ) / μ) P :=
    (integrable_const (Real.log μ)).add hsub_int
  have hQ_int : Integrable Q P := hadd_int.sub hsq_scaled_int
  have hR_int : Integrable R P := by
    refine Integrable.of_bound (by fun_prop) ((2 / 3 : ℝ) * (1 / 2 : ℝ) ^ 3) ?_
    filter_upwards [hbd] with ω hω
    have hratio : |X ω - μ| / μ ≤ 1 / 2 := (div_le_iff₀ hμ).mpr (by linarith)
    have hnn : 0 ≤ R ω := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 3) (by positivity)
  have hrem_int : Integrable (fun ω ↦ Real.log (X ω) - Q ω) P := by
    refine Integrable.of_bound (hlog_meas.sub hQ_meas) ((2 / 3 : ℝ) * (1 / 2 : ℝ) ^ 3) ?_
    filter_upwards [hbd] with ω hω
    have htay := abs_log_sub_quad_taylor_le hμ hω
    have hratio : |X ω - μ| / μ ≤ 1 / 2 := (div_le_iff₀ hμ).mpr (by linarith)
    have hcube : (2 / 3 : ℝ) * (|X ω - μ| / μ) ^ 3 ≤ (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 3) (by positivity)
    rw [Real.norm_eq_abs]
    exact le_trans htay hcube
  have hlog_int : Integrable (fun ω ↦ Real.log (X ω)) P := by
    have hsum : (fun ω ↦ Real.log (X ω)) = fun ω ↦ (Real.log (X ω) - Q ω) + Q ω := by
      ext ω; ring
    rw [hsum]
    exact hrem_int.add hQ_int
  have hmean_sub : ∫ ω, (X ω - μ) / μ ∂P = 0 := by
    rw [integral_div, integral_sub hX_int (integrable_const μ), integral_const,
      probReal_univ, one_smul, hmean, sub_self, zero_div]
  have hvar_eq : ∫ ω, (X ω - μ) ^ 2 ∂P = Var[X; P] := by
    rw [variance_eq_integral hX_meas.aemeasurable, hmean]
  have hQ_eq : ∫ ω, Q ω ∂P = approxLogMean μ (Real.sqrt Var[X; P]) := by
    have hlin : ∫ ω, (Real.log μ + (X ω - μ) / μ - (1 / 2) * ((X ω - μ) / μ) ^ 2) ∂P =
        (∫ _ω, Real.log μ ∂P) + (∫ ω, (X ω - μ) / μ ∂P) -
          ∫ ω, (1 / 2 : ℝ) * ((X ω - μ) / μ) ^ 2 ∂P := by
      rw [integral_sub hadd_int hsq_scaled_int,
        integral_add (integrable_const (Real.log μ)) hsub_int]
    change ∫ ω, (Real.log μ + (X ω - μ) / μ - (1 / 2) * ((X ω - μ) / μ) ^ 2) ∂P = _
    rw [hlin, integral_const, probReal_univ, one_smul, hmean_sub, add_zero]
    have hsq_exp : ∫ ω, (1 / 2 : ℝ) * ((X ω - μ) / μ) ^ 2 ∂P =
        (1 / 2 : ℝ) * (Var[X; P] / μ ^ 2) := by
      rw [integral_const_mul]
      simp_rw [div_pow, integral_div, hvar_eq]
    rw [hsq_exp, approxLogMean_def, div_pow, Real.sq_sqrt (variance_nonneg X P)]
  have hR_eq : ∫ ω, R ω ∂P = (2 / 3) * (P[fun ω ↦ |X ω - μ| ^ 3] / μ ^ 3) := by
    simp only [R]
    rw [integral_const_mul]
    simp_rw [div_pow, integral_div]
  calc |P[fun ω ↦ Real.log (X ω)] - approxLogMean μ (Real.sqrt Var[X; P])|
      = |∫ ω, (Real.log (X ω) - Q ω) ∂P| := by
          rw [← hQ_eq, ← integral_sub hlog_int hQ_int]
    _ ≤ ∫ ω, |Real.log (X ω) - Q ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, R ω ∂P := by
          refine integral_mono_ae hrem_int.abs hR_int ?_
          filter_upwards [hbd] with ω hω
          exact abs_log_sub_quad_taylor_le hμ hω
    _ = (2 / 3) * (P[fun ω ↦ |X ω - μ| ^ 3] / μ ^ 3) := hR_eq

end LogTaylor

/-! ### Variance decomposition (and Appendix A covariance factor-of-2 witness) -/

section VarianceDecomposition

/-- **First-order variance approximation of `log X`** (Appendix A, lines 981, 986 & 993):
for an `AEStronglyMeasurable` random variable `X` and `μ > 0`, the linear Taylor term
`log'(μ) * (X - μ) = (X - μ) / μ` has variance
`(√Var[X; P] / μ)^2 = approxLogVar μ (√Var[X; P])`. -/
theorem variance_linear_log_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {μ : ℝ}
    (hXm : AEStronglyMeasurable X P) (hμ : 0 < μ) :
    Var[fun ω ↦ deriv Real.log μ * (X ω - μ); P] =
        ((approxLogVar μ (Real.sqrt Var[X; P]) : ℝ≥0) : ℝ) ∧
      Var[fun ω ↦ (X ω - μ) / μ; P] =
        ((approxLogVar μ (Real.sqrt Var[X; P]) : ℝ≥0) : ℝ) := by
  have hderiv : deriv Real.log μ = μ⁻¹ := (Real.hasDerivAt_log hμ.ne').deriv
  have hvar : Var[fun ω ↦ μ⁻¹ * (X ω - μ); P] =
      ((approxLogVar μ (Real.sqrt Var[X; P]) : ℝ≥0) : ℝ) := by
    rw [variance_const_mul, variance_sub_const hXm μ, coe_approxLogVar, div_pow,
      Real.sq_sqrt (variance_nonneg X P)]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [hderiv] using hvar
  · have hfun : (fun ω ↦ (X ω - μ) / μ) = fun ω ↦ μ⁻¹ * (X ω - μ) := by
      ext ω; ring
    rw [hfun]
    exact hvar

/-- **Exact variance of a sum** (correcting the missing factor of `2` on lines 982, 987, and 989
of Appendix A): for `A, B ∈ L^2(P)`,
`Var[A + B; P] = Var[A; P] + Var[B; P] + 2 * cov[A, B; P]`. -/
theorem variance_add_eq_variance_add_two_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → ℝ}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    Var[A + B; P] = Var[A; P] + Var[B; P] + 2 * cov[A, B; P] := by
  have h := variance_add hA hB
  linarith

/-- **Counterexample to the Appendix A variance-of-sum formula omitting the factor of `2`**
(lines 981–982 of `main.tex`): on the canonical standard Gaussian
probability space `(ℝ, gaussianReal 0 1)`, taking `A = B = id` gives
`Var[A + B] = 4 ≠ 3 = Var[A] + Var[B] + Cov[A, B]`. -/
theorem exists_variance_add_ne_add_one_cov :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (A B : ℝ → ℝ),
      MemLp A 2 P ∧ MemLp B 2 P ∧
        Var[A + B; P] ≠ Var[A; P] + Var[B; P] + cov[A, B; P] := by
  refine ⟨gaussianReal 0 1, inferInstance, id, id,
    memLp_id_gaussianReal 2, memLp_id_gaussianReal 2, ?_⟩
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hadd := variance_add_eq_variance_add_two_cov hmem hmem
  have hcov : cov[id, id; gaussianReal 0 1] = Var[id; gaussianReal 0 1] :=
    covariance_self hmem.aemeasurable
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp
  rw [hadd, hcov, hvar]
  norm_num

end VarianceDecomposition

/-! ### Log-product identity and Central Limit Theorem (Appendix A) -/

section ProductCLT

/-- **Logarithm of a finite product of positive random variables** (Appendix A, line 995):
if `X i ω > 0` for all `i ∈ Finset.range m`, then
`log (∏ i ∈ Finset.range m, X i ω) = ∑ i ∈ Finset.range m, log (X i ω)`. -/
theorem log_finset_prod_eq_sum_log {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (hpos : ∀ i ∈ Finset.range m, 0 < X i ω) :
    Real.log (∏ i ∈ Finset.range m, X i ω) = ∑ i ∈ Finset.range m, Real.log (X i ω) :=
  Real.log_prod fun i hi ↦ (hpos i hi).ne'

/-- **Central Limit Theorem for the log of a product of i.i.d. positive random variables**
(Appendix A, lines 995–997): if `X : ℕ → Ω → ℝ` are i.i.d. almost surely positive random
variables with `Z_i = log ∘ X_i` in `L^2(P)`, and `G` follows `gaussianReal 0 Var[Z_0; P]`, then
`(√m)⁻¹ * (log (∏_{k < m} X_k) - m * 𝔼[log X_0])` converges in distribution to `G`. -/
theorem tendstoInDistribution_log_prod_clt {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    (hpos : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω)
    (hZ : MemLp (fun ω ↦ Real.log (X 0 ω)) 2 P)
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hG : HasLaw G (gaussianReal 0 Var[fun ω ↦ Real.log (X 0 ω); P].toNNReal) P') :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ (√(m : ℝ))⁻¹ *
        (Real.log (∏ k ∈ Finset.range m, X k ω) - (m : ℝ) * P[fun ω ↦ Real.log (X 0 ω)]))
      atTop G (fun _ ↦ P) P' := by
  have hindepZ : iIndepFun (fun k ω ↦ Real.log (X k ω)) P :=
    hindep.comp (fun _ ↦ Real.log) (fun _ ↦ Real.measurable_log)
  have hidentZ : ∀ i, IdentDistrib (fun ω ↦ Real.log (X i ω)) (fun ω ↦ Real.log (X 0 ω)) P P :=
    fun i ↦ (hident i).comp Real.measurable_log
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun k ω ↦ Real.log (X k ω)) hG hZ hindepZ hidentZ
  refine TendstoInDistribution.congr (fun m ↦ ?_) (EventuallyEq.refl _ _) hclt
  have hae : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range m, 0 < X k ω :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range m))).mpr fun k _ ↦ hpos k
  filter_upwards [hae] with ω hω
  rw [log_finset_prod_eq_sum_log X m ω hω]

end ProductCLT

end Papers.arxiv_2211_04010
