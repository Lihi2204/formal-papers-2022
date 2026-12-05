module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Proof of a Theorem of Hardy and Ramanujan", arXiv:2207.09410,
   https://arxiv.org/abs/2207.09410, DOI: https://doi.org/10.1007/s11139-023-00808-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2207_09410.PrimorialSeries

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Papers.arxiv_2207_09410.Basic
import Papers.arxiv_2207_09410.ElementaryInequalities

/-!
# Asymptotic Estimate for the Primorial Logarithmic Series (`arXiv:2207.09410`)

Asymptotic estimates and proof of Lemma 1.1 (`\label{lem:technical}`, Section 3
`\label{sec:tech}` of Asaf Cohen Antonir and Asaf Shapira, *An Elementary Proof of a Theorem of
Hardy and Ramanujan*, `main.tex`), establishing
$$\Phi(\delta) = \sum_{k=1}^{\infty} (\log \ell_k) \ell_k^{-\delta}
  \sim \frac{\delta^{-2}}{\log(1/\delta)} \qquad (\delta \to 0^+)$$
from the exact integral decomposition in `Papers.arxiv_2207_09410.PrimorialSeries` and
Chebyshev's linear bounds $C_1 x \le \vartheta(x) \le C_2 x$.

## Main declarations

* `abs_neg_two_rpow_mul_log_two_add_le`,
  `abs_second_term_integral_sub_le`,
  `abs_third_term_integral_sub_le`,
  `eventually_abs_primorialLogSeries_add_integral_sub_le`.
* `chebyshevLaplaceIntegral_eq_sub_integral_Ioi`,
  `chebyshevLaplaceIntegral_eq_sub_integral_change_var`: repaired integration-by-parts and
  change-of-variables identities.
* `eventually_integral_z_exp_div_log_le`,
  `eventually_integral_z_exp_div_log_ge`,
  `eventually_abs_chebyshevLaplaceIntegral_sub_add_le` (repaired `\label{eq*}`).
* `primorialLogSeries_isEquivalent`, `primorialLogSeries_isEquivalent_inv_sq`,
  `exists_delta_abs_primorialLogSeries_sub_le`,
  `exists_delta_primorialLogSeries_le`, `exists_delta_le_primorialLogSeries`:
  main asymptotic equivalence and quantitative $\delta_0(\varepsilon)$
  bounds.
* `not_eventually_printed_eq_last_integral`,
  `chebyshevLaplaceIntegral_ne_printed_add`,
  `chebyshevLaplaceIntegral_one_one_ne_printed_add`,
  `not_eventually_printed_eq_star_of_pos`,
  `not_eventually_printed_eq_star`: witnesses for the canceling sign slips in Section 3.

## Source correspondence

* Section 1.2 (line 209): `\label{lem:technical}` (`primorialLogSeries_isEquivalent`).
* Section 3 `\label{sec:tech}` (lines 330–367): `\label{eq:first_term}`, `\label{eq*}`.
* Section 2 (line 292) & Section 4 (line 401):
  `exists_delta_abs_primorialLogSeries_sub_le`, `exists_delta_primorialLogSeries_le`,
  `exists_delta_le_primorialLogSeries`.

## Formalization Notes

See `Papers.arxiv_2207_09410.PrimorialSeries` for item (1) on lines 320–323. In addition:
1. On line 346, the sign before $\int_2^{\infty}$ and the constant
   term $\frac{1}{\log(2)\delta^2}$ are inverted relative to the true identity; the repaired bound
   is `eventually_abs_primorialLogSeries_add_integral_sub_le`, and the printed form is
   refuted by `not_eventually_printed_eq_last_integral`.
2. In `\label{eq_whatisf}` (line 355) and `\label{eq*}` (line 351), integrating $f_C(\delta)$ by
   parts yields a minus sign before the remaining integral, so
   $f_C(\delta) - \frac{1}{\log(2)\delta^2} \sim -\frac{1}{\delta^2 \log(1/\delta)}$ rather than
   $+\frac{1}{\delta^2 \log(1/\delta)}$ (refuted for all $C, \delta > 0$ by
   `chebyshevLaplaceIntegral_ne_printed_add` and `not_eventually_printed_eq_star_of_pos`, and
   at $C = \delta = 1$ by `chebyshevLaplaceIntegral_one_one_ne_printed_add` and
   `not_eventually_printed_eq_star`).
The two sign slips cancel when combining repaired `\eqref{eq_last_integral}` and repaired
`\eqref{eq*}`, leaving `\label{lem:technical}` true verbatim.
-/

public section

namespace Papers.arxiv_2207_09410

open Real

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Integral estimates (`\eqref{eq:first_term}`–`\eqref{eq_last_integral}`) -/

private lemma tendsto_inv_log_one_div_nhdsGT :
    Filter.Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.congr fun δ ↦ (one_div δ).symm)

private lemma tendsto_mul_log_one_div_nhdsGT :
    Filter.Tendsto (fun δ : ℝ ↦ Real.log (1 / δ) * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlog : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), Real.log (1 / δ) * δ = -(Real.log δ * δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [one_div, Real.log_inv]; ring
  rw [Filter.tendsto_congr' hlog]
  simpa using (tendsto_log_mul_rpow_nhdsGT_zero one_pos).neg

private lemma integrableOn_z_mul_exp_neg_Ioi (a : ℝ) (_ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn (fun z : ℝ ↦ z * Real.exp (-z)) (Set.Ioi a) := by
  have hcont : ContinuousOn (fun z : ℝ ↦ z * Real.exp (-z)) (Set.Ici a) :=
    (continuous_id.mul continuous_neg.rexp).continuousOn
  have hbigO : (fun z : ℝ ↦ z * Real.exp (-z)) =O[Filter.atTop]
      (fun z : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * z)) := by
    have htend := tendsto_poly_exp_neg_atTop 1 0 (1 / 2) (by norm_num)
    have hbound : ∀ᶠ z in Filter.atTop,
        ‖z * Real.exp (-z)‖ ≤ 1 * ‖Real.exp (-(1 / 2 : ℝ) * z)‖ := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
        htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with z hz hzt
      have hzt' : z * Real.exp (-(1 / 2 : ℝ) * z) ≤ 1 := by
        simp only [one_mul, add_zero, dist_zero_right, Real.norm_eq_abs] at hzt
        exact (le_abs_self _).trans hzt.le
      have hsplit : Real.exp (-z) = Real.exp (-(1 / 2 : ℝ) * z) * Real.exp (-(1 / 2 : ℝ) * z) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hsplit, one_mul]
      calc
        z * (Real.exp (-(1 / 2 : ℝ) * z) * Real.exp (-(1 / 2 : ℝ) * z))
            = (z * Real.exp (-(1 / 2 : ℝ) * z)) * Real.exp (-(1 / 2 : ℝ) * z) := by ring
        _ ≤ 1 * Real.exp (-(1 / 2 : ℝ) * z) := by gcongr
        _ = Real.exp (-(1 / 2 : ℝ) * z) := one_mul _
    exact Asymptotics.IsBigO.of_bound _ hbound
  exact integrable_of_isBigO_exp_neg (by norm_num) hcont hbigO

private lemma integral_z_mul_exp_neg_Ioi (a : ℝ) (ha : 0 ≤ a) :
    (∫ z in Set.Ioi a, z * Real.exp (-z)) = (a + 1) * Real.exp (-a) := by
  have hint := integrableOn_z_mul_exp_neg_Ioi a ha
  have htend : Filter.Tendsto (fun z : ℝ ↦ -(z + 1) * Real.exp (-z)) Filter.atTop (nhds 0) := by
    have h := tendsto_poly_exp_neg_atTop (-1) (-1) 1 one_pos
    exact h.congr fun z ↦ by ring_nf
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := a) (f := fun z : ℝ ↦ -(z + 1) * Real.exp (-z)) (f' := fun z : ℝ ↦ z * Real.exp (-z))
    (fun z _ ↦ by
      have ha' : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) z := ((hasDerivAt_id z).add_const 1).neg
      have hb' : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-z)) z := by
        simpa using (hasDerivAt_id z).neg.exp
      refine (ha'.mul hb').congr_deriv ?_; ring)
    hint htend
  rw [zero_sub] at hFTC
  linarith [hFTC, show -(-(a + 1) * Real.exp (-a)) = (a + 1) * Real.exp (-a) by ring]

private lemma integrableOn_theta_div_log_sq {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
          (δ ^ 2 * Real.log x ^ 2 * x))
      (Set.Ioi (2 : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁_pos, hC₁C₂, hθ⟩ := exists_chebyshev_theta_linear_bounds
  have hC₂_pos : 0 < C₂ := hC₁_pos.trans_le hC₁C₂
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦
        δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
          (δ ^ 2 * Real.log x ^ 2 * x))
      (volume.restrict (Set.Ioi (2 : ℝ))) := by
    have hθ_meas : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
    exact (((measurable_const.mul hθ_meas).mul (measurable_const.mul hθ_meas).exp).div
      ((measurable_const.mul (Real.measurable_log.pow_const 2)).mul
        measurable_id)).aestronglyMeasurable
  let K : ℝ := C₂ / (δ * Real.log 2 ^ 2)
  refine ((exp_neg_integrableOn_Ioi 2 (by positivity : 0 < δ * C₁)).const_mul K).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx2 : (2 : ℝ) ≤ x := le_of_lt hx
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx2
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
  have hθ_bds := hθ x hx2
  have hθ_nn := Chebyshev.theta_nonneg x
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hδ.le hθ_nn)
    (Real.exp_pos _).le) (mul_nonneg (mul_nonneg (sq_nonneg δ) (sq_nonneg _)) hx0.le))]
  have hid :
      δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x) =
        ((Chebyshev.theta x / x) / (δ * Real.log x ^ 2)) * Real.exp (-δ * Chebyshev.theta x) := by
    field_simp
  rw [hid]
  have hquot : (Chebyshev.theta x / x) / (δ * Real.log x ^ 2) ≤ K :=
    div_le_div₀ hC₂_pos.le ((div_le_iff₀ hx0).mpr hθ_bds.2) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2.le hlogx 2) hδ.le)
  have hexp_θ : Real.exp (-δ * Chebyshev.theta x) ≤ Real.exp (-(δ * C₁) * x) :=
    Real.exp_le_exp.mpr (by nlinarith [hθ_bds.1])
  exact mul_le_mul hquot hexp_θ (Real.exp_pos _).le (div_nonneg hC₂_pos.le (by positivity))

private lemma integrableOn_exp_theta_div_log_sq {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x))
      (Set.Ioi (2 : ℝ)) := by
  obtain ⟨C₁, _, hC₁_pos, _, hθ⟩ := exists_chebyshev_theta_linear_bounds
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x))
      (volume.restrict (Set.Ioi (2 : ℝ))) := by
    have hθ_meas : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
    exact (((measurable_const.mul hθ_meas).exp).div
      ((measurable_const.mul (Real.measurable_log.pow_const 2)).mul
        measurable_id)).aestronglyMeasurable
  let K : ℝ := 1 / (δ ^ 2 * Real.log 2 ^ 2 * 2)
  refine ((exp_neg_integrableOn_Ioi 2 (by positivity : 0 < δ * C₁)).const_mul K).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx2 : (2 : ℝ) ≤ x := le_of_lt hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx2
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
  have hden_pos : 0 < δ ^ 2 * Real.log x ^ 2 * x :=
    mul_pos (mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hlogx_pos)) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hden_pos.le)]
  have hexp_θ : Real.exp (-δ * Chebyshev.theta x) ≤ Real.exp (-(δ * C₁) * x) :=
    Real.exp_le_exp.mpr (by nlinarith [(hθ x hx2).1])
  have hden : δ ^ 2 * Real.log 2 ^ 2 * 2 ≤ δ ^ 2 * Real.log x ^ 2 * x :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2.le hlogx 2) (sq_nonneg δ))
      hx2 zero_le_two (by positivity)
  rw [div_eq_mul_inv, mul_comm K, ← one_div]
  exact mul_le_mul hexp_θ (one_div_le_one_div_of_le (by positivity) hden) (by positivity)
    (Real.exp_pos _).le

private lemma integrableOn_theta_laplace {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        (δ * Chebyshev.theta x + 1) * Real.exp (-δ * Chebyshev.theta x) /
          (δ ^ 2 * Real.log x ^ 2 * x))
      (Set.Ioi (2 : ℝ)) := by
  refine ((integrableOn_theta_div_log_sq hδ).add
    (integrableOn_exp_theta_div_log_sq hδ)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply]; ring

private lemma abs_first_term_sub_le {δ : ℝ} (hδ : 0 < δ) :
    |(2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 - 1 / (Real.log 2 * δ ^ 2)| ≤ 1 / 12 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hz : 0 < δ * Real.log 2 := mul_pos hδ hlog2
  have hid :
      (2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 - 1 / (Real.log 2 * δ ^ 2) =
        Real.log 2 * (Real.exp (δ * Real.log 2) / (Real.exp (δ * Real.log 2) - 1) ^ 2 -
          1 / (δ * Real.log 2) ^ 2) := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
    have hne : Real.log 2 ≠ 0 := hlog2.ne'
    have hδne : δ ≠ 0 := hδ.ne'
    field_simp
  have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  rw [hid, abs_mul, abs_of_pos hlog2]
  calc
    Real.log 2 * |Real.exp (δ * Real.log 2) / (Real.exp (δ * Real.log 2) - 1) ^ 2 -
        1 / (δ * Real.log 2) ^ 2|
        ≤ 1 * (1 / 12) :=
          mul_le_mul hlog2_lt (abs_exp_div_exp_sub_one_sq_sub_inv_sq_le hz)
            (abs_nonneg _) zero_le_one
    _ = 1 / 12 := one_mul _

/-- Uniform bound on the boundary term for $\delta > 0$:
$\left|-\frac{2^\delta \log 2}{(2^\delta - 1)^2} + \frac{1}{\log(2)\delta^2}\right| \le$
$\frac{1}{12}$. -/
theorem abs_neg_two_rpow_mul_log_two_add_le {δ : ℝ} (hδ : 0 < δ) :
    |-(2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 +
        1 / (Real.log 2 * δ ^ 2)| ≤ 1 / 12 := by
  have heq :
      -(2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 + 1 / (Real.log 2 * δ ^ 2) =
        -((2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 - 1 / (Real.log 2 * δ ^ 2)) := by ring
  rw [heq, abs_neg]
  exact abs_first_term_sub_le hδ

/-- Error bound replacing $x^\delta / (x^\delta - 1)^2$ by $1 / (\delta \log x)^2$ in the
Chebyshev-weighted integral under linear bounds $C_1 x \le \vartheta(x) \le C_2 x$. -/
theorem abs_second_term_integral_sub_le {δ C₁ C₂ : ℝ} (hδ : 0 < δ) (hC₁ : 0 < C₁)
    (hθ : ∀ x : ℝ, 2 ≤ x → C₁ * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ C₂ * x) :
    |(∫ x in Set.Ioi (2 : ℝ),
        δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
          ((x ^ δ - 1) ^ 2 * x)) -
      (∫ x in Set.Ioi (2 : ℝ),
        δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
          (δ ^ 2 * Real.log x ^ 2 * x))| ≤
      C₂ / (12 * C₁) := by
  have hint1 := integrableOn_theta_mul_rpow_exp hδ
  have hint2 := integrableOn_theta_div_log_sq hδ
  have hint_bound : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (δ * C₂ / 12) * Real.exp (-(δ * C₁) * x)) (Set.Ioi (2 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 2 (by positivity)).const_mul _
  rw [← MeasureTheory.integral_sub hint1 hint2]
  have hpt : ∀ x ∈ Set.Ioi (2 : ℝ),
      ‖(fun x : ℝ ↦
          δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
            ((x ^ δ - 1) ^ 2 * x) -
          δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
            (δ ^ 2 * Real.log x ^ 2 * x)) x‖ ≤
        (δ * C₂ / 12) * Real.exp (-(δ * C₁) * x) := fun x hx ↦ by
    have hx2 : (2 : ℝ) ≤ x := le_of_lt hx
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hz : 0 < δ * Real.log x := mul_pos hδ hlogx
    have hid :
        δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
            ((x ^ δ - 1) ^ 2 * x) -
          δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
            (δ ^ 2 * Real.log x ^ 2 * x) =
          (δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) / x) *
            (Real.exp (δ * Real.log x) / (Real.exp (δ * Real.log x) - 1) ^ 2 -
              1 / (δ * Real.log x) ^ 2) := by
      rw [Real.rpow_def_of_pos hx0, mul_comm]
      have hsub : Real.exp (δ * Real.log x) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)).ne'
      have hne : δ * Real.log x ≠ 0 := hz.ne'
      field_simp
    dsimp only
    rw [Real.norm_eq_abs, hid, abs_mul]
    have := Chebyshev.theta_nonneg x
    rw [abs_of_nonneg (by positivity)]
    have hθx := hθ x hx2
    have hC₂_nonneg : 0 ≤ C₂ := by
      have := (Chebyshev.theta_nonneg 2).trans (Chebyshev.theta_mono hx2)
      nlinarith [hθx.2]
    have hpre_le : δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) / x ≤
        δ * C₂ * Real.exp (-(δ * C₁) * x) := by
      have hθ_div : Chebyshev.theta x / x ≤ C₂ := (div_le_iff₀ hx0).mpr hθx.2
      have hexp_le : Real.exp (-δ * Chebyshev.theta x) ≤ Real.exp (-(δ * C₁) * x) :=
        Real.exp_le_exp.mpr (by nlinarith [hθx.1])
      calc
        δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) / x
            = δ * (Chebyshev.theta x / x) * Real.exp (-δ * Chebyshev.theta x) := by ring
        _ ≤ δ * C₂ * Real.exp (-(δ * C₁) * x) := by
              have : 0 ≤ Chebyshev.theta x / x := div_nonneg (Chebyshev.theta_nonneg x) hx0.le
              gcongr
    calc
      (δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) / x) *
          |Real.exp (δ * Real.log x) / (Real.exp (δ * Real.log x) - 1) ^ 2 -
            1 / (δ * Real.log x) ^ 2|
          ≤ (δ * C₂ * Real.exp (-(δ * C₁) * x)) * (1 / 12) :=
            mul_le_mul hpre_le (abs_exp_div_exp_sub_one_sq_sub_inv_sq_le hz) (abs_nonneg _)
              (by positivity)
      _ = (δ * C₂ / 12) * Real.exp (-(δ * C₁) * x) := by ring
  have hnorm_le :
      |∫ x in Set.Ioi (2 : ℝ),
          (δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
              ((x ^ δ - 1) ^ 2 * x) -
            δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
              (δ ^ 2 * Real.log x ^ 2 * x))| ≤
        ∫ x in Set.Ioi (2 : ℝ),
          ‖δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
              ((x ^ δ - 1) ^ 2 * x) -
            δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
              (δ ^ 2 * Real.log x ^ 2 * x)‖ :=
    MeasureTheory.norm_integral_le_integral_norm
      (fun x : ℝ ↦
        δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
            ((x ^ δ - 1) ^ 2 * x) -
          δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
            (δ ^ 2 * Real.log x ^ 2 * x))
  have hint_mono := MeasureTheory.setIntegral_mono_on (hint1.sub hint2).norm hint_bound
    measurableSet_Ioi hpt
  have hC₂_nonneg : 0 ≤ C₂ := by have := (hθ 2 le_rfl).2; have := Chebyshev.theta_nonneg 2; linarith
  calc
    |∫ x in Set.Ioi (2 : ℝ),
        (δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
            ((x ^ δ - 1) ^ 2 * x) -
          δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
            (δ ^ 2 * Real.log x ^ 2 * x))|
        ≤ ∫ x in Set.Ioi (2 : ℝ), (δ * C₂ / 12) * Real.exp (-(δ * C₁) * x) :=
          hnorm_le.trans hint_mono
    _ = (δ * C₂ / 12) * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-(δ * C₁) * x) :=
          MeasureTheory.integral_const_mul _ _
    _ = (δ * C₂ / 12) * (-Real.exp (-(δ * C₁) * 2) / -(δ * C₁)) := by
          rw [integral_exp_mul_Ioi (by nlinarith) 2]
    _ = (C₂ / (12 * C₁)) * Real.exp (-2 * δ * C₁) := by
          have hδ_ne : δ ≠ 0 := hδ.ne'
          have hC₁_ne : C₁ ≠ 0 := hC₁.ne'
          rw [show -(δ * C₁) * 2 = -2 * δ * C₁ by ring]; field_simp
    _ ≤ (C₂ / (12 * C₁)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) (by positivity)
    _ = C₂ / (12 * C₁) := mul_one _

/-- Error bound replacing the cubic exponential kernel by $1 / (\delta \log x)^2$ on $(2, \infty)$
under a linear lower bound $C_1 x \le \vartheta(x)$. -/
theorem abs_third_term_integral_sub_le {δ C₁ : ℝ} (hδ : 0 < δ) (hC₁ : 0 < C₁)
    (hθ : ∀ x : ℝ, 2 ≤ x → C₁ * x ≤ Chebyshev.theta x) :
    |(∫ x in Set.Ioi (2 : ℝ),
        x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
          (Real.exp (-δ * Chebyshev.theta x) / x)) -
      (∫ x in Set.Ioi (2 : ℝ),
        Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x))| ≤
      1 / (δ * C₁) := by
  have hint1 := integrableOn_cubic_mul_exp hδ
  have hint2 := integrableOn_exp_theta_div_log_sq hδ
  have hint_bound : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(δ * C₁) * x)) (Set.Ioi (2 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 2 (by positivity)).const_mul _
  rw [← MeasureTheory.integral_sub hint1 hint2]
  have hpt : ∀ x ∈ Set.Ioi (2 : ℝ),
      ‖(fun x : ℝ ↦
          x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
            (Real.exp (-δ * Chebyshev.theta x) / x) -
          Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x)) x‖ ≤
        (1 / 2 : ℝ) * Real.exp (-(δ * C₁) * x) := fun x hx ↦ by
    have hx2 : (2 : ℝ) ≤ x := le_of_lt hx
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hz : 0 < δ * Real.log x := mul_pos hδ hlogx
    have hexp : x ^ δ = Real.exp (δ * Real.log x) := by rw [Real.rpow_def_of_pos hx0, mul_comm]
    have hlog_eq : Real.log (x ^ δ) = δ * Real.log x := by rw [Real.log_rpow hx0, mul_comm]
    have hid :
        x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
            (Real.exp (-δ * Chebyshev.theta x) / x) -
          Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x) =
          (Real.exp (-δ * Chebyshev.theta x) / x) *
            (Real.exp (δ * Real.log x) *
                ((Real.exp (δ * Real.log x) + 1) * (δ * Real.log x) -
                  Real.exp (δ * Real.log x) + 1) /
                (Real.exp (δ * Real.log x) - 1) ^ 3 -
              1 / (δ * Real.log x) ^ 2) := by
      rw [hlog_eq, hexp]
      have hsub : Real.exp (δ * Real.log x) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)).ne'
      have hne : δ * Real.log x ≠ 0 := hz.ne'
      field_simp
    dsimp only
    rw [Real.norm_eq_abs, hid, abs_mul, abs_of_nonneg (by positivity)]
    have hexp_le : Real.exp (-δ * Chebyshev.theta x) / x ≤
        (1 / 2 : ℝ) * Real.exp (-(δ * C₁) * x) := by
      have hexp_θ : Real.exp (-δ * Chebyshev.theta x) ≤ Real.exp (-(δ * C₁) * x) :=
        Real.exp_le_exp.mpr (by nlinarith [hθ x hx2])
      calc
        Real.exp (-δ * Chebyshev.theta x) / x ≤ Real.exp (-(δ * C₁) * x) / 2 := by gcongr
        _ = (1 / 2 : ℝ) * Real.exp (-(δ * C₁) * x) := by ring
    calc
      (Real.exp (-δ * Chebyshev.theta x) / x) *
          |Real.exp (δ * Real.log x) *
              ((Real.exp (δ * Real.log x) + 1) * (δ * Real.log x) -
                Real.exp (δ * Real.log x) + 1) /
              (Real.exp (δ * Real.log x) - 1) ^ 3 -
            1 / (δ * Real.log x) ^ 2|
          ≤ ((1 / 2 : ℝ) * Real.exp (-(δ * C₁) * x)) * 1 :=
            mul_le_mul hexp_le (abs_exp_cubic_quot_sub_inv_sq_le_one hz) (abs_nonneg _)
              (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (-(δ * C₁) * x) := mul_one _
  have hnorm_le :
      |∫ x in Set.Ioi (2 : ℝ),
          (x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
              (Real.exp (-δ * Chebyshev.theta x) / x) -
            Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x))| ≤
        ∫ x in Set.Ioi (2 : ℝ),
          ‖x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
              (Real.exp (-δ * Chebyshev.theta x) / x) -
            Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x)‖ :=
    MeasureTheory.norm_integral_le_integral_norm
      (fun x : ℝ ↦
        x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
            (Real.exp (-δ * Chebyshev.theta x) / x) -
          Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x))
  have hint_mono := MeasureTheory.setIntegral_mono_on (hint1.sub hint2).norm hint_bound
    measurableSet_Ioi hpt
  calc
    |∫ x in Set.Ioi (2 : ℝ),
        (x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
            (Real.exp (-δ * Chebyshev.theta x) / x) -
          Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x))|
        ≤ ∫ x in Set.Ioi (2 : ℝ), (1 / 2 : ℝ) * Real.exp (-(δ * C₁) * x) :=
          hnorm_le.trans hint_mono
    _ = (1 / 2 : ℝ) * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-(δ * C₁) * x) :=
          MeasureTheory.integral_const_mul _ _
    _ = (1 / 2 : ℝ) * (-Real.exp (-(δ * C₁) * 2) / -(δ * C₁)) := by
          rw [integral_exp_mul_Ioi (by nlinarith) 2]
    _ ≤ (1 / 2 : ℝ) * (1 / (δ * C₁)) := by
          have hexp_le : Real.exp (-(δ * C₁) * 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          rw [show -Real.exp (-(δ * C₁) * 2) / -(δ * C₁) =
            Real.exp (-(δ * C₁) * 2) / (δ * C₁) by ring]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_le (by positivity))
            (by positivity)
    _ ≤ 1 / (δ * C₁) := by linarith [show 0 ≤ 1 / (δ * C₁) by positivity]

/-- Asymptotic reduction of $\Phi(\delta)$ (`primorialLogSeries δ`) to a single Chebyshev Laplace
integral as $\delta \to 0^+$:
$$\left|\Phi(\delta) + \int_2^{\infty}
  \frac{(\delta \vartheta(x) + 1) e^{-\delta \vartheta(x)}}{\delta^2 \log^2(x) x}\,dx
  - \frac{1}{\log(2)\delta^2}\right| \le \frac{\varepsilon / 2}{\delta^2 \log(1/\delta)}.$$ -/
theorem eventually_abs_primorialLogSeries_add_integral_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |primorialLogSeries δ +
          (∫ x in Set.Ioi (2 : ℝ),
            (δ * Chebyshev.theta x + 1) * Real.exp (-δ * Chebyshev.theta x) /
              (δ ^ 2 * Real.log x ^ 2 * x)) -
          1 / (Real.log 2 * δ ^ 2)| ≤
        (ε / 2) / (δ ^ 2 * Real.log (1 / δ)) := by
  obtain ⟨C₁, C₂, hC₁_pos, _, hθ⟩ := exists_chebyshev_theta_linear_bounds
  have ht1 := tendsto_mul_log_one_div_nhdsGT
  have ht2 : Filter.Tendsto (fun δ : ℝ ↦ δ ^ 2 * Real.log (1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmul := (continuousWithinAt_id.tendsto).mul ht1
    rw [mul_zero] at hmul
    exact hmul.congr fun δ ↦ by dsimp [id]; ring
  have ht1' : Filter.Tendsto (fun δ : ℝ ↦ (1 / C₁) * (δ * Real.log (1 / δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa [mul_comm] using ht1.const_mul (1 / C₁)
  have ht2' : Filter.Tendsto
      (fun δ : ℝ ↦ (1 / 12 + C₂ / (12 * C₁)) * (δ ^ 2 * Real.log (1 / δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ht2.const_mul (1 / 12 + C₂ / (12 * C₁))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    ht2'.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
    ht1'.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 4))]
    with δ ⟨hδ_pos, hδ_half⟩ hbd2 hbd1
  have hlog_inv_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ_pos (by linarith))
  have hdecomp := primorialLogSeries_eq_sub_integrals hδ_pos
  have hsplit_int :
      (∫ x in Set.Ioi (2 : ℝ),
        (δ * Chebyshev.theta x + 1) * Real.exp (-δ * Chebyshev.theta x) /
          (δ ^ 2 * Real.log x ^ 2 * x)) =
      (∫ x in Set.Ioi (2 : ℝ),
        δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
          (δ ^ 2 * Real.log x ^ 2 * x)) +
      (∫ x in Set.Ioi (2 : ℝ),
        Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x)) := by
    rw [← MeasureTheory.integral_add (integrableOn_theta_div_log_sq hδ_pos)
      (integrableOn_exp_theta_div_log_sq hδ_pos)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  have h1 := abs_first_term_sub_le hδ_pos
  have h2 := abs_second_term_integral_sub_le hδ_pos hC₁_pos hθ
  have h3 := abs_third_term_integral_sub_le hδ_pos hC₁_pos (fun x hx ↦ (hθ x hx).1)
  have hcomb :
      primorialLogSeries δ +
          (∫ x in Set.Ioi (2 : ℝ),
            (δ * Chebyshev.theta x + 1) * Real.exp (-δ * Chebyshev.theta x) /
              (δ ^ 2 * Real.log x ^ 2 * x)) -
          1 / (Real.log 2 * δ ^ 2) =
        ((2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 - 1 / (Real.log 2 * δ ^ 2)) -
          ((∫ x in Set.Ioi (2 : ℝ),
              δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
                ((x ^ δ - 1) ^ 2 * x)) -
            (∫ x in Set.Ioi (2 : ℝ),
              δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
                (δ ^ 2 * Real.log x ^ 2 * x))) -
          ((∫ x in Set.Ioi (2 : ℝ),
              x ^ δ * ((x ^ δ + 1) * Real.log (x ^ δ) - x ^ δ + 1) / (x ^ δ - 1) ^ 3 *
                (Real.exp (-δ * Chebyshev.theta x) / x)) -
            (∫ x in Set.Ioi (2 : ℝ),
              Real.exp (-δ * Chebyshev.theta x) / (δ ^ 2 * Real.log x ^ 2 * x))) := by
    rw [hdecomp, hsplit_int]; ring
  have htri :
      |primorialLogSeries δ +
          (∫ x in Set.Ioi (2 : ℝ),
            (δ * Chebyshev.theta x + 1) * Real.exp (-δ * Chebyshev.theta x) /
              (δ ^ 2 * Real.log x ^ 2 * x)) -
          1 / (Real.log 2 * δ ^ 2)| ≤
        1 / 12 + C₂ / (12 * C₁) + 1 / (δ * C₁) := by
    rw [hcomb]
    have hsub12 : |((2 : ℝ) ^ δ * Real.log 2 / ((2 : ℝ) ^ δ - 1) ^ 2 - 1 / (Real.log 2 * δ ^ 2)) -
        ((∫ x in Set.Ioi (2 : ℝ),
            δ * Chebyshev.theta x * x ^ δ * Real.exp (-δ * Chebyshev.theta x) /
              ((x ^ δ - 1) ^ 2 * x)) -
          (∫ x in Set.Ioi (2 : ℝ),
            δ * Chebyshev.theta x * Real.exp (-δ * Chebyshev.theta x) /
              (δ ^ 2 * Real.log x ^ 2 * x)))| ≤ 1 / 12 + C₂ / (12 * C₁) :=
      (abs_sub _ _).trans (add_le_add h1 h2)
    exact (abs_sub _ _).trans (add_le_add hsub12 h3)
  have hden_pos : 0 < δ ^ 2 * Real.log (1 / δ) := by positivity
  have hmul_eq :
      (1 / 12 + C₂ / (12 * C₁) + 1 / (δ * C₁)) * (δ ^ 2 * Real.log (1 / δ)) =
        (1 / 12 + C₂ / (12 * C₁)) * (δ ^ 2 * Real.log (1 / δ)) +
          (1 / C₁) * (δ * Real.log (1 / δ)) := by
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    have hC₁_ne : C₁ ≠ 0 := hC₁_pos.ne'
    field_simp
  rw [le_div_iff₀ hden_pos]
  calc
    |primorialLogSeries δ +
        (∫ x in Set.Ioi (2 : ℝ),
          (δ * Chebyshev.theta x + 1) * Real.exp (-δ * Chebyshev.theta x) /
            (δ ^ 2 * Real.log x ^ 2 * x)) -
        1 / (Real.log 2 * δ ^ 2)| * (δ ^ 2 * Real.log (1 / δ))
        ≤ (1 / 12 + C₂ / (12 * C₁) + 1 / (δ * C₁)) * (δ ^ 2 * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_right htri hden_pos.le
    _ = (1 / 12 + C₂ / (12 * C₁)) * (δ ^ 2 * Real.log (1 / δ)) +
          (1 / C₁) * (δ * Real.log (1 / δ)) := hmul_eq
    _ ≤ ε / 4 + ε / 4 := add_le_add hbd2 hbd1
    _ = ε / 2 := by ring

/-! ### 2. Integration by parts `\eqref{eq_whatisf}`, tail bounds, and repaired `\eqref{eq*}` -/

private lemma integrableOn_x_mul_exp_div_log {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ x * Real.exp (-δ * C * x) / Real.log x) (Set.Ioi (2 : ℝ)) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ x * Real.exp (-δ * C * x) / Real.log x) (Set.Ici (2 : ℝ)) :=
    ContinuousOn.div (continuous_id.mul (continuous_const.mul continuous_id).rexp).continuousOn
      (continuousOn_id.log fun _ hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_two hx))
      fun x hx ↦ (Real.log_pos (by linarith [show (2 : ℝ) ≤ x from hx])).ne'
  have hbigO :
      (fun x : ℝ ↦ x * Real.exp (-δ * C * x) / Real.log x) =O[Filter.atTop]
        (fun x : ℝ ↦ Real.exp (-(δ * C / 2) * x)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have htend := tendsto_poly_exp_neg_atTop 1 0 (δ * C / 2) (by positivity)
    have hbound : ∀ᶠ x in Filter.atTop,
        ‖x * Real.exp (-δ * C * x) / Real.log x‖ ≤
          (1 / Real.log 2) * ‖Real.exp (-(δ * C / 2) * x)‖ := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
        htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx hxt
      have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
      have hxt' : x * Real.exp (-(δ * C / 2) * x) ≤ 1 := by
        simp only [one_mul, add_zero, dist_zero_right, Real.norm_eq_abs] at hxt
        exact (le_abs_self _).trans hxt.le
      have hexp_split : Real.exp (-δ * C * x) =
          Real.exp (-(δ * C / 2) * x) * Real.exp (-(δ * C / 2) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hexp_split]
      calc
        x * (Real.exp (-(δ * C / 2) * x) * Real.exp (-(δ * C / 2) * x)) / Real.log x
            = (x * Real.exp (-(δ * C / 2) * x)) * Real.exp (-(δ * C / 2) * x) / Real.log x := by
              ring
        _ ≤ 1 * Real.exp (-(δ * C / 2) * x) / Real.log x := by gcongr
        _ ≤ 1 * Real.exp (-(δ * C / 2) * x) / Real.log 2 := by gcongr
        _ = (1 / Real.log 2) * Real.exp (-(δ * C / 2) * x) := by ring
    exact Asymptotics.IsBigO.of_bound _ hbound
  exact integrable_of_isBigO_exp_neg (by positivity) hcont hbigO

/-- Integration-by-parts identity for `chebyshevLaplaceIntegral C δ` when $C > 0$ and
$\delta > 0$:
$$f_C(\delta) = \frac{(2\delta C + 1) e^{-2\delta C}}{\log(2)\delta^2}
  - C^2 \int_2^{\infty} \frac{x e^{-\delta C x}}{\log x}\,dx.$$ -/
theorem chebyshevLaplaceIntegral_eq_sub_integral_Ioi {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    chebyshevLaplaceIntegral C δ =
      (2 * δ * C + 1) * Real.exp (-2 * δ * C) / (Real.log 2 * δ ^ 2) -
        C ^ 2 * ∫ x in Set.Ioi (2 : ℝ), x * Real.exp (-δ * C * x) / Real.log x := by
  have hint_f := integrableOn_chebyshevLaplaceIntegral hC hδ
  have hint_g := integrableOn_x_mul_exp_div_log hC hδ
  let F : ℝ → ℝ := fun x ↦ -((δ * C * x + 1) * Real.exp (-δ * C * x) / (δ ^ 2 * Real.log x))
  let F' : ℝ → ℝ := fun x ↦
    (δ * C * x + 1) * Real.exp (-δ * C * x) / (δ ^ 2 * Real.log x ^ 2 * x) +
      C ^ 2 * (x * Real.exp (-δ * C * x) / Real.log x)
  have hderiv : ∀ x ∈ Set.Ici (2 : ℝ), HasDerivAt F (F' x) x := fun x hx ↦ by
    have hx2 : (2 : ℝ) ≤ x := hx
    have hx0 : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hd1 : HasDerivAt (fun t : ℝ ↦ (δ * C * t + 1) * Real.exp (-δ * C * t))
        ((δ * C) * Real.exp (-δ * C * x) +
          (δ * C * x + 1) * ((-δ * C) * Real.exp (-δ * C * x))) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ δ * C * t + 1) (δ * C) x := by
        simpa using ((hasDerivAt_id x).const_mul (δ * C)).add_const 1
      have hb : HasDerivAt (fun t : ℝ ↦ Real.exp (-δ * C * t))
          ((-δ * C) * Real.exp (-δ * C * x)) x := by
        simpa [mul_comm] using (hasDerivAt_id x).const_mul (-δ * C) |>.exp
      exact ha.mul hb
    have hd2 : HasDerivAt (fun t : ℝ ↦ δ ^ 2 * Real.log t) (δ ^ 2 * x⁻¹) x :=
      (Real.hasDerivAt_log hx0.ne').const_mul (δ ^ 2)
    refine (hd1.div hd2 (by positivity)).neg.congr_deriv ?_
    dsimp [F']
    have hlog_ne : Real.log x ≠ 0 := hlog.ne'
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hx_ne : x ≠ 0 := hx0.ne'
    field_simp; ring
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hnum := tendsto_poly_exp_neg_atTop (δ * C) 1 (δ * C) (by positivity)
    have hinv_log : Filter.Tendsto (fun x : ℝ ↦ (δ ^ 2 * Real.log x)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.const_mul_atTop (by positivity))
    have hprod := (hnum.mul hinv_log).neg
    rw [mul_zero, neg_zero] at hprod
    exact hprod.congr fun x ↦ by
      dsimp [F]
      rw [div_eq_mul_inv, neg_mul]
      congr 1
      ring_nf
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint_f.add (hint_g.const_mul (C ^ 2))) htend
  have hadd : (∫ x in Set.Ioi (2 : ℝ), F' x) =
      chebyshevLaplaceIntegral C δ +
        C ^ 2 * ∫ x in Set.Ioi (2 : ℝ), x * Real.exp (-δ * C * x) / Real.log x := by
    rw [chebyshevLaplaceIntegral_def, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_add hint_f (hint_g.const_mul (C ^ 2))
  rw [hadd, zero_sub] at hFTC
  have hF2 : -F 2 = (2 * δ * C + 1) * Real.exp (-2 * δ * C) / (Real.log 2 * δ ^ 2) := by
    dsimp [F]
    rw [show -δ * C * 2 = -2 * δ * C by ring, show δ * C * 2 + 1 = 2 * δ * C + 1 by ring]
    ring
  linarith

private lemma integrableOn_z_exp_div_log_shifted {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun z : ℝ ↦ z * Real.exp (-z) / Real.log (z / (C * δ))) (Set.Ioi (2 * δ * C)) := by
  have hint_g := integrableOn_x_mul_exp_div_log hC hδ
  have hb : 0 < C * δ := mul_pos hC hδ
  have hint_comp : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (C * δ * x) * Real.exp (-(C * δ * x)) / Real.log ((C * δ * x) / (C * δ)))
      (Set.Ioi (2 : ℝ)) := by
    have hmul : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (C * δ) * (x * Real.exp (-δ * C * x) / Real.log x)) (Set.Ioi (2 : ℝ)) :=
      hint_g.const_mul (C * δ)
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    rw [mul_div_cancel_left₀ _ hb.ne', show -(C * δ * x) = -δ * C * x by ring]
    ring
  rw [integrableOn_Ioi_comp_mul_left_iff
    (fun z : ℝ ↦ z * Real.exp (-z) / Real.log (z / (C * δ))) 2 hb] at hint_comp
  simpa [mul_comm, mul_assoc, mul_left_comm] using hint_comp

/-- Integration-by-parts and change-of-variables identity for `chebyshevLaplaceIntegral C δ`
when $C > 0$ and $\delta > 0$:
$$f_C(\delta) = \frac{(2\delta C + 1) e^{-2\delta C}}{\log(2)\delta^2}
  - \frac{1}{\delta^2} \int_{2\delta C}^{\infty} \frac{z e^{-z}}{\log(z/(C\delta))}\,dz.$$ -/
theorem chebyshevLaplaceIntegral_eq_sub_integral_change_var {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    chebyshevLaplaceIntegral C δ =
      (2 * δ * C + 1) * Real.exp (-2 * δ * C) / (Real.log 2 * δ ^ 2) -
        1 / δ ^ 2 *
          ∫ z in Set.Ioi (2 * δ * C), z * Real.exp (-z) / Real.log (z / (C * δ)) := by
  rw [chebyshevLaplaceIntegral_eq_sub_integral_Ioi hC hδ]
  congr 1
  have hb : 0 < C * δ := mul_pos hC hδ
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun z : ℝ ↦ z * Real.exp (-z) / Real.log (z / (C * δ))) 2 hb
  rw [show C * δ * 2 = 2 * δ * C by ring] at hcomp
  have hlhs :
      (∫ x in Set.Ioi (2 : ℝ),
          (C * δ * x) * Real.exp (-(C * δ * x)) / Real.log (C * δ * x / (C * δ))) =
        (C * δ) * ∫ x in Set.Ioi (2 : ℝ), x * Real.exp (-δ * C * x) / Real.log x := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [mul_div_cancel_left₀ _ hb.ne', show -(C * δ * x) = -δ * C * x by ring]
    ring
  rw [hlhs] at hcomp
  have hmul := congrArg ((C * δ)⁻¹ * ·) hcomp
  simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] at hmul
  rw [hmul]
  have hC_ne : C ≠ 0 := hC.ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  field_simp

/-- For all $C > 0$ and $\delta > 0$, `chebyshevLaplaceIntegral C δ` does not equal the
boundary term plus $C^2 \int_2^{\infty} \frac{x e^{-\delta C x}}{\log x}\,dx$ printed in
`\eqref{eq_whatisf}` (line 355 of `main.tex`), because the integral is strictly positive. -/
theorem chebyshevLaplaceIntegral_ne_printed_add {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    chebyshevLaplaceIntegral C δ ≠
      (2 * δ * C + 1) * Real.exp (-2 * δ * C) / (Real.log 2 * δ ^ 2) +
        C ^ 2 * ∫ x in Set.Ioi (2 : ℝ), x * Real.exp (-δ * C * x) / Real.log x := by
  have hint_pos : 0 < ∫ x in Set.Ioi (2 : ℝ), x * Real.exp (-δ * C * x) / Real.log x := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun x : ℝ ↦ x * Real.exp (-δ * C * x) / Real.log x) ∩
          Set.Ioi (2 : ℝ) = Set.Ioi (2 : ℝ) := by
        rw [Set.inter_eq_right]
        intro x hx
        rw [Function.mem_support]
        have hx0 : 0 < x := lt_trans zero_lt_two hx
        have hlog : 0 < Real.log x := Real.log_pos (by linarith [hx.out])
        exact div_ne_zero (mul_ne_zero hx0.ne' (Real.exp_pos _).ne') hlog.ne'
      rw [hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := le_of_lt (lt_trans zero_lt_two hx)
      have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [hx.out])
      positivity
    · exact integrableOn_x_mul_exp_div_log hC hδ
  have hprod_pos :
      0 < C ^ 2 * ∫ x in Set.Ioi (2 : ℝ), x * Real.exp (-δ * C * x) / Real.log x :=
    mul_pos (sq_pos_of_pos hC) hint_pos
  have heq := chebyshevLaplaceIntegral_eq_sub_integral_Ioi hC hδ
  intro hcontra
  linarith

/-- At $C = 1$ and $\delta = 1$, `chebyshevLaplaceIntegral 1 1` does not equal the boundary term
$3 e^{-2} / \log 2$ plus the strictly positive integral
$\int_2^{\infty} \frac{x e^{-x}}{\log x}\,dx$. -/
theorem chebyshevLaplaceIntegral_one_one_ne_printed_add :
    chebyshevLaplaceIntegral 1 1 ≠
      (2 * 1 * 1 + 1) * Real.exp (-2 * 1 * 1) / (Real.log 2 * 1 ^ 2) +
        1 ^ 2 * ∫ x in Set.Ioi (2 : ℝ), x * Real.exp (-1 * 1 * x) / Real.log x :=
  chebyshevLaplaceIntegral_ne_printed_add one_pos one_pos

/-- Asymptotic upper bound on the rescaled Laplace integral: for $C > 0$ and $\varepsilon > 0$,
eventually as $\delta \to 0^+$,
$$\int_{2\delta C}^{\infty} \frac{z e^{-z}}{\log(z/(C\delta))}\,dz \le
  \frac{1 + \varepsilon / 4}{\log(1/\delta)}.$$ -/
theorem eventually_integral_z_exp_div_log_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∫ z in Set.Ioi (2 * δ * C), z * Real.exp (-z) / Real.log (z / (C * δ))) ≤
        (1 + ε / 4) / Real.log (1 / δ) := by
  have hlog_atTop := tendsto_inv_log_one_div_nhdsGT
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hloglog_tend : Filter.Tendsto
      (fun δ : ℝ ↦ Real.log (Real.log (1 / δ)) / Real.log (1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlog_atTop
  have h1 : Filter.Tendsto (fun δ : ℝ ↦ δ * Real.log (1 / δ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcomp : Filter.Tendsto (fun δ : ℝ ↦ 1 / δ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.congr (fun δ ↦ (one_div δ).symm)
    have hlog_rpow := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ))
      (by norm_num)).tendsto_div_nhds_zero.comp hcomp
    have hsq := hlog_rpow.pow 2
    rw [zero_pow (by norm_num)] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hpos : 0 < 1 / δ := by positivity
    dsimp only [Function.comp_def]
    rw [div_pow, ← Real.rpow_natCast ((1 / δ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hpos.le]
    norm_num; ring
  have h2 : Filter.Tendsto
      (fun δ : ℝ ↦ (C / Real.log 2) / Real.log (1 / δ) +
        (2 * Real.log (Real.log (1 / δ))) / Real.log (1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ha : Filter.Tendsto (fun δ : ℝ ↦ (C / Real.log 2) / Real.log (1 / δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht := (tendsto_inv_atTop_zero.comp hlog_atTop).const_mul (C / Real.log 2)
      rw [mul_zero] at ht
      exact ht.congr fun δ ↦ by dsimp; rw [← div_eq_mul_inv]
    have hb : Filter.Tendsto (fun δ : ℝ ↦ (2 * Real.log (Real.log (1 / δ))) / Real.log (1 / δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht := hloglog_tend.const_mul 2
      rw [mul_zero] at ht
      exact ht.congr fun δ ↦ by rw [← mul_div_assoc]
    simpa using ha.add hb
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    h2.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < (ε / 4) / (1 + ε / 4))),
    hlog_atTop.eventually_gt_atTop (1 : ℝ)]
    with δ ⟨hδ_pos, _⟩ ht_half ht_one herr_le hlog_gt
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  have hprod_pos : 0 < δ * Real.log (1 / δ) ^ 2 := by positivity
  have hlog_gt1 : 1 < 1 / (δ * Real.log (1 / δ) ^ 2) := one_lt_one_div hprod_pos ht_one
  let b : ℝ := C / Real.log (1 / δ) ^ 2
  have hb_gt : 2 * δ * C < b := by dsimp [b]; rw [lt_div_iff₀ (sq_pos_of_pos hlog_pos)]; nlinarith
  have hint_full := integrableOn_z_exp_div_log_shifted hC hδ_pos
  have hint_low : MeasureTheory.IntegrableOn
      (fun z : ℝ ↦ z * Real.exp (-z) / Real.log (z / (C * δ))) (Set.Ioc (2 * δ * C) b) :=
    hint_full.mono_set (fun _ hz ↦ hz.1)
  have hint_high := hint_full.mono_set (Set.Ioi_subset_Ioi hb_gt.le)
  have hsplit :
      (∫ z in Set.Ioi (2 * δ * C), z * Real.exp (-z) / Real.log (z / (C * δ))) =
        (∫ z in Set.Ioc (2 * δ * C) b, z * Real.exp (-z) / Real.log (z / (C * δ))) +
        (∫ z in Set.Ioi b, z * Real.exp (-z) / Real.log (z / (C * δ))) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hb_gt.le]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_low hint_high
  have hpiece1 :
      (∫ z in Set.Ioc (2 * δ * C) b, z * Real.exp (-z) / Real.log (z / (C * δ))) ≤
        C / (Real.log 2 * Real.log (1 / δ) ^ 2) := by
    have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ 1 / Real.log 2)
        (Set.Ioc (2 * δ * C) b) := integrableOn_const measure_Ioc_lt_top.ne
    have hmono :
        (∫ z in Set.Ioc (2 * δ * C) b, z * Real.exp (-z) / Real.log (z / (C * δ))) ≤
          ∫ _ in Set.Ioc (2 * δ * C) b, (1 / Real.log 2 : ℝ) := by
      refine MeasureTheory.setIntegral_mono_on hint_low hconst_int measurableSet_Ioc fun z hz ↦ ?_
      have hze : z * Real.exp (-z) ≤ 1 := by
        have := Real.add_one_le_exp z
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos z)]; linarith
      have hz_ge : 2 ≤ z / (C * δ) := by rw [le_div_iff₀ (mul_pos hC hδ_pos)]; linarith [hz.1]
      exact div_le_div₀ zero_le_one hze hlog2_pos (Real.log_le_log zero_lt_two hz_ge)
    refine hmono.trans ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hb_gt.le]
    have hlen : b - 2 * δ * C ≤ C / Real.log (1 / δ) ^ 2 := by
      dsimp [b]; linarith [show 0 ≤ 2 * δ * C by positivity]
    calc
      (b - 2 * δ * C) * (1 / Real.log 2)
          ≤ (C / Real.log (1 / δ) ^ 2) * (1 / Real.log 2) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = C / (Real.log 2 * Real.log (1 / δ) ^ 2) := by ring
  have hlog_den_pos : 0 < Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) := Real.log_pos hlog_gt1
  have hpiece2 :
      (∫ z in Set.Ioi b, z * Real.exp (-z) / Real.log (z / (C * δ))) ≤
        1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) := by
    have hbound_int := (integrableOn_z_mul_exp_neg_Ioi b (by positivity)).const_mul
      (1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2)))
    have hmono :
        (∫ z in Set.Ioi b, z * Real.exp (-z) / Real.log (z / (C * δ))) ≤
          ∫ z in Set.Ioi b,
            (1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2))) * (z * Real.exp (-z)) := by
      refine MeasureTheory.setIntegral_mono_on hint_high hbound_int measurableSet_Ioi fun z hz ↦ ?_
      have harg_ge : 1 / (δ * Real.log (1 / δ) ^ 2) ≤ z / (C * δ) := by
        have hb_eq : b / (C * δ) = 1 / (δ * Real.log (1 / δ) ^ 2) := by
          dsimp [b]; have hC_ne : C ≠ 0 := hC.ne'; field_simp
        rw [← hb_eq]
        exact div_le_div_of_nonneg_right (le_of_lt hz) (by positivity)
      have hlog_ge : Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) ≤ Real.log (z / (C * δ)) :=
        Real.log_le_log (by positivity) harg_ge
      have hz_nonneg : 0 ≤ z * Real.exp (-z) := by
        have : 0 ≤ z := by linarith [show 0 ≤ b by positivity, show b < z from hz]
        positivity
      rw [div_eq_mul_inv, mul_comm (z * Real.exp (-z)), ← one_div (Real.log (z / (C * δ)))]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hlog_den_pos hlog_ge) hz_nonneg
    refine hmono.trans ?_
    rw [MeasureTheory.integral_const_mul, integral_z_mul_exp_neg_Ioi b (by positivity)]
    have hb_exp : (b + 1) * Real.exp (-b) ≤ 1 := by
      have h := Real.add_one_le_exp b
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos b)]; exact h
    calc
      (1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2))) * ((b + 1) * Real.exp (-b))
          ≤ (1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2))) * 1 :=
            mul_le_mul_of_nonneg_left hb_exp (by positivity)
      _ = 1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) := mul_one _
  have hden_log_eq :
      Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) =
        Real.log (1 / δ) - 2 * Real.log (Real.log (1 / δ)) := by
    have hinv_pos : 0 < 1 / δ := by positivity
    rw [show 1 / (δ * Real.log (1 / δ) ^ 2) = (1 / δ) / Real.log (1 / δ) ^ 2 by ring,
      Real.log_div hinv_pos.ne' (pow_ne_zero 2 hlog_pos.ne'), Real.log_pow]
    norm_num
  have herr_sub :
      C / (Real.log 2 * Real.log (1 / δ) ^ 2) +
          1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) ≤
        (1 + ε / 4) / Real.log (1 / δ) := by
    have hden_pos : 0 < Real.log (1 / δ) - 2 * Real.log (Real.log (1 / δ)) := by
      linarith [hden_log_eq, hlog_den_pos]
    set a := (C / Real.log 2) / Real.log (1 / δ)
    set b' := (2 * Real.log (Real.log (1 / δ))) / Real.log (1 / δ)
    have ha_nn : 0 ≤ a := by positivity
    have hb_nn : 0 ≤ b' :=
      div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hlog_gt.le)) hlog_pos.le
    have hη_lt : (ε / 4) / (1 + ε / 4) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h1mb' : 0 < 1 - b' := by linarith
    have h1mab : 0 < 1 - (a + b') := by linarith
    have hprod_le : (1 - (a + b')) * (1 - b') ≤ 1 := by nlinarith
    have h_ineq1 : a + 1 / (1 - b') ≤ 1 / (1 - (a + b')) := by
      have hdiff : 1 / (1 - (a + b')) - 1 / (1 - b') = a / ((1 - (a + b')) * (1 - b')) := by
        have h1' : 1 - (a + b') ≠ 0 := h1mab.ne'
        have h2' : 1 - b' ≠ 0 := h1mb'.ne'
        field_simp; ring
      have hdiv_ge : a ≤ a / ((1 - (a + b')) * (1 - b')) := by
        rw [le_div_iff₀ (mul_pos h1mab h1mb')]
        exact mul_le_of_le_one_right ha_nn hprod_le
      linarith
    have h_ineq2 : 1 / (1 - (a + b')) ≤ 1 + ε / 4 := by
      have h1mη : 1 - (ε / 4) / (1 + ε / 4) = 1 / (1 + ε / 4) := by
        have : 1 + ε / 4 ≠ 0 := by positivity
        field_simp; ring
      calc
        1 / (1 - (a + b')) ≤ 1 / (1 - (ε / 4) / (1 + ε / 4)) :=
          one_div_le_one_div_of_le (by rw [h1mη]; positivity) (by linarith [herr_le])
        _ = 1 + ε / 4 := by rw [h1mη, one_div_one_div]
    have hdivL := div_le_div_of_nonneg_right (h_ineq1.trans h_ineq2) hlog_pos.le
    have hLHS_eq :
        (a + 1 / (1 - b')) / Real.log (1 / δ) =
          C / (Real.log 2 * Real.log (1 / δ) ^ 2) +
            1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) := by
      rw [hden_log_eq]
      dsimp [a, b']
      have hL_ne : Real.log (1 / δ) ≠ 0 := hlog_pos.ne'
      have hd_ne : Real.log (1 / δ) - 2 * Real.log (Real.log (1 / δ)) ≠ 0 := hden_pos.ne'
      have h1m_ne : 1 - 2 * Real.log (Real.log (1 / δ)) / Real.log (1 / δ) ≠ 0 := by
        intro h; apply hd_ne
        have := congrArg (· * Real.log (1 / δ)) h
        field_simp at this; linarith
      field_simp
    linarith [hdivL, hLHS_eq]
  exact (hsplit ▸ add_le_add hpiece1 hpiece2).trans herr_sub

/-- Asymptotic lower bound on the rescaled Laplace integral: for $C > 0$ and $\varepsilon > 0$,
eventually as $\delta \to 0^+$,
$$\frac{1 - \varepsilon / 4}{\log(1/\delta)} \le
  \int_{2\delta C}^{\infty} \frac{z e^{-z}}{\log(z/(C\delta))}\,dz.$$ -/
theorem eventually_integral_z_exp_div_log_ge {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 - ε / 4) / Real.log (1 / δ) ≤
        ∫ z in Set.Ioi (2 * δ * C), z * Real.exp (-z) / Real.log (z / (C * δ)) := by
  have hlog_atTop := tendsto_inv_log_one_div_nhdsGT
  by_cases hε_ge : 4 ≤ ε
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      hlog_atTop.eventually_gt_atTop (0 : ℝ)] with δ ⟨hδ_pos, _⟩ hlog_pos
    have hnonneg :
        0 ≤ ∫ z in Set.Ioi (2 * δ * C), z * Real.exp (-z) / Real.log (z / (C * δ)) := by
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun z hz ↦ ?_
      have hz_pos : 0 ≤ z := by linarith [hz.out, mul_pos hδ_pos hC]
      have harg : 2 ≤ z / (C * δ) := by rw [le_div_iff₀ (mul_pos hC hδ_pos)]; linarith [hz.out]
      have hlogz : 0 ≤ Real.log (z / (C * δ)) := Real.log_nonneg (by linarith)
      positivity
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hlog_pos.le).trans hnonneg
  have hε_lt : ε < 4 := not_le.mp hε_ge
  have hloglog_tend : Filter.Tendsto
      (fun δ : ℝ ↦ Real.log (Real.log (1 / δ)) / Real.log (1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlog_atTop
  have htail_tend : Filter.Tendsto
      (fun δ : ℝ ↦ (2 * δ * C + 1) * Real.exp (-(2 * δ * C)) -
        (C * Real.log (1 / δ) + 1) * Real.exp (-(C * Real.log (1 / δ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) := by
    have ha : Filter.Tendsto (fun δ : ℝ ↦ (2 * δ * C + 1) * Real.exp (-(2 * δ * C)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * 0 * C + 1) * Real.exp (-(2 * 0 * C)))) :=
      (Continuous.continuousWithinAt (by fun_prop)).tendsto
    simp only [mul_zero, zero_mul, zero_add, neg_zero, Real.exp_zero, mul_one] at ha
    have hb : Filter.Tendsto
        (fun δ : ℝ ↦ (C * Real.log (1 / δ) + 1) * Real.exp (-(C * Real.log (1 / δ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [Function.comp_def, neg_mul] using
        (tendsto_poly_exp_neg_atTop C 1 C hC).comp hlog_atTop
    exact ha.sub hb
  rw [sub_zero] at htail_tend
  have herr_tend : Filter.Tendsto
      (fun δ : ℝ ↦
        ((2 * δ * C + 1) * Real.exp (-(2 * δ * C)) -
          (C * Real.log (1 / δ) + 1) * Real.exp (-(C * Real.log (1 / δ)))) /
          (1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (1 + 0))) :=
    htail_tend.div (tendsto_const_nhds.add hloglog_tend) (by norm_num)
  rw [add_zero, div_one] at herr_tend
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    hlog_atTop.eventually_gt_atTop (1 : ℝ),
    herr_tend.eventually (Ici_mem_nhds (by linarith : 1 - ε / 4 < 1))]
    with δ ⟨hδ_pos, hδ_half⟩ hlog_gt hratio_ge
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  have hcut_lt : 2 * δ * C < C * Real.log (1 / δ) := by nlinarith
  let b : ℝ := C * Real.log (1 / δ)
  have hint_full := integrableOn_z_exp_div_log_shifted hC hδ_pos
  have hint_piece : MeasureTheory.IntegrableOn
      (fun z : ℝ ↦ z * Real.exp (-z) / Real.log (z / (C * δ))) (Set.Ioc (2 * δ * C) b) :=
    hint_full.mono_set (fun _ hz ↦ hz.1)
  have hint_ge_piece :
      (∫ z in Set.Ioc (2 * δ * C) b, z * Real.exp (-z) / Real.log (z / (C * δ))) ≤
        ∫ z in Set.Ioi (2 * δ * C), z * Real.exp (-z) / Real.log (z / (C * δ)) := by
    refine MeasureTheory.setIntegral_mono_set hint_full ?_ Set.Ioc_subset_Ioi_self.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz_pos : 0 ≤ z := by linarith [hz.out, mul_pos hδ_pos hC]
    have harg : 2 ≤ z / (C * δ) := by rw [le_div_iff₀ (mul_pos hC hδ_pos)]; linarith [hz.out]
    have hlogz : 0 ≤ Real.log (z / (C * δ)) := Real.log_nonneg (by linarith)
    positivity
  have hze_int : MeasureTheory.IntegrableOn (fun z : ℝ ↦ z * Real.exp (-z))
      (Set.Ioc (2 * δ * C) b) :=
    (integrableOn_z_mul_exp_neg_Ioi (2 * δ * C) (by positivity)).mono_set (fun _ hz ↦ hz.1)
  have hlow_piece :
      (∫ z in Set.Ioc (2 * δ * C) b,
          (1 / Real.log (Real.log (1 / δ) / δ)) * (z * Real.exp (-z))) ≤
        ∫ z in Set.Ioc (2 * δ * C) b, z * Real.exp (-z) / Real.log (z / (C * δ)) := by
    refine MeasureTheory.setIntegral_mono_on (hze_int.const_mul _) hint_piece
      measurableSet_Ioc fun z hz ↦ ?_
    have hz_pos : 0 ≤ z := by linarith [hz.1, mul_pos hδ_pos hC]
    have hz_arg_pos : 0 < z / (C * δ) :=
      div_pos (by linarith [hz.1, mul_pos hδ_pos hC]) (by positivity)
    have harg_gt_one : 1 < z / (C * δ) := by
      rw [one_lt_div (mul_pos hC hδ_pos)]; linarith [hz.1, mul_pos hδ_pos hC]
    have hlogz_pos : 0 < Real.log (z / (C * δ)) := Real.log_pos harg_gt_one
    have hz_le : z / (C * δ) ≤ Real.log (1 / δ) / δ := by
      have hb_eq : b / (C * δ) = Real.log (1 / δ) / δ := by
        dsimp [b]; have hC_ne : C ≠ 0 := hC.ne'; field_simp
      rw [← hb_eq]
      exact div_le_div_of_nonneg_right hz.2 (by positivity)
    rw [div_eq_mul_inv (z * Real.exp (-z)), mul_comm (z * Real.exp (-z)),
      ← one_div (Real.log (z / (C * δ)))]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le hlogz_pos (Real.log_le_log hz_arg_pos hz_le)) (by positivity)
  have hIoc_val :
      (∫ z in Set.Ioc (2 * δ * C) b, z * Real.exp (-z)) =
        (2 * δ * C + 1) * Real.exp (-(2 * δ * C)) -
          (C * Real.log (1 / δ) + 1) * Real.exp (-(C * Real.log (1 / δ))) := by
    have h1 := integrableOn_z_mul_exp_neg_Ioi (2 * δ * C) (by positivity)
    have h2 := integrableOn_z_mul_exp_neg_Ioi b (by positivity)
    have hsplit : (∫ z in Set.Ioi (2 * δ * C), z * Real.exp (-z)) =
        (∫ z in Set.Ioc (2 * δ * C) b, z * Real.exp (-z)) +
          ∫ z in Set.Ioi b, z * Real.exp (-z) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hcut_lt.le]
      exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (h1.mono_set (fun _ hz ↦ hz.1)) h2
    rw [integral_z_mul_exp_neg_Ioi (2 * δ * C) (by positivity),
      integral_z_mul_exp_neg_Ioi b (by positivity)] at hsplit
    dsimp [b] at hsplit; linarith
  have hden_eq :
      Real.log (Real.log (1 / δ) / δ) =
        Real.log (1 / δ) * (1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ)) := by
    rw [show Real.log (1 / δ) / δ = Real.log (1 / δ) * (1 / δ) by ring,
      Real.log_mul hlog_pos.ne' (by positivity), add_comm]
    have hL_ne : Real.log (1 / δ) ≠ 0 := hlog_pos.ne'
    field_simp
  have hfinal_mul :
      (1 - ε / 4) / Real.log (1 / δ) ≤
        (1 / Real.log (Real.log (1 / δ) / δ)) *
          ∫ z in Set.Ioc (2 * δ * C) b, z * Real.exp (-z) := by
    rw [hIoc_val, hden_eq]
    have hstep_eq :
        (1 / (Real.log (1 / δ) * (1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ)))) *
          ((2 * δ * C + 1) * Real.exp (-(2 * δ * C)) -
            (C * Real.log (1 / δ) + 1) * Real.exp (-(C * Real.log (1 / δ)))) =
          (((2 * δ * C + 1) * Real.exp (-(2 * δ * C)) -
              (C * Real.log (1 / δ) + 1) * Real.exp (-(C * Real.log (1 / δ)))) /
              (1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ))) /
            Real.log (1 / δ) := by
      have hL_ne : Real.log (1 / δ) ≠ 0 := hlog_pos.ne'
      have hpos1 : 0 < 1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ) := by
        have : 0 ≤ Real.log (Real.log (1 / δ)) / Real.log (1 / δ) :=
          div_nonneg (Real.log_nonneg hlog_gt.le) hlog_pos.le
        linarith
      have hpos1_ne :
          1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ) ≠ 0 := hpos1.ne'
      field_simp
    rw [hstep_eq]
    exact div_le_div_of_nonneg_right hratio_ge hlog_pos.le
  rw [MeasureTheory.integral_const_mul] at hlow_piece
  exact hfinal_mul.trans (hlow_piece.trans hint_ge_piece)

/-- Asymptotic expansion of `chebyshevLaplaceIntegral C δ`: for $C > 0$ and $\varepsilon > 0$,
eventually as
$\delta \to 0^+$,
$$\left|f_C(\delta) - \frac{1}{\log(2)\delta^2} + \frac{1}{\delta^2 \log(1/\delta)}\right|
  \le \frac{\varepsilon / 2}{\delta^2 \log(1/\delta)}.$$ -/
theorem eventually_abs_chebyshevLaplaceIntegral_sub_add_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |chebyshevLaplaceIntegral C δ - 1 / (Real.log 2 * δ ^ 2) +
          1 / (δ ^ 2 * Real.log (1 / δ))| ≤
        (ε / 2) / (δ ^ 2 * Real.log (1 / δ)) := by
  have hub := eventually_integral_z_exp_div_log_le hC hε
  have hlb := eventually_integral_z_exp_div_log_ge hC hε
  have hbdy_tend : Filter.Tendsto
      (fun δ : ℝ ↦
        |((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2| * Real.log (1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlog_mul : Filter.Tendsto (fun δ : ℝ ↦ (4 * C / Real.log 2) * (Real.log (1 / δ) * δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_mul_log_one_div_nhdsGT.const_mul (4 * C / Real.log 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_mul ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ ⟨hδ_pos, _⟩
      have := Real.log_pos (one_lt_one_div hδ_pos (by linarith))
      positivity
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ ⟨hδ_pos, hδ_half⟩
      have hlog_pos := Real.log_pos (one_lt_one_div hδ_pos (by linarith))
      have hexp_low : 1 - 2 * δ * C ≤ Real.exp (-2 * δ * C) := by
        linarith [Real.add_one_le_exp (-2 * δ * C)]
      have hexp_up : Real.exp (-2 * δ * C) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 : (2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1 ≤ 2 * δ * C := by
        have := mul_le_mul_of_nonneg_left hexp_up (by nlinarith : 0 ≤ 2 * δ * C + 1); linarith
      have h2 : -(4 * δ * C) ≤ (2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1 := by
        by_cases h2δC : 2 * δ * C ≤ 1
        · have hmul := mul_le_mul_of_nonneg_left hexp_low (by nlinarith : 0 ≤ 2 * δ * C + 1)
          have hsq : 4 * δ ^ 2 * C ^ 2 ≤ 2 * δ * C := by
            have := mul_le_mul_of_nonneg_left h2δC (by positivity : 0 ≤ 2 * δ * C)
            linarith
          nlinarith
        · have hgt : 1 < 2 * δ * C := not_le.mp h2δC
          have hnn : 0 ≤ (2 * δ * C + 1) * Real.exp (-2 * δ * C) := by positivity
          linarith
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlin : |((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2| ≤
          (4 * C / Real.log 2) * δ := by
        rw [abs_div, abs_of_pos hlog2, div_le_iff₀ hlog2]
        have h4 : 4 * C / Real.log 2 * δ * Real.log 2 = 4 * δ * C := by
          have : Real.log 2 ≠ 0 := hlog2.ne'; field_simp
        rw [h4, abs_le]; exact ⟨by linarith, by linarith⟩
      calc
        |((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2| * Real.log (1 / δ)
            ≤ ((4 * C / Real.log 2) * δ) * Real.log (1 / δ) :=
              mul_le_mul_of_nonneg_right hlin hlog_pos.le
        _ = (4 * C / Real.log 2) * (Real.log (1 / δ) * δ) := by ring
  filter_upwards [hub, hlb, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    hbdy_tend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 4))]
    with δ h_ub h_lb ⟨hδ_pos, hδ_half⟩ hbdy
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ_pos (by linarith))
  have hden_pos : 0 < δ ^ 2 * Real.log (1 / δ) := by positivity
  rw [chebyshevLaplaceIntegral_eq_sub_integral_change_var hC hδ_pos]
  set I := ∫ z in Set.Ioi (2 * δ * C), z * Real.exp (-z) / Real.log (z / (C * δ))
  have hI_err : |1 / Real.log (1 / δ) - I| ≤ (ε / 4) / Real.log (1 / δ) := by
    rw [abs_le]
    have h1 : (1 - ε / 4) / Real.log (1 / δ) =
        1 / Real.log (1 / δ) - (ε / 4) / Real.log (1 / δ) := by ring
    have h2 : (1 + ε / 4) / Real.log (1 / δ) =
        1 / Real.log (1 / δ) + (ε / 4) / Real.log (1 / δ) := by ring
    constructor <;> linarith
  have hsplit_eq :
      ((2 * δ * C + 1) * Real.exp (-2 * δ * C) / (Real.log 2 * δ ^ 2) - 1 / δ ^ 2 * I) -
          1 / (Real.log 2 * δ ^ 2) + 1 / (δ ^ 2 * Real.log (1 / δ)) =
        (((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2) / δ ^ 2 +
          (1 / Real.log (1 / δ) - I) / δ ^ 2 := by ring
  rw [hsplit_eq]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htri :
      |(((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2) / δ ^ 2 +
          (1 / Real.log (1 / δ) - I) / δ ^ 2| ≤
        |((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2| / δ ^ 2 +
          |1 / Real.log (1 / δ) - I| / δ ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div _ (δ ^ 2), abs_div _ (δ ^ 2), abs_of_pos (sq_pos_of_pos hδ_pos)]
  rw [le_div_iff₀ hden_pos]
  have hmul_eq :
      (|((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2| / δ ^ 2 +
          |1 / Real.log (1 / δ) - I| / δ ^ 2) * (δ ^ 2 * Real.log (1 / δ)) =
        |((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2| * Real.log (1 / δ) +
          |1 / Real.log (1 / δ) - I| * Real.log (1 / δ) := by
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'; field_simp
  have hI_err_mul : |1 / Real.log (1 / δ) - I| * Real.log (1 / δ) ≤ ε / 4 := by
    rw [← le_div_iff₀ hlog_pos]; exact hI_err
  calc
    |(((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2) / δ ^ 2 +
        (1 / Real.log (1 / δ) - I) / δ ^ 2| * (δ ^ 2 * Real.log (1 / δ))
        ≤ (|((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2| / δ ^ 2 +
            |1 / Real.log (1 / δ) - I| / δ ^ 2) * (δ ^ 2 * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_right htri hden_pos.le
    _ = |((2 * δ * C + 1) * Real.exp (-2 * δ * C) - 1) / Real.log 2| * Real.log (1 / δ) +
          |1 / Real.log (1 / δ) - I| * Real.log (1 / δ) := hmul_eq
    _ ≤ ε / 4 + ε / 4 := add_le_add hbdy hI_err_mul
    _ = ε / 2 := by ring

/-- For every $C > 0$, subtracting $\frac{1}{\delta^2 \log(1/\delta)}$ instead of adding it in the
asymptotic expansion of `chebyshevLaplaceIntegral C δ` fails to stay bounded by
$\frac{1/2}{\delta^2 \log(1/\delta)}$ as $\delta \to 0^+$. -/
theorem not_eventually_printed_eq_star_of_pos {C : ℝ} (hC : 0 < C) :
    ¬ ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |chebyshevLaplaceIntegral C δ - 1 / (Real.log 2 * δ ^ 2) -
          1 / (δ ^ 2 * Real.log (1 / δ))| ≤
        (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) := by
  intro hprinted
  have hrep := eventually_abs_chebyshevLaplaceIntegral_sub_add_le hC one_pos
  have hIoo : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hcontr : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
    filter_upwards [hprinted, hrep, hIoo] with δ hp hr ⟨hδ_pos, hδ_half⟩
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ_pos (by linarith))
    have hden_pos : 0 < δ ^ 2 * Real.log (1 / δ) := by positivity
    have h1 := (le_abs_self _).trans hr
    have h2 := (neg_le_abs _).trans hp
    have hcomb :
        2 / (δ ^ 2 * Real.log (1 / δ)) ≤
          (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) +
            (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) := by
      have : 2 / (δ ^ 2 * Real.log (1 / δ)) =
          1 / (δ ^ 2 * Real.log (1 / δ)) + 1 / (δ ^ 2 * Real.log (1 / δ)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb hden_pos.le
    rw [show (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) +
        (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) = 1 / (δ ^ 2 * Real.log (1 / δ)) by ring,
      div_mul_cancel₀ _ hden_pos.ne', one_div_mul_cancel hden_pos.ne'] at hmul
    norm_num at hmul
  exact absurd (Eventually.exists hcontr) (fun ⟨_, h⟩ ↦ h)

/-- At $C = 1$, subtracting $\frac{1}{\delta^2 \log(1/\delta)}$ instead of adding it in the
asymptotic expansion of `chebyshevLaplaceIntegral 1 δ` fails to stay bounded by
$\frac{1/2}{\delta^2 \log(1/\delta)}$ as $\delta \to 0^+$. -/
theorem not_eventually_printed_eq_star :
    ¬ ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |chebyshevLaplaceIntegral 1 δ - 1 / (Real.log 2 * δ ^ 2) -
          1 / (δ ^ 2 * Real.log (1 / δ))| ≤
        (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) :=
  not_eventually_printed_eq_star_of_pos one_pos

/-! ### 3. Main Lemma 1.1 and quantitative corollaries -/

private lemma one_add_mul_exp_neg_antitoneOn :
    AntitoneOn (fun u : ℝ ↦ (u + 1) * Real.exp (-u)) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hu
  have hd : HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.exp (-t)) (-u * Real.exp (-u)) u := by
    have ha : HasDerivAt (fun t : ℝ ↦ t + 1) 1 u := (hasDerivAt_id u).add_const 1
    have hb : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    refine (ha.mul hb).congr_deriv ?_; ring
  rw [hd.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) (Real.exp_pos _).le

private lemma eventually_abs_primorialLogSeries_sub_inv_sq_mul_log_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |primorialLogSeries δ - 1 / (δ ^ 2 * Real.log (1 / δ))| ≤
        ε / (δ ^ 2 * Real.log (1 / δ)) := by
  obtain ⟨C₁, C₂, hC₁_pos, hC₁C₂, hθ⟩ := exists_chebyshev_theta_linear_bounds
  have hC₂_pos : 0 < C₂ := hC₁_pos.trans_le hC₁C₂
  have hlast := eventually_abs_primorialLogSeries_add_integral_sub_le hε
  have hf1 := eventually_abs_chebyshevLaplaceIntegral_sub_add_le hC₁_pos hε
  have hf2 := eventually_abs_chebyshevLaplaceIntegral_sub_add_le hC₂_pos hε
  filter_upwards [hlast, hf1, hf2, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with δ h_last h_f1 h_f2 ⟨hδ_pos, _⟩
  let J := ∫ x in Set.Ioi (2 : ℝ),
    (δ * Chebyshev.theta x + 1) * Real.exp (-δ * Chebyshev.theta x) /
      (δ ^ 2 * Real.log x ^ 2 * x)
  have hJ_le : J ≤ chebyshevLaplaceIntegral C₁ δ := by
    rw [chebyshevLaplaceIntegral_def]
    refine MeasureTheory.setIntegral_mono_on (integrableOn_theta_laplace hδ_pos)
      (integrableOn_chebyshevLaplaceIntegral hC₁_pos hδ_pos) measurableSet_Ioi fun x hx ↦ ?_
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith [hx.out])
    have hden_pos : 0 < δ ^ 2 * Real.log x ^ 2 * x :=
      mul_pos (mul_pos (sq_pos_of_pos hδ_pos) (sq_pos_of_pos hlogx)) (by linarith [hx.out])
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have h1 : 0 ≤ δ * C₁ * x := mul_nonneg (mul_nonneg hδ_pos.le hC₁_pos.le) (by linarith [hx.out])
    have h2 : δ * C₁ * x ≤ δ * Chebyshev.theta x := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hθ x (le_of_lt hx)).1 hδ_pos.le
    simpa [mul_assoc] using one_add_mul_exp_neg_antitoneOn h1 (h1.trans h2) h2
  have hJ_ge : chebyshevLaplaceIntegral C₂ δ ≤ J := by
    rw [chebyshevLaplaceIntegral_def]
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_chebyshevLaplaceIntegral hC₂_pos hδ_pos)
      (integrableOn_theta_laplace hδ_pos) measurableSet_Ioi fun x hx ↦ ?_
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith [hx.out])
    have hden_pos : 0 < δ ^ 2 * Real.log x ^ 2 * x :=
      mul_pos (mul_pos (sq_pos_of_pos hδ_pos) (sq_pos_of_pos hlogx)) (by linarith [hx.out])
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have h1 : 0 ≤ δ * Chebyshev.theta x := mul_nonneg hδ_pos.le (Chebyshev.theta_nonneg x)
    have h2 : δ * Chebyshev.theta x ≤ δ * C₂ * x := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hθ x (le_of_lt hx)).2 hδ_pos.le
    simpa [mul_assoc] using one_add_mul_exp_neg_antitoneOn h1 (h1.trans h2) h2
  have h_last_bds := abs_le.mp h_last
  have h_f1_bds := abs_le.mp h_f1
  have h_f2_bds := abs_le.mp h_f2
  change -(ε / 2 / (δ ^ 2 * Real.log (1 / δ))) ≤ _ ∧ _ at h_last_bds
  change -(ε / 2 / (δ ^ 2 * Real.log (1 / δ))) ≤ _ ∧ _ at h_f1_bds
  change -(ε / 2 / (δ ^ 2 * Real.log (1 / δ))) ≤ _ ∧ _ at h_f2_bds
  have hhalf_eq : ε / 2 / (δ ^ 2 * Real.log (1 / δ)) + ε / 2 / (δ ^ 2 * Real.log (1 / δ)) =
      ε / (δ ^ 2 * Real.log (1 / δ)) := by ring
  rw [abs_le]
  constructor
  · linarith [h_last_bds.1, h_f1_bds.2, hJ_le, hhalf_eq]
  · linarith [h_last_bds.2, h_f2_bds.1, hJ_ge, hhalf_eq]

/-- Asymptotic equivalence $\Phi(\delta) \sim \delta^{-2} / \log(1/\delta)$ for
`primorialLogSeries` as $\delta \to 0^+$. -/
theorem primorialLogSeries_isEquivalent :
    Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      primorialLogSeries (fun δ : ℝ ↦ δ ^ (-2 : ℝ) / Real.log (1 / δ)) := by
  have hbase : Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      primorialLogSeries (fun δ : ℝ ↦ 1 / (δ ^ 2 * Real.log (1 / δ))) := by
    rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [eventually_abs_primorialLogSeries_sub_inv_sq_mul_log_le hc,
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hbd ⟨hδ_pos, hδ_half⟩
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ_pos (by linarith))
    have hden_pos : 0 < δ ^ 2 * Real.log (1 / δ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hden_pos)]
    rwa [← mul_div_assoc, mul_one]
  refine hbase.congr_right ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ.le, Real.rpow_natCast]
  ring

/-- Natural-power denominator form $\Phi(\delta) \sim 1 / (\delta^2 \log(1/\delta))$ for
`primorialLogSeries` as $\delta \to 0^+$. -/
theorem primorialLogSeries_isEquivalent_inv_sq :
    Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      primorialLogSeries (fun δ : ℝ ↦ 1 / (δ ^ 2 * Real.log (1 / δ))) := by
  refine primorialLogSeries_isEquivalent.congr_right ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ.le, Real.rpow_natCast]
  ring

/-- Quantitative $\delta_0(\varepsilon)$ asymptotic estimate for `primorialLogSeries`: for every
$\varepsilon > 0$ there exists $\delta_0 > 0$ such that
$\left|\Phi(\delta) - \frac{1}{\delta^2 \log(1/\delta)}\right| \le$
$\frac{\varepsilon}{\delta^2 \log(1/\delta)}$ for all $0 < \delta < \delta_0$. -/
theorem exists_delta_abs_primorialLogSeries_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        |primorialLogSeries δ - 1 / (δ ^ 2 * Real.log (1 / δ))| ≤
          ε / (δ ^ 2 * Real.log (1 / δ)) := by
  have hev := eventually_abs_primorialLogSeries_sub_inv_sq_mul_log_le hε
  obtain ⟨δ₀, hδ₀, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  exact ⟨δ₀, hδ₀, fun δ hδ1 hδ2 ↦ hbound ⟨hδ1, hδ2⟩⟩

/-- Quantitative small-$\delta$ upper bound on `primorialLogSeries`: for every $\varepsilon > 0$
there
exists $\delta_0 > 0$ such that $\Phi(\delta) \le \frac{1 + \varepsilon}{\delta^2 \log(1/\delta)}$
for all $0 < \delta < \delta_0$. -/
theorem exists_delta_primorialLogSeries_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        primorialLogSeries δ ≤ (1 + ε) / (δ ^ 2 * Real.log (1 / δ)) := by
  obtain ⟨δ₀, hδ₀, hbound⟩ := exists_delta_abs_primorialLogSeries_sub_le hε
  refine ⟨δ₀, hδ₀, fun δ hδ1 hδ2 ↦ ?_⟩
  have := (abs_le.mp (hbound δ hδ1 hδ2)).2
  linarith [show (1 + ε) / (δ ^ 2 * Real.log (1 / δ)) =
    1 / (δ ^ 2 * Real.log (1 / δ)) + ε / (δ ^ 2 * Real.log (1 / δ)) by ring]

/-- Quantitative small-$\delta$ lower bound on `primorialLogSeries`: for every $\varepsilon > 0$
there
exists $\delta_0 > 0$ such that $\frac{1 - \varepsilon}{\delta^2 \log(1/\delta)} \le \Phi(\delta)$
for all $0 < \delta < \delta_0$. -/
theorem exists_delta_le_primorialLogSeries {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        (1 - ε) / (δ ^ 2 * Real.log (1 / δ)) ≤ primorialLogSeries δ := by
  obtain ⟨δ₀, hδ₀, hbound⟩ := exists_delta_abs_primorialLogSeries_sub_le hε
  refine ⟨δ₀, hδ₀, fun δ hδ1 hδ2 ↦ ?_⟩
  have := (abs_le.mp (hbound δ hδ1 hδ2)).1
  linarith [show (1 - ε) / (δ ^ 2 * Real.log (1 / δ)) =
    1 / (δ ^ 2 * Real.log (1 / δ)) - ε / (δ ^ 2 * Real.log (1 / δ)) by ring]

/-- Subtracting the Chebyshev Laplace integral and adding $\frac{1}{\log(2)\delta^2}$ to
`primorialLogSeries δ` fails to stay bounded by $\frac{1/2}{\delta^2 \log(1/\delta)}$ as
$\delta \to 0^+$. -/
theorem not_eventually_printed_eq_last_integral :
    ¬ ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |primorialLogSeries δ -
          (∫ x in Set.Ioi (2 : ℝ),
            (δ * Chebyshev.theta x + 1) * Real.exp (-δ * Chebyshev.theta x) /
              (δ ^ 2 * Real.log x ^ 2 * x)) +
          1 / (Real.log 2 * δ ^ 2)| ≤
        (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) := by
  intro hprinted
  have hrep := eventually_abs_primorialLogSeries_add_integral_sub_le one_pos
  obtain ⟨δ₀, hδ₀, hlow⟩ := exists_delta_le_primorialLogSeries (ε := (1 / 8 : ℝ)) (by norm_num)
  have hIoo : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ ∈ Set.Ioo (0 : ℝ) (min δ₀ (1 / 2)) :=
    Ioo_mem_nhdsGT (lt_min hδ₀ (by norm_num))
  have hcontr : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
    filter_upwards [hprinted, hrep, hIoo] with δ hp hr ⟨hδ_pos, hδ_lt⟩
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδ_lt_half : δ < 1 / 2 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ_pos (by linarith))
    have hden_pos : 0 < δ ^ 2 * Real.log (1 / δ) := by positivity
    have hphi_ge := hlow δ hδ_pos hδ_lt_δ₀
    have h1 := (le_abs_self _).trans hr
    have h2 := (le_abs_self _).trans hp
    have hsum_le :
        2 * primorialLogSeries δ ≤
          (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) +
            (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) := by linarith
    have hcontr_ineq :
        2 * ((1 - 1 / 8 : ℝ) / (δ ^ 2 * Real.log (1 / δ))) ≤
          1 / (δ ^ 2 * Real.log (1 / δ)) := by
      calc
        2 * ((1 - 1 / 8 : ℝ) / (δ ^ 2 * Real.log (1 / δ))) ≤ 2 * primorialLogSeries δ :=
          mul_le_mul_of_nonneg_left hphi_ge zero_le_two
        _ ≤ (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) +
              (1 / 2 : ℝ) / (δ ^ 2 * Real.log (1 / δ)) := hsum_le
        _ = 1 / (δ ^ 2 * Real.log (1 / δ)) := by ring
    have hmul := mul_le_mul_of_nonneg_right hcontr_ineq hden_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne', one_div_mul_cancel hden_pos.ne'] at hmul
    norm_num at hmul
  exact absurd (Eventually.exists hcontr) (fun ⟨_, h⟩ ↦ h)

end Papers.arxiv_2207_09410
