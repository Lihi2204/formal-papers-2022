module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, "Maximum principle for
   time-fractional parabolic equations with a reaction coefficient of arbitrary sign",
   arXiv:2202.10220, https://arxiv.org/abs/2202.10220. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10220.Defs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Maximum Principle for Strong Solutions (`arXiv:2202.10220v2`, Section 2)

This module formalizes Section 2 of Natalia Kopteva, *Maximum principle for time-fractional
parabolic equations with a reaction coefficient of arbitrary sign* (`arXiv:2202.10220v2`):

1. **Luchko--Kopteva kernel properties**: positivity and upper bounds for $\omega(t)$, the near-
   and far-from-$t_0$ integral bounds for $\partial_s \omega(t_0 - s)$, Equation (2.6)
   ($\int_0^\infty \alpha s^{-\alpha - 1}(1 - e^{-\mu s})\,ds = \Lambda_\infty$), and the
   identity $t^{-\alpha} + \Lambda(t) = \omega(t) + \Lambda_\infty$.
2. **Equation (2.2) (`gamma_mul_caputoTimeDeriv_eq_add_integral`)**: Luchko's integration-by-parts
   representation of $\Gamma(1 - \alpha) D_t^\alpha v(t)$ for any
   $v \in C[0, T] \cap \bigcap_{0 < \epsilon < t \le T} W^{1, \infty}(\epsilon, t)$.
3. **Equations (2.3), (2.5), and (2.7) (`exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoLambda`,
   `exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoOmega`, `rescaled_caputo_sub_lambda_bound`,
   `rescaled_caputo_sub_lambda_nonpos`)**: the rescaled Caputo identities and inequalities in terms
   of $\hat v(t) = e^{-\mu t} v(t)$.
4. **Lemma 2.1 and Remark 2.2 (`expRescale_nonpos_of_isMaxOn_of_caputoTimeDeriv_sub_mul_nonpos`,
   `not_isMaxOn_expRescale_of_caputoTimeDeriv_sub_mul_nonpos`,
   `nonpos_of_forall_caputoTimeDeriv_sub_mul_nonpos`)**: the single-point Caputo maximum principle.
5. **Theorem 2.3 (`strong_maximum_principle`, `strong_comparison_principle`)**: the maximum and
   comparison principles for strong solutions of $(D_t^\alpha + \mathcal{L}(t) + c(x, t)) u \le 0$.
6. **Remark 2.4 (`luchkoTildeLambdaInfty_eq_integral`,
   `luchkoTildeLambdaInfty_le_luchkoLambdaInfty`, `tendsto_luchkoTildeLambdaInfty_nhdsGT_zero`,
   `exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoTildeLambdaInfty`)**: integral representation,
   bound, $t \to 0^+$ limit, and integration-by-parts Equation (2.8).

## Main declarations

* `Papers.arxiv_2202_10220.luchkoOmega_pos`: $\omega(t) > 0$ for $\alpha > 0, \mu \ge 0, t > 0$.
* `Papers.arxiv_2202_10220.integral_Ioi_rpow_mul_one_sub_exp`: Equation (2.6),
  $\int_0^\infty \alpha s^{-\alpha - 1}(1 - e^{-\mu s})\,ds = \Gamma(1 - \alpha)\mu^\alpha$.
* `Papers.arxiv_2202_10220.gamma_mul_caputoTimeDeriv_eq_add_integral`: Equation (2.2).
* `Papers.arxiv_2202_10220.exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoOmega`: Equation (2.5).
* `Papers.arxiv_2202_10220.rescaled_caputo_sub_lambda_bound`: generalized Equation (2.7).
* `Papers.arxiv_2202_10220.not_isMaxOn_expRescale_of_caputoTimeDeriv_sub_mul_nonpos`: Lemma 2.1.
* `Papers.arxiv_2202_10220.strong_maximum_principle`: Theorem 2.3 (maximum principle).
* `Papers.arxiv_2202_10220.strong_comparison_principle`: Theorem 2.3 (comparison principle).

## Source correspondence

* Lemma 2.1 (`main.tex:363-376`)
* Remark 2.2 (`main.tex:378-387`)
* Equation (2.2) (`main.tex:393-396`)
* Equations (2.3)--(2.7) (`main.tex:404-449`)
* Theorem 2.3 (`main.tex:464-491`)
* Remark 2.4 (`main.tex:493-514`)
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10220

open MeasureTheory Set Filter Topology TopologicalSpace RealInnerProductSpace TauCeti TauCeti.PDE
open scoped NNReal

/-! ### 1. Properties of the Luchko--Kopteva Kernels $\omega(t)$, $\Lambda(t)$, $\Lambda_\infty$ -/

private lemma setIntegral_Ioo_comp_sub_left {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (d : ℝ) :
    ∫ s in Ioo a b, f (d - s) = ∫ s in Ioo (d - b) (d - a), f s := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left f d,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

private lemma setIntegral_Ioi_zero_add_right (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in Ioi 0, f (s + t) = ∫ s in Ioi t, f s := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_right_eq_self (indicator (Ioi t) f) t]
  congr 1
  ext s
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · have hst : s + t ∈ Ioi t := by
      simp only [mem_Ioi] at hs ⊢
      linarith
    rw [indicator_of_mem hs, indicator_of_mem hst]
  · have hst : s + t ∉ Ioi t := by
      simp only [mem_Ioi] at hs ⊢
      linarith
    rw [indicator_of_notMem hs, indicator_of_notMem hst]

private lemma one_sub_exp_neg_mul_bounds {μ s : ℝ} (hμ : 0 ≤ μ) (hs : 0 ≤ s) :
    0 ≤ 1 - Real.exp (-μ * s) ∧ 1 - Real.exp (-μ * s) ≤ μ * s := by
  have h1 : Real.exp (-μ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : -μ * s + 1 ≤ Real.exp (-μ * s) := Real.add_one_le_exp (-μ * s)
  exact ⟨by linarith, by linarith⟩

private lemma integrableOn_rpow_Ioi_of_pos {α t : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun s ↦ α * s ^ (-α - 1)) (Ioi t) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith) ht).const_mul α

private lemma integral_rpow_Ioi_of_pos {α t : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    ∫ s in Ioi t, α * s ^ (-α - 1) = t ^ (-α) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht]
  have hα : α ≠ 0 := hα0.ne'
  rw [show -α - 1 + 1 = -α by ring]
  field_simp [hα]

private lemma integrableOn_rpow_Ioo_zero {β b : ℝ} (hβ : -1 < β) (hb : 0 ≤ b) :
    IntegrableOn (fun s : ℝ ↦ s ^ β) (Ioo 0 b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' hβ)

private lemma integrableOn_rpow_Ioc_zero {β b : ℝ} (hβ : -1 < β) (hb : 0 ≤ b) :
    IntegrableOn (fun s : ℝ ↦ s ^ β) (Ioc 0 b) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' hβ)

private lemma integral_rpow_Ioo_zero {β b : ℝ} (hβ : -1 < β) (hb : 0 ≤ b) :
    ∫ s in Ioo 0 b, s ^ β = b ^ (β + 1) / (β + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    integral_rpow (Or.inl hβ), Real.zero_rpow (by linarith), sub_zero]

theorem integrableOn_luchkoOmega {α μ t : ℝ} (hα0 : 0 < α) (hμ : 0 ≤ μ) (ht : 0 < t) :
    IntegrableOn (fun s ↦ α * s ^ (-α - 1) * Real.exp (-μ * s)) (Ioi t) := by
  refine (integrableOn_rpow_Ioi_of_pos hα0 ht).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun s hs ↦ Or.inl (ht.trans hs).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := ht.trans hs
    have hpos : 0 ≤ α * s ^ (-α - 1) * Real.exp (-μ * s) :=
      mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hs0.le _)) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have hexp : Real.exp (-μ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_of_le_one_right (mul_nonneg hα0.le (Real.rpow_nonneg hs0.le _)) hexp

/-- For $\mu = 0$, the tail kernel $\omega(t)$ equals $t^{-\alpha}$ (Remark 2.4,
`main.tex:496`). -/
theorem luchkoOmega_zero_mu {α t : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    luchkoOmega α 0 t = t ^ (-α) := by
  rw [luchkoOmega_def]
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact integral_rpow_Ioi_of_pos hα0 ht

/-- For $\mu \ge 0$ and $t > 0$, $\omega(t) \le t^{-\alpha}$
(`main.tex:687`). -/
theorem luchkoOmega_le_rpow_neg {α μ t : ℝ} (hα0 : 0 < α) (hμ : 0 ≤ μ) (ht : 0 < t) :
    luchkoOmega α μ t ≤ t ^ (-α) := by
  rw [luchkoOmega_def, ← integral_rpow_Ioi_of_pos hα0 ht]
  refine MeasureTheory.setIntegral_mono_on (integrableOn_luchkoOmega hα0 hμ ht)
    (integrableOn_rpow_Ioi_of_pos hα0 ht) measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := ht.trans hs
  have hexp : Real.exp (-μ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact mul_le_of_le_one_right (mul_nonneg hα0.le (Real.rpow_nonneg hs0.le _)) hexp

/-- For $\alpha > 0$, $\mu \ge 0$, and $t > 0$, the tail kernel $\omega(t)$ is strictly positive
(`main.tex:430`). -/
theorem luchkoOmega_pos {α μ t : ℝ} (hα0 : 0 < α) (hμ : 0 ≤ μ) (ht : 0 < t) :
    0 < luchkoOmega α μ t := by
  rw [luchkoOmega_def, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun s ↦ α * s ^ (-α - 1) * Real.exp (-μ * s)) ∩ Ioi t =
        Ioi t := by
      ext s
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      intro hs
      exact (mul_pos (mul_pos hα0 (Real.rpow_pos_of_pos (ht.trans hs) _)) (Real.exp_pos _)).ne'
    rw [hsupp, Real.volume_Ioi]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (mul_pos (mul_pos hα0 (Real.rpow_pos_of_pos (ht.trans hs) _)) (Real.exp_pos _)).le
  · exact integrableOn_luchkoOmega hα0 hμ ht

/-- Bound on the far-from-$t_0$ integral of $\partial_s \omega(t_0 - s)$ over
$(0, t_0 - \varepsilon)$ (`main.tex:685-687`):
$\int_0^{t_0 - \varepsilon} \partial_s \omega(t_0 - s)\,ds \le \omega(\varepsilon)$. -/
theorem integral_luchkoOmegaKernel_Ioo_sub_le {α μ t₀ ε : ℝ}
    (hα0 : 0 < α) (hμ : 0 ≤ μ) (hε0 : 0 < ε) (hεt : ε < t₀) :
    ∫ s in Ioo 0 (t₀ - ε), luchkoOmegaKernel α μ t₀ s ≤ luchkoOmega α μ ε := by
  have hchg : ∫ s in Ioo 0 (t₀ - ε), luchkoOmegaKernel α μ t₀ s =
      ∫ s in Ioo ε t₀, α * s ^ (-α - 1) * Real.exp (-μ * s) := by
    have h1 := setIntegral_Ioo_comp_sub_left (a := 0) (b := t₀ - ε) (by linarith)
      (fun u ↦ α * u ^ (-α - 1) * Real.exp (-μ * u)) t₀
    simpa [luchkoOmegaKernel_def, sub_sub_cancel, sub_zero] using h1
  rw [hchg, luchkoOmega_def]
  refine MeasureTheory.integral_mono_measure
    (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) ?_
    (integrableOn_luchkoOmega hα0 hμ hε0)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (mul_pos (mul_pos hα0 (Real.rpow_pos_of_pos (hε0.trans hs) _)) (Real.exp_pos _)).le

/-- Bound on the far-from-$t_0$ integral of $\partial_s \omega(t_0 - s)$ over
$(0, t_0 - \varepsilon)$ (`main.tex:685-687`):
$\int_0^{t_0 - \varepsilon} \partial_s \omega(t_0 - s)\,ds \le \varepsilon^{-\alpha}$. -/
theorem integral_luchkoOmegaKernel_Ioo_sub_le_rpow {α μ t₀ ε : ℝ}
    (hα0 : 0 < α) (hμ : 0 ≤ μ) (hε0 : 0 < ε) (hεt : ε < t₀) :
    ∫ s in Ioo 0 (t₀ - ε), luchkoOmegaKernel α μ t₀ s ≤ ε ^ (-α) :=
  (integral_luchkoOmegaKernel_Ioo_sub_le hα0 hμ hε0 hεt).trans
    (luchkoOmega_le_rpow_neg hα0 hμ hε0)

/-- Change of variables for the near-$t_0$ weighted kernel integral over $(t_0 - \varepsilon, t_0)$
(`main.tex:689-691`):
$\int_{t_0 - \varepsilon}^{t_0} (t_0 - s)\,\partial_s \omega(t_0 - s)\,ds =
\int_0^\varepsilon \alpha s^{-\alpha} e^{-\mu s}\,ds$. -/
theorem integral_sub_mul_luchkoOmegaKernel_Ioo_eq {α μ t₀ ε : ℝ}
    (_hα0 : 0 < α) (_hα1 : α < 1) (hε0 : 0 < ε) (_hεt : ε ≤ t₀) :
    ∫ s in Ioo (t₀ - ε) t₀, (t₀ - s) * luchkoOmegaKernel α μ t₀ s =
      ∫ s in Ioo 0 ε, α * s ^ (-α) * Real.exp (-μ * s) := by
  have hcongr : ∫ s in Ioo (t₀ - ε) t₀, (t₀ - s) * luchkoOmegaKernel α μ t₀ s =
      ∫ s in Ioo (t₀ - ε) t₀, α * (t₀ - s) ^ (-α) * Real.exp (-μ * (t₀ - s)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t₀ - s := sub_pos.mpr hs.2
    rw [luchkoOmegaKernel_apply]
    have hrpow : (t₀ - s) * (t₀ - s) ^ (-α - 1) = (t₀ - s) ^ (-α) := by
      rw [show (t₀ - s) * (t₀ - s) ^ (-α - 1) = (t₀ - s) ^ (1 : ℝ) * (t₀ - s) ^ (-α - 1) by
        rw [Real.rpow_one], ← Real.rpow_add hts]
      congr 1
      ring
    calc (t₀ - s) * (α * (t₀ - s) ^ (-α - 1) * Real.exp (-μ * (t₀ - s)))
        = α * ((t₀ - s) * (t₀ - s) ^ (-α - 1)) * Real.exp (-μ * (t₀ - s)) := by ring
      _ = α * (t₀ - s) ^ (-α) * Real.exp (-μ * (t₀ - s)) := by rw [hrpow]
  rw [hcongr]
  have h1 := setIntegral_Ioo_comp_sub_left (a := t₀ - ε) (b := t₀) (by linarith)
    (fun u ↦ α * u ^ (-α) * Real.exp (-μ * u)) t₀
  simpa [sub_self, sub_sub_cancel] using h1

/-- Upper bound for the near-$t_0$ weighted kernel integral over $(t_0 - \varepsilon, t_0)$
(`main.tex:689-691`):
$\int_{t_0 - \varepsilon}^{t_0} (t_0 - s)\,\partial_s \omega(t_0 - s)\,ds \le
\frac{\alpha \varepsilon^{1 - \alpha}}{1 - \alpha}$. -/
theorem integral_sub_mul_luchkoOmegaKernel_Ioo_le {α μ t₀ ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hε0 : 0 < ε) (hεt : ε ≤ t₀) :
    ∫ s in Ioo (t₀ - ε) t₀, (t₀ - s) * luchkoOmegaKernel α μ t₀ s ≤
      α * ε ^ (1 - α) / (1 - α) := by
  rw [integral_sub_mul_luchkoOmegaKernel_Ioo_eq hα0 hα1 hε0 hεt]
  have hdom : IntegrableOn (fun s : ℝ ↦ α * s ^ (-α)) (Ioo 0 ε) :=
    (integrableOn_rpow_Ioo_zero (by linarith) hε0.le).const_mul α
  have hint : IntegrableOn (fun s : ℝ ↦ α * s ^ (-α) * Real.exp (-μ * s)) (Ioo 0 ε) := by
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      exact (((continuousOn_const (s := Ioo 0 ε)).mul
        (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl hs.1.ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hpos : 0 ≤ α * s ^ (-α) * Real.exp (-μ * s) :=
        mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hs.1.le _)) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      have hexp : Real.exp (-μ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      exact mul_le_of_le_one_right (mul_nonneg hα0.le (Real.rpow_nonneg hs.1.le _)) hexp
  have hle : ∫ s in Ioo 0 ε, α * s ^ (-α) * Real.exp (-μ * s) ≤ ∫ s in Ioo 0 ε, α * s ^ (-α) := by
    refine MeasureTheory.setIntegral_mono_on hint hdom measurableSet_Ioo fun s hs ↦ ?_
    have hexp : Real.exp (-μ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    exact mul_le_of_le_one_right (mul_nonneg hα0.le (Real.rpow_nonneg hs.1.le _)) hexp
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_rpow_Ioo_zero (by linarith) hε0.le,
    show -α + 1 = 1 - α by ring, mul_div_assoc]

theorem integrableOn_luchkoLambda_Ioi {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) :
    IntegrableOn (fun s ↦ α * s ^ (-α - 1) * (1 - Real.exp (-μ * s))) (Ioi 0) := by
  have hmeas : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioi 0 →
      AEStronglyMeasurable (fun s ↦ α * s ^ (-α - 1) * (1 - Real.exp (-μ * s)))
        (volume.restrict S) := fun S hS hsub ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ hS
    exact (((continuousOn_const (s := S)).mul
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (hsub hs).ne')).mul
      (continuousOn_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
  have h1 : IntegrableOn (fun s ↦ α * s ^ (-α - 1) * (1 - Real.exp (-μ * s))) (Ioc 0 1) := by
    have hdom := (integrableOn_rpow_Ioc_zero (β := -α) (by linarith) zero_le_one).const_mul (α * μ)
    refine hdom.mono' (hmeas (Ioc 0 1) measurableSet_Ioc Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨h0, hle⟩ := one_sub_exp_neg_mul_bounds hμ hs.1.le
    have hpos : 0 ≤ α * s ^ (-α - 1) * (1 - Real.exp (-μ * s)) :=
      mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hs.1.le _)) h0
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have hrpow : s ^ (-α - 1) * s = s ^ (-α) := by
      rw [show s ^ (-α - 1) * s = s ^ (-α - 1) * s ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hs.1]
      congr 1
      ring
    calc α * s ^ (-α - 1) * (1 - Real.exp (-μ * s))
        ≤ α * s ^ (-α - 1) * (μ * s) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hα0.le (Real.rpow_nonneg hs.1.le _))
      _ = α * μ * (s ^ (-α - 1) * s) := by ring
      _ = α * μ * s ^ (-α) := by rw [hrpow]
  have h2 : IntegrableOn (fun s ↦ α * s ^ (-α - 1) * (1 - Real.exp (-μ * s))) (Ioi 1) := by
    refine (integrableOn_rpow_Ioi_of_pos hα0 one_pos).mono'
      (hmeas (Ioi 1) measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := one_pos.trans hs
    obtain ⟨h0, _⟩ := one_sub_exp_neg_mul_bounds hμ hs0.le
    have hpos : 0 ≤ α * s ^ (-α - 1) * (1 - Real.exp (-μ * s)) :=
      mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hs0.le _)) h0
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have hle1 : 1 - Real.exp (-μ * s) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
    exact mul_le_of_le_one_right (mul_nonneg hα0.le (Real.rpow_nonneg hs0.le _)) hle1
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h1.union h2

/-- Equation (2.6) (`main.tex:432-435`):
$\int_0^\infty \alpha s^{-\alpha - 1}(1 - e^{-\mu s})\,ds = \Lambda_\infty =
\Gamma(1 - \alpha)\mu^\alpha$. -/
theorem integral_Ioi_rpow_mul_one_sub_exp {α μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) :
    ∫ s in Ioi 0, α * s ^ (-α - 1) * (1 - Real.exp (-μ * s)) = luchkoLambdaInfty α μ := by
  rcases eq_or_lt_of_le hμ with rfl | hμ0
  · simp [luchkoLambdaInfty_zero_mu hα0]
  · let u : ℝ → ℝ := fun s ↦ 1 - Real.exp (-μ * s)
    let u' : ℝ → ℝ := fun s ↦ μ * Real.exp (-μ * s)
    let v : ℝ → ℝ := fun s ↦ -s ^ (-α)
    let v' : ℝ → ℝ := fun s ↦ α * s ^ (-α - 1)
    have hu : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt u (u' s) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -μ * x) (-μ) s := by
        simpa using (hasDerivAt_id s).const_mul (-μ)
      exact ((hasDerivAt_const s (1 : ℝ)).sub h1.exp).congr_deriv (by dsimp [u']; ring)
    have hv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt v (v' s) s := fun s hs ↦ by
      have h1 := ((hasDerivAt_id s).rpow_const (p := -α) (Or.inl hs.ne')).neg
      exact h1.congr_deriv (by dsimp [v']; ring)
    have huv' : IntegrableOn (u * v') (Ioi 0) := by
      refine (integrableOn_luchkoLambda_Ioi hα0 hα1 hμ).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp [u, v']
      ring
    have hgamma_eq := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - α) (r := μ)
      (by linarith) hμ0
    have hgamma_int : IntegrableOn (fun s ↦ s ^ (1 - α - 1) * Real.exp (-(μ * s))) (Ioi 0) := by
      by_contra hnot
      have hzero : ∫ s in Ioi 0, s ^ (1 - α - 1) * Real.exp (-(μ * s)) = 0 :=
        MeasureTheory.integral_undef hnot
      have hpos : 0 < (1 / μ) ^ (1 - α) * Real.Gamma (1 - α) :=
        mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hμ0) _)
          (Real.Gamma_pos_of_pos (by linarith))
      linarith
    have hu'v : IntegrableOn (u' * v) (Ioi 0) := by
      have hmul : IntegrableOn (fun s ↦ -μ * (s ^ (1 - α - 1) * Real.exp (-(μ * s)))) (Ioi 0) :=
        hgamma_int.const_mul (-μ)
      refine hmul.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp [u', v]
      rw [show 1 - α - 1 = -α by ring, show -(μ * s) = -μ * s by ring]
      ring
    have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
      have hlow : Tendsto (fun s : ℝ ↦ -(μ * s ^ (1 - α))) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun s : ℝ ↦ -(μ * s ^ (1 - α))) 0 :=
          ((continuousAt_id.rpow_const (Or.inr (by linarith))).const_mul μ).neg
        simpa [Real.zero_rpow (by linarith : 1 - α ≠ 0)] using hc.continuousWithinAt.tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        obtain ⟨_, hle⟩ := one_sub_exp_neg_mul_bounds hμ hs.le
        dsimp [u, v]
        have hrpow : μ * s * s ^ (-α) = μ * s ^ (1 - α) := by
          rw [mul_assoc, show s * s ^ (-α) = s ^ (1 : ℝ) * s ^ (-α) by rw [Real.rpow_one],
            ← Real.rpow_add hs, show (1 : ℝ) + -α = 1 - α by ring]
        have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs.le (-α))
        linarith
      · filter_upwards [self_mem_nhdsWithin] with s hs
        obtain ⟨h0, _⟩ := one_sub_exp_neg_mul_bounds hμ hs.le
        dsimp [u, v]
        nlinarith [Real.rpow_nonneg hs.le (-α)]
    have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
      have hlow : Tendsto (fun s : ℝ ↦ -s ^ (-α)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hα0).neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        have hle1 : 1 - Real.exp (-μ * s) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
        dsimp [u, v]
        have hmul := mul_le_of_le_one_left (Real.rpow_nonneg hs.le (-α)) hle1
        linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        obtain ⟨h0, _⟩ := one_sub_exp_neg_mul_bounds hμ hs.le
        dsimp [u, v]
        nlinarith [Real.rpow_nonneg hs.le (-α)]
    have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
    have hleft : ∫ s in Ioi 0, α * s ^ (-α - 1) * (1 - Real.exp (-μ * s)) =
        ∫ s in Ioi 0, u s * v' s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp [u, v']
      ring
    have hright : ∫ s in Ioi 0, u' s * v s =
        -μ * ∫ s in Ioi 0, s ^ (1 - α - 1) * Real.exp (-(μ * s)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp [u', v]
      rw [show 1 - α - 1 = -α by ring, show -(μ * s) = -μ * s by ring]
      ring
    rw [hleft, hibp, sub_self, zero_sub, hright, hgamma_eq, luchkoLambdaInfty_def]
    have hpow : μ * (1 / μ) ^ (1 - α) = μ ^ α := by
      rw [one_div, Real.inv_rpow hμ, ← Real.rpow_neg hμ,
        show μ * μ ^ (-(1 - α)) = μ ^ (1 : ℝ) * μ ^ (-(1 - α)) by rw [Real.rpow_one],
        ← Real.rpow_add hμ0]
      congr 1
      ring
    rw [← hpow]
    ring

/-- Relation $\Lambda_\infty - \Lambda(t) = t^{-\alpha} - \omega(t)$ from the proof of Lemma 2.1
(`main.tex:422-424`). -/
theorem luchkoLambdaInfty_sub_luchkoLambda {α μ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (ht : 0 < t) :
    luchkoLambdaInfty α μ - luchkoLambda α μ t = t ^ (-α) - luchkoOmega α μ t := by
  rw [← integral_Ioi_rpow_mul_one_sub_exp hα0 hα1 hμ, luchkoLambda_def,
    ← integral_Ioc_eq_integral_Ioo]
  have hint := integrableOn_luchkoLambda_Ioi hα0 hα1 hμ
  have hunion : Ioc 0 t ∪ Ioi t = Ioi 0 := Ioc_union_Ioi_eq_Ioi ht.le
  have hdisj : Disjoint (Ioc 0 t) (Ioi t) := Ioc_disjoint_Ioi_same
  rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ht.le)),
    add_sub_cancel_left, ← integral_rpow_Ioi_of_pos hα0 ht, luchkoOmega_def,
    ← integral_sub (integrableOn_rpow_Ioi_of_pos hα0 ht) (integrableOn_luchkoOmega hα0 hμ ht)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  ring

/-- Relation $t^{-\alpha} + \Lambda(t) = \omega(t) + \Lambda_\infty$ from the proof of Lemma 2.1
(`main.tex:424`). -/
theorem rpow_neg_add_luchkoLambda {α μ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (ht : 0 < t) :
    t ^ (-α) + luchkoLambda α μ t = luchkoOmega α μ t + luchkoLambdaInfty α μ := by
  linarith [luchkoLambdaInfty_sub_luchkoLambda hα0 hα1 hμ ht]

/-! ### 2. Equation (2.2): Luchko's Integration-by-Parts Representation -/

private lemma integrableOn_sub_rpow_Ioo {β a b : ℝ} (hβ : -1 < β) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ β) (Ioo a b) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ β) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' hβ
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ β) volume a b := by
    simpa [sub_self] using (h0.comp_sub_left b).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h1

theorem IsCaputoAdmissible.integrableOn_rpow_mul_sub {α T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : IsCaputoAdmissible α T v)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntegrableOn (fun s ↦ α * (t - s) ^ (-α - 1) * (v t - v s)) (Ioo 0 t) := by
  have ht0 : 0 < t := ht.1
  have hhalf : 0 < t / 2 := half_pos ht0
  have hhalft : t / 2 < t := half_lt_self ht0
  have h1 : IntegrableOn (fun s ↦ α * (t - s) ^ (-α - 1) * (v t - v s)) (Ioc 0 (t / 2)) := by
    have hcont : ContinuousOn (fun s ↦ α * (t - s) ^ (-α - 1) * (v t - v s)) (Icc 0 (t / 2)) := by
      refine ((continuousOn_const.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun s hs ↦
          Or.inl (sub_ne_zero.mpr (hs.2.trans_lt hhalft).ne'))).mul
        (continuousOn_const.sub (hv.continuousOn_Icc.mono
          (Icc_subset_Icc_right (hhalft.le.trans ht.2)))))
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨K, hK⟩ := hv.lipschitzOnWith_Icc hhalf hhalft ht.2
  have h2 : IntegrableOn (fun s ↦ α * (t - s) ^ (-α - 1) * (v t - v s)) (Ioo (t / 2) t) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (α * (K : ℝ)) * (t - s) ^ (-α)) (Ioo (t / 2) t) :=
      (integrableOn_sub_rpow_Ioo (by linarith) hhalft.le).const_mul _
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (((continuousOn_const (s := Ioo (t / 2) t)).mul
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦
          Or.inl (sub_ne_zero.mpr hs.2.ne'))).mul
        (continuousOn_const.sub (hv.continuousOn_Icc.mono fun s hs ↦
          ⟨(hhalf.trans hs.1).le, hs.2.le.trans ht.2⟩)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hlip : |v t - v s| ≤ (K : ℝ) * (t - s) := by
        have hd := hK.dist_le_mul t ⟨hhalft.le, le_rfl⟩ s ⟨hs.1.le, hs.2.le⟩
        simpa [Real.dist_eq, abs_of_pos hts] using hd
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα0,
        abs_of_pos (Real.rpow_pos_of_pos hts _)]
      have hrpow : (t - s) ^ (-α - 1) * (t - s) = (t - s) ^ (-α) := by
        rw [show (t - s) ^ (-α - 1) * (t - s) = (t - s) ^ (-α - 1) * (t - s) ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hts]
        congr 1
        ring
      calc α * (t - s) ^ (-α - 1) * |v t - v s|
          ≤ α * (t - s) ^ (-α - 1) * ((K : ℝ) * (t - s)) :=
            mul_le_mul_of_nonneg_left hlip
              (mul_nonneg hα0.le (Real.rpow_nonneg hts.le _))
        _ = (α * (K : ℝ)) * ((t - s) ^ (-α - 1) * (t - s)) := by ring
        _ = (α * (K : ℝ)) * (t - s) ^ (-α) := by rw [hrpow]
  have hunion : Ioc 0 (t / 2) ∪ Ioo (t / 2) t = Ioo 0 t :=
    Ioc_union_Ioo_eq_Ioo hhalf.le hhalft
  rw [← hunion]
  exact h1.union h2

private lemma integral_Ioo_caputoKernel_eq_add_of_subinterval {α T : ℝ} {v : ℝ → ℝ}
    (hv : IsCaputoAdmissible α T v) {t ε b : ℝ}
    (ht : t ≤ T) (hε0 : 0 < ε) (hεb : ε < b) (hbt : b < t) :
    ∫ s in Ioo ε b, (t - s) ^ (-α) * deriv v s =
      (t - b) ^ (-α) * (v b - v t) + (t - ε) ^ (-α) * (v t - v ε) +
        ∫ s in Ioo ε b, α * (t - s) ^ (-α - 1) * (v t - v s) := by
  let f : ℝ → ℝ := fun s ↦ (t - s) ^ (-α)
  let g : ℝ → ℝ := fun s ↦ v s - v t
  have huIcc : uIcc ε b = Icc ε b := uIcc_of_le hεb.le
  have hf_ac : AbsolutelyContinuousOnInterval f ε b := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rw [huIcc]
    exact (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun s hs ↦
      sub_ne_zero.mpr (hs.2.trans_lt hbt).ne'
  obtain ⟨K, hK⟩ := hv.lipschitzOnWith_Icc hε0 (hεb.trans hbt) ht
  have hg_ac : AbsolutelyContinuousOnInterval g ε b := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K) ?_
    rw [huIcc]
    intro x hx y hy
    simpa [g, edist_dist, dist_sub_right] using
      hK (Icc_subset_Icc_right hbt.le hx) (Icc_subset_Icc_right hbt.le hy)
  have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul hg_ac
  have hleft : ∫ s in ε..b, f s * deriv g s = ∫ s in Ioo ε b, (t - s) ^ (-α) * deriv v s := by
    rw [intervalIntegral.integral_of_le hεb.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp [f, g]
    rw [deriv_sub_const]
  have hright : ∫ s in ε..b, deriv f s * g s =
      -∫ s in Ioo ε b, α * (t - s) ^ (-α - 1) * (v t - v s) := by
    rw [intervalIntegral.integral_of_le hεb.le, integral_Ioc_eq_integral_Ioo, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr (hs.2.trans hbt)
    have hdf : HasDerivAt f (α * (t - s) ^ (-α - 1)) s := by
      have h1 := ((hasDerivAt_id' s).const_sub t).rpow_const (p := -α) (Or.inl hts.ne')
      exact h1.congr_deriv (by ring)
    dsimp [g]
    rw [hdf.deriv]
    ring
  rw [hleft, hright] at hibp
  dsimp [f, g] at hibp
  linarith

private def caputoEps (t : ℝ) (n : ℕ) : ℝ := t / ((n : ℝ) + 3)

private def caputoRight (t : ℝ) (n : ℕ) : ℝ := t - caputoEps t n

private lemma caputoEps_pos {t : ℝ} (ht0 : 0 < t) (n : ℕ) : 0 < caputoEps t n :=
  div_pos ht0 (by positivity)

private lemma caputoEps_lt_half {t : ℝ} (ht0 : 0 < t) (n : ℕ) : caputoEps t n < t / 2 :=
  div_lt_div_of_pos_left ht0 two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma half_lt_caputoRight {t : ℝ} (ht0 : 0 < t) (n : ℕ) : t / 2 < caputoRight t n := by
  dsimp [caputoRight]; linarith [caputoEps_lt_half ht0 n]

private lemma caputoEps_lt_caputoRight {t : ℝ} (ht0 : 0 < t) (n : ℕ) :
    caputoEps t n < caputoRight t n :=
  (caputoEps_lt_half ht0 n).trans (half_lt_caputoRight ht0 n)

private lemma caputoRight_lt {t : ℝ} (ht0 : 0 < t) (n : ℕ) : caputoRight t n < t :=
  sub_lt_self t (caputoEps_pos ht0 n)

private lemma caputoRight_sub {t : ℝ} (n : ℕ) : t - caputoRight t n = caputoEps t n := by
  dsimp [caputoRight]; ring

private lemma Ioo_caputoEps_subset {t : ℝ} (ht0 : 0 < t) (n : ℕ) :
    Ioo (caputoEps t n) (caputoRight t n) ⊆ Ioo 0 t := fun _ hs ↦
  ⟨(caputoEps_pos ht0 n).trans hs.1, hs.2.trans (caputoRight_lt ht0 n)⟩

private lemma tendsto_caputoEps (t : ℝ) : Tendsto (caputoEps t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_caputoRight (t : ℝ) : Tendsto (caputoRight t) atTop (𝓝 t) := by
  have h : caputoRight t = fun n ↦ t - caputoEps t n := rfl
  rw [h]
  simpa using tendsto_const_nhds.sub (tendsto_caputoEps t)

private lemma iUnion_Ioo_caputoEps_caputoRight {t : ℝ} (ht0 : 0 < t) :
    Ioo 0 t = ⋃ n : ℕ, Ioo (caputoEps t n) (caputoRight t n) := by
  ext s
  simp only [mem_Ioo, mem_iUnion]
  constructor
  · rintro ⟨hs0, hst⟩
    obtain ⟨n₁, hn₁⟩ :=
      ((tendsto_caputoEps t).eventually (eventually_lt_nhds hs0)).exists_forall_of_atTop
    obtain ⟨n₂, hn₂⟩ :=
      ((tendsto_caputoRight t).eventually (eventually_gt_nhds hst)).exists_forall_of_atTop
    exact ⟨max n₁ n₂, hn₁ _ (le_max_left _ _), hn₂ _ (le_max_right _ _)⟩
  · rintro ⟨n, hs1, hs2⟩
    exact ⟨(caputoEps_pos ht0 n).trans hs1, hs2.trans (caputoRight_lt ht0 n)⟩

private lemma aecover_caputoEps_caputoRight {t : ℝ} (_ht0 : 0 < t) :
    AECover (volume.restrict (Ioo 0 t)) atTop
      (fun n ↦ Ioo (caputoEps t n) (caputoRight t n)) :=
  aecover_Ioo_of_Ioo (tendsto_caputoEps t) (tendsto_caputoRight t)

private lemma tendsto_eval_caputoEps {α T : ℝ} {v : ℝ → ℝ}
    (hv : IsCaputoAdmissible α T v) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Tendsto (v ∘ caputoEps t) atTop (𝓝 (v 0)) := by
  have hmem : ∀ᶠ n in atTop, caputoEps t n ∈ Icc 0 T :=
    Eventually.of_forall fun n ↦
      ⟨(caputoEps_pos ht.1 n).le, ((caputoEps_lt_caputoRight ht.1 n).trans
        (caputoRight_lt ht.1 n)).le.trans ht.2⟩
  exact (hv.continuousOn_Icc 0 ⟨le_rfl, ht.1.le.trans ht.2⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_caputoEps t) hmem)

private lemma tendsto_rpow_neg_mul_lip_caputoEps {α C : ℝ} {t : ℝ}
    (hα1 : α < 1) (ht0 : 0 < t) (_hC : 0 ≤ C) {f : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ (caputoEps t n) ^ (-α) * (C * caputoEps t n)) :
    Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n ↦ C * (caputoEps t n) ^ (1 - α)) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    have hpow : (caputoEps t n) ^ (-α) * caputoEps t n = (caputoEps t n) ^ (1 - α) := by
      rw [show (caputoEps t n) ^ (-α) * caputoEps t n =
        (caputoEps t n) ^ (-α) * (caputoEps t n) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add (caputoEps_pos ht0 n)]
      congr 1; ring
    calc |f n| ≤ (caputoEps t n) ^ (-α) * (C * caputoEps t n) := hf n
      _ = C * ((caputoEps t n) ^ (-α) * caputoEps t n) := by ring
      _ = C * (caputoEps t n) ^ (1 - α) := by rw [hpow]
  · have hpow : Tendsto (fun n ↦ (caputoEps t n) ^ (1 - α)) atTop (𝓝 ((0 : ℝ) ^ (1 - α))) :=
      (tendsto_caputoEps t).rpow_const (Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : 1 - α ≠ 0)] using hpow.const_mul C

/-- Equation (2.2) (`main.tex:393-396`):
for $0 < \alpha < 1$, any $v$ in the admissible regularity class on $[0, T]$, and $t \in (0, T]$,
$\Gamma(1 - \alpha) D_t^\alpha v(t) = t^{-\alpha}(v(t) - v(0)) +
\int_0^t \alpha (t - s)^{-\alpha - 1}(v(t) - v(s))\,ds$. -/
theorem gamma_mul_caputoTimeDeriv_eq_add_integral {α T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : IsCaputoAdmissible α T v)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Real.Gamma (1 - α) * caputoTimeDeriv α v t =
      t ^ (-α) * (v t - v 0) +
        ∫ s in Ioo 0 t, α * (t - s) ^ (-α - 1) * (v t - v s) := by
  rw [gamma_mul_caputoTimeDeriv hα1]
  have ht0 : 0 < t := ht.1
  let ε := caputoEps t
  let b := caputoRight t
  have hcover := aecover_caputoEps_caputoRight ht0
  have hLHS_lim : Tendsto (fun n ↦ ∫ s in Ioo (ε n) (b n), (t - s) ^ (-α) * deriv v s) atTop
      (𝓝 (∫ s in Ioo 0 t, (t - s) ^ (-α) * deriv v s)) :=
    (hcover.integral_tendsto_of_countably_generated (hv.integrableOn_caputoKernel hα1 ht)).congr
      fun n ↦ by rw [Measure.restrict_restrict_of_subset (Ioo_caputoEps_subset ht0 n)]
  have hInt_lim : Tendsto
      (fun n ↦ ∫ s in Ioo (ε n) (b n), α * (t - s) ^ (-α - 1) * (v t - v s)) atTop
      (𝓝 (∫ s in Ioo 0 t, α * (t - s) ^ (-α - 1) * (v t - v s))) :=
    (hcover.integral_tendsto_of_countably_generated
      (hv.integrableOn_rpow_mul_sub hα0 hα1 ht)).congr
      fun n ↦ by rw [Measure.restrict_restrict_of_subset (Ioo_caputoEps_subset ht0 n)]
  have hbdry_zero : Tendsto (fun n ↦ (t - ε n) ^ (-α) * (v t - v (ε n))) atTop
      (𝓝 (t ^ (-α) * (v t - v 0))) := by
    have h1 : Tendsto (fun n ↦ (t - ε n) ^ (-α)) atTop (𝓝 (t ^ (-α))) :=
      (tendsto_caputoRight t).rpow_const (Or.inl ht0.ne')
    exact h1.mul (tendsto_const_nhds.sub (tendsto_eval_caputoEps hv ht))
  obtain ⟨K, hK⟩ := hv.lipschitzOnWith_Icc (half_pos ht0) (half_lt_self ht0) ht.2
  have hbdry_t : Tendsto (fun n ↦ (t - b n) ^ (-α) * (v (b n) - v t)) atTop (𝓝 0) := by
    refine tendsto_rpow_neg_mul_lip_caputoEps hα1 ht0 K.2 fun n ↦ ?_
    have hlip : |v (b n) - v t| ≤ (K : ℝ) * ε n := by
      have hd := hK.dist_le_mul t ⟨(half_lt_self ht0).le, le_rfl⟩ (b n)
        ⟨(half_lt_caputoRight ht0 n).le, (caputoRight_lt ht0 n).le⟩
      rwa [Real.dist_eq, Real.dist_eq, abs_sub_comm, caputoRight_sub,
        abs_of_pos (caputoEps_pos ht0 n)] at hd
    rw [caputoRight_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (caputoEps_pos ht0 n) _)]
    exact mul_le_mul_of_nonneg_left hlip (Real.rpow_nonneg (caputoEps_pos ht0 n).le _)
  have hRHS_lim : Tendsto
      (fun n ↦ (t - b n) ^ (-α) * (v (b n) - v t) + (t - ε n) ^ (-α) * (v t - v (ε n)) +
        ∫ s in Ioo (ε n) (b n), α * (t - s) ^ (-α - 1) * (v t - v s)) atTop
      (𝓝 (t ^ (-α) * (v t - v 0) +
        ∫ s in Ioo 0 t, α * (t - s) ^ (-α - 1) * (v t - v s))) := by
    simpa using (hbdry_t.add hbdry_zero).add hInt_lim
  have heq : (fun n ↦ ∫ s in Ioo (ε n) (b n), (t - s) ^ (-α) * deriv v s) =
      (fun n ↦ (t - b n) ^ (-α) * (v (b n) - v t) + (t - ε n) ^ (-α) * (v t - v (ε n)) +
        ∫ s in Ioo (ε n) (b n), α * (t - s) ^ (-α - 1) * (v t - v s)) := by
    ext n
    exact integral_Ioo_caputoKernel_eq_add_of_subinterval hv ht.2
      (caputoEps_pos ht0 n) (caputoEps_lt_caputoRight ht0 n) (caputoRight_lt ht0 n)
  rw [heq] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-! ### 3. Equations (2.3), (2.5), and (2.7): Rescaled Caputo Identities and Inequalities -/

private lemma integrableOn_luchkoLambda_comp_sub {α μ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (ht : 0 < t) :
    IntegrableOn (fun s ↦ α * (t - s) ^ (-α - 1) * (1 - Real.exp (-μ * (t - s)))) (Ioo 0 t) := by
  have h0 : IntegrableOn (fun u ↦ α * u ^ (-α - 1) * (1 - Real.exp (-μ * u))) (Ioo 0 t) :=
    (integrableOn_luchkoLambda_Ioi hα0 hα1 hμ).mono_set Ioo_subset_Ioi_self
  have h1 : IntervalIntegrable
      (fun u ↦ α * u ^ (-α - 1) * (1 - Real.exp (-μ * u))) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr h0
  have h2 : IntervalIntegrable
      (fun s ↦ α * (t - s) ^ (-α - 1) * (1 - Real.exp (-μ * (t - s)))) volume 0 t := by
    simpa [sub_self, sub_zero] using (h1.comp_sub_left t).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h2

private lemma integral_luchkoLambda_comp_sub {α μ t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioo 0 t, α * (t - s) ^ (-α - 1) * (1 - Real.exp (-μ * (t - s))) =
      luchkoLambda α μ t := by
  rw [luchkoLambda_def]
  have h := setIntegral_Ioo_comp_sub_left ht
    (fun u ↦ α * u ^ (-α - 1) * (1 - Real.exp (-μ * u))) t
  simpa [sub_self, sub_zero] using h

private lemma exp_neg_mul_rpow_sub_eq_add_luchkoOmegaKernel (α μ t s : ℝ) (v : ℝ → ℝ) :
    Real.exp (-μ * t) * (α * (t - s) ^ (-α - 1) * (v t - v s)) =
      (α * (t - s) ^ (-α - 1) * (1 - Real.exp (-μ * (t - s)))) * expRescale μ v t +
        luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s) := by
  rw [luchkoOmegaKernel_apply, expRescale_apply, expRescale_apply]
  have hexp : Real.exp (-μ * (t - s)) * Real.exp (-μ * s) = Real.exp (-μ * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-μ * t) * (α * (t - s) ^ (-α - 1) * (v t - v s))
      = α * (t - s) ^ (-α - 1) * (Real.exp (-μ * t) * v t) -
          α * (t - s) ^ (-α - 1) *
            ((Real.exp (-μ * (t - s)) * Real.exp (-μ * s)) * v s) := by
        rw [hexp]
        ring
    _ = (α * (t - s) ^ (-α - 1) * (1 - Real.exp (-μ * (t - s)))) * (Real.exp (-μ * t) * v t) +
          α * (t - s) ^ (-α - 1) * Real.exp (-μ * (t - s)) *
            (Real.exp (-μ * t) * v t - Real.exp (-μ * s) * v s) := by ring

theorem IsCaputoAdmissible.integrableOn_luchkoOmegaKernel_mul_sub {α μ T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hv : IsCaputoAdmissible α T v)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntegrableOn (fun s ↦ luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s))
      (Ioo 0 t) := by
  have h1 : IntegrableOn
      (fun s ↦ Real.exp (-μ * t) * (α * (t - s) ^ (-α - 1) * (v t - v s))) (Ioo 0 t) :=
    (hv.integrableOn_rpow_mul_sub hα0 hα1 ht).const_mul _
  have h2 : IntegrableOn
      (fun s ↦ (α * (t - s) ^ (-α - 1) * (1 - Real.exp (-μ * (t - s)))) * expRescale μ v t)
      (Ioo 0 t) :=
    (integrableOn_luchkoLambda_comp_sub hα0 hα1 hμ ht.1).mul_const _
  refine (h1.sub h2).congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
  have hid := exp_neg_mul_rpow_sub_eq_add_luchkoOmegaKernel α μ t s v
  dsimp only [Pi.sub_apply]
  linarith

/-- Equation (2.3) (`main.tex:405-410`):
$e^{-\mu t}(\Gamma(1 - \alpha) D_t^\alpha v(t) + t^{-\alpha} v(0)) =
(t^{-\alpha} + \Lambda(t))\hat v(t) +
\int_0^t \alpha (t - s)^{-\alpha - 1} e^{-\mu(t - s)}(\hat v(t) - \hat v(s))\,ds$. -/
theorem exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoLambda {α μ T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hv : IsCaputoAdmissible α T v)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Real.exp (-μ * t) * (Real.Gamma (1 - α) * caputoTimeDeriv α v t + t ^ (-α) * v 0) =
      (t ^ (-α) + luchkoLambda α μ t) * expRescale μ v t +
        ∫ s in Ioo 0 t, luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s) := by
  rw [gamma_mul_caputoTimeDeriv_eq_add_integral hα0 hα1 hv ht]
  have hsplit :
      Real.exp (-μ * t) *
        ((t ^ (-α) * (v t - v 0) + ∫ s in Ioo 0 t, α * (t - s) ^ (-α - 1) * (v t - v s)) +
          t ^ (-α) * v 0) =
      t ^ (-α) * expRescale μ v t +
        ∫ s in Ioo 0 t, Real.exp (-μ * t) * (α * (t - s) ^ (-α - 1) * (v t - v s)) := by
    rw [integral_const_mul, expRescale_apply]
    ring
  rw [hsplit]
  have hint1 : IntegrableOn
      (fun s ↦ (α * (t - s) ^ (-α - 1) * (1 - Real.exp (-μ * (t - s)))) * expRescale μ v t)
      (Ioo 0 t) :=
    (integrableOn_luchkoLambda_comp_sub hα0 hα1 hμ ht.1).mul_const _
  have hint2 := hv.integrableOn_luchkoOmegaKernel_mul_sub hα0 hα1 hμ ht
  have hint_eq :
      (∫ s in Ioo 0 t, Real.exp (-μ * t) * (α * (t - s) ^ (-α - 1) * (v t - v s))) =
        luchkoLambda α μ t * expRescale μ v t +
          ∫ s in Ioo 0 t, luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s) := by
    have hcongr :
        (∫ s in Ioo 0 t, Real.exp (-μ * t) * (α * (t - s) ^ (-α - 1) * (v t - v s))) =
        ∫ s in Ioo 0 t,
          ((α * (t - s) ^ (-α - 1) * (1 - Real.exp (-μ * (t - s)))) * expRescale μ v t +
            luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s)) :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
        exp_neg_mul_rpow_sub_eq_add_luchkoOmegaKernel α μ t s v
    rw [hcongr, integral_add hint1 hint2, integral_mul_const,
      integral_luchkoLambda_comp_sub ht.1.le]
  rw [hint_eq]
  ring

/-- Equation (2.5) (`main.tex:425-429`):
$e^{-\mu t}(\Gamma(1 - \alpha) D_t^\alpha v(t) + t^{-\alpha} v(0)) =
(\omega(t) + \Lambda_\infty)\hat v(t) +
\int_0^t \partial_s \omega(t - s)(\hat v(t) - \hat v(s))\,ds$. -/
theorem exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoOmega {α μ T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hv : IsCaputoAdmissible α T v)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Real.exp (-μ * t) * (Real.Gamma (1 - α) * caputoTimeDeriv α v t + t ^ (-α) * v 0) =
      (luchkoOmega α μ t + luchkoLambdaInfty α μ) * expRescale μ v t +
        ∫ s in Ioo 0 t, luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s) := by
  rw [exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoLambda hα0 hα1 hμ hv ht,
    rpow_neg_add_luchkoLambda hα0 hα1 hμ ht.1]

/-- Quantitative rescaled Caputo inequality unifying Equation (2.7)
(`main.tex:442-449`, when $R = 0$) and Section 3's inhomogeneous
bound (`main.tex:679-682`, when
$R = e^{\mu t_0} \varepsilon C_{\mathcal{L}}$). -/
theorem rescaled_caputo_sub_lambda_bound {α μ lam T R : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hv : IsCaputoAdmissible α T v)
    (hv0 : v 0 ≤ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T)
    (hsub : caputoTimeDeriv α v t₀ - lam * v t₀ ≤ R) :
    (luchkoOmega α μ t₀ + Real.Gamma (1 - α) * (μ ^ α - lam)) * expRescale μ v t₀ +
      (∫ s in Ioo 0 t₀,
        luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s)) ≤
      Real.exp (-μ * t₀) * Real.Gamma (1 - α) * R := by
  have heq := exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoOmega hα0 hα1 hμ hv ht₀
  rw [luchkoLambdaInfty_def] at heq
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hexp : 0 < Real.exp (-μ * t₀) := Real.exp_pos _
  have hv0_term : t₀ ^ (-α) * v 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht₀.1.le _) hv0
  have hcap_le :
      Real.exp (-μ * t₀) *
        (Real.Gamma (1 - α) * (caputoTimeDeriv α v t₀ - lam * v t₀) + t₀ ^ (-α) * v 0) ≤
      Real.exp (-μ * t₀) * Real.Gamma (1 - α) * R := by
    have h1 : Real.Gamma (1 - α) * (caputoTimeDeriv α v t₀ - lam * v t₀) + t₀ ^ (-α) * v 0 ≤
        Real.Gamma (1 - α) * R := by
      nlinarith [mul_le_mul_of_nonneg_left hsub hG.le]
    nlinarith [mul_le_mul_of_nonneg_left h1 hexp.le]
  have hid :
      (luchkoOmega α μ t₀ + Real.Gamma (1 - α) * (μ ^ α - lam)) * expRescale μ v t₀ +
        (∫ s in Ioo 0 t₀,
          luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s)) =
      Real.exp (-μ * t₀) *
        (Real.Gamma (1 - α) * (caputoTimeDeriv α v t₀ - lam * v t₀) + t₀ ^ (-α) * v 0) := by
    have hlam : Real.Gamma (1 - α) * lam * expRescale μ v t₀ =
        Real.exp (-μ * t₀) * (Real.Gamma (1 - α) * (lam * v t₀)) := by
      rw [expRescale_apply]
      ring
    linarith [heq, hlam]
  rw [hid]
  exact hcap_le

/-- Equation (2.7) (`main.tex:442-449`):
if $v(0) \le 0$ and $D_t^\alpha v(t_0) - \lambda v(t_0) \le 0$, then
$(\omega(t_0) + \Gamma(1 - \alpha)(\mu^\alpha - \lambda))\hat v(t_0) +
\int_0^{t_0} \partial_s \omega(t_0 - s)(\hat v(t_0) - \hat v(s))\,ds \le 0$. -/
theorem rescaled_caputo_sub_lambda_nonpos {α μ lam T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hv : IsCaputoAdmissible α T v)
    (hv0 : v 0 ≤ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T)
    (hsub : caputoTimeDeriv α v t₀ - lam * v t₀ ≤ 0) :
    (luchkoOmega α μ t₀ + Real.Gamma (1 - α) * (μ ^ α - lam)) * expRescale μ v t₀ +
      (∫ s in Ioo 0 t₀,
        luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s)) ≤ 0 := by
  simpa using rescaled_caputo_sub_lambda_bound hα0 hα1 hμ hv hv0 ht₀ hsub

/-! ### 4. Lemma 2.1 and Remark 2.2: Single-Point Caputo Maximum Principle -/

/-- **Lemma 2.1** (`main.tex:363-376`):
for $0 < \alpha < 1$, $\mu \ge 0$, $\lambda \le \mu^\alpha$, any $v$ in the admissible regularity
class on $[0, T]$ with $v(0) \le 0$, and $t_0 \in (0, T]$ satisfying
$D_t^\alpha v(t_0) - \lambda v(t_0) \le 0$, if $\hat v(t) = e^{-\mu t} v(t)$ attains its maximum on
$[0, t_0]$ at $t_0$, then $\hat v(t_0) \le 0$. -/
theorem expRescale_nonpos_of_isMaxOn_of_caputoTimeDeriv_sub_mul_nonpos
    {α μ lam T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlamμ : lam ≤ μ ^ α)
    (hv : IsCaputoAdmissible α T v) (hv0 : v 0 ≤ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T)
    (hsub : caputoTimeDeriv α v t₀ - lam * v t₀ ≤ 0)
    (hmax : ∀ s ∈ Icc 0 t₀, expRescale μ v s ≤ expRescale μ v t₀) :
    expRescale μ v t₀ ≤ 0 := by
  have hineq := rescaled_caputo_sub_lambda_nonpos hα0 hα1 hμ hv hv0 ht₀ hsub
  have hint_nonneg :
      0 ≤ ∫ s in Ioo 0 t₀,
        luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s) := by
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    exact mul_nonneg (luchkoOmegaKernel_pos hα0 hs.2).le
      (sub_nonneg.mpr (hmax s (Ioo_subset_Icc_self hs)))
  have hcoeff_pos : 0 < luchkoOmega α μ t₀ + Real.Gamma (1 - α) * (μ ^ α - lam) := by
    have hω : 0 < luchkoOmega α μ t₀ := luchkoOmega_pos hα0 hμ ht₀.1
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    nlinarith
  nlinarith

/-- **Lemma 2.1** (contrapositive form, `main.tex:363-376`): under the hypotheses of Lemma 2.1,
$\hat v(t) = e^{-\mu t} v(t)$ cannot attain a positive maximum on $[0, t_0]$ at $t = t_0$. -/
theorem not_isMaxOn_expRescale_of_caputoTimeDeriv_sub_mul_nonpos
    {α μ lam T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlamμ : lam ≤ μ ^ α)
    (hv : IsCaputoAdmissible α T v) (hv0 : v 0 ≤ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T)
    (hsub : caputoTimeDeriv α v t₀ - lam * v t₀ ≤ 0) :
    ¬ (0 < expRescale μ v t₀ ∧ ∀ s ∈ Icc 0 t₀, expRescale μ v s ≤ expRescale μ v t₀) := by
  rintro ⟨hpos, hmax⟩
  exact hpos.not_ge
    (expRescale_nonpos_of_isMaxOn_of_caputoTimeDeriv_sub_mul_nonpos
      hα0 hα1 hμ hlamμ hv hv0 ht₀ hsub hmax)

/-- **Remark 2.2** (`main.tex:378-387`): if $v(0) \le 0$ and
$D_t^\alpha v(t) - \lambda v(t) \le 0$ holds at every $t \in (0, T]$ with $\lambda \ge 0$, then
$v(t) \le 0$ for all $t \in [0, T]$. -/
theorem nonpos_of_forall_caputoTimeDeriv_sub_mul_nonpos {α lam T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    (hv : IsCaputoAdmissible α T v) (hv0 : v 0 ≤ 0)
    (hsub : ∀ t ∈ Ioc 0 T, caputoTimeDeriv α v t - lam * v t ≤ 0) :
    ∀ t ∈ Icc 0 T, v t ≤ 0 := by
  let μ : ℝ := lam ^ (1 / α)
  have hμ : 0 ≤ μ := Real.rpow_nonneg hlam (1 / α)
  have hμα : μ ^ α = lam := by
    dsimp [μ]
    rw [← Real.rpow_mul hlam, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hcont : ContinuousOn (expRescale μ v) (Icc 0 T) := by
    have hfn : expRescale μ v = fun t ↦ Real.exp (-μ * t) * v t :=
      funext (expRescale_apply μ v)
    rw [hfn]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hv.continuousOn_Icc
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hcont
  have ht₀_nonpos : expRescale μ v t₀ ≤ 0 := by
    rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht₀_pos
    · simpa using hv0
    · have ht₀_Ioc : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, ht₀_mem.2⟩
      exact expRescale_nonpos_of_isMaxOn_of_caputoTimeDeriv_sub_mul_nonpos
        hα0 hα1 hμ hμα.ge hv hv0 ht₀_Ioc (hsub t₀ ht₀_Ioc) fun s hs ↦
          ht₀_max ⟨hs.1, hs.2.trans ht₀_mem.2⟩
  intro t ht
  exact expRescale_nonpos_iff.mp ((ht₀_max ht).trans ht₀_nonpos)

/-! ### 5. Theorem 2.3: Maximum and Comparison Principle for Strong Solutions -/

/-- **Theorem 2.3** (maximum principle for strong solutions, `main.tex:464-491`): let $\Omega
\subset \mathbb{R}^d$ be a bounded
open domain, $0 < \alpha < 1$, $T > 0$, $\lambda \ge 0$, and $c(x, t) \ge -\lambda$ on
$\Omega \times (0, T]$. If $u \in C(\bar\Omega \times [0, T])$ satisfies $u(\cdot, 0) \le 0$ in
$\Omega$, $u \le 0$ on $\partial\Omega \times [0, T]$, $u(\cdot, t) \in C^2(\Omega)$ for
$t \in (0, T]$, $u(x, \cdot)$ is Caputo-admissible on $[0, T]$ for $x \in \Omega$, and
$(D_t^\alpha + \mathcal{L}(t) + c(x, t)) u \le 0$ in $\Omega \times (0, T]$, then $u \le 0$ on
$\bar\Omega \times [0, T]$. -/
theorem strong_maximum_principle {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {α T lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (_hT : 0 < T) (hlam : 0 ≤ lam)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hc : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, -lam ≤ c x t)
    (ha_diff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ a y t i j) x)
    (ha_pos : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 ≤ (a x t).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T))
    (hu_init : ∀ x ∈ Omega, u x 0 ≤ 0)
    (hu_bdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Icc 0 T, u x t ≤ 0)
    (hu_c2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Omega, IsCaputoAdmissible α T (u x))
    (hsub : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T,
      caputoTimeDeriv α (u x) t + strongEllipticOp a b t (fun y ↦ u y t) x +
        c x t * u x t ≤ 0) :
    ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Icc 0 T, u x t ≤ 0 := by
  intro x hx t ht
  let μ : ℝ := lam ^ (1 / α)
  have hμ : 0 ≤ μ := Real.rpow_nonneg hlam (1 / α)
  have hμα : μ ^ α = lam := by
    dsimp [μ]
    rw [← Real.rpow_mul hlam, one_div_mul_cancel hα0.ne', Real.rpow_one]
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    closure (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T
  let uHat : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ expRescale μ (u p.1) p.2
  have hK_compact : IsCompact K := hΩ_bdd.isCompact_closure.prod isCompact_Icc
  have huHat_cont : ContinuousOn uHat K := by
    have hfn : uHat = fun p ↦ Real.exp (-μ * p.2) * Function.uncurry u p := by
      ext p
      exact expRescale_apply μ (u p.1) p.2
    rw [hfn]
    have hexp_cont :
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (-μ * p.2)) K :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn
    exact hexp_cont.mul hu_cont
  obtain ⟨⟨xStar, tStar⟩, ⟨hxStar, htStar⟩, hmax⟩ :=
    hK_compact.exists_isMaxOn ⟨(x, t), ⟨hx, ht⟩⟩ huHat_cont
  have hStar_nonpos : uHat (xStar, tStar) ≤ 0 := by
    by_cases hx_in : xStar ∈ Omega
    · rcases eq_or_lt_of_le htStar.1 with rfl | ht_pos
      · simpa [uHat] using hu_init xStar hx_in
      · have ht_Ioc : tStar ∈ Ioc 0 T := ⟨ht_pos, htStar.2⟩
        by_contra hpos_not
        push Not at hpos_not
        have hu_pos : 0 < u xStar tStar := expRescale_pos_iff.mp hpos_not
        have hlocMax : IsLocalMax (fun y ↦ u y tStar) xStar := by
          refine Filter.eventually_of_mem (Omega.isOpen.mem_nhds hx_in) fun y hy ↦ ?_
          have hle : uHat (y, tStar) ≤ uHat (xStar, tStar) :=
            hmax (a := (y, tStar)) ⟨subset_closure hy, htStar⟩
          dsimp [uHat] at hle
          rw [expRescale_apply, expRescale_apply] at hle
          exact le_of_mul_le_mul_left hle (Real.exp_pos (-μ * tStar))
        have hL_nonneg : 0 ≤ strongEllipticOp a b tStar (fun y ↦ u y tStar) xStar :=
          strongEllipticOp_nonneg_of_isLocalMax a b tStar
            (hu_c2 tStar ht_Ioc xStar hx_in) (ha_diff tStar ht_Ioc xStar hx_in)
            (ha_pos tStar ht_Ioc xStar hx_in) hlocMax
        have hc_le : -lam * u xStar tStar ≤ c xStar tStar * u xStar tStar :=
          mul_le_mul_of_nonneg_right (hc xStar hx_in tStar ht_Ioc) hu_pos.le
        have hcap_sub : caputoTimeDeriv α (u xStar) tStar - lam * u xStar tStar ≤ 0 := by
          linarith [hsub xStar hx_in tStar ht_Ioc]
        have htime_max : ∀ s ∈ Icc 0 tStar,
            expRescale μ (u xStar) s ≤ expRescale μ (u xStar) tStar := fun s hs ↦
          hmax (a := (xStar, s)) ⟨hxStar, ⟨hs.1, hs.2.trans htStar.2⟩⟩
        exact not_isMaxOn_expRescale_of_caputoTimeDeriv_sub_mul_nonpos
          hα0 hα1 hμ hμα.ge (hu_time xStar hx_in) (hu_init xStar hx_in) ht_Ioc hcap_sub
          ⟨hpos_not, htime_max⟩
    · have hx_front : xStar ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [frontier, Omega.isOpen.interior_eq]
        exact ⟨hxStar, hx_in⟩
      exact expRescale_nonpos_iff.mpr (hu_bdry xStar hx_front tStar htStar)
  have hxt_le : expRescale μ (u x) t ≤ 0 :=
    (hmax (a := (x, t)) ⟨hx, ht⟩).trans hStar_nonpos
  exact expRescale_nonpos_iff.mp hxt_le

/-- **Theorem 2.3** (comparison principle for strong solutions, `main.tex:464-474`): if the
difference $w := u_1 - u_2$ of two
functions satisfies the regularity, initial, boundary, and subsolution hypotheses of Theorem 2.3,
then $u_1 \le u_2$ on $\bar\Omega \times [0, T]$. -/
theorem strong_comparison_principle {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {α T lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hlam : 0 ≤ lam)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hc : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, -lam ≤ c x t)
    (ha_diff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ a y t i j) x)
    (ha_pos : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 ≤ (a x t).toQuadraticForm' ξ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry fun x t ↦ u₁ x t - u₂ x t)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T))
    (hu_init : ∀ x ∈ Omega, u₁ x 0 ≤ u₂ x 0)
    (hu_bdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t)
    (hu_c2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ContDiffAt ℝ 2 (fun y ↦ u₁ y t - u₂ y t) x)
    (hu_time : ∀ x ∈ Omega, IsCaputoAdmissible α T (fun t ↦ u₁ x t - u₂ x t))
    (hsub : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T,
      caputoTimeDeriv α (fun s ↦ u₁ x s - u₂ x s) t +
        strongEllipticOp a b t (fun y ↦ u₁ y t - u₂ y t) x +
          c x t * (u₁ x t - u₂ x t) ≤ 0) :
    ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t := by
  intro x hx t ht
  have h := strong_maximum_principle hΩ_bdd hα0 hα1 hT hlam hc ha_diff ha_pos hu_cont
    (fun y hy ↦ sub_nonpos.mpr (hu_init y hy))
    (fun y hy s hs ↦ sub_nonpos.mpr (hu_bdry y hy s hs))
    hu_c2 hu_time hsub x hx t ht
  exact sub_nonpos.mp h

/-! ### 6. Remark 2.4: Properties of $\widetilde\Lambda_\infty(t)$ and Equation (2.8) -/

/-- Integral representation of $\widetilde\Lambda_\infty(t)$ from Remark 2.4
(`main.tex:507-509`):
$\widetilde\Lambda_\infty(t) = e^{-\mu t} \int_0^\infty \alpha (s + t)^{-\alpha - 1}
(1 - e^{-\mu s})\,ds$. -/
theorem luchkoTildeLambdaInfty_eq_integral {α μ t : ℝ}
    (hα0 : 0 < α) (hμ : 0 ≤ μ) (ht : 0 < t) :
    luchkoTildeLambdaInfty α μ t =
      Real.exp (-μ * t) * ∫ s in Ioi 0, α * (s + t) ^ (-α - 1) * (1 - Real.exp (-μ * s)) := by
  rw [luchkoTildeLambdaInfty_def, ← integral_rpow_Ioi_of_pos hα0 ht, luchkoOmega_def,
    ← integral_mul_const,
    ← integral_sub ((integrableOn_rpow_Ioi_of_pos hα0 ht).mul_const _)
      (integrableOn_luchkoOmega hα0 hμ ht),
    ← setIntegral_Ioi_zero_add_right
      (fun s ↦ α * s ^ (-α - 1) * Real.exp (-μ * t) - α * s ^ (-α - 1) * Real.exp (-μ * s)) t,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hexp : Real.exp (-μ * (s + t)) = Real.exp (-μ * t) * Real.exp (-μ * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma integrableOn_luchkoLambda_add_Ioi {α μ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (ht : 0 < t) :
    IntegrableOn (fun s ↦ α * (s + t) ^ (-α - 1) * (1 - Real.exp (-μ * s))) (Ioi 0) := by
  refine (integrableOn_luchkoLambda_Ioi hα0 hα1 hμ).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (((continuousOn_const (s := Ioi 0)).mul
      (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun s hs ↦
        Or.inl (add_pos hs ht).ne')).mul
      (continuousOn_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    obtain ⟨h0, _⟩ := one_sub_exp_neg_mul_bounds hμ hs.le
    have hpos : 0 ≤ α * (s + t) ^ (-α - 1) * (1 - Real.exp (-μ * s)) :=
      mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (add_pos hs ht).le _)) h0
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have hrpow : (s + t) ^ (-α - 1) ≤ s ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos hs (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hα0.le) h0

/-- Upper bound $\widetilde\Lambda_\infty(t) \le \Lambda_\infty$ from Remark 2.4
(`main.tex:509`). -/
theorem luchkoTildeLambdaInfty_le_luchkoLambdaInfty {α μ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (ht : 0 < t) :
    luchkoTildeLambdaInfty α μ t ≤ luchkoLambdaInfty α μ := by
  rw [luchkoTildeLambdaInfty_eq_integral hα0 hμ ht,
    ← integral_Ioi_rpow_mul_one_sub_exp hα0 hα1 hμ]
  have hdom := integrableOn_luchkoLambda_Ioi hα0 hα1 hμ
  have hint := integrableOn_luchkoLambda_add_Ioi hα0 hα1 hμ ht
  have hint_le :
      (∫ s in Ioi 0, α * (s + t) ^ (-α - 1) * (1 - Real.exp (-μ * s))) ≤
        ∫ s in Ioi 0, α * s ^ (-α - 1) * (1 - Real.exp (-μ * s)) := by
    refine MeasureTheory.setIntegral_mono_on hint hdom measurableSet_Ioi fun s hs ↦ ?_
    obtain ⟨h0, _⟩ := one_sub_exp_neg_mul_bounds hμ hs.le
    have hrpow : (s + t) ^ (-α - 1) ≤ s ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos hs (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hα0.le) h0
  have hint_nonneg : 0 ≤ ∫ s in Ioi 0, α * (s + t) ^ (-α - 1) * (1 - Real.exp (-μ * s)) := by
    refine setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_
    obtain ⟨h0, _⟩ := one_sub_exp_neg_mul_bounds hμ hs.le
    exact mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (add_pos hs ht).le _)) h0
  have hexp : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact (mul_le_of_le_one_left hint_nonneg hexp).trans hint_le

/-- Limit $\lim_{t \to 0^+} \widetilde\Lambda_\infty(t) = \Lambda_\infty$ from Remark 2.4
(`main.tex:510`, written $\widetilde\Lambda_\infty(0) = \Lambda_\infty$). -/
theorem tendsto_luchkoTildeLambdaInfty_nhdsGT_zero {α μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) :
    Tendsto (luchkoTildeLambdaInfty α μ) (𝓝[>] 0) (𝓝 (luchkoLambdaInfty α μ)) := by
  have hdom := integrableOn_luchkoLambda_Ioi hα0 hα1 hμ
  have heq : EqOn (luchkoTildeLambdaInfty α μ)
      (fun t ↦ Real.exp (-μ * t) *
        ∫ s in Ioi 0, α * (s + t) ^ (-α - 1) * (1 - Real.exp (-μ * s))) (Ioi 0) :=
    fun t ht ↦ luchkoTildeLambdaInfty_eq_integral hα0 hμ ht
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ Real.exp (-μ * t)) 0 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    simpa using h0.continuousWithinAt.tendsto
  have hint_lim : Tendsto
      (fun t : ℝ ↦ ∫ s in Ioi (0 : ℝ), α * (s + t) ^ (-α - 1) * (1 - Real.exp (-μ * s)))
      (𝓝[>] 0) (𝓝 (luchkoLambdaInfty α μ)) := by
    rw [← integral_Ioi_rpow_mul_one_sub_exp hα0 hα1 hμ]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ α * s ^ (-α - 1) * (1 - Real.exp (-μ * s))) ?_ ?_ hdom ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (integrableOn_luchkoLambda_add_Ioi hα0 hα1 hμ ht).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      obtain ⟨h0, _⟩ := one_sub_exp_neg_mul_bounds hμ hs.le
      have hpos : 0 ≤ α * (s + t) ^ (-α - 1) * (1 - Real.exp (-μ * s)) :=
        mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (add_pos hs0 ht0).le _)) h0
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      have hrpow : (s + t) ^ (-α - 1) ≤ s ^ (-α - 1) :=
        Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hα0.le) h0
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have hcont : ContinuousAt
          (fun t : ℝ ↦ α * (s + t) ^ (-α - 1) * (1 - Real.exp (-μ * s))) 0 := by
        refine (continuousAt_const.mul ?_).mul continuousAt_const
        exact ((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by simp [hs0.ne']))).congr (Eventually.of_forall fun _ ↦ rfl)
      simpa using hcont.continuousWithinAt.tendsto
  have hprod := hexp.mul hint_lim
  rw [one_mul] at hprod
  exact hprod.congr' (EventuallyEq.symm (eventually_mem_nhdsWithin.mono heq))

private lemma hasDerivAt_luchkoOmega {α μ u : ℝ} (hα0 : 0 < α) (hμ : 0 ≤ μ) (hu : 0 < u) :
    HasDerivAt (luchkoOmega α μ) (-(α * u ^ (-α - 1) * Real.exp (-μ * u))) u := by
  let a : ℝ := u / 2
  have ha0 : 0 < a := half_pos hu
  have hau : a < u := half_lt_self hu
  let f : ℝ → ℝ := fun s ↦ α * s ^ (-α - 1) * Real.exp (-μ * s)
  have hint_a : IntegrableOn f (Ioi a) := integrableOn_luchkoOmega hα0 hμ ha0
  have heq : ∀ x ∈ Ioo a (2 * u),
      luchkoOmega α μ x = (∫ s in Ioi a, f s) - ∫ s in a..x, f s := fun x hx ↦ by
    have hx_a : a ≤ x := hx.1.le
    have hx0 : 0 < x := ha0.trans hx.1
    have hsplit : (∫ s in Ioi a, f s) = (∫ s in Ioc a x, f s) + (∫ s in Ioi x, f s) := by
      have hunion : Ioc a x ∪ Ioi x = Ioi a := Ioc_union_Ioi_eq_Ioi hx_a
      have hdisj : Disjoint (Ioc a x) (Ioi x) := Ioc_disjoint_Ioi le_rfl
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
        (hint_a.mono_set Ioc_subset_Ioi_self) (integrableOn_luchkoOmega hα0 hμ hx0)]
    rw [intervalIntegral.integral_of_le hx_a, luchkoOmega_def]
    change ∫ s in Ioi x, f s = (∫ s in Ioi a, f s) - ∫ s in Ioc a x, f s
    linarith
  have hf_cont : ContinuousAt f u := by
    refine (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hu.ne'))).mul ?_
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
  have hint_int : IntervalIntegrable f volume a (2 * u) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hint_a.mono_set Ioc_subset_Ioi_self
  have hmeas : StronglyMeasurableAtFilter f (𝓝 u) volume :=
    ⟨Ioi a, Ioi_mem_nhds hau, hint_a.aestronglyMeasurable⟩
  have hu_mem : u ∈ uIcc a (2 * u) := Set.mem_uIcc.mpr (Or.inl ⟨hau.le, by linarith⟩)
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hint_int.mono_set (uIcc_subset_uIcc_left hu_mem)) hmeas hf_cont
  have hsub := (hasDerivAt_const u (∫ s in Ioi a, f s)).sub hftc
  rw [zero_sub] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hau (by linarith : u < 2 * u)] with x hx
  exact heq x hx

private lemma continuousOn_luchkoOmega {α μ : ℝ} (hα0 : 0 < α) (hμ : 0 ≤ μ) :
    ContinuousOn (luchkoOmega α μ) (Ioi 0) :=
  fun _ hu ↦ (hasDerivAt_luchkoOmega hα0 hμ hu).continuousAt.continuousWithinAt

private lemma hasDerivAt_luchkoOmega_sub {α μ t s : ℝ}
    (hα0 : 0 < α) (hμ : 0 ≤ μ) (hst : s < t) :
    HasDerivAt (fun r ↦ luchkoOmega α μ (t - r)) (luchkoOmegaKernel α μ t s) s := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have h1 := hasDerivAt_luchkoOmega hα0 hμ hts
  have h2 : HasDerivAt (fun r ↦ t - r) (-1) s := (hasDerivAt_id' s).const_sub t
  have hcomp : HasDerivAt (fun r ↦ luchkoOmega α μ (t - r))
      (-(α * (t - s) ^ (-α - 1) * Real.exp (-μ * (t - s))) * -1) s := h1.comp s h2
  refine hcomp.congr_deriv ?_
  rw [luchkoOmegaKernel_def]
  ring

private lemma exists_abs_bound_on_Icc {v : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b)) :
    ∃ Bv : ℝ, 0 ≤ Bv ∧ ∀ s ∈ Icc a b, |v s| ≤ Bv := by
  obtain ⟨Bv, hBv⟩ := (isCompact_Icc.image_of_continuousOn hv).isBounded.subset_closedBall 0
  refine ⟨max Bv 0, le_max_right _ _, fun s hs ↦ ?_⟩
  have hmem := hBv (mem_image_of_mem v hs)
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
  exact hmem.trans (le_max_left _ _)

private lemma ae_differentiableAt_of_isCaputoAdmissible {α T : ℝ} {v : ℝ → ℝ}
    (hv : IsCaputoAdmissible α T v) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 t), DifferentiableAt ℝ v s := by
  rw [iUnion_Ioo_caputoEps_caputoRight ht.1, ae_restrict_iUnion_iff]
  intro n
  have hεb := caputoEps_lt_caputoRight ht.1 n
  obtain ⟨K, hK⟩ := hv.lipschitzOnWith_Icc (caputoEps_pos ht.1 n)
    hεb ((caputoRight_lt ht.1 n).le.trans ht.2)
  rw [← uIcc_of_le hεb.le] at hK
  have hae := hK.absolutelyContinuousOnInterval.ae_differentiableAt
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with s hs hdiff
  exact hdiff (by rw [uIcc_of_le hεb.le]; exact Ioo_subset_Icc_self hs)

private lemma integrableOn_luchkoOmega_mul_deriv_expRescale {α μ T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hv : IsCaputoAdmissible α T v)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntegrableOn (fun s ↦ luchkoOmega α μ (t - s) * deriv (expRescale μ v) s) (Ioo 0 t) := by
  have ht0 : 0 < t := ht.1
  obtain ⟨B, _hB0, hB⟩ := exists_abs_bound_on_Icc ht0.le
    (hv.continuousOn_Icc.mono (Icc_subset_Icc_right ht.2))
  let F : ℝ → ℝ := fun s ↦ (t - s) ^ (-α) * |deriv v s| + μ * B * (t - s) ^ (-α)
  have hdom : IntegrableOn F (Ioo 0 t) := by
    have h1 : IntegrableOn (fun s ↦ (t - s) ^ (-α) * |deriv v s|) (Ioo 0 t) := by
      refine (hv.integrableOn_caputoKernel hα1 ht).norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hts _)]
    have h2 : IntegrableOn (fun s ↦ μ * B * (t - s) ^ (-α)) (Ioo 0 t) :=
      (integrableOn_sub_rpow_Ioo (by linarith) ht0.le).const_mul (μ * B)
    exact h1.add h2
  have hae_diff := ae_differentiableAt_of_isCaputoAdmissible hv ht
  refine hdom.mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun s ↦ luchkoOmega α μ (t - s))
        (volume.restrict (Ioo 0 t)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      exact (continuousOn_luchkoOmega hα0 hμ).comp
        (continuousOn_const.sub continuousOn_id) fun s hs ↦ sub_pos.mpr hs.2
    have hm2 : AEStronglyMeasurable (deriv (expRescale μ v)) (volume.restrict (Ioo 0 t)) :=
      (measurable_deriv (expRescale μ v)).aestronglyMeasurable
    exact hm1.mul hm2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_diff] with s hs hdiff
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hω0 : 0 ≤ luchkoOmega α μ (t - s) := (luchkoOmega_pos hα0 hμ hts).le
    have hω_le : luchkoOmega α μ (t - s) ≤ (t - s) ^ (-α) := luchkoOmega_le_rpow_neg hα0 hμ hts
    have hexp_le : Real.exp (-μ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have hexp_pos : 0 ≤ Real.exp (-μ * s) := (Real.exp_pos _).le
    have hderiv_eq : deriv (expRescale μ v) s =
        Real.exp (-μ * s) * deriv v s - μ * Real.exp (-μ * s) * v s := by
      have hexp_deriv : HasDerivAt (fun r : ℝ ↦ Real.exp (-μ * r))
          (-μ * Real.exp (-μ * s)) s := by
        have h1 := ((hasDerivAt_id' s).const_mul (-μ)).exp
        convert h1 using 1; ring
      have hprod := hexp_deriv.mul hdiff.hasDerivAt
      rw [show expRescale μ v = (fun r ↦ Real.exp (-μ * r)) * v from funext (expRescale_apply μ v)]
      rw [hprod.deriv]; ring
    have habs_deriv : |deriv (expRescale μ v) s| ≤ |deriv v s| + μ * B := by
      rw [hderiv_eq]
      calc |Real.exp (-μ * s) * deriv v s - μ * Real.exp (-μ * s) * v s|
          ≤ |Real.exp (-μ * s) * deriv v s| + |μ * Real.exp (-μ * s) * v s| := abs_sub _ _
        _ = Real.exp (-μ * s) * |deriv v s| + μ * Real.exp (-μ * s) * |v s| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hexp_pos, abs_of_nonneg hμ]
        _ ≤ 1 * |deriv v s| + μ * 1 * B := by gcongr; exact hB s (Ioo_subset_Icc_self hs)
        _ = |deriv v s| + μ * B := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hω0]
    calc luchkoOmega α μ (t - s) * |deriv (expRescale μ v) s|
        ≤ (t - s) ^ (-α) * (|deriv v s| + μ * B) := mul_le_mul hω_le habs_deriv (abs_nonneg _)
          (Real.rpow_nonneg hts.le _)
      _ = F s := by dsimp [F]; ring

private lemma abs_exp_neg_mul_sub_le {μ x y : ℝ} (hμ : 0 ≤ μ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-μ * x) - Real.exp (-μ * y)| ≤ μ * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  have hfactor : Real.exp (-μ * y) - Real.exp (-μ * x) =
      -(Real.exp (-μ * x) * (1 - Real.exp (-μ * (y - x)))) := by
    have h1 : Real.exp (-μ * x) * Real.exp (-μ * (y - x)) = Real.exp (-μ * y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have h1 : Real.exp (-μ * (y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : -μ * (y - x) + 1 ≤ Real.exp (-μ * (y - x)) := Real.add_one_le_exp (-μ * (y - x))
  have hexp_x : Real.exp (-μ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [abs_sub_comm, hfactor, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (sub_nonneg.mpr h1), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  calc Real.exp (-μ * x) * (1 - Real.exp (-μ * (y - x)))
      ≤ 1 * (μ * (y - x)) := mul_le_mul hexp_x (by linarith) (sub_nonneg.mpr h1) zero_le_one
    _ = μ * (y - x) := one_mul _

private lemma abs_expRescale_sub_le_of_lipschitz {μ Bv : ℝ} {K : ℝ≥0} {v : ℝ → ℝ}
    {a b x y : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hK : LipschitzOnWith K v (Icc a b)) (hBv : ∀ s ∈ Icc a b, |v s| ≤ Bv)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |expRescale μ v x - expRescale μ v y| ≤ ((K : ℝ) + μ * Bv) * |x - y| := by
  rw [show expRescale μ v x - expRescale μ v y =
    Real.exp (-μ * x) * (v x - v y) + (Real.exp (-μ * x) - Real.exp (-μ * y)) * v y by
    rw [expRescale_apply, expRescale_apply]; ring]
  have hexp_x : Real.exp (-μ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ha.trans hx.1])
  have hlip_v : |v x - v y| ≤ (K : ℝ) * |x - y| := by
    simpa [Real.dist_eq] using hK.dist_le_mul x hx y hy
  have hlip_exp := abs_exp_neg_mul_sub_le hμ (ha.trans hx.1) (ha.trans hy.1)
  calc |Real.exp (-μ * x) * (v x - v y) + (Real.exp (-μ * x) - Real.exp (-μ * y)) * v y|
      ≤ |Real.exp (-μ * x) * (v x - v y)| + |(Real.exp (-μ * x) - Real.exp (-μ * y)) * v y| :=
        abs_add_le _ _
    _ = Real.exp (-μ * x) * |v x - v y| + |Real.exp (-μ * x) - Real.exp (-μ * y)| * |v y| := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 * ((K : ℝ) * |x - y|) + (μ * |x - y|) * Bv := by gcongr; exact hBv y hy
    _ = ((K : ℝ) + μ * Bv) * |x - y| := by ring

private lemma integral_luchkoOmega_mul_deriv_expRescale_of_subinterval {α μ T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hμ : 0 ≤ μ) (hv : IsCaputoAdmissible α T v) {t ε b : ℝ}
    (ht : t ≤ T) (hε0 : 0 < ε) (hεb : ε < b) (hbt : b < t) :
    ∫ s in Ioo ε b, luchkoOmega α μ (t - s) * deriv (expRescale μ v) s =
      luchkoOmega α μ (t - b) * (expRescale μ v b - expRescale μ v t) +
      luchkoOmega α μ (t - ε) * (expRescale μ v t - expRescale μ v ε) +
      ∫ s in Ioo ε b, luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s) := by
  let f : ℝ → ℝ := fun s ↦ luchkoOmega α μ (t - s)
  let g : ℝ → ℝ := fun s ↦ expRescale μ v s - expRescale μ v t
  have huIcc : uIcc ε b = Icc ε b := uIcc_of_le hεb.le
  have hf_ac : AbsolutelyContinuousOnInterval f ε b := by
    let Mf : ℝ := α * (t - b) ^ (-α - 1)
    have hMf0 : 0 ≤ Mf := mul_nonneg hα0.le (Real.rpow_nonneg (sub_pos.mpr hbt).le _)
    let Cf : ℝ≥0 := ⟨Mf, hMf0⟩
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Cf) ?_
    rw [huIcc]
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc ε b)
      (fun s hs ↦ (hasDerivAt_luchkoOmega_sub hα0 hμ (hs.2.trans_lt hbt)).hasDerivWithinAt)
      fun s hs ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos (luchkoOmegaKernel_pos hα0 (hs.2.trans_lt hbt)), luchkoOmegaKernel_def]
    have htb : 0 < t - b := sub_pos.mpr hbt
    have hrpow : (t - s) ^ (-α - 1) ≤ (t - b) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos htb (by linarith [hs.2]) (by linarith)
    have hexp : Real.exp (-μ * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.2, hbt])
    have hpow0 : 0 ≤ (t - s) ^ (-α - 1) :=
      Real.rpow_nonneg (sub_pos.mpr (hs.2.trans_lt hbt)).le _
    calc α * (t - s) ^ (-α - 1) * Real.exp (-μ * (t - s))
        ≤ α * (t - s) ^ (-α - 1) * 1 :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hα0.le hpow0)
      _ = α * (t - s) ^ (-α - 1) := mul_one _
      _ ≤ Mf := mul_le_mul_of_nonneg_left hrpow hα0.le
  obtain ⟨K, hK⟩ := hv.lipschitzOnWith_Icc hε0 (hεb.trans hbt) ht
  obtain ⟨Bv, hBv0, hBv⟩ := exists_abs_bound_on_Icc hεb.le
    (hv.continuousOn_Icc.mono (Icc_subset_Icc hε0.le (hbt.le.trans ht)))
  have hg_ac : AbsolutelyContinuousOnInterval g ε b := by
    let Cg : ℝ≥0 := ⟨(K : ℝ) + μ * Bv, add_nonneg K.coe_nonneg (mul_nonneg hμ hBv0)⟩
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Cg) ?_
    rw [huIcc]
    intro x hx y hy
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg Cg)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [g, Cg]
    rw [sub_sub_sub_cancel_right]
    exact abs_expRescale_sub_le_of_lipschitz hμ hε0.le
      (hK.mono (Icc_subset_Icc_right hbt.le)) hBv hx hy
  have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul hg_ac
  have hleft : ∫ s in ε..b, f s * deriv g s =
      ∫ s in Ioo ε b, luchkoOmega α μ (t - s) * deriv (expRescale μ v) s := by
    rw [intervalIntegral.integral_of_le hεb.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp [f, g]; rw [deriv_sub_const]
  have hright : ∫ s in ε..b, deriv f s * g s =
      -∫ s in Ioo ε b, luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s) := by
    rw [intervalIntegral.integral_of_le hεb.le, integral_Ioc_eq_integral_Ioo, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hdf := (hasDerivAt_luchkoOmega_sub hα0 hμ (hs.2.trans hbt)).deriv
    dsimp [f, g]; rw [hdf]; ring
  rw [hleft, hright] at hibp
  dsimp [f, g] at hibp
  linarith

/-- Pre-integration-by-parts algebraic reformulation of Equation (2.5) in terms of
$\Lambda_\infty$ and $\widetilde\Lambda_\infty(t)$ from Remark 2.4 (`main.tex:499-510`). -/
theorem exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoTildeLambdaInfty_preIBP {α μ T : ℝ}
    {v : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hv : IsCaputoAdmissible α T v)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Real.exp (-μ * t) * (Real.Gamma (1 - α) * caputoTimeDeriv α v t) =
      (luchkoLambdaInfty α μ * expRescale μ v t -
        luchkoTildeLambdaInfty α μ t * expRescale μ v 0) +
      luchkoOmega α μ t * (expRescale μ v t - expRescale μ v 0) +
      ∫ s in Ioo 0 t, luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s) := by
  have heq := exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoOmega hα0 hα1 hμ hv ht
  rw [luchkoTildeLambdaInfty_def, expRescale_at_zero]
  linarith

/-- **Equation (2.8)** from Remark 2.4 (`main.tex:499-510`): integration by parts in Equation (2.5)
yields
$e^{-\mu t}\Gamma(1 - \alpha) D_t^\alpha v(t) =
(\Lambda_\infty \hat v(t) - \widetilde\Lambda_\infty(t) \hat v(0)) +
\int_0^t \omega(t - s)\,\partial_s \hat v(s)\,ds$. -/
theorem exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoTildeLambdaInfty {α μ T : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hv : IsCaputoAdmissible α T v)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Real.exp (-μ * t) * (Real.Gamma (1 - α) * caputoTimeDeriv α v t) =
      (luchkoLambdaInfty α μ * expRescale μ v t -
        luchkoTildeLambdaInfty α μ t * expRescale μ v 0) +
      ∫ s in Ioo 0 t, luchkoOmega α μ (t - s) * deriv (expRescale μ v) s := by
  have ht0 : 0 < t := ht.1
  let ε := caputoEps t
  let b := caputoRight t
  have hcover := aecover_caputoEps_caputoRight ht0
  have hLHS_lim : Tendsto
      (fun n ↦ ∫ s in Ioo (ε n) (b n), luchkoOmega α μ (t - s) * deriv (expRescale μ v) s)
      atTop (𝓝 (∫ s in Ioo 0 t, luchkoOmega α μ (t - s) * deriv (expRescale μ v) s)) :=
    (hcover.integral_tendsto_of_countably_generated
      (integrableOn_luchkoOmega_mul_deriv_expRescale hα0 hα1 hμ hv ht)).congr
      fun n ↦ by rw [Measure.restrict_restrict_of_subset (Ioo_caputoEps_subset ht0 n)]
  have hInt_lim : Tendsto
      (fun n ↦ ∫ s in Ioo (ε n) (b n),
        luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s))
      atTop
      (𝓝 (∫ s in Ioo 0 t, luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s))) :=
    (hcover.integral_tendsto_of_countably_generated
      (hv.integrableOn_luchkoOmegaKernel_mul_sub hα0 hα1 hμ ht)).congr
      fun n ↦ by rw [Measure.restrict_restrict_of_subset (Ioo_caputoEps_subset ht0 n)]
  have hbdry_zero : Tendsto
      (fun n ↦ luchkoOmega α μ (t - ε n) * (expRescale μ v t - expRescale μ v (ε n)))
      atTop (𝓝 (luchkoOmega α μ t * (expRescale μ v t - expRescale μ v 0))) := by
    have h1 : Tendsto (fun n ↦ luchkoOmega α μ (t - ε n)) atTop (𝓝 (luchkoOmega α μ t)) :=
      ((continuousOn_luchkoOmega hα0 hμ t ht0).continuousAt
        (Ioi_mem_nhds ht0)).tendsto.comp (tendsto_caputoRight t)
    have hexp0 : Tendsto (fun n ↦ Real.exp (-μ * ε n)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun r : ℝ ↦ Real.exp (-μ * r)) (𝓝 0) (𝓝 (Real.exp (-μ * 0))) :=
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const (y := -μ)).mul continuousAt_id)).tendsto
      rw [mul_zero, Real.exp_zero] at h0
      exact h0.comp (tendsto_caputoEps t)
    have hhat0 : Tendsto (fun n ↦ expRescale μ v (ε n)) atTop (𝓝 (expRescale μ v 0)) := by
      simpa [expRescale_apply] using hexp0.mul (tendsto_eval_caputoEps hv ht)
    exact h1.mul (tendsto_const_nhds.sub hhat0)
  obtain ⟨K, hK⟩ := hv.lipschitzOnWith_Icc (half_pos ht0) (half_lt_self ht0) ht.2
  obtain ⟨Bv, hBv0, hBv⟩ := exists_abs_bound_on_Icc (half_lt_self ht0).le
    (hv.continuousOn_Icc.mono (Icc_subset_Icc (half_pos ht0).le ht.2))
  have hbdry_t : Tendsto
      (fun n ↦ luchkoOmega α μ (t - b n) * (expRescale μ v (b n) - expRescale μ v t))
      atTop (𝓝 0) := by
    refine tendsto_rpow_neg_mul_lip_caputoEps hα1 ht0 (add_nonneg K.2 (mul_nonneg hμ hBv0))
      fun n ↦ ?_
    have h1 := abs_expRescale_sub_le_of_lipschitz hμ (half_pos ht0).le hK hBv
      ⟨(half_lt_caputoRight ht0 n).le, (caputoRight_lt ht0 n).le⟩
      ⟨(half_lt_self ht0).le, le_rfl⟩
    rw [abs_sub_comm (caputoRight t n) t, caputoRight_sub,
      abs_of_pos (caputoEps_pos ht0 n)] at h1
    rw [caputoRight_sub, abs_mul, abs_of_pos (luchkoOmega_pos hα0 hμ (caputoEps_pos ht0 n))]
    exact mul_le_mul (luchkoOmega_le_rpow_neg hα0 hμ (caputoEps_pos ht0 n)) h1 (abs_nonneg _)
      (Real.rpow_nonneg (caputoEps_pos ht0 n).le _)
  have hRHS_lim : Tendsto
      (fun n ↦ luchkoOmega α μ (t - b n) * (expRescale μ v (b n) - expRescale μ v t) +
        luchkoOmega α μ (t - ε n) * (expRescale μ v t - expRescale μ v (ε n)) +
        ∫ s in Ioo (ε n) (b n),
          luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s))
      atTop
      (𝓝 (luchkoOmega α μ t * (expRescale μ v t - expRescale μ v 0) +
        ∫ s in Ioo 0 t, luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s))) := by
    simpa using (hbdry_t.add hbdry_zero).add hInt_lim
  have heq_sub :
      (fun n ↦ ∫ s in Ioo (ε n) (b n), luchkoOmega α μ (t - s) * deriv (expRescale μ v) s) =
      (fun n ↦ luchkoOmega α μ (t - b n) * (expRescale μ v (b n) - expRescale μ v t) +
        luchkoOmega α μ (t - ε n) * (expRescale μ v t - expRescale μ v (ε n)) +
        ∫ s in Ioo (ε n) (b n),
          luchkoOmegaKernel α μ t s * (expRescale μ v t - expRescale μ v s)) := by
    ext n
    exact integral_luchkoOmega_mul_deriv_expRescale_of_subinterval
      hα0 hμ hv ht.2 (caputoEps_pos ht0 n) (caputoEps_lt_caputoRight ht0 n) (caputoRight_lt ht0 n)
  rw [heq_sub] at hLHS_lim
  have hIBP := tendsto_nhds_unique hLHS_lim hRHS_lim
  have hpre := exp_neg_mul_gamma_caputoTimeDeriv_eq_luchkoTildeLambdaInfty_preIBP hα0 hα1 hμ hv ht
  linarith

end Papers.arxiv_2202_10220
