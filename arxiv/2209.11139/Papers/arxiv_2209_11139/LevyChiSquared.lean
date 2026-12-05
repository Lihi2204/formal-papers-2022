module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11139.LogRatioCriterion
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Levy.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2209_11139.Properties
import TauCeti.Probability.Density

/-!
# True Positive Skewness of the Lévy and Chi-Squared Distributions

This module establishes the moment domains, modes, median bounds, and true positive skewness of the
Lévy distribution $\mathrm{L\acute{e}vy}(m, c)$ ($c > 0$) and the chi-squared distribution
$\chi^2(k)$ ($k > 0$, including all positive integer degrees of freedom $k \ge 1$) from
`arXiv:2209.11139v1` under standard Lean axioms.

## Main declarations

* `pMeanDomain_levyMeasure`: $\mathcal{D}_{\mathrm{L\acute{e}vy}(m, c)} = [1, 3 / 2)$ for $c > 0$.
* `isUniqueMode_levyPDFReal`: unique mode $m + c / 3$ of the Lévy density on $(m, \infty)$.
* `cdf_levyMeasure_zero_one`, `pMean_one_levyMeasure_zero_one`,
  `two_thirds_lt_pMean_one_levyMeasure_zero_one`: standard Lévy CDF
  $\mathrm{erfc}(1 / \sqrt{2 x})$, explicit median $1 / (2\,\mathrm{erfInv}(1 / 2)^2)$, and bound
  $2 / 3 < \nu_1(\mathrm{L\acute{e}vy}(0, 1))$.
* `isTrulyPositivelySkewed_levyMeasure`: Theorem 2.11.
* `pMeanDomain_chiSquaredMeasure`: $\mathcal{D}_{\chi^2(k)} = [1, \infty)$ for $k > 0$.
* `chiSquaredMode`, `isUniqueMode_chiSquaredPDFReal`, `strictAntiOn_chiSquaredPDFReal`: mode
  $\max(k - 2, 0)$ of $\chi^2(k)$, unique interior mode for $k > 2$, and strictly decreasing
  density on $(0, \infty)$ for $0 < k \le 2$.
* `sub_two_lt_pMean_one_chiSquaredMeasure`: Sen's median-mode inequality
  $k - 2 < \nu_1(\chi^2(k))$ for $k > 2$, proved unconditionally from first principles via
  log-ratio reflection around $k - 2$.
* `isTrulyPositivelySkewed_chiSquaredMeasure`, `isTrulyPositivelySkewed_chiSquaredMeasure_nat`:
  Theorem 2.12.

## Source correspondence

`SkewnessJournalARXIV.tex`:
- Section 2.2 (`\label{Levy TPS}`, lines 370–372) and Section 3.3 (lines 589–617).
- Section 2.2 (`\label{chi-squared TPS}`, lines 374–376) and Section 3.3 (lines 619–639).

## Formalization Notes

In the proof of Theorem 2.11 (`SkewnessJournalARXIV.tex`, lines 608–610), clearing denominators in
$R'_p(x) = 0$ yields $-(3\nu_p + 1)x^2 + \nu_p^2(3\nu_p - 1) = 0$ rather than
$(3\nu_p + 2)x^2 + \nu_p^2(3\nu_p - 2) = 0$; this equation still has at most one positive root for
every $\nu_p > 0$ (and a unique root in $(0, \nu_p)$ for $\nu_p > 1 / 3$, hence a fortiori for
$\nu_p > 2 / 3$), leaving Theorem 2.11 and its proof strategy intact.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

/-! ### 1. Lévy Distribution -/

private lemma levyMeasure_zero_one_withDensity :
    levyMeasure 0 1 = volume.withDensity fun x ↦ ENNReal.ofReal (levyPDFReal 0 1 x) := by
  rw [levyMeasure_eq_withDensity, funext (levyPDF_eq_ofReal 0 1)]

private lemma integrable_levyPDFReal_zero_one : Integrable (levyPDFReal 0 1) volume := by
  have : IsProbabilityMeasure (levyMeasure 0 1) := isProbabilityMeasure_levyMeasure zero_lt_one 0
  exact TauCeti.Probability.integrable_of_eq_withDensity levyMeasure_zero_one_withDensity
    (measurable_levyPDFReal 0 1).aemeasurable (ae_of_all _ (levyPDFReal_nonneg 0 1))

private lemma levyPDFReal_zero_one_of_pos {x : ℝ} (hx : 0 < x) :
    levyPDFReal 0 1 x =
      Real.sqrt (1 / (2 * Real.pi)) * x ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (2 * x)) := by
  simpa only [sub_zero] using levyPDFReal_of_lt (m := 0) (c := 1) hx

private lemma levyPDFReal_zero_one_pos {x : ℝ} (hx : 0 < x) : 0 < levyPDFReal 0 1 x := by
  rw [levyPDFReal_zero_one_of_pos hx]; positivity

private lemma continuousOn_levyPDFReal_zero_one : ContinuousOn (levyPDFReal 0 1) (Ioi 0) := by
  refine ContinuousOn.congr ?_ fun x hx ↦ levyPDFReal_zero_one_of_pos hx
  refine (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
    Or.inl (mem_Ioi.mp hx).ne')).mul ?_
  exact Real.continuous_exp.comp_continuousOn
    (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun x hx ↦ mul_ne_zero two_ne_zero (mem_Ioi.mp hx).ne')

private lemma tendsto_levyPDFReal_zero_one_nhdsGT_zero :
    Tendsto (levyPDFReal 0 1) (𝓝[>] 0) (𝓝 0) := by
  have hpow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) (1 / 2) (by norm_num)
  have hcomp : Tendsto (fun x : ℝ ↦
      Real.sqrt (1 / (2 * Real.pi)) * ((x⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2) * x⁻¹)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (hpow.comp tendsto_inv_nhdsGT_zero).const_mul (Real.sqrt (1 / (2 * Real.pi)))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  change _ = levyPDFReal 0 1 x
  rw [levyPDFReal_zero_one_of_pos hx0, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le,
    show -(1 / 2 : ℝ) * x⁻¹ = -1 / (2 * x) by ring, mul_assoc]

private lemma pMeanDomain_levyMeasure_zero_one :
    pMeanDomain (levyMeasure 0 1) = Ico 1 (3 / 2) := by
  have : IsProbabilityMeasure (levyMeasure 0 1) := isProbabilityMeasure_levyMeasure zero_lt_one 0
  have hfm : AEMeasurable (levyPDFReal 0 1) volume := (measurable_levyPDFReal 0 1).aemeasurable
  have hf_nn : 0 ≤ᵐ[volume] levyPDFReal 0 1 := ae_of_all _ (levyPDFReal_nonneg 0 1)
  ext p
  rw [mem_pMeanDomain_iff, mem_Ico]
  refine and_congr_right fun hp1 ↦ ?_
  rw [levyMeasure_zero_one_withDensity,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn]
  simp_rw [smul_eq_mul]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (1 : ℝ)), integrableOn_union]
  have hIic : IntegrableOn (fun x : ℝ ↦ levyPDFReal 0 1 x * |x| ^ (p - 1)) (Iic 1) volume := by
    refine integrable_levyPDFReal_zero_one.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (levyPDFReal_nonneg 0 1 x)
      (Real.rpow_nonneg (abs_nonneg x) _))]
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [levyPDFReal_of_le hx0, zero_mul]
    · rw [abs_of_pos hx0]
      exact mul_le_of_le_one_right (levyPDFReal_nonneg 0 1 x)
        (Real.rpow_le_one hx0.le hx (sub_nonneg.mpr hp1))
  rw [and_iff_right hIic]
  set K : ℝ := Real.sqrt (1 / (2 * Real.pi))
  have hK : 0 < K := by dsimp [K]; positivity
  have hpt : ∀ x > (1 : ℝ),
      levyPDFReal 0 1 x * |x| ^ (p - 1) = K * Real.exp (-1 / (2 * x)) * x ^ (p - 5 / 2) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [levyPDFReal_zero_one_of_pos hx0, abs_of_pos hx0]
    have hrp : x ^ (-(3 / 2 : ℝ)) * x ^ (p - 1) = x ^ (p - 5 / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    calc K * x ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (2 * x)) * x ^ (p - 1)
        = K * Real.exp (-1 / (2 * x)) * (x ^ (-(3 / 2 : ℝ)) * x ^ (p - 1)) := by ring
      _ = K * Real.exp (-1 / (2 * x)) * x ^ (p - 5 / 2) := by rw [hrp]
  constructor
  · intro hint
    have hlow : IntegrableOn (fun x : ℝ ↦ x ^ (p - 5 / 2)) (Ioi 1) volume := by
      refine (hint.const_mul (K * Real.exp (-1 / 2))⁻¹).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), hpt x hx]
      have hexp : Real.exp (-1 / 2) ≤ Real.exp (-1 / (2 * x)) := by
        rw [Real.exp_le_exp, div_le_div_iff₀ two_pos (by positivity)]; linarith [mem_Ioi.mp hx]
      have hcpos : 0 < K * Real.exp (-1 / 2) := by positivity
      calc x ^ (p - 5 / 2)
          = (K * Real.exp (-1 / 2))⁻¹ * (K * Real.exp (-1 / 2) * x ^ (p - 5 / 2)) := by
            field_simp [hcpos.ne']
        _ ≤ (K * Real.exp (-1 / 2))⁻¹ * (K * Real.exp (-1 / (2 * x)) * x ^ (p - 5 / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp hK.le) (Real.rpow_nonneg hx0.le _))
              (inv_nonneg.mpr hcpos.le)
    linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp hlow]
  · intro hp32
    have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (p - 5 / 2)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
    refine (hrpow.const_mul K).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_of_nonneg (mul_nonneg (levyPDFReal_nonneg 0 1 x)
      (Real.rpow_nonneg (abs_nonneg x) _)), hpt x hx]
    have hexp : Real.exp (-1 / (2 * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le hexp)
      (Real.rpow_nonneg hx0.le _)

/-- For $c > 0$, the moment domain of $\mathrm{L\acute{e}vy}(m, c)$ is $[1, 3 / 2)$. -/
theorem pMeanDomain_levyMeasure {m c : ℝ} (hc : 0 < c) :
    pMeanDomain (TauCeti.Probability.levyMeasure m c) = Ico 1 (3 / 2) := by
  have : IsProbabilityMeasure (levyMeasure 0 1) := isProbabilityMeasure_levyMeasure zero_lt_one 0
  rw [levyMeasure_eq_map_affine_levyMeasure_zero_one hc m]
  have hfun : (fun x : ℝ ↦ m + c * x) = fun x ↦ c * x + m := funext fun x ↦ add_comm m (c * x)
  rw [hfun, pMeanDomain_map_affine hc.ne', pMeanDomain_levyMeasure_zero_one]

private lemma levy_logKernel_lt_one_third {t : ℝ} (ht : 0 < t) (hne : t ≠ 1 / 3) :
    -(3 / 2 : ℝ) * Real.log t - (1 / 2 : ℝ) * t⁻¹ <
      -(3 / 2 : ℝ) * Real.log (1 / 3) - (1 / 2 : ℝ) * (1 / 3 : ℝ)⁻¹ := by
  set g : ℝ → ℝ := fun s ↦ -(3 / 2 : ℝ) * Real.log s - (1 / 2 : ℝ) * s⁻¹
  have hg_deriv : ∀ s > 0, HasDerivAt g ((1 - 3 * s) / (2 * s ^ 2)) s := by
    intro s hs
    have hd1 := (Real.hasDerivAt_log hs.ne').const_mul (-(3 / 2 : ℝ))
    have hd2 := (hasDerivAt_inv hs.ne').const_mul (1 / 2 : ℝ)
    refine (hd1.fun_sub hd2).congr_deriv ?_
    field_simp [hs.ne']; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn g (Icc t (1 / 3)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t (1 / 3))
        (fun s hs ↦ (hg_deriv s (ht.trans_le hs.1)).continuousAt.continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Icc, mem_Ioo] at hs
      rw [(hg_deriv s (ht.trans hs.1)).deriv]
      exact div_pos (by linarith [hs.2]) (by have := ht.trans hs.1; positivity)
    exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hanti : StrictAntiOn g (Icc (1 / 3) t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 3) t)
        (fun s hs ↦ (hg_deriv s (by linarith [hs.1])).continuousAt.continuousWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc, mem_Ioo] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      rw [(hg_deriv s hs0).deriv]
      exact div_neg_of_neg_of_pos (by linarith [hs.1]) (by positivity)
    exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- For $c > 0$, the Lévy density on $(m, \infty)$ has unique mode $m + c / 3$. -/
theorem isUniqueMode_levyPDFReal {m c : ℝ} (hc : 0 < c) :
    IsUniqueMode (TauCeti.Probability.levyPDFReal m c) (Ioi m) (m + c / 3) := by
  rw [isUniqueMode_iff]
  have hm0 : m < m + c / 3 := by linarith
  refine ⟨hm0, fun x hx hne ↦ ?_⟩
  set t : ℝ := (x - m) / c
  have ht : 0 < t := div_pos (sub_pos.mpr hx) hc
  have ht_ne : t ≠ 1 / 3 := fun h ↦ hne (by
    have : x - m = c / 3 := by dsimp [t] at h; rw [div_eq_iff hc.ne'] at h; linarith
    linarith)
  have hexp_id : ∀ u > 0, (c * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (2 * (c * u))) =
      c ^ (-(3 / 2 : ℝ)) * Real.exp (-(3 / 2 : ℝ) * Real.log u - (1 / 2 : ℝ) * u⁻¹) := by
    intro u hu
    rw [Real.mul_rpow hc.le hu.le, sub_eq_add_neg, Real.exp_add,
      mul_comm (-(3 / 2 : ℝ)) (Real.log u), ← Real.rpow_def_of_pos hu, mul_assoc]
    congr 3
    field_simp [hc.ne', hu.ne']
  rw [levyPDFReal_of_lt hx, levyPDFReal_of_lt hm0]
  have hx_eq : x - m = c * t := by dsimp [t]; exact (mul_div_cancel₀ _ hc.ne').symm
  rw [hx_eq, show m + c / 3 - m = c * (1 / 3 : ℝ) by ring, mul_assoc, mul_assoc,
    hexp_id t ht, hexp_id (1 / 3) (by norm_num)]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (levy_logKernel_lt_one_third ht ht_ne))
    (Real.rpow_pos_of_pos hc _)) (by positivity)

private lemma hasDerivAt_erfc_inv_sqrt_two_mul {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ TauCeti.Real.erfc (1 / Real.sqrt (2 * s)))
      (levyPDFReal 0 1 t) t := by
  have h2t : 0 < 2 * t := by positivity
  have hd_mul : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * s))
      (1 / (2 * Real.sqrt (2 * t)) * 2) t :=
    (Real.hasDerivAt_sqrt h2t.ne').comp t hd_mul
  have hd_inv : HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt (2 * s))
      (-(1 / (2 * Real.sqrt (2 * t)) * 2) / (Real.sqrt (2 * t)) ^ 2) t := by
    simpa only [one_div] using hd_sqrt.fun_inv (Real.sqrt_ne_zero'.mpr h2t)
  have hd_erfc := (TauCeti.Real.hasDerivAt_erfc (1 / Real.sqrt (2 * t))).comp t hd_inv
  refine hd_erfc.congr_deriv ?_
  rw [levyPDFReal_zero_one_of_pos ht]
  have hneg_sq : -(1 / Real.sqrt (2 * t)) ^ 2 = -1 / (2 * t) := by
    rw [div_pow, one_pow, Real.sq_sqrt h2t.le, neg_div]
  have hrpow : t ^ (-(3 / 2 : ℝ)) = (t * Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsqrt_pi : Real.sqrt (1 / (2 * Real.pi)) = 1 / (Real.sqrt 2 * Real.sqrt Real.pi) := by
    rw [Real.sqrt_div' 1 (by positivity), Real.sqrt_one, Real.sqrt_mul zero_le_two Real.pi]
  rw [hneg_sq, Real.sq_sqrt h2t.le, Real.sqrt_mul zero_le_two t, hrpow, hsqrt_pi]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have ht_sqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hpi_ne, h2_ne, ht_sqrt_ne, ht.ne']

/-- For $x > 0$, the cumulative distribution function of $\mathrm{L\acute{e}vy}(0, 1)$ is
$\mathrm{erfc}(1 / \sqrt{2 x})$. -/
theorem cdf_levyMeasure_zero_one {x : ℝ} (hx : 0 < x) :
    cdf (TauCeti.Probability.levyMeasure 0 1) x = TauCeti.Real.erfc (1 / Real.sqrt (2 * x)) := by
  have : IsProbabilityMeasure (levyMeasure 0 1) := isProbabilityMeasure_levyMeasure zero_lt_one 0
  have hcompl : cdf (levyMeasure 0 1) x + (levyMeasure 0 1).real (Ioi x) = 1 := by
    rw [cdf_eq_real, ← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Iic_union_Ioi, probReal_univ]
  have htail : (levyMeasure 0 1).real (Ioi x) = ∫ t in Ioi x, levyPDFReal 0 1 t := by
    rw [levyMeasure_zero_one_withDensity]
    exact TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (levyPDFReal_nonneg 0 1)) measurableSet_Ioi
      integrable_levyPDFReal_zero_one.aemeasurable.restrict
  have htend : Tendsto (fun t : ℝ ↦ TauCeti.Real.erfc (1 / Real.sqrt (2 * t))) atTop (𝓝 1) := by
    have hsqrt_top : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * t)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
    have hinv_zero : Tendsto (fun t : ℝ ↦ 1 / Real.sqrt (2 * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsqrt_top
    simpa only [Function.comp_def, TauCeti.Real.erfc_zero] using
      (TauCeti.Real.continuous_erfc.tendsto 0).comp hinv_zero
  have hint_eq : ∫ t in Ioi x, levyPDFReal 0 1 t =
      1 - TauCeti.Real.erfc (1 / Real.sqrt (2 * x)) :=
    integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun t ht ↦ hasDerivAt_erfc_inv_sqrt_two_mul (hx.trans_le ht))
      (fun t _ ↦ levyPDFReal_nonneg 0 1 t) htend
  linarith

private lemma hasUniqueMedian_levyMeasure_zero_one :
    HasUniqueMedian (levyMeasure 0 1) (1 / (2 * Real.erfInv (1 / 2) ^ 2)) := by
  have : IsProbabilityMeasure (levyMeasure 0 1) := isProbabilityMeasure_levyMeasure zero_lt_one 0
  obtain ⟨m, _, hm⟩ := hasUniqueMedian_of_withDensity_pos_Ioi (L := 0)
    levyMeasure_zero_one_withDensity (measurable_levyPDFReal 0 1).aemeasurable
    (fun x hx ↦ levyPDFReal_of_le hx 1) (fun x hx ↦ levyPDFReal_zero_one_pos hx)
  have hm' := hasUniqueMedian_iff.mp hm
  set m₀ : ℝ := 1 / (2 * Real.erfInv (1 / 2) ^ 2)
  have he_pos : 0 < Real.erfInv (1 / 2) := Real.erfInv_pos_iff.mpr (by norm_num)
  have hm₀_pos : 0 < m₀ := by dsimp [m₀]; positivity
  have hcdf_m₀ : cdf (levyMeasure 0 1) m₀ = 1 / 2 := by
    rw [cdf_levyMeasure_zero_one hm₀_pos]
    have harg : 1 / Real.sqrt (2 * m₀) = Real.erfInv (1 / 2) := by
      dsimp [m₀]
      have h2 : 2 * (1 / (2 * Real.erfInv (1 / 2) ^ 2)) = (1 / Real.erfInv (1 / 2)) ^ 2 := by
        field_simp [he_pos.ne']
      rw [h2, Real.sqrt_sq (by positivity), one_div_one_div]
    rw [harg, TauCeti.Real.erfc_def, Real.erf_erfInv (by norm_num)]
    norm_num
  have heq : m = m₀ := by
    rcases lt_trichotomy m₀ m with hlt | rfl | hgt
    · linarith [hm'.2.1 m₀ hlt]
    · rfl
    · linarith [hm'.2.2 m₀ hgt]
  exact heq ▸ hm

/-- The median $\nu_1(\mathrm{L\acute{e}vy}(0, 1))$ equals $1 / (2\,\mathrm{erfInv}(1 / 2)^2)$. -/
theorem pMean_one_levyMeasure_zero_one :
    pMean (TauCeti.Probability.levyMeasure 0 1) 1 = 1 / (2 * Real.erfInv (1 / 2) ^ 2) :=
  pMean_one_eq_of_hasUniqueMedian hasUniqueMedian_levyMeasure_zero_one

/-- The median of $\mathrm{L\acute{e}vy}(0, 1)$ strictly exceeds $2 / 3$. -/
theorem two_thirds_lt_pMean_one_levyMeasure_zero_one :
    (2 : ℝ) / 3 < pMean (TauCeti.Probability.levyMeasure 0 1) 1 := by
  have : IsProbabilityMeasure (levyMeasure 0 1) := isProbabilityMeasure_levyMeasure zero_lt_one 0
  have hm := hasUniqueMedian_levyMeasure_zero_one
  rw [← pMean_one_levyMeasure_zero_one] at hm
  have hm' := hasUniqueMedian_iff.mp hm
  suffices hcdf : cdf (levyMeasure 0 1) (2 / 3) < 1 / 2 by
    by_contra hle; push Not at hle
    linarith [monotone_cdf (levyMeasure 0 1) hle, hm'.1]
  rw [cdf_levyMeasure_zero_one (by norm_num), TauCeti.Real.erfc_def]
  suffices herf : 1 / 2 < TauCeti.Real.erf (1 / Real.sqrt (2 * (2 / 3 : ℝ))) by linarith
  have hlt_arg : (3 / 5 : ℝ) < 1 / Real.sqrt (2 * (2 / 3 : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hsqrt : Real.sqrt (2 * (2 / 3 : ℝ)) < 5 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have herf_mono := TauCeti.Real.strictMono_erf hlt_arg
  suffices herf35 : 1 / 2 < TauCeti.Real.erf (3 / 5) by linarith
  rw [TauCeti.Real.erf_def]
  have hint_poly : ∫ t in (0 : ℝ)..(3 / 5), (1 - t ^ 2) = 66 / 125 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) (3 / 5),
        HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 3) (1 - t ^ 2) t := fun t _ ↦ by
      refine ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_pow 2)).intervalIntegrable _ _)]
    norm_num
  have hint_le : (66 / 125 : ℝ) ≤ ∫ t in (0 : ℝ)..(3 / 5), Real.exp (-t ^ 2) := by
    rw [← hint_poly]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.sub (continuous_pow 2)).intervalIntegrable _ _)
      ((Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable _ _) fun t _ ↦ ?_
    linarith [Real.add_one_le_exp (-t ^ 2)]
  have hsqrt_pi_lt : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hcoef : 1 < 2 / Real.sqrt Real.pi :=
    (one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)).mpr hsqrt_pi_lt
  nlinarith

private lemma hasDerivAt_logRatio_levy_zero_one {ν x : ℝ} (hx : x ∈ Ioo 0 ν) :
    HasDerivAt (fun y ↦ Real.log (levyPDFReal 0 1 (ν - y) / levyPDFReal 0 1 (ν + y)))
      ((-(3 * ν + 1) * x ^ 2 + ν ^ 2 * (3 * ν - 1)) / ((ν - x) ^ 2 * (ν + x) ^ 2)) x := by
  have hev : (fun y ↦ Real.log (levyPDFReal 0 1 (ν - y) / levyPDFReal 0 1 (ν + y))) =ᶠ[𝓝 x]
      fun y ↦ (3 / 2 : ℝ) * (Real.log (ν + y) - Real.log (ν - y)) -
        (1 / 2 : ℝ) * ((ν - y)⁻¹ - (ν + y)⁻¹) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hmy : 0 < ν - y := sub_pos.mpr hy.2
    have hpy : 0 < ν + y := by linarith [hy.1, hy.2]
    set K : ℝ := Real.sqrt (1 / (2 * Real.pi))
    have hK : 0 < K := by dsimp [K]; positivity
    change Real.log (levyPDFReal 0 1 (ν - y) / levyPDFReal 0 1 (ν + y)) = _
    rw [levyPDFReal_zero_one_of_pos hmy, levyPDFReal_zero_one_of_pos hpy,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul hK.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul hK.ne' (by positivity),
      Real.log_rpow hmy, Real.log_rpow hpy, Real.log_exp, Real.log_exp]
    field_simp [hmy.ne', hpy.ne']; ring
  have hmx : 0 < ν - x := sub_pos.mpr hx.2
  have hpx : 0 < ν + x := by linarith [hx.1, hx.2]
  have hd_add : HasDerivAt (fun y : ℝ ↦ ν + y) 1 x := by
    simpa only [id_eq, zero_add] using (hasDerivAt_const x ν).fun_add (hasDerivAt_id x)
  have hd_sub : HasDerivAt (fun y : ℝ ↦ ν - y) (-1) x := by
    simpa only [id_eq, zero_sub] using (hasDerivAt_const x ν).fun_sub (hasDerivAt_id x)
  have hd_log_add := (Real.hasDerivAt_log hpx.ne').comp x hd_add
  have hd_log_sub := (Real.hasDerivAt_log hmx.ne').comp x hd_sub
  have hd := ((hd_log_add.fun_sub hd_log_sub).const_mul (3 / 2 : ℝ)).fun_sub
    (((hd_sub.fun_inv hmx.ne').fun_sub (hd_add.fun_inv hpx.ne')).const_mul (1 / 2 : ℝ))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hmx.ne', hpx.ne']; ring

private lemma isTrulyPositivelySkewed_levyMeasure_zero_one :
    IsTrulyPositivelySkewed (levyMeasure 0 1) (1 / 3) := by
  have : IsProbabilityMeasure (levyMeasure 0 1) := isProbabilityMeasure_levyMeasure zero_lt_one 0
  have hdom_int : (interior (pMeanDomain (levyMeasure 0 1))).Nonempty := by
    rw [pMeanDomain_levyMeasure_zero_one, interior_Ico]; exact ⟨5 / 4, by norm_num⟩
  refine isTrulyPositivelySkewed_of_atMostOne_critPt_logRatio (C := 2 / 3) (ν₀ := 1 / 3)
    levyMeasure_zero_one_withDensity (measurable_levyPDFReal 0 1).aemeasurable
    (fun x hx ↦ levyPDFReal_of_le hx 1) (fun x hx ↦ levyPDFReal_zero_one_pos hx)
    continuousOn_levyPDFReal_zero_one tendsto_levyPDFReal_zero_one_nhdsGT_zero hdom_int
    two_thirds_lt_pMean_one_levyMeasure_zero_one
    ((by norm_num : (1 : ℝ) / 3 < 2 / 3).trans two_thirds_lt_pMean_one_levyMeasure_zero_one)
    fun p _ _ hCp x₁ hx₁ x₂ hx₂ hd₁ hd₂ ↦ ?_
  set ν := pMean (levyMeasure 0 1) p
  rw [(hasDerivAt_logRatio_levy_zero_one hx₁).deriv] at hd₁
  rw [(hasDerivAt_logRatio_levy_zero_one hx₂).deriv] at hd₂
  have hden₁ : ((ν - x₁) ^ 2 * (ν + x₁) ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sub_pos.mpr hx₁.2).ne')
      (pow_ne_zero 2 (by linarith [hx₁.1, hx₁.2]))
  have hden₂ : ((ν - x₂) ^ 2 * (ν + x₂) ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sub_pos.mpr hx₂.2).ne')
      (pow_ne_zero 2 (by linarith [hx₂.1, hx₂.2]))
  rw [div_eq_zero_iff, or_iff_left hden₁] at hd₁
  rw [div_eq_zero_iff, or_iff_left hden₂] at hd₂
  have hcoef : 0 < 3 * ν + 1 := by linarith
  have hsq : x₁ ^ 2 = x₂ ^ 2 := mul_left_cancel₀ hcoef.ne' (by linarith)
  nlinarith [hx₁.1, hx₂.1]

/-- For every location $m \in \mathbb{R}$ and scale $c > 0$, the Lévy distribution
$\mathrm{L\acute{e}vy}(m, c)$ is truly positively skewed with mode $m + c / 3$. -/
theorem isTrulyPositivelySkewed_levyMeasure {m c : ℝ} (hc : 0 < c) :
    IsTrulyPositivelySkewed (TauCeti.Probability.levyMeasure m c) (m + c / 3) := by
  have : IsProbabilityMeasure (levyMeasure 0 1) := isProbabilityMeasure_levyMeasure zero_lt_one 0
  rw [levyMeasure_eq_map_affine_levyMeasure_zero_one hc m]
  have hfun : (fun x : ℝ ↦ m + c * x) = fun x ↦ c * x + m := funext fun x ↦ add_comm m (c * x)
  rw [hfun, show m + c / 3 = c * (1 / 3) + m by ring]
  exact isTrulyPositivelySkewed_levyMeasure_zero_one.map_affine hc

/-! ### 2. Chi-Squared Distribution -/

private lemma chiSquaredMeasure_withDensity {k : ℝ} (hk : 0 < k) :
    chiSquaredMeasure k = volume.withDensity fun x ↦ ENNReal.ofReal (chiSquaredPDFReal k x) := by
  rw [chiSquaredMeasure_eq_withDensity hk, funext (chiSquaredPDF_eq_ofReal k)]

private lemma integrable_chiSquaredPDFReal {k : ℝ} (hk : 0 < k) :
    Integrable (chiSquaredPDFReal k) volume := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  exact TauCeti.Probability.integrable_of_eq_withDensity (chiSquaredMeasure_withDensity hk)
    (measurable_chiSquaredPDFReal k).aemeasurable (ae_of_all _ (chiSquaredPDFReal_nonneg hk.le))

/-- For every $k > 0$, the moment domain of $\chi^2(k)$ is $[1, \infty)$. -/
theorem pMeanDomain_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    pMeanDomain (TauCeti.Probability.chiSquaredMeasure k) = Ici 1 := by
  ext p
  rw [mem_pMeanDomain_iff, mem_Ici, and_iff_left_iff_imp]
  intro hp1
  have hcongr : (fun x : ℝ ↦ |x| ^ (p - 1)) =ᵐ[chiSquaredMeasure k] fun x ↦ x ^ (p - 1) := by
    filter_upwards [ae_pos_chiSquaredMeasure hk] with x hx
    exact congrArg (· ^ (p - 1)) (abs_of_pos hx)
  rw [integrable_congr hcongr, integrable_rpow_chiSquaredMeasure_iff hk]
  linarith

/-- The mode $\max(k - 2, 0)$ of the $\chi^2(k)$ distribution on $[0, \infty)$. -/
def chiSquaredMode (k : ℝ) : ℝ :=
  max (k - 2) 0

/-- Defining formula for `chiSquaredMode`. -/
theorem chiSquaredMode_def (k : ℝ) : chiSquaredMode k = max (k - 2) 0 := by
  rfl

/-- For $k \le 2$, the mode of $\chi^2(k)$ is $0$. -/
@[simp]
theorem chiSquaredMode_of_le {k : ℝ} (hk : k ≤ 2) : chiSquaredMode k = 0 := by
  rw [chiSquaredMode, max_eq_right (sub_nonpos.mpr hk)]

/-- For $k \ge 2$, the mode of $\chi^2(k)$ is $k - 2$. -/
@[simp]
theorem chiSquaredMode_of_ge {k : ℝ} (hk : 2 ≤ k) : chiSquaredMode k = k - 2 := by
  rw [chiSquaredMode, max_eq_left (sub_nonneg.mpr hk)]

private lemma chiSquaredPDFReal_pos {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    0 < chiSquaredPDFReal k x := by
  rw [chiSquaredPDFReal_of_nonneg hx.le]
  have hgamma : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (half_pos hk)
  have hpow : 0 < (2 : ℝ) ^ (k / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hxr : 0 < x ^ (k / 2 - 1) := Real.rpow_pos_of_pos hx _
  positivity

private lemma chiSquaredPDFReal_eq_exp_div {k x : ℝ} (hx : 0 < x) :
    chiSquaredPDFReal k x =
      Real.exp ((k / 2 - 1) * Real.log x - x / 2) / (2 ^ (k / 2) * Real.Gamma (k / 2)) := by
  rw [chiSquaredPDFReal_of_nonneg hx.le, sub_eq_add_neg (_ * _), Real.exp_add,
    mul_comm (k / 2 - 1) (Real.log x), ← Real.rpow_def_of_pos hx, neg_div]

private lemma hasDerivAt_chiSquared_logKernel (k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s ↦ (k / 2 - 1) * Real.log s - s / 2) ((k - 2 - x) / (2 * x)) x := by
  have hd1 := (Real.hasDerivAt_log hx.ne').const_mul (k / 2 - 1)
  have hd2 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  refine (hd1.fun_sub hd2).congr_deriv ?_
  field_simp [hx.ne']

/-- For $k > 2$, the $\chi^2(k)$ density on $(0, \infty)$ has unique mode $k - 2$. -/
theorem isUniqueMode_chiSquaredPDFReal {k : ℝ} (hk : 2 < k) :
    IsUniqueMode (TauCeti.Probability.chiSquaredPDFReal k) (Ioi 0) (k - 2) := by
  rw [isUniqueMode_iff]
  have hm0 : 0 < k - 2 := sub_pos.mpr hk
  have hk0 : 0 < k := by linarith
  have hden : 0 < (2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2) :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (half_pos hk0))
  refine ⟨hm0, fun x hx hne ↦ ?_⟩
  rw [chiSquaredPDFReal_eq_exp_div hx, chiSquaredPDFReal_eq_exp_div hm0]
  refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hden
  set g : ℝ → ℝ := fun s ↦ (k / 2 - 1) * Real.log s - s / 2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn g (Icc x (k - 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x (k - 2))
        (fun s hs ↦
          (hasDerivAt_chiSquared_logKernel k (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc, mem_Ioo] at hs
      have hs0 : 0 < s := hx.trans hs.1
      rw [(hasDerivAt_chiSquared_logKernel k hs0).deriv]
      exact div_pos (by linarith [hs.2]) (by positivity)
    exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hanti : StrictAntiOn g (Icc (k - 2) x) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc (k - 2) x)
        (fun s hs ↦
          (hasDerivAt_chiSquared_logKernel k (hm0.trans_le hs.1)).continuousAt.continuousWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc, mem_Ioo] at hs
      have hs0 : 0 < s := hm0.trans hs.1
      rw [(hasDerivAt_chiSquared_logKernel k hs0).deriv]
      exact div_neg_of_neg_of_pos (by linarith [hs.1]) (by positivity)
    exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- For $0 < k \le 2$, the $\chi^2(k)$ density is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_chiSquaredPDFReal {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 2) :
    StrictAntiOn (TauCeti.Probability.chiSquaredPDFReal k) (Ioi 0) := by
  have hden : 0 < (2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2) :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (half_pos hk0))
  intro x hx y hy hxy
  rw [chiSquaredPDFReal_eq_exp_div hx, chiSquaredPDFReal_eq_exp_div hy]
  refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hden
  set g : ℝ → ℝ := fun s ↦ (k / 2 - 1) * Real.log s - s / 2
  have hanti : StrictAntiOn g (Icc x y) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x y)
      (fun s hs ↦
        (hasDerivAt_chiSquared_logKernel k (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
      fun s hs ↦ ?_
    rw [interior_Icc, mem_Ioo] at hs
    have hs0 : 0 < s := hx.trans hs.1
    rw [(hasDerivAt_chiSquared_logKernel k hs0).deriv]
    exact div_neg_of_neg_of_pos (by linarith [hs.1]) (by positivity)
  exact hanti ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy

private lemma chiSquaredPDFReal_of_nonpos_of_two_lt {k x : ℝ} (hk : 2 < k) (hx : x ≤ 0) :
    chiSquaredPDFReal k x = 0 := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact chiSquaredPDFReal_of_neg hlt
  · rw [chiSquaredPDFReal_of_nonneg le_rfl, Real.zero_rpow (by linarith), zero_mul, zero_div]

private lemma tendsto_chiSquaredPDFReal_nhdsGT_zero {k : ℝ} (hk : 2 < k) :
    Tendsto (chiSquaredPDFReal k) (𝓝[>] 0) (𝓝 0) := by
  have hr : 0 < k / 2 - 1 := by linarith
  have hc : Continuous (fun x : ℝ ↦
      x ^ (k / 2 - 1) * Real.exp (-x / 2) / (2 ^ (k / 2) * Real.Gamma (k / 2))) :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).mul
      (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).div_const _)
  have htend : Tendsto (fun x : ℝ ↦
      x ^ (k / 2 - 1) * Real.exp (-x / 2) / (2 ^ (k / 2) * Real.Gamma (k / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := hc.tendsto 0
    rw [Real.zero_rpow hr.ne', zero_mul, zero_div] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (chiSquaredPDFReal_of_nonneg (mem_Ioi.mp hx).le).symm

/-- Sen's median-mode inequality: for every $k > 2$, the median $\nu_1(\chi^2(k))$ strictly
exceeds the mode $k - 2$. -/
theorem sub_two_lt_pMean_one_chiSquaredMeasure {k : ℝ} (hk : 2 < k) :
    k - 2 < pMean (TauCeti.Probability.chiSquaredMeasure k) 1 := by
  have hk0 : 0 < k := by linarith
  set m : ℝ := k - 2
  have hm_pos : 0 < m := sub_pos.mpr hk
  have : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk0.le
  have hdens := chiSquaredMeasure_withDensity hk0
  have hf_int := integrable_chiSquaredPDFReal hk0
  obtain ⟨med, _, hmed⟩ := hasUniqueMedian_of_withDensity_pos_Ioi (L := 0) hdens
    (measurable_chiSquaredPDFReal k).aemeasurable
    (fun x hx ↦ chiSquaredPDFReal_of_nonpos_of_two_lt hk hx)
    (fun x hx ↦ chiSquaredPDFReal_pos hk0 hx)
  have hmed' := hasUniqueMedian_iff.mp hmed
  rw [pMean_one_eq_of_hasUniqueMedian hmed]
  suffices hcdf : cdf (chiSquaredMeasure k) m < 1 / 2 by
    by_contra hle; push Not at hle
    linarith [monotone_cdf (chiSquaredMeasure k) hle, hmed'.1]
  have hcompl : cdf (chiSquaredMeasure k) m + (chiSquaredMeasure k).real (Ioi m) = 1 := by
    rw [cdf_eq_real, ← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Iic_union_Ioi, probReal_univ]
  have hIic0 : (chiSquaredMeasure k).real (Iic 0) = 0 := by
    rw [hdens, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (chiSquaredPDFReal_nonneg hk0.le)) measurableSet_Iic
      hf_int.aemeasurable.restrict]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      chiSquaredPDFReal_of_nonpos_of_two_lt hk hx
  have hcdf_eq : cdf (chiSquaredMeasure k) m = ∫ x in (0 : ℝ)..m, chiSquaredPDFReal k x := by
    rw [cdf_eq_real, ← Iic_union_Ioc_eq_Iic hm_pos.le,
      measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hIic0, zero_add, hdens,
      TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ (chiSquaredPDFReal_nonneg hk0.le)) measurableSet_Ioc
        hf_int.aemeasurable.restrict,
      intervalIntegral.integral_of_le hm_pos.le]
  have htail_ge : ∫ x in m..(2 * m), chiSquaredPDFReal k x ≤
      (chiSquaredMeasure k).real (Ioi m) := by
    rw [intervalIntegral.integral_of_le (by linarith : m ≤ 2 * m),
      ← TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ (chiSquaredPDFReal_nonneg hk0.le)) measurableSet_Ioc
        hf_int.aemeasurable.restrict,
      ← hdens]
    exact measureReal_mono Ioc_subset_Ioi_self
  have hrefl_L : ∫ u in (0 : ℝ)..m, chiSquaredPDFReal k (m - u) =
      ∫ x in (0 : ℝ)..m, chiSquaredPDFReal k x := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (chiSquaredPDFReal k) m (a := 0) (b := m)
  have hrefl_R : ∫ u in (0 : ℝ)..m, chiSquaredPDFReal k (m + u) =
      ∫ x in m..(2 * m), chiSquaredPDFReal k x := by
    simpa only [add_zero, two_mul] using
      intervalIntegral.integral_comp_add_left (chiSquaredPDFReal k) m (a := 0) (b := m)
  have hi_L : IntervalIntegrable (fun u ↦ chiSquaredPDFReal k (m - u)) volume 0 m := by
    simpa only [sub_self, sub_zero] using
      (hf_int.intervalIntegrable (a := m) (b := 0)).comp_sub_left m
  have hi_R : IntervalIntegrable (fun u ↦ chiSquaredPDFReal k (m + u)) volume 0 m := by
    simpa only [sub_self, show 2 * m - m = m by ring] using
      (hf_int.intervalIntegrable (a := m) (b := 2 * m)).comp_add_left m
  have hpt_lt : ∀ u ∈ Ioo 0 m, chiSquaredPDFReal k (m - u) < chiSquaredPDFReal k (m + u) := by
    intro u hu
    have hmu : 0 < m - u := sub_pos.mpr hu.2
    have hpu : 0 < m + u := by linarith [hu.1, hu.2]
    have hden : 0 < (2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2) :=
      mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (half_pos hk0))
    rw [chiSquaredPDFReal_eq_exp_div hmu, chiSquaredPDFReal_eq_exp_div hpu]
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hden
    set φ : ℝ → ℝ := fun t ↦ (m / 2) * (Real.log (m + t) - Real.log (m - t)) - t
    have hφ_deriv : ∀ t ∈ Icc 0 u, HasDerivAt φ (t ^ 2 / (m ^ 2 - t ^ 2)) t := by
      intro t ht
      have hmt : 0 < m - t := by linarith [ht.2, hu.2]
      have hpt : 0 < m + t := by linarith [ht.1, hm_pos]
      have hd_add : HasDerivAt (fun s : ℝ ↦ m + s) 1 t := by
        simpa only [id_eq, zero_add] using (hasDerivAt_const t m).fun_add (hasDerivAt_id t)
      have hd_sub : HasDerivAt (fun s : ℝ ↦ m - s) (-1) t := by
        simpa only [id_eq, zero_sub] using (hasDerivAt_const t m).fun_sub (hasDerivAt_id t)
      have hd := ((((Real.hasDerivAt_log hpt.ne').comp t hd_add).fun_sub
        ((Real.hasDerivAt_log hmt.ne').comp t hd_sub)).const_mul (m / 2)).fun_sub (hasDerivAt_id t)
      refine hd.congr_deriv ?_
      rw [show m ^ 2 - t ^ 2 = (m + t) * (m - t) by ring]
      field_simp [hpt.ne', hmt.ne']; ring
    have hφ_mono : StrictMonoOn φ (Icc 0 u) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 u)
        (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Icc, mem_Ioo] at ht
      rw [(hφ_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact div_pos (sq_pos_of_pos ht.1) (by nlinarith [ht.1, ht.2, hu.2])
    have hφ_pos : 0 < φ u := by
      have h0 : φ 0 = 0 := by simp [φ]
      simpa only [h0] using hφ_mono ⟨le_rfl, hu.1.le⟩ ⟨hu.1.le, le_rfl⟩ hu.1
    rw [show k / 2 - 1 = m / 2 by dsimp [m]; ring]
    dsimp only [φ] at hφ_pos; linarith
  have hint_pos : 0 < ∫ u in (0 : ℝ)..m,
      (chiSquaredPDFReal k (m + u) - chiSquaredPDFReal k (m - u)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi_R.sub hi_L)
      (fun u hu ↦ sub_pos.mpr (hpt_lt u hu)) hm_pos
  rw [intervalIntegral.integral_sub hi_R hi_L, hrefl_R, hrefl_L] at hint_pos
  linarith

private lemma hasDerivAt_logRatio_chiSquared {k ν x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo 0 ν) :
    HasDerivAt (fun y ↦ Real.log (chiSquaredPDFReal k (ν - y) / chiSquaredPDFReal k (ν + y)))
      (((2 - k) * ν + (ν ^ 2 - x ^ 2)) / ((ν - x) * (ν + x))) x := by
  have hev : (fun y ↦ Real.log (chiSquaredPDFReal k (ν - y) / chiSquaredPDFReal k (ν + y)))
      =ᶠ[𝓝 x] fun y ↦ (k / 2 - 1) * (Real.log (ν - y) - Real.log (ν + y)) + y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hmy : 0 < ν - y := sub_pos.mpr hy.2
    have hpy : 0 < ν + y := by linarith [hy.1, hy.2]
    have hden : 0 < (2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2) :=
      mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (half_pos hk))
    change Real.log (chiSquaredPDFReal k (ν - y) / chiSquaredPDFReal k (ν + y)) = _
    rw [chiSquaredPDFReal_eq_exp_div hmy, chiSquaredPDFReal_eq_exp_div hpy,
      div_div_div_cancel_right₀ hden.ne', ← Real.exp_sub, Real.log_exp]
    ring
  have hmx : 0 < ν - x := sub_pos.mpr hx.2
  have hpx : 0 < ν + x := by linarith [hx.1, hx.2]
  have hd_add : HasDerivAt (fun y : ℝ ↦ ν + y) 1 x := by
    simpa only [id_eq, zero_add] using (hasDerivAt_const x ν).fun_add (hasDerivAt_id x)
  have hd_sub : HasDerivAt (fun y : ℝ ↦ ν - y) (-1) x := by
    simpa only [id_eq, zero_sub] using (hasDerivAt_const x ν).fun_sub (hasDerivAt_id x)
  have hd := ((((Real.hasDerivAt_log hmx.ne').comp x hd_sub).fun_sub
    ((Real.hasDerivAt_log hpx.ne').comp x hd_add)).const_mul (k / 2 - 1)).fun_add (hasDerivAt_id x)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hmx.ne', hpx.ne']; ring

/-- For every $k > 0$, the chi-squared distribution $\chi^2(k)$ is truly positively skewed with
mode $\max(k - 2, 0)$. -/
theorem isTrulyPositivelySkewed_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    IsTrulyPositivelySkewed (TauCeti.Probability.chiSquaredMeasure k) (chiSquaredMode k) := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk.le
  have hdom_int : (interior (pMeanDomain (chiSquaredMeasure k))).Nonempty := by
    rw [pMeanDomain_chiSquaredMeasure hk, interior_Ici]; exact ⟨2, by norm_num⟩
  rcases le_or_gt k 2 with hk2 | hk2
  · rw [chiSquaredMode_of_le hk2]
    set f₀ : ℝ → ℝ := fun x ↦ if 0 < x then chiSquaredPDFReal k x else 0
    have hμ : chiSquaredMeasure k = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x) := by
      rw [chiSquaredMeasure_withDensity hk]
      refine withDensity_congr_ae ?_
      have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [h0] with x hx
      dsimp only [f₀]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [chiSquaredPDFReal_of_neg hlt, ite_eq_right (not_lt.mpr hlt.le)]
      · rw [ite_eq_left hgt]
    have hfm : AEMeasurable f₀ volume :=
      (Measurable.ite measurableSet_Ioi (measurable_chiSquaredPDFReal k)
        measurable_const).aemeasurable
    have hanti : StrictAntiOn f₀ (Ioi 0) := fun x hx y hy hxy ↦ by
      dsimp only [f₀]
      rw [ite_eq_left (mem_Ioi.mp hx), ite_eq_left (mem_Ioi.mp hy)]
      exact strictAntiOn_chiSquaredPDFReal hk hk2 hx hy hxy
    exact isTrulyPositivelySkewed_of_strictAntiOn_Ioi hμ hfm
      (fun x hx ↦ ite_eq_right (not_lt.mpr hx))
      (fun x hx ↦ by dsimp only [f₀]; rw [ite_eq_left hx]; exact chiSquaredPDFReal_pos hk hx)
      hanti hdom_int
  · rw [chiSquaredMode_of_ge hk2.le]
    have hcont : ContinuousOn (chiSquaredPDFReal k) (Ioi 0) := by
      rw [funext (chiSquaredPDFReal_eq_gammaPDFReal k)]
      exact continuousOn_gammaPDFReal (k / 2) (1 / 2)
    have hmed := sub_two_lt_pMean_one_chiSquaredMeasure hk2
    refine isTrulyPositivelySkewed_of_atMostOne_critPt_logRatio (C := k - 2) (ν₀ := k - 2)
      (chiSquaredMeasure_withDensity hk) (measurable_chiSquaredPDFReal k).aemeasurable
      (fun x hx ↦ chiSquaredPDFReal_of_nonpos_of_two_lt hk2 hx)
      (fun x hx ↦ chiSquaredPDFReal_pos hk hx)
      hcont (tendsto_chiSquaredPDFReal_nhdsGT_zero hk2) hdom_int hmed hmed
      fun p _ _ _ x₁ hx₁ x₂ hx₂ hd₁ hd₂ ↦ ?_
    set ν := pMean (chiSquaredMeasure k) p
    rw [(hasDerivAt_logRatio_chiSquared hk hx₁).deriv] at hd₁
    rw [(hasDerivAt_logRatio_chiSquared hk hx₂).deriv] at hd₂
    have hden₁ : (ν - x₁) * (ν + x₁) ≠ 0 :=
      mul_ne_zero (sub_pos.mpr hx₁.2).ne' (by linarith [hx₁.1, hx₁.2])
    have hden₂ : (ν - x₂) * (ν + x₂) ≠ 0 :=
      mul_ne_zero (sub_pos.mpr hx₂.2).ne' (by linarith [hx₂.1, hx₂.2])
    rw [div_eq_zero_iff, or_iff_left hden₁] at hd₁
    rw [div_eq_zero_iff, or_iff_left hden₂] at hd₂
    nlinarith [hx₁.1, hx₂.1]

/-- For every integer degree of freedom $k \ge 1$, the chi-squared distribution $\chi^2(k)$ is
truly positively skewed with mode $\max(k - 2, 0)$. -/
theorem isTrulyPositivelySkewed_chiSquaredMeasure_nat {k : ℕ} (hk : 1 ≤ k) :
    IsTrulyPositivelySkewed (TauCeti.Probability.chiSquaredMeasure k) (chiSquaredMode k) :=
  isTrulyPositivelySkewed_chiSquaredMeasure (by exact_mod_cast hk)

end Papers.arxiv_2209_11139

end
