module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2209_11139.LogRatioCriterion
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Papers.arxiv_2209_11139.Properties
import Papers.arxiv_2209_11139.WeakLimits

/-!
# Weibull True Skewness Characterization

Characterizes true skewness for $\mathrm{Weibull}(k, \lambda)$ (`weibullMeasure k lam`) under
standard Lean axioms: sharp threshold $0 < k < \frac{1}{1 - \log 2}$ via binomial-series root
counting (`isTrulyPositivelySkewed_weibullMeasure_iff`) and true non-negative skewness at
$k = \frac{1}{1 - \log 2}$ via uniform CDF convergence
(`isTrulyNonnegativelySkewed_weibullMeasure_critical`).

## Source correspondence

`SkewnessJournalARXIV.tex`: Theorem 2.13 (`\label{Weibull TPS}`,
lines 378–381, 641–748, `\eqref{Weibull mode/median}`, `\eqref{Weibull Rp*}`, `\eqref{Weibull E1}`,
`\eqref{Weibull E2}`) and Section 2.3 boundary limit (`\label{Ss:Weak Limits}`, line 410).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

/-! ### Section 1: Mode, Median, Moment Domain, Scale Reduction, and Non-Negativity -/

/-- Mode of $\mathrm{Weibull}(k, \lambda)$: $0$ for $k \le 1$, and $\lambda ((k - 1)/k)^{1/k}$
for $k > 1$. -/
def weibullMode (k lam : ℝ) : ℝ := if k ≤ 1 then 0 else lam * ((k - 1) / k) ^ (1 / k)

/-- Explicit formula for `weibullMode`. -/
theorem weibullMode_def (k lam : ℝ) :
    weibullMode k lam = if k ≤ 1 then 0 else lam * ((k - 1) / k) ^ (1 / k) := by rfl

private lemma weibullMode_scale (k lam : ℝ) : lam * weibullMode k 1 = weibullMode k lam := by
  unfold weibullMode; split_ifs <;> ring

private lemma weibullCritShape_bounds : 3 < 1 / (1 - Real.log 2) ∧ 1 / (1 - Real.log 2) < 4 :=
  ⟨by rw [lt_div_iff₀ (by linarith [Real.log_two_lt_d9])]; linarith [Real.log_two_gt_d9],
   by rw [div_lt_iff₀ (by linarith [Real.log_two_lt_d9])]; linarith [Real.log_two_lt_d9]⟩

/-- For $0 < k \le 1$ and $\lambda > 0$, `weibullPDFReal k lam` is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_weibullPDFReal {k lam : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) (hlam : 0 < lam) :
    StrictAntiOn (weibullPDFReal k lam) (Ioi 0) := by
  intro x hx y hy hxy; rw [weibullPDFReal_of_pos hk0 hlam hx, weibullPDFReal_of_pos hk0 hlam hy]
  have hux : 0 < x / lam := div_pos hx hlam; have huy : 0 < y / lam := div_pos hy hlam
  have huxy : x / lam < y / lam := div_lt_div_of_pos_right hxy hlam
  have hpow : (y / lam) ^ (k - 1) ≤ (x / lam) ^ (k - 1) := by
    rw [show k - 1 = -(1 - k) by ring, Real.rpow_neg huy.le, Real.rpow_neg hux.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hux _) (Real.rpow_le_rpow hux.le huxy.le (by linarith))
  have hexp : Real.exp (-(y / lam) ^ k) < Real.exp (-(x / lam) ^ k) :=
    Real.exp_lt_exp.mpr (neg_lt_neg (Real.rpow_lt_rpow hux.le huxy hk0))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (div_pos hk0 hlam).le)
    (Real.exp_pos _).le).trans_lt (mul_lt_mul_of_pos_left hexp
      (mul_pos (div_pos hk0 hlam) ((Real.rpow_pos_of_pos huy _).trans_le hpow)))

/-- For $k > 1$ and $\lambda > 0$, `weibullMode k lam` is the unique mode of `weibullPDFReal k lam`
on $(0, \infty)$. -/
theorem isUniqueMode_weibullPDFReal {k lam : ℝ} (hk : 1 < k) (hlam : 0 < lam) :
    IsUniqueMode (weibullPDFReal k lam) (Ioi 0) (weibullMode k lam) := by
  have hk0 : 0 < k := by linarith
  set u₀ := (k - 1) / k; have hu₀ : 0 < u₀ := div_pos (by linarith) hk0
  have hmode : weibullMode k lam = lam * u₀ ^ (1 / k) := by
    rw [weibullMode_def, ite_eq_right (not_le.mpr hk)]
  have hmode_pos : 0 < weibullMode k lam := hmode ▸ mul_pos hlam (Real.rpow_pos_of_pos hu₀ _)
  rw [isUniqueMode_iff]; refine ⟨hmode_pos, fun x hx hne ↦ ?_⟩
  rw [weibullPDFReal_of_pos hk0 hlam hx, weibullPDFReal_of_pos hk0 hlam hmode_pos]
  set u := (x / lam) ^ k; have hux : 0 < x / lam := div_pos hx hlam
  have hu : 0 < u := Real.rpow_pos_of_pos hux k
  have hu_ne : u ≠ u₀ := fun heq ↦ hne <| by
    rw [hmode, ← show x / lam = u₀ ^ (1 / k) by
      rw [← heq, ← Real.rpow_mul hux.le, mul_one_div_cancel hk0.ne', Real.rpow_one],
      mul_div_cancel₀ _ hlam.ne']
  have hterm : ∀ t > 0, t ^ (k - 1) * Real.exp (-t ^ k) =
      Real.exp (u₀ * Real.log (t ^ k) - t ^ k) := fun t ht ↦ by
    have hp : t ^ (k - 1) = (t ^ k) ^ u₀ := by
      dsimp [u₀]; rw [← Real.rpow_mul ht.le, mul_div_cancel₀ _ hk0.ne']
    rw [hp, Real.rpow_def_of_pos (Real.rpow_pos_of_pos ht k), mul_comm _ u₀, ← Real.exp_add,
      sub_eq_add_neg]
  have hm_pow : (weibullMode k lam / lam) ^ k = u₀ := by
    rw [hmode, mul_div_cancel_left₀ _ hlam.ne', ← Real.rpow_mul hu₀.le,
      one_div_mul_cancel hk0.ne', Real.rpow_one]
  rw [mul_assoc, hterm _ hux, mul_assoc, hterm _ (div_pos hmode_pos hlam), hm_pow]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (div_pos hk0 hlam)
  have hlt := Real.add_one_lt_exp (Real.log_ne_zero_of_pos_of_ne_one (div_pos hu hu₀)
    ((div_eq_one_iff_eq hu₀.ne').not.mpr hu_ne))
  rw [Real.exp_log (div_pos hu hu₀), Real.log_div hu.ne' hu₀.ne'] at hlt
  linarith [mul_lt_mul_of_pos_left hlt hu₀, mul_div_cancel₀ u hu₀.ne']

/-- For $k, \lambda > 0$, the $p$-mean domain of $\mathrm{Weibull}(k, \lambda)$ is $[1, \infty)$. -/
theorem pMeanDomain_weibullMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    pMeanDomain (weibullMeasure k lam) = Ici 1 := by
  ext p; rw [mem_pMeanDomain_iff, mem_Ici]; refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
  have hae : (fun x : ℝ ↦ x ^ (p - 1)) =ᵐ[weibullMeasure k lam] fun x : ℝ ↦ |x| ^ (p - 1) := by
    filter_upwards [ae_pos_weibullMeasure k lam] with x hx; rw [abs_of_pos hx]
  exact ((integrable_rpow_weibullMeasure_iff hk hlam (p - 1)).mpr (by linarith)).congr hae

/-- For $k, \lambda > 0$, $\mathrm{Weibull}(k, \lambda)$ has unique median
$\lambda (\log 2)^{1/k}$. -/
theorem hasUniqueMedian_weibullMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    HasUniqueMedian (weibullMeasure k lam) (lam * (Real.log 2) ^ (1 / k)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set m := lam * (Real.log 2) ^ (1 / k)
  have hm_pos : 0 < m := mul_pos hlam (Real.rpow_pos_of_pos hlog2 _)
  have hm_pow : (m / lam) ^ k = Real.log 2 := by
    dsimp [m]; rw [mul_div_cancel_left₀ _ hlam.ne', ← Real.rpow_mul hlog2.le,
      one_div_mul_cancel hk.ne', Real.rpow_one]
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring
  rw [hasUniqueMedian_iff]; refine ⟨?_, fun x hxm ↦ ?_, fun x hmx ↦ ?_⟩
  · rw [cdf_weibullMeasure_eq hk hlam m, ite_eq_right (not_le.mpr hm_pos), hm_pow, hexp]; ring
  · rw [cdf_weibullMeasure_eq hk hlam x]; split_ifs with hx0; · norm_num
    have hlt : (x / lam) ^ k < Real.log 2 := hm_pow ▸ Real.rpow_lt_rpow
      (div_nonneg (not_le.mp hx0).le hlam.le) (div_lt_div_of_pos_right hxm hlam) hk
    linarith [hexp ▸ Real.exp_lt_exp.mpr (neg_lt_neg hlt)]
  · rw [cdf_weibullMeasure_eq hk hlam x, ite_eq_right (not_le.mpr (hm_pos.trans hmx))]
    have hgt : Real.log 2 < (x / lam) ^ k := hm_pow ▸ Real.rpow_lt_rpow
      (div_nonneg hm_pos.le hlam.le) (div_lt_div_of_pos_right hmx hlam) hk
    linarith [hexp ▸ Real.exp_lt_exp.mpr (neg_lt_neg hgt)]

/-- Median ($1$-mean) of $\mathrm{Weibull}(k, \lambda)$ for $k, \lambda > 0$. -/
theorem pMean_one_weibullMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    pMean (weibullMeasure k lam) 1 = lam * (Real.log 2) ^ (1 / k) :=
  pMean_one_eq_of_hasUniqueMedian (hasUniqueMedian_weibullMeasure hk hlam)

/-- For $k, \lambda > 0$, $\nu_0 < \nu_1$ for $\mathrm{Weibull}(k, \lambda)$ iff
$k < \frac{1}{1 - \log 2}$. -/
theorem weibullMode_lt_pMean_one_iff {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    weibullMode k lam < pMean (weibullMeasure k lam) 1 ↔ k < 1 / (1 - Real.log 2) := by
  rw [pMean_one_weibullMeasure hk hlam, weibullMode_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  split_ifs with hk1
  · exact ⟨fun _ ↦ hk1.trans_lt (by linarith [weibullCritShape_bounds.1]),
      fun _ ↦ mul_pos hlam (Real.rpow_pos_of_pos hlog2 _)⟩
  · have hdiv_pos : 0 < (k - 1) / k := div_pos (by linarith [not_le.mp hk1]) hk
    rw [mul_lt_mul_iff_right₀ hlam, Real.rpow_lt_rpow_iff hdiv_pos.le hlog2.le (one_div_pos.mpr hk),
      div_lt_iff₀ hk, lt_div_iff₀ (by linarith [Real.log_two_lt_d9])]
    constructor <;> intro h <;> linarith

/-- For $k, \lambda > 0$, $\mathrm{Weibull}(k, \lambda)$ is never truly negatively skewed on its
$p$-mean domain. -/
theorem not_isTrulyNegativelySkewedOnDomain_weibullMeasure {k lam : ℝ} (hk : 0 < k)
    (hlam : 0 < lam) : ¬ IsTrulyNegativelySkewedOnDomain (weibullMeasure k lam) := by
  have : IsProbabilityMeasure (weibullMeasure k lam) := isProbabilityMeasure_weibullMeasure hk hlam
  exact not_isTrulyNegativelySkewedOnDomain_of_Ioi (L := 0)
    (by rw [compl_Ioi]; exact weibullMeasure_Iic_zero k lam)
    (fun p hp ↦ by rw [pMeanDomain_weibullMeasure hk hlam]; exact hp)
    (fun x hx ↦ by rw [measureReal_Ioi_weibullMeasure hk hlam hx]; exact Real.exp_pos _)

/-- For $k, \lambda > 0$ and any $\nu_0$, $\mathrm{Weibull}(k, \lambda)$ is never truly negatively
skewed. -/
theorem not_isTrulyNegativelySkewed_weibullMeasure {k lam ν₀ : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    ¬ IsTrulyNegativelySkewed (weibullMeasure k lam) ν₀ := fun h ↦
  not_isTrulyNegativelySkewedOnDomain_weibullMeasure hk hlam (isTrulyNegativelySkewed_iff.mp h).1

private lemma map_scale_weibullMeasure_one {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    (weibullMeasure k 1).map (fun x ↦ lam * x + 0) = weibullMeasure k lam := by
  have : IsProbabilityMeasure (weibullMeasure k 1) :=
    isProbabilityMeasure_weibullMeasure hk zero_lt_one
  have : IsProbabilityMeasure (weibullMeasure k lam) := isProbabilityMeasure_weibullMeasure hk hlam
  have hmeas : Measurable (fun x : ℝ ↦ lam * x + 0) := by fun_prop
  have : IsProbabilityMeasure ((weibullMeasure k 1).map (fun x ↦ lam * x + 0)) :=
    Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable |>.mpr inferInstance
  apply Measure.eq_of_cdf; ext y
  rw [cdf_eq_real, Measure.real_def, Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (fun x : ℝ ↦ lam * x + 0) ⁻¹' Iic y = Iic (y / lam) := by
    ext x; simp only [mem_preimage, mem_Iic, add_zero]; rw [le_div_iff₀ hlam, mul_comm]
  rw [hpre, ← Measure.real_def, ← cdf_eq_real, cdf_weibullMeasure_eq hk zero_lt_one,
    cdf_weibullMeasure_eq hk hlam]
  have hle : y / lam ≤ 0 ↔ y ≤ 0 := ⟨fun h ↦ by
    have := mul_nonpos_of_nonneg_of_nonpos hlam.le h; rwa [mul_div_cancel₀ _ hlam.ne'] at this,
    fun h ↦ div_nonpos_of_nonpos_of_nonneg h hlam.le⟩
  by_cases hy : y ≤ 0
  · rw [ite_eq_left (hle.mpr hy), ite_eq_left hy]
  · rw [ite_eq_right (mt hle.mp hy), ite_eq_right hy, div_one]

/-! ### Section 2: Log-Ratio Critical Equation, Binomial Series, and Sign-Rule Root Count -/

/-- Rescaled numerator of the log-density-ratio derivative for $\mathrm{Weibull}(k, 1)$ at $\nu$:
$k (\nu^2 - x^2)\bigl((\nu - x)^{k - 1} + (\nu + x)^{k - 1}\bigr) - 2(k - 1)\nu$. -/
def weibullCritFunc (k ν x : ℝ) : ℝ :=
  k * (ν ^ 2 - x ^ 2) * ((ν - x) ^ (k - 1) + (ν + x) ^ (k - 1)) - 2 * (k - 1) * ν

/-- Explicit formula for `weibullCritFunc`. -/
theorem weibullCritFunc_def (k ν x : ℝ) :
    weibullCritFunc k ν x =
      k * (ν ^ 2 - x ^ 2) * ((ν - x) ^ (k - 1) + (ν + x) ^ (k - 1)) - 2 * (k - 1) * ν := by rfl

/-- On $(0, \nu)$, critical points of $x \mapsto \log(f(\nu - x)/f(\nu + x))$ for the unit-scale
Weibull density $f = \mathrm{weibullPDFReal}(k, 1)$ coincide with zeros of `weibullCritFunc k ν`. -/
theorem deriv_logRatio_weibullPDFReal_eq_zero_iff {k ν x : ℝ} (hk : 0 < k) (hν : 0 < ν)
    (hx : x ∈ Ioo 0 ν) :
    deriv (fun y ↦ Real.log (weibullPDFReal k 1 (ν - y) / weibullPDFReal k 1 (ν + y))) x = 0 ↔
      weibullCritFunc k ν x = 0 := by
  set R₀ : ℝ → ℝ := fun y ↦
    (k - 1) * (Real.log (ν - y) - Real.log (ν + y)) - (ν - y) ^ k + (ν + y) ^ k
  have heq : (fun y ↦ Real.log (weibullPDFReal k 1 (ν - y) / weibullPDFReal k 1 (ν + y)))
      =ᶠ[𝓝 x] R₀ := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hsub : 0 < ν - y := sub_pos.mpr hy.2; have hadd : 0 < ν + y := by linarith [hy.1]
    rw [weibullPDFReal_of_pos hk zero_lt_one hsub, weibullPDFReal_of_pos hk zero_lt_one hadd]
    simp only [div_one]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (mul_pos hk (Real.rpow_pos_of_pos hsub _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos hk (Real.rpow_pos_of_pos hadd _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hk.ne' (Real.rpow_pos_of_pos hsub _).ne',
      Real.log_mul hk.ne' (Real.rpow_pos_of_pos hadd _).ne',
      Real.log_rpow hsub, Real.log_rpow hadd, Real.log_exp, Real.log_exp]
    dsimp [R₀]; ring
  have hsub_x : 0 < ν - x := sub_pos.mpr hx.2; have hadd_x : 0 < ν + x := by linarith [hx.1]
  have hd_sub : HasDerivAt (fun y : ℝ ↦ ν - y) (-1) x :=
    ((hasDerivAt_const x ν).sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have hd_add : HasDerivAt (fun y : ℝ ↦ ν + y) 1 x :=
    ((hasDerivAt_const x ν).add (hasDerivAt_id' x)).congr_deriv (by ring)
  have hdR₀ : HasDerivAt R₀ ((k - 1) * (-1 / (ν - x) - 1 / (ν + x)) -
      (-k * (ν - x) ^ (k - 1)) + k * (ν + x) ^ (k - 1)) x :=
    ((((hd_sub.log hsub_x.ne').sub (hd_add.log hadd_x.ne')).const_mul (k - 1)).sub
      ((hd_sub.rpow_const (Or.inl hsub_x.ne')).congr_deriv (by ring))).add
      ((hd_add.rpow_const (Or.inl hadd_x.ne')).congr_deriv (by ring))
  have hsq_pos : 0 < ν ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [heq.deriv_eq, hdR₀.deriv]
  have hident : (k - 1) * (-1 / (ν - x) - 1 / (ν + x)) - (-k * (ν - x) ^ (k - 1)) +
      k * (ν + x) ^ (k - 1) = weibullCritFunc k ν x / (ν ^ 2 - x ^ 2) := by
    rw [weibullCritFunc_def, show ν ^ 2 - x ^ 2 = (ν - x) * (ν + x) by ring]
    have : ν - x ≠ 0 := hsub_x.ne'; have : ν + x ≠ 0 := hadd_x.ne'; field_simp; ring
  rw [hident, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hsq_pos.ne', fun h ↦ Or.inl h⟩

private lemma real_choose_eq_prod_div (a : ℝ) (n : ℕ) :
    Ring.choose a n = (∏ j ∈ Finset.range n, (a - j)) / (n.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ← descPochhammer_eval_eq_ascPochhammer,
    descPochhammer_eval_eq_prod_range, inv_mul_eq_div]

private lemma prod_range_succ_sub (a : ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), (a - (j : ℝ)) = a * ∏ j ∈ Finset.range n, (a - 1 - (j : ℝ)) := by
  rw [Finset.prod_range_succ', Finset.prod_congr rfl fun x _ ↦
    (by push_cast; ring : a - ((x + 1 : ℕ) : ℝ) = a - 1 - (x : ℝ))]; simp [mul_comm]

private def weibullBinomDiff (k : ℝ) (m : ℕ) : ℝ :=
  Ring.choose (k - 1) (2 * (m + 1)) - Ring.choose (k - 1) (2 * m)

private lemma weibullBinomDiff_eq (k : ℝ) (m : ℕ) :
    weibullBinomDiff k m = ((∏ j ∈ Finset.range (2 * m + 1), (k - j)) *
      (k - 4 * (m : ℝ) - 3)) / ((2 * m + 2).factorial : ℝ) := by
  unfold weibullBinomDiff
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, real_choose_eq_prod_div, real_choose_eq_prod_div,
    Finset.prod_range_succ, Finset.prod_range_succ, prod_range_succ_sub k (2 * m),
    Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)]
  have : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have : ((2 * m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- Product formula for consecutive even generalized binomial coefficients
$\binom{k - 1}{2n} - \binom{k - 1}{2n - 2}$ for $n \ge 1$. -/
theorem choose_even_sub_choose_even_pred (k : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Ring.choose (k - 1) (2 * n) - Ring.choose (k - 1) (2 * n - 2) =
      ((∏ j ∈ Finset.range (2 * n - 1), (k - j)) * (k + 1 - 4 * (n : ℝ))) /
        ((2 * n).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) - 2 = 2 * m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show k + 1 - 4 * ((m + 1 : ℕ) : ℝ) = k - 4 * (m : ℝ) - 3 by push_cast; ring]
  simpa [weibullBinomDiff, show 2 * (m + 1) = 2 * m + 2 by omega] using weibullBinomDiff_eq k m

private lemma hasSum_binomial_real (a : ℝ) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun j : ℕ ↦ Ring.choose a j * u ^ j) ((1 + u) ^ a) := by
  have hmem : u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr hu
  have h := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a).hasSum hmem
  rw [zero_add] at h
  exact h.congr_fun fun _ ↦ by
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]

private lemma summable_choose_even_pow (a : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ Ring.choose a (2 * n) * z ^ n) := by
  set u := Real.sqrt |z|
  have hu : |u| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (abs_nonneg z) hz
  refine Summable.of_norm_bounded ((hasSum_binomial_real a hu).summable.norm.comp_injective
    fun _ _ h ↦ Nat.mul_left_cancel zero_lt_two h) fun n ↦ ?_
  dsimp [Function.comp]
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _), pow_mul,
    Real.sq_sqrt (abs_nonneg z)]

private lemma summable_weibullBinomDiff_pow (k : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun m : ℕ ↦ weibullBinomDiff k m * z ^ (m + 1)) := by
  have hs := summable_choose_even_pow (k - 1) hz
  have hs0 : Summable (fun m : ℕ ↦ Ring.choose (k - 1) (2 * m) * z ^ (m + 1)) :=
    (hs.mul_left z).congr fun _ ↦ by rw [pow_succ]; ring
  exact (((summable_nat_add_iff 1).mpr hs).sub hs0).congr fun _ ↦ by
    simp [weibullBinomDiff, sub_mul]

private def weibullPhi (k z : ℝ) : ℝ :=
  (1 - z) * ((1 - Real.sqrt z) ^ (k - 1) + (1 + Real.sqrt z) ^ (k - 1))

private lemma weibullPhi_eq_tsum {k z : ℝ} (hz : z ∈ Ico 0 1) :
    weibullPhi k z = 2 + 2 * ∑' m : ℕ, weibullBinomDiff k m * z ^ (m + 1) := by
  set u := Real.sqrt z; have hu_sq : u ^ 2 = z := Real.sq_sqrt hz.1
  have hu_lt : |u| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg z), ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hz.1 hz.2
  have hs_pos := hasSum_binomial_real (k - 1) hu_lt
  have hs_neg := hasSum_binomial_real (k - 1) (show |-u| < 1 by rwa [abs_neg])
  rw [show 1 + -u = 1 - u by ring] at hs_neg
  have hs_add := hs_pos.add hs_neg
  have heven_sum : Summable (fun n : ℕ ↦ Ring.choose (k - 1) (2 * n) * u ^ (2 * n) +
      Ring.choose (k - 1) (2 * n) * (-u) ^ (2 * n)) :=
    hs_add.summable.comp_injective fun _ _ h ↦ Nat.mul_left_cancel zero_lt_two h
  have hodd_sum : Summable (fun n : ℕ ↦ Ring.choose (k - 1) (2 * n + 1) * u ^ (2 * n + 1) +
      Ring.choose (k - 1) (2 * n + 1) * (-u) ^ (2 * n + 1)) :=
    hs_add.summable.comp_injective fun _ _ h ↦ by omega
  have hpair_eq : (1 - u) ^ (k - 1) + (1 + u) ^ (k - 1) =
      2 * ∑' n : ℕ, Ring.choose (k - 1) (2 * n) * z ^ n := by
    rw [add_comm, ← hs_add.tsum_eq, ← tsum_even_add_odd heven_sum hodd_sum]
    have ht : ∀ n : ℕ, Ring.choose (k - 1) (2 * n + 1) * u ^ (2 * n + 1) +
        Ring.choose (k - 1) (2 * n + 1) * (-u) ^ (2 * n + 1) = 0 :=
      fun n ↦ by rw [Odd.neg_pow ⟨n, rfl⟩]; ring
    simp only [ht, tsum_zero, add_zero]; rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [Even.neg_pow ⟨n, by ring⟩, pow_mul, hu_sq]; ring
  have hs_z := summable_choose_even_pow (k - 1) (by rw [abs_of_nonneg hz.1]; exact hz.2)
  have hs_shift : Summable (fun m : ℕ ↦ Ring.choose (k - 1) (2 * (m + 1)) * z ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hs_z
  have hs_mul : Summable (fun m : ℕ ↦ Ring.choose (k - 1) (2 * m) * z ^ (m + 1)) :=
    (hs_z.mul_left z).congr fun _ ↦ by rw [pow_succ]; ring
  have h0 := hs_z.tsum_eq_zero_add
  simp only [mul_zero, Ring.choose_zero_right, pow_zero, mul_one] at h0
  have hmul_z : z * (∑' n : ℕ, Ring.choose (k - 1) (2 * n) * z ^ n) =
      ∑' m : ℕ, Ring.choose (k - 1) (2 * m) * z ^ (m + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by rw [pow_succ]; ring
  have htelesc : (1 - z) * (∑' n : ℕ, Ring.choose (k - 1) (2 * n) * z ^ n) =
      1 + ∑' m : ℕ, weibullBinomDiff k m * z ^ (m + 1) := by
    rw [sub_mul, one_mul, hmul_z, h0, add_sub_assoc, ← hs_shift.tsum_sub hs_mul]
    exact congrArg (1 + ·) (tsum_congr fun _ ↦ by simp [weibullBinomDiff, sub_mul])
  unfold weibullPhi; rw [hpair_eq]
  rw [show (1 - z) * (2 * ∑' n : ℕ, Ring.choose (k - 1) (2 * n) * z ^ n) =
    2 * ((1 - z) * ∑' n : ℕ, Ring.choose (k - 1) (2 * n) * z ^ n) by ring, htelesc]; ring

private lemma weibullCritFunc_eq_weibullPhi {k ν x : ℝ} (hν : 0 < ν) (hx : x ∈ Ico 0 ν) :
    weibullCritFunc k ν x = ν * (k * ν ^ k * weibullPhi k ((x / ν) ^ 2) - 2 * (k - 1)) := by
  set u := x / ν; have hu_nn : 0 ≤ u := div_nonneg hx.1 hν.le
  have hu_lt : u < 1 := (div_lt_one hν).mpr hx.2
  have h1 : (ν - x) ^ (k - 1) = ν ^ (k - 1) * (1 - u) ^ (k - 1) := by
    rw [show ν - x = ν * (1 - u) by dsimp [u]; field_simp, Real.mul_rpow hν.le (by linarith)]
  have h2 : (ν + x) ^ (k - 1) = ν ^ (k - 1) * (1 + u) ^ (k - 1) := by
    rw [show ν + x = ν * (1 + u) by dsimp [u]; field_simp, Real.mul_rpow hν.le (by linarith)]
  have hpow : ν ^ 2 * ν ^ (k - 1) = ν * ν ^ k := by
    rw [← Real.rpow_two, ← Real.rpow_add hν, show (2 : ℝ) + (k - 1) = 1 + k by ring,
      Real.rpow_add hν, Real.rpow_one]
  rw [weibullCritFunc_def, weibullPhi, Real.sqrt_sq hu_nn,
    show ν ^ 2 - x ^ 2 = ν ^ 2 * (1 - u ^ 2) by dsimp [u]; field_simp, h1, h2]
  linear_combination k * (1 - u ^ 2) * ((1 - u) ^ (k - 1) + (1 + u) ^ (k - 1)) * hpow

/-- Binomial series expansion of `weibullCritFunc k ν x` on $[0, \nu)$ for $\nu > 0$. -/
theorem weibullCritFunc_eq_tsum {k ν x : ℝ} (hν : 0 < ν) (hx : x ∈ Ico 0 ν) :
    weibullCritFunc k ν x =
      2 * k * (∑' n : ℕ, (Ring.choose (k - 1) (2 * (n + 1)) - Ring.choose (k - 1) (2 * n)) *
        ν ^ (k - 2 * (n : ℝ) - 1) * x ^ (2 * (n + 1))) + 2 * ν * (k * ν ^ k - k + 1) := by
  have hz : (x / ν) ^ 2 ∈ Ico 0 1 :=
    ⟨sq_nonneg _, by nlinarith [div_nonneg hx.1 hν.le, (div_lt_one hν).mpr hx.2]⟩
  rw [weibullCritFunc_eq_weibullPhi hν hx, weibullPhi_eq_tsum hz]
  set S := ∑' n : ℕ, weibullBinomDiff k n * ((x / ν) ^ 2) ^ (n + 1)
  have htsum : ν * (k * ν ^ k * S) =
      k * ∑' n : ℕ, (Ring.choose (k - 1) (2 * (n + 1)) - Ring.choose (k - 1) (2 * n)) *
        ν ^ (k - 2 * (n : ℝ) - 1) * x ^ (2 * (n + 1)) := by
    dsimp [S]; rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hpow_ν : ν * ν ^ k / ν ^ (2 * (n + 1)) = ν ^ (k - 2 * (n : ℝ) - 1) := by
      rw [show ν * ν ^ k = ν ^ (k + 1) by rw [Real.rpow_add hν, Real.rpow_one, mul_comm],
        ← Real.rpow_natCast ν (2 * (n + 1)), ← Real.rpow_sub hν]
      congr 1; push_cast; ring
    rw [← pow_mul, div_pow, weibullBinomDiff, ← hpow_ν]; ring
  rw [show ν * (k * ν ^ k * (2 + 2 * S) - 2 * (k - 1)) =
    2 * (ν * (k * ν ^ k * S)) + 2 * ν * (k * ν ^ k - k + 1) by ring, htsum]; ring

/-! #### Coefficient signs, convexity, and single-root uniqueness of `weibullPhi` -/

private lemma prod_range_add_sub (a : ℝ) (d m : ℕ) :
    ∏ j ∈ Finset.range (d + m), (a - (j : ℝ)) =
      (∏ j ∈ Finset.range d, (a - (j : ℝ))) * ∏ j ∈ Finset.range m, (a - (d : ℝ) - (j : ℝ)) := by
  rw [Finset.prod_range_add]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring)

private lemma prod_range_even_pos {a : ℝ} (ha : a < 0) (l : ℕ) :
    0 < ∏ j ∈ Finset.range (2 * l), (a - (j : ℝ)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
    exact mul_pos ih (mul_pos_of_neg_of_neg (by linarith) (by push_cast; linarith))

private lemma weibullBinomDiff_zero (k : ℝ) : weibullBinomDiff k 0 = k * (k - 3) / 2 := by
  rw [weibullBinomDiff_eq]; norm_num

private lemma weibullBinomDiff_one (k : ℝ) :
    weibullBinomDiff k 1 = k * (k - 1) * (k - 2) * (k - 7) / 24 := by
  simp only [weibullBinomDiff_eq, show (2 * 1 + 2).factorial = 24 from rfl, Finset.prod_range_succ,
    Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma weibullBinomDiff_nonpos_of_Icc_two_three {k : ℝ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    (m : ℕ) : weibullBinomDiff k m ≤ 0 := by
  rw [weibullBinomDiff_eq]
  have hprod : 0 ≤ ∏ j ∈ Finset.range (2 * m + 1), (k - (j : ℝ)) := by
    rcases m with _ | l
    · simp; linarith
    · rw [show 2 * (l + 1) + 1 = 3 + 2 * l by omega, prod_range_add_sub]
      have h3 : 0 ≤ ∏ j ∈ Finset.range 3, (k - (j : ℝ)) := Finset.prod_nonneg fun j hj ↦
        sub_nonneg.mpr <| le_trans (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj))
          hk2
      refine mul_nonneg h3 ?_
      rcases lt_or_eq_of_le hk3 with hk_lt | rfl
      · exact (prod_range_even_pos (by push_cast; linarith) l).le
      · rcases l with _ | l'; · simp
        rw [Nat.mul_succ, prod_range_succ_sub]; simp
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hprod (by linarith))
    (by positivity)

private lemma weibullBinomDiff_pos_of_Ioo {k : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hk_lo : ((2 * r - 1 : ℕ) : ℝ) < k) (hk_hi : k < ((2 * r : ℕ) : ℝ)) (l : ℕ) :
    0 < weibullBinomDiff k (l + r) := by
  rw [weibullBinomDiff_eq, show 2 * (l + r) + 1 = 2 * r + (2 * l + 1) by omega,
    prod_range_add_sub, Finset.prod_range_succ _ (2 * l), mul_assoc, mul_assoc]
  have hpre : 0 < ∏ j ∈ Finset.range (2 * r), (k - (j : ℝ)) :=
    Finset.prod_pos fun j hj ↦ sub_pos.mpr <| lt_of_le_of_lt
      (by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ 2 * r - 1)) hk_lo
  have hev : 0 < ∏ j ∈ Finset.range (2 * l), (k - ↑(2 * r) - (j : ℝ)) :=
    prod_range_even_pos (sub_neg.mpr hk_hi) l
  have hneg : 0 < (k - ↑(2 * r) - ↑(2 * l)) * (k - 4 * ↑(l + r) - 3) :=
    mul_pos_of_neg_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) (2 * l)])
      (by push_cast at hk_hi ⊢; linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) r])
  exact div_pos (mul_pos hpre (mul_pos hev hneg)) (by positivity)

private lemma tsum_lt_tsum_of_le_of_lt {f g : ℕ → ℝ} {i : ℕ} (hf : Summable f) (hg : Summable g)
    (hle : ∀ n, f n ≤ g n) (hlt : f i < g i) : ∑' n, f n < ∑' n, g n := by
  have hpos := lt_of_lt_of_le (sub_pos.mpr hlt)
    ((hg.sub hf).le_tsum i fun j _ ↦ sub_nonneg.mpr (hle j))
  rw [hg.tsum_sub hf] at hpos; linarith

private lemma strictConvexOn_affine_add_tsum_pow (α β : ℝ) {c : ℕ → ℝ}
    (hc : ∀ l, 0 < c l) (hsum : ∀ z ∈ Ico (0 : ℝ) 1, Summable fun l ↦ c l * z ^ (l + 2)) :
    StrictConvexOn ℝ (Ico 0 1) (fun z ↦ α + β * z + ∑' l : ℕ, c l * z ^ (l + 2)) := by
  refine ⟨convex_Ico 0 1, fun x hx y hy hxy p q hp hq hpq ↦ ?_⟩; simp only [smul_eq_mul]
  have hxy_mem : p * x + q * y ∈ Ico (0 : ℝ) 1 := (convex_Ico 0 1) hx hy hp.le hq.le hpq
  have hterm : ∀ l : ℕ,
      c l * (p * x + q * y) ^ (l + 2) < p * (c l * x ^ (l + 2)) + q * (c l * y ^ (l + 2)) := by
    intro l; have hpow := (strictConvexOn_pow (n := l + 2) (by omega)).2 hx.1 hy.1 hxy hp hq hpq
    simp only [smul_eq_mul] at hpow; linarith [mul_lt_mul_of_pos_left hpow (hc l)]
  have htsum := tsum_lt_tsum_of_le_of_lt (hsum _ hxy_mem)
    (((hsum x hx).mul_left p).add ((hsum y hy).mul_left q)) (fun l ↦ (hterm l).le) (hterm 0)
  rw [Summable.tsum_add ((hsum x hx).mul_left p) ((hsum y hy).mul_left q),
    tsum_mul_left, tsum_mul_left] at htsum
  linarith [show p * (α + β * x) + q * (α + β * y) = α + β * (p * x + q * y) by
    linear_combination α * hpq]

private lemma strictAntiOn_weibullPhi_of_Icc_two_three {k : ℝ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) :
    StrictAntiOn (weibullPhi k) (Ico 0 1) := by
  intro x hx y hy hxy; rw [weibullPhi_eq_tsum hx, weibullPhi_eq_tsum hy]
  have hle : ∀ m : ℕ, weibullBinomDiff k m * y ^ (m + 1) ≤ weibullBinomDiff k m * x ^ (m + 1) :=
    fun m ↦ mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx.1 hxy.le (m + 1))
      (weibullBinomDiff_nonpos_of_Icc_two_three hk2 hk3 m)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, weibullBinomDiff k i < 0 := by
    rcases lt_or_eq_of_le hk3 with hk_lt | rfl
    · refine ⟨0, ?_⟩; rw [weibullBinomDiff_zero]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) zero_lt_two
    · refine ⟨1, ?_⟩; rw [weibullBinomDiff_one]; norm_num
  have hlt := mul_lt_mul_of_neg_left (pow_lt_pow_left₀ hxy hx.1 (Nat.succ_ne_zero i)) hi
  have htsum := tsum_lt_tsum_of_le_of_lt
    (summable_weibullBinomDiff_pow k (by rw [abs_of_nonneg hy.1]; exact hy.2))
    (summable_weibullBinomDiff_pow k (by rw [abs_of_nonneg hx.1]; exact hx.2)) hle hlt
  linarith

private lemma strictConvexOn_weibullPhi_of_Ioo_one_two {k : ℝ} (hk1 : 1 < k) (hk2 : k < 2) :
    StrictConvexOn ℝ (Ico 0 1) (weibullPhi k) := by
  refine (strictConvexOn_affine_add_tsum_pow 2 (2 * weibullBinomDiff k 0)
    (fun l ↦ mul_pos zero_lt_two (weibullBinomDiff_pos_of_Ioo (r := 1) le_rfl
      (by norm_num; exact hk1) (by norm_num; exact hk2) l)) ?_).congr fun z hz ↦ ?_
  · intro z hz
    exact (((summable_nat_add_iff 1).mpr
      (summable_weibullBinomDiff_pow k (by rw [abs_of_nonneg hz.1]; exact hz.2))).mul_left 2).congr
      fun _ ↦ by ring
  · rw [weibullPhi_eq_tsum hz]
    have hs := summable_weibullBinomDiff_pow k (by rw [abs_of_nonneg hz.1]; exact hz.2)
    rw [hs.tsum_eq_zero_add, pow_one, mul_add, ← tsum_mul_left,
      tsum_congr fun l ↦ (by ring : 2 * (weibullBinomDiff k (l + 1) * z ^ (l + 1 + 1)) =
        2 * weibullBinomDiff k (l + 1) * z ^ (l + 2))]
    ring

private lemma strictConvexOn_div_sq_weibullPhi_of_Ioo_three_four {k c : ℝ} (hk3 : 3 < k)
    (hk4 : k < 4) (hc2 : c < 2) :
    StrictConvexOn ℝ (Ioo 0 1) (fun z ↦ (weibullPhi k z - c) / z ^ 2) := by
  have htail_sc : StrictConvexOn ℝ (Ioo 0 1) (fun z ↦ 2 * weibullBinomDiff k 1 +
      2 * weibullBinomDiff k 2 * z + ∑' r : ℕ, (2 * weibullBinomDiff k (r + 3)) * z ^ (r + 2)) := by
    refine (strictConvexOn_affine_add_tsum_pow _ _
      (fun r ↦ mul_pos zero_lt_two (weibullBinomDiff_pos_of_Ioo (r := 2) (by omega)
        (by norm_num; exact hk3) (by norm_num; exact hk4) (r + 1)))
      ?_).subset Ioo_subset_Ico_self (convex_Ioo 0 1)
    intro z hz
    have hs := (summable_nat_add_iff 3).mpr
      (summable_weibullBinomDiff_pow k (by rw [abs_of_nonneg hz.1]; exact hz.2))
    refine (hs.mul_left (2 * (z ^ 2)⁻¹)).congr fun r ↦ ?_
    by_cases hz0 : z = 0; · subst hz0; simp [zero_pow]
    rw [show z ^ (r + 3 + 1) = z ^ 2 * z ^ (r + 2) by ring]; field_simp [hz0]
  have hb0_pos : 0 ≤ 2 * weibullBinomDiff k 0 := by
    rw [weibullBinomDiff_zero]
    exact mul_nonneg zero_le_two (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two)
  have hzm2 := ((strictConvexOn_zpow (m := -2) (by decide) (by decide)).subset
    Ioo_subset_Ioi_self (convex_Ioo 0 1)).convexOn.smul (by linarith : 0 ≤ 2 - c)
  have hzm1 := ((strictConvexOn_zpow (m := -1) (by decide) (by decide)).subset
    Ioo_subset_Ioi_self (convex_Ioo 0 1)).convexOn.smul hb0_pos
  refine ((hzm2.add hzm1).add_strictConvexOn htail_sc).congr fun z hz ↦ ?_
  have hz0 : z ≠ 0 := hz.1.ne'
  have hs0 := summable_weibullBinomDiff_pow k (by rw [abs_of_nonneg hz.1.le]; exact hz.2)
  have hs1 := (summable_nat_add_iff 1).mpr hs0; have hs2 := (summable_nat_add_iff 2).mpr hs0
  have hpeel : (∑' m : ℕ, weibullBinomDiff k m * z ^ (m + 1)) =
      weibullBinomDiff k 0 * z + weibullBinomDiff k 1 * z ^ 2 + weibullBinomDiff k 2 * z ^ 3 +
        z ^ 2 * ∑' r : ℕ, weibullBinomDiff k (r + 3) * z ^ (r + 2) := by
    rw [hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add, ← tsum_mul_left,
      tsum_congr fun r ↦ (by ring : weibullBinomDiff k (r + 1 + 1 + 1) * z ^ (r + 1 + 1 + 1 + 1) =
        z ^ 2 * (weibullBinomDiff k (r + 3) * z ^ (r + 2)))]
    ring
  rw [weibullPhi_eq_tsum ⟨hz.1.le, hz.2⟩, hpeel]; dsimp [smul_eq_mul]
  rw [show (∑' r : ℕ, 2 * weibullBinomDiff k (r + 3) * z ^ (r + 2)) =
    2 * ∑' r : ℕ, weibullBinomDiff k (r + 3) * z ^ (r + 2) by
      rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring]
  simp only [zpow_neg, zpow_one, zpow_two]; field_simp [hz0]; ring

private lemma tendsto_weibullPhi_nhdsLT_one {k : ℝ} (hk1 : 1 < k) :
    Tendsto (weibullPhi k) (𝓝[<] 1) (𝓝 0) := by
  unfold weibullPhi
  have hc : ContinuousAt (fun z : ℝ ↦
      (1 - z) * ((1 - Real.sqrt z) ^ (k - 1) + (1 + Real.sqrt z) ^ (k - 1))) 1 :=
    (continuousAt_const.sub continuousAt_id).mul
      (((continuousAt_const.sub Real.continuous_sqrt.continuousAt).rpow_const
        (Or.inr (by linarith))).add
        ((continuousAt_const.add Real.continuous_sqrt.continuousAt).rpow_const
          (Or.inr (by linarith))))
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma no_two_zeros_of_strictConvexOn {g : ℝ → ℝ} (hconv : StrictConvexOn ℝ (Ioo 0 1) g)
    {L : ℝ} (hL : L < 0) (htend : Tendsto g (𝓝[<] 1) (𝓝 L)) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Ioo 0 1) (hz₂ : z₂ ∈ Ioo 0 1) (hg₁ : g z₁ = 0) (hg₂ : g z₂ = 0) :
    z₁ = z₂ := by
  by_contra hne
  wlog hlt : z₁ < z₂ generalizing z₁ z₂
  · exact this hz₂ hz₁ hg₂ hg₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨z₃, hz₃, hg₃_neg⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hz₂.2)).and ((tendsto_order.mp htend).2 0 hL)).exists
  set p := (z₃ - z₂) / (z₃ - z₁); set q := (z₂ - z₁) / (z₃ - z₁)
  have hden : 0 < z₃ - z₁ := by linarith [hz₃.1]
  have hp : 0 < p := div_pos (by linarith [hz₃.1]) hden
  have hq : 0 < q := div_pos (by linarith) hden
  have hpq : p + q = 1 := by dsimp [p, q]; field_simp [hden.ne']; ring
  have hcomb : p * z₁ + q * z₃ = z₂ := by dsimp [p, q]; field_simp [hden.ne']; ring
  have hineq := hconv.2 hz₁ ⟨hz₁.1.trans (hlt.trans hz₃.1), hz₃.2⟩ (by linarith [hz₃.1]) hp hq hpq
  simp only [smul_eq_mul, hcomb, hg₁, hg₂, mul_zero, zero_add] at hineq
  linarith [mul_neg_of_pos_of_neg hq hg₃_neg]

private lemma weibullCritFunc_inj_of_gt_mode {k ν : ℝ} (hk1 : 1 < k)
    (hk_crit : k < 1 / (1 - Real.log 2)) (hν_mode : weibullMode k 1 < ν)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo 0 ν) (hx₂ : x₂ ∈ Ioo 0 ν)
    (heq₁ : weibullCritFunc k ν x₁ = 0) (heq₂ : weibullCritFunc k ν x₂ = 0) : x₁ = x₂ := by
  have hk0 : 0 < k := by linarith
  have hν : 0 < ν := lt_trans (by
    rw [weibullMode_def, ite_eq_right (not_le.mpr hk1), one_mul]
    exact Real.rpow_pos_of_pos (div_pos (by linarith) hk0) _) hν_mode
  set c := 2 * (k - 1) / (k * ν ^ k)
  have hc0 : 0 < c := div_pos (by linarith) (mul_pos hk0 (Real.rpow_pos_of_pos hν k))
  have hc2 : c < 2 := by
    rw [weibullMode_def, ite_eq_right (not_le.mpr hk1), one_mul] at hν_mode
    have hpow := Real.rpow_lt_rpow
      (Real.rpow_nonneg (div_nonneg (by linarith) hk0.le) _) hν_mode hk0
    rw [← Real.rpow_mul (div_nonneg (by linarith) hk0.le), one_div_mul_cancel hk0.ne',
      Real.rpow_one, div_lt_iff₀ hk0] at hpow
    dsimp [c]; rw [div_lt_iff₀ (mul_pos hk0 (Real.rpow_pos_of_pos hν k))]; linarith
  have hphi_eq : ∀ x ∈ Ioo 0 ν, weibullCritFunc k ν x = 0 → weibullPhi k ((x / ν) ^ 2) = c := by
    intro x hx h0; rw [weibullCritFunc_eq_weibullPhi hν ⟨hx.1.le, hx.2⟩, mul_eq_zero] at h0
    dsimp [c]; rw [eq_div_iff (mul_pos hk0 (Real.rpow_pos_of_pos hν k)).ne']
    linarith [h0.resolve_left hν.ne']
  have hz_mem : ∀ x ∈ Ioo 0 ν, (x / ν) ^ 2 ∈ Ioo 0 1 := fun x hx ↦
    ⟨sq_pos_of_pos (div_pos hx.1 hν), by nlinarith [div_pos hx.1 hν, (div_lt_one hν).mpr hx.2]⟩
  have hz₁ := hz_mem x₁ hx₁; have hz₂ := hz_mem x₂ hx₂
  have hp₁ := hphi_eq x₁ hx₁ heq₁; have hp₂ := hphi_eq x₂ hx₂ heq₂
  have hz_eq : (x₁ / ν) ^ 2 = (x₂ / ν) ^ 2 := by
    rcases lt_or_ge k 2 with hk2 | hk2
    · have hsc : StrictConvexOn ℝ (Ioo 0 1) (fun z ↦ weibullPhi k z - c) :=
        (((strictConvexOn_weibullPhi_of_Ioo_one_two hk1 hk2).subset
          Ioo_subset_Ico_self (convex_Ioo 0 1)).add_const (-c)).congr fun _ _ ↦ sub_eq_add_neg _ _
      have ht : Tendsto (fun z ↦ weibullPhi k z - c) (𝓝[<] 1) (𝓝 (-c)) := by
        rw [show (-c : ℝ) = 0 - c by ring]
        exact (tendsto_weibullPhi_nhdsLT_one hk1).sub tendsto_const_nhds
      exact no_two_zeros_of_strictConvexOn hsc (by linarith) ht hz₁ hz₂
        (sub_eq_zero.mpr hp₁) (sub_eq_zero.mpr hp₂)
    · rcases le_or_gt k 3 with hk3 | hk3
      · exact (strictAntiOn_weibullPhi_of_Icc_two_three hk2 hk3).injOn
          ⟨hz₁.1.le, hz₁.2⟩ ⟨hz₂.1.le, hz₂.2⟩ (hp₁.trans hp₂.symm)
      · have hden : Tendsto (fun z : ℝ ↦ z ^ 2) (𝓝[<] 1) (𝓝 1) := by
          simpa using ((continuous_pow 2).continuousAt.tendsto (x := (1 : ℝ))).mono_left
            nhdsWithin_le_nhds
        have ht : Tendsto (fun z ↦ (weibullPhi k z - c) / z ^ 2) (𝓝[<] 1) (𝓝 (-c)) := by
          rw [show (-c : ℝ) = (0 - c) / 1 by ring]
          exact ((tendsto_weibullPhi_nhdsLT_one hk1).sub tendsto_const_nhds).div hden one_ne_zero
        exact no_two_zeros_of_strictConvexOn
          (strictConvexOn_div_sq_weibullPhi_of_Ioo_three_four hk3
            (hk_crit.trans weibullCritShape_bounds.2) hc2) (by linarith) ht hz₁ hz₂
          (by rw [hp₁, sub_self, zero_div]) (by rw [hp₂, sub_self, zero_div])
  have hsqrt_eq := congrArg Real.sqrt hz_eq
  rwa [Real.sqrt_sq (div_nonneg hx₁.1.le hν.le), Real.sqrt_sq (div_nonneg hx₂.1.le hν.le),
    div_left_inj₀ hν.ne'] at hsqrt_eq

/-! ### Section 3: Main Characterization and Critical-Shape Boundary Limit -/

private lemma isTrulyPositivelySkewed_weibullMeasure_one {k : ℝ} (hk : 0 < k)
    (hk_crit : k < 1 / (1 - Real.log 2)) :
    IsTrulyPositivelySkewed (weibullMeasure k 1) (weibullMode k 1) := by
  have : IsProbabilityMeasure (weibullMeasure k 1) :=
    isProbabilityMeasure_weibullMeasure hk zero_lt_one
  have hμ : weibullMeasure k 1 = volume.withDensity fun x ↦ ENNReal.ofReal (weibullPDFReal k 1 x) :=
    by rw [weibullMeasure_def]; congr 1; ext x; exact weibullPDF_eq_ofReal k 1 x
  have hfm : AEMeasurable (weibullPDFReal k 1) := (measurable_weibullPDFReal k 1).aemeasurable
  have hf_out : ∀ x ≤ 0, weibullPDFReal k 1 x = 0 := fun x hx ↦ weibullPDFReal_of_nonpos hx k 1
  have hf_pos : ∀ x > 0, 0 < weibullPDFReal k 1 x :=
    fun x hx ↦ (weibullPDFReal_pos_iff hk zero_lt_one).mpr hx
  have hdom_int : (interior (pMeanDomain (weibullMeasure k 1))).Nonempty := by
    rw [pMeanDomain_weibullMeasure hk zero_lt_one, interior_Ici]; exact ⟨2, by norm_num⟩
  rcases le_or_gt k 1 with hk1 | hk1
  · rw [weibullMode_def, ite_eq_left hk1]
    exact isTrulyPositivelySkewed_of_strictAntiOn_Ioi hμ hfm hf_out hf_pos
      (strictAntiOn_weibullPDFReal hk hk1 zero_lt_one) hdom_int
  · have heq_on : EqOn (weibullPDFReal k 1) (fun x : ℝ ↦ k * x ^ (k - 1) * Real.exp (-x ^ k))
        (Ioi 0) := fun x hx ↦ by rw [weibullPDFReal_of_pos hk zero_lt_one hx]; simp
    have hf_cont : ContinuousOn (weibullPDFReal k 1) (Ioi 0) :=
      (ContinuousOn.mul (continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne'))
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne').neg)).congr heq_on
    have hf_zero : Tendsto (weibullPDFReal k 1) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ k * x ^ (k - 1) * Real.exp (-x ^ k)) 0 :=
        (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by linarith)))).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_id.rpow_const (Or.inr hk.le)).neg)
      rw [tendsto_congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall heq_on))]
      simpa [Real.zero_rpow (by linarith : k - 1 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmed := (weibullMode_lt_pMean_one_iff hk zero_lt_one).mpr hk_crit
    refine isTrulyPositivelySkewed_of_atMostOne_critPt_logRatio hμ hfm hf_out hf_pos hf_cont
      hf_zero hdom_int hmed hmed fun p _ hp hCp x₁ hx₁ x₂ hx₂ hd₁ hd₂ ↦ ?_
    have hν : 0 < pMean (weibullMeasure k 1) p :=
      lt_pMean_of_Ioi (by rw [compl_Ioi]; exact weibullMeasure_Iic_zero k 1) hp
    exact weibullCritFunc_inj_of_gt_mode hk1 hk_crit hCp hx₁ hx₂
      ((deriv_logRatio_weibullPDFReal_eq_zero_iff hk hν hx₁).mp hd₁)
      ((deriv_logRatio_weibullPDFReal_eq_zero_iff hk hν hx₂).mp hd₂)

/-- For $k, \lambda > 0$, $\mathrm{Weibull}(k, \lambda)$ is truly positively skewed (with mode
`weibullMode k lam`) if and only if $k < \frac{1}{1 - \log 2}$. -/
theorem isTrulyPositivelySkewed_weibullMeasure_iff {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    IsTrulyPositivelySkewed (weibullMeasure k lam) (weibullMode k lam) ↔
      k < 1 / (1 - Real.log 2) := by
  have : IsProbabilityMeasure (weibullMeasure k lam) := isProbabilityMeasure_weibullMeasure hk hlam
  have : IsProbabilityMeasure (weibullMeasure k 1) :=
    isProbabilityMeasure_weibullMeasure hk zero_lt_one
  refine ⟨fun h ↦ (weibullMode_lt_pMean_one_iff hk hlam).mp
    ((isTrulyPositivelySkewed_iff.mp h).2 1 (one_mem_pMeanDomain _)), fun hk_crit ↦ ?_⟩
  have h1 := (isTrulyPositivelySkewed_weibullMeasure_one hk hk_crit).map_affine (s := 0) hlam
  rwa [map_scale_weibullMeasure_one hk hlam, add_zero, weibullMode_scale] at h1

private lemma abs_exp_neg_rpow_sub_le {u k₁ k₂ : ℝ} (hu : 0 < u) (hk₁ : 2 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) :
    |Real.exp (-u ^ k₁) - Real.exp (-u ^ k₂)| ≤ 2 * (k₂ - k₁) := by
  rcases eq_or_lt_of_le hk₁₂ with rfl | hlt; · simp
  set g : ℝ → ℝ := fun k ↦ Real.exp (-u ^ k)
  have hdg : ∀ k : ℝ, HasDerivAt g (-Real.exp (-u ^ k) * (u ^ k * Real.log u)) k := fun k ↦
    (((hasDerivAt_id' k).const_rpow hu).neg.exp).congr_deriv (by dsimp; ring)
  obtain ⟨c, hc_mem, hslope⟩ := exists_deriv_eq_slope g hlt
    (fun k _ ↦ (hdg k).continuousAt.continuousWithinAt)
    (fun k _ ↦ (hdg k).differentiableAt.differentiableWithinAt)
  rw [(hdg c).deriv] at hslope
  set w := u ^ c; have hw : 0 < w := Real.rpow_pos_of_pos hu c
  have hc_pos : 2 < c := hk₁.trans_lt hc_mem.1
  have hlog_u : Real.log u = Real.log w / c := by
    rw [show w = u ^ c from rfl, Real.log_rpow hu, mul_div_cancel_left₀ _ (by linarith)]
  have hw_bound : Real.exp (-w) * w * |Real.log w| ≤ 4 := by
    rcases lt_or_ge w 1 with hw1 | hw1
    · have habs : |Real.log w| ≤ w⁻¹ := by
        rw [abs_of_neg (Real.log_neg hw hw1), ← Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hw)]
      have h1 : Real.exp (-w) * w * |Real.log w| ≤ 1 * w * w⁻¹ := by
        gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
      rw [one_mul, mul_inv_cancel₀ hw.ne'] at h1; linarith
    · have habs : |Real.log w| ≤ w := by
        rw [abs_of_nonneg (Real.log_nonneg hw1)]; linarith [Real.log_le_sub_one_of_pos hw]
      have h1 : (w / 2) ^ 2 ≤ (Real.exp (w / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (w / 2)]) 2
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (w / 2) = w by push_cast; ring] at h1
      have hsq : w ^ 2 ≤ 4 * Real.exp w := by linarith [show (w / 2) ^ 2 = w ^ 2 / 4 by ring]
      have hle : Real.exp (-w) * w * |Real.log w| ≤ Real.exp (-w) * (4 * Real.exp w) :=
        (mul_le_mul_of_nonneg_left habs (by positivity)).trans
          (by rw [mul_assoc, ← sq]; gcongr)
      rw [show Real.exp (-w) * (4 * Real.exp w) = 4 by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos w).ne']] at hle
      exact hle
  have hderiv_le : |-Real.exp (-w) * (w * Real.log u)| ≤ 2 := by
    rw [hlog_u, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hw,
      abs_div, abs_of_pos (by linarith : 0 < c), show Real.exp (-w) * (w * (|Real.log w| / c)) =
        (Real.exp (-w) * w * |Real.log w|) / c by ring]
    linarith [div_le_div₀ (by norm_num) hw_bound (by norm_num) hc_pos.le]
  rw [abs_sub_comm, show Real.exp (-u ^ k₂) - Real.exp (-u ^ k₁) = g k₂ - g k₁ from rfl,
    (eq_div_iff (sub_pos.mpr hlt).ne').mp hslope |>.symm, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
  exact mul_le_mul_of_nonneg_right hderiv_le (sub_pos.mpr hlt).le

/-- At the critical shape parameter $k_* = \frac{1}{1 - \log 2}$ and any scale $\lambda > 0$,
$\mathrm{Weibull}(k_*, \lambda)$ is truly non-negatively skewed. -/
theorem isTrulyNonnegativelySkewed_weibullMeasure_critical {lam : ℝ} (hlam : 0 < lam) :
    IsTrulyNonnegativelySkewed (weibullMeasure (1 / (1 - Real.log 2)) lam) := by
  set k₀ := 1 / (1 - Real.log 2)
  have hk₀_pos : 0 < k₀ := by linarith [weibullCritShape_bounds.1]
  set kseq : ℕ → ℝ := fun n ↦ k₀ - 1 / ((n : ℝ) + 1)
  have hkseq_gt2 : ∀ n, 2 < kseq n := fun n ↦ by
    dsimp [kseq]; linarith [weibullCritShape_bounds.1,
      div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)]
  have hkseq_lt : ∀ n, kseq n < k₀ := fun n ↦ by
    dsimp [kseq]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  let μs : ℕ → Measure ℝ := fun n ↦ weibullMeasure (kseq n) lam
  have : ∀ n, IsProbabilityMeasure (μs n) :=
    fun n ↦ isProbabilityMeasure_weibullMeasure (by linarith [hkseq_gt2 n]) hlam
  have : IsProbabilityMeasure (weibullMeasure k₀ lam) :=
    isProbabilityMeasure_weibullMeasure hk₀_pos hlam
  have hunif : TendstoUniformly (fun n x ↦ cdf (μs n) x)
      (fun x ↦ cdf (weibullMeasure k₀ lam) x) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn x
    have hkn_pos : 0 < kseq n := by linarith [hkseq_gt2 n]
    rw [Real.dist_eq, cdf_weibullMeasure_eq hk₀_pos hlam x, cdf_weibullMeasure_eq hkn_pos hlam x]
    split_ifs with hx0; · simpa using hε
    have hlip := abs_exp_neg_rpow_sub_le (div_pos (not_le.mp hx0) hlam)
      (hkseq_gt2 n).le (hkseq_lt n).le
    rw [show |(1 - Real.exp (-(x / lam) ^ k₀)) - (1 - Real.exp (-(x / lam) ^ kseq n))| =
        |Real.exp (-(x / lam) ^ kseq n) - Real.exp (-(x / lam) ^ k₀)| by congr 1; ring]
    rw [show k₀ - kseq n = 1 / ((n : ℝ) + 1) by dsimp [kseq]; ring] at hlip
    have hn_pos : (2 : ℝ) / ε < (n : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    exact hlip.trans_lt (by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      exact ((div_lt_iff₀ hε).mp hn_pos).trans_eq (mul_comm _ _))
  have hmom : ∀ p ∈ pMeanDomain (weibullMeasure k₀ lam), ∃ δ > 0, ∃ M : ℝ, ∀ n,
      Integrable (fun x : ℝ ↦ |x| ^ (p + δ)) (μs n) ∧ ∫ x, |x| ^ (p + δ) ∂(μs n) ≤ M := by
    intro p hp; rw [pMeanDomain_weibullMeasure hk₀_pos hlam, mem_Ici] at hp
    refine ⟨3, by norm_num, lam ^ (p + 3) * Real.Gamma (1 + (p + 3) / 2), fun n ↦ ?_⟩
    have hkn_pos : 0 < kseq n := by linarith [hkseq_gt2 n]
    have hae : (fun x : ℝ ↦ x ^ (p + 3)) =ᵐ[μs n] fun x : ℝ ↦ |x| ^ (p + 3) := by
      filter_upwards [ae_pos_weibullMeasure (kseq n) lam] with x hx; rw [abs_of_pos hx]
    refine ⟨((integrable_rpow_weibullMeasure_iff hkn_pos hlam (p + 3)).mpr (by linarith)).congr
      hae, ?_⟩
    rw [← integral_congr_ae hae, integral_rpow_weibullMeasure hkn_pos hlam (by linarith)]
    have harg_ge2 : 2 ≤ 1 + (p + 3) / kseq n := by
      linarith [(one_le_div hkn_pos).mpr
        (by linarith [hkseq_lt n, weibullCritShape_bounds.2] : kseq n ≤ p + 3)]
    have harg_le : 1 + (p + 3) / kseq n ≤ 1 + (p + 3) / 2 := by gcongr; exact (hkseq_gt2 n).le
    exact mul_le_mul_of_nonneg_left
      (Real.Gamma_strictMonoOn_Ici.monotoneOn harg_ge2 (harg_ge2.trans harg_le) harg_le)
      (Real.rpow_nonneg hlam.le _)
  exact isTrulyNonnegativelySkewed_of_tendstoUniformly_cdf
    (hasUniqueMedian_weibullMeasure hk₀_pos hlam) hunif hmom fun n ↦
    isTrulyNonnegativelySkewed_of_isTrulyPositivelySkewedOnDomain
      ((isTrulyPositivelySkewed_iff.mp ((isTrulyPositivelySkewed_weibullMeasure_iff
        (by linarith [hkseq_gt2 n]) hlam).mpr (hkseq_lt n))).1)

end Papers.arxiv_2209_11139
end
