module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stan Tendijck, Jonathan Tawn, Philip
   Jonathan, "Extremal Characteristics of Conditional Models", arXiv:2202.11673 (v1),
   https://arxiv.org/abs/2202.11673, DOI: https://doi.org/10.1007/s10687-022-00453-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.AsymptoticIndependence
public import Papers.arxiv_2202_11673.HaverWinterstein.Basic

import PaperLib.Analysis.Asymptotics.GeneralizedLaplace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Density

/-!
# Haver–Winterstein Conditional Model: Tail Decay, Quantiles, and Asymptotic Independence

Formalization of Section 3 (,
`paper3_extremes.tex:449–477`) of Tendijck, Tawn, and Jonathan
(`arXiv:2202.11673v1`), establishing:
- `hw_marginal_survival_bounds`: two-sided logarithmic tail bounds for the second marginal
  $\mathbb{P}(Y > y) = \exp\{-\log^2 y / (2(\sigma_0 + \sigma_1)) + O(\log y)\}$ as
  $y \to \infty$;
- `hw_quantile_snd_bounds`: quantile inversion on standard exponential margins
  $\log F_Y^{-1}(1 - \mathrm{e}^{-u}) = \sqrt{2(\sigma_0 + \sigma_1) u} + O(1)$ as
  $u \to \infty$;
- `hw_expScaleJointSurvival_bounds`: exponential-scale joint survival decay
  $\chi(u) = \exp\{-(2 + \sigma_1 / \sigma_0) u + O(u^{1/2 + \mu_2 / k})\}$ as $u \to \infty$;
- `hw_upperTailDepCoeff_eq_zero`, `hw_asympIndepCoeff_eq`, and `hw_asympIndepCoeff_mem_Ioo`:
  vanishing upper tail dependence $\chi = 0$ and negative asymptotic independence
  $\eta = (2 + \sigma_1 / \sigma_0)^{-1} \in (0, 1/2)$.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_11673

/-! ### 1. Auxiliary Gaussian Tail, Conditional Survival, and Integrability Lemmas -/

private lemma integrable_gaussianKernel_aux :
    Integrable (fun t : ℝ ↦ 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) volume := by
  simpa only [neg_one_mul] using
    (integrable_exp_neg_mul_sq zero_lt_one).const_mul (2 / Real.sqrt Real.pi)

private lemma erfc_eq_setIntegral_Ioi (x : ℝ) :
    TauCeti.Real.erfc x = ∫ t in Set.Ioi x, (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) := by
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt (fun z ↦ -TauCeti.Real.erfc z)
      (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) t :=
    fun t _ ↦ (TauCeti.Real.hasDerivAt_erfc t).neg.congr_deriv (by simp)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrable_gaussianKernel_aux.integrableOn
    (by simpa using TauCeti.Real.tendsto_erfc_atTop.neg), zero_sub, neg_neg]

private lemma erfc_ge_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    2 / Real.sqrt Real.pi * Real.exp (-(x + 1) ^ 2) ≤ TauCeti.Real.erfc x := by
  rw [erfc_eq_setIntegral_Ioi x]
  have hint := integrable_gaussianKernel_aux.integrableOn (s := Set.Ioi x)
  have hvol_ne : volume (Set.Ioc x (x + 1)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hconst : 2 / Real.sqrt Real.pi * Real.exp (-(x + 1) ^ 2) ≤
      ∫ t in Set.Ioc x (x + 1), (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) := by
    calc 2 / Real.sqrt Real.pi * Real.exp (-(x + 1) ^ 2)
        = ∫ _t in Set.Ioc x (x + 1), (2 / Real.sqrt Real.pi * Real.exp (-(x + 1) ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith), add_sub_cancel_left, one_mul]
      _ ≤ ∫ t in Set.Ioc x (x + 1), (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) :=
          setIntegral_mono_on (integrableOn_const hvol_ne)
            (hint.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (neg_le_neg (by nlinarith [ht.1, ht.2] : t ^ 2 ≤ (x + 1) ^ 2))) (by positivity)
  exact hconst.trans (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ by positivity)
    Set.Ioc_subset_Ioi_self.eventuallySubset)

private lemma erfc_le_exp_neg_sq {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erfc x ≤ Real.exp (-x ^ 2) := by
  have hint_pos := integrable_gaussianKernel_aux.integrableOn (s := Set.Ioi (0 : ℝ))
  have hshift : ∫ t in Set.Ioi x, (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) =
      ∫ u in Set.Ioi (0 : ℝ), (2 / Real.sqrt Real.pi * Real.exp (-(u + x) ^ 2)) := by
    have hind : (Set.Ioi x).indicator (fun t ↦ 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) =
        fun t ↦ (Set.Ioi (0 : ℝ)).indicator
          (fun u ↦ 2 / Real.sqrt Real.pi * Real.exp (-(u + x) ^ 2)) (t - x) := by
      funext t; by_cases ht : x < t
      · simp [Set.indicator_of_mem (show t ∈ Set.Ioi x from ht),
          Set.indicator_of_mem (show t - x ∈ Set.Ioi (0 : ℝ) from sub_pos.mpr ht)]
      · simp [Set.indicator_of_notMem (show t ∉ Set.Ioi x from ht),
          Set.indicator_of_notMem (show t - x ∉ Set.Ioi (0 : ℝ) from fun h ↦ ht (sub_pos.mp h))]
    rw [← integral_indicator measurableSet_Ioi, hind,
      integral_sub_right_eq_self (fun u ↦ (Set.Ioi (0 : ℝ)).indicator
        (fun w ↦ 2 / Real.sqrt Real.pi * Real.exp (-(w + x) ^ 2)) u) x,
      integral_indicator measurableSet_Ioi]
  have hint_shift : IntegrableOn (fun u ↦ 2 / Real.sqrt Real.pi * Real.exp (-(u + x) ^ 2))
      (Set.Ioi (0 : ℝ)) volume := by
    refine hint_pos.mono' ((measurable_const.mul
      ((measurable_id.add_const x).pow_const 2).neg.exp).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (by nlinarith [hu.out] : u ^ 2 ≤ (u + x) ^ 2))) (by positivity)
  rw [erfc_eq_setIntegral_Ioi x, hshift]
  have hdom : ∫ u in Set.Ioi (0 : ℝ), (2 / Real.sqrt Real.pi * Real.exp (-(u + x) ^ 2)) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * (2 / Real.sqrt Real.pi * Real.exp (-u ^ 2)) := by
    refine setIntegral_mono_on hint_shift (hint_pos.const_mul _) measurableSet_Ioi fun u hu ↦ ?_
    have h1 : 2 / Real.sqrt Real.pi * Real.exp (-(u + x) ^ 2) ≤
        2 / Real.sqrt Real.pi * Real.exp (-(x ^ 2 + u ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (by nlinarith [hu.out] : x ^ 2 + u ^ 2 ≤ (u + x) ^ 2))) (by positivity)
    exact h1.trans_eq (by rw [neg_add, Real.exp_add]; ring)
  have hzero := erfc_eq_setIntegral_Ioi 0
  rw [TauCeti.Real.erfc_zero] at hzero
  rw [integral_const_mul (Real.exp (-x ^ 2))] at hdom
  rwa [← hzero, mul_one] at hdom

private lemma hwSigmaSq_ge_sigma0 (p : HWParams) (x : ℝ) : p.σ₀ ≤ hwSigmaSq p x := by
  rw [hwSigmaSq_def]; linarith [mul_pos p.hσ₁ (Real.exp_pos (-p.σ₂ * x))]

private lemma sqrt_two_mul_hwSigma_ge (p : HWParams) (x : ℝ) :
    Real.sqrt (2 * p.σ₀) ≤ Real.sqrt 2 * hwSigma p x := by
  rw [hwSigma_def, ← Real.sqrt_mul zero_le_two,
    Real.sqrt_le_sqrt_iff (mul_nonneg zero_le_two (hwSigmaSq_pos p x).le)]
  linarith [hwSigmaSq_ge_sigma0 p x]

private lemma sqrt_two_mul_hwSigma_sq (p : HWParams) (x : ℝ) :
    (Real.sqrt 2 * hwSigma p x) ^ 2 = 2 * hwSigmaSq p x := by
  rw [mul_pow, Real.sq_sqrt zero_le_two, hwSigma_def, Real.sq_sqrt (hwSigmaSq_pos p x).le]

private lemma rpow_half_sq {u : ℝ} (hu : 0 ≤ u) : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num

private lemma rpow_half_mul_rpow {u b : ℝ} (hu : 0 < u) :
    u ^ (1 / 2 : ℝ) * u ^ b = u ^ (1 / 2 + b) :=
  (Real.rpow_add hu (1 / 2 : ℝ) b).symm

private lemma rpow_neg_half_sub_mul_half {u b : ℝ} (hu : 0 < u) :
    u ^ (-(1 / 2 - b)) * u ^ (1 / 2 : ℝ) = u ^ b := by
  rw [← Real.rpow_add hu]; congr 1; ring

private lemma rpow_eq_mul_rpow_neg_one_sub {u α : ℝ} (hu : 0 < u) :
    u ^ α = u * u ^ (-(1 - α)) := by
  calc u ^ α = u ^ ((1 : ℝ) + -(1 - α)) := by congr 1; ring
    _ = u * u ^ (-(1 - α)) := by rw [Real.rpow_add hu, Real.rpow_one]

private lemma hwCondSurvival_le_exp_of_bounds (p : HWParams) {x y B : ℝ}
    (hnum : 0 ≤ Real.log y - hwMu p x)
    (hz : B ≤ (Real.log y - hwMu p x) ^ 2 / (2 * hwSigmaSq p x)) :
    hwCondSurvival p x y ≤ Real.exp (-B) := by
  set z : ℝ := (Real.log y - hwMu p x) / (Real.sqrt 2 * hwSigma p x)
  have hz_nn : 0 ≤ z := div_nonneg hnum (mul_nonneg (Real.sqrt_nonneg 2) (hwSigma_pos p x).le)
  have hz_sq : B ≤ z ^ 2 := by rwa [div_pow, sqrt_two_mul_hwSigma_sq]
  rw [hwCondSurvival_def]
  change (1 / 2) * TauCeti.Real.erfc z ≤ Real.exp (-B)
  exact (mul_le_mul (by norm_num) (erfc_le_exp_neg_sq hz_nn)
    (TauCeti.Real.erfc_pos _).le zero_le_one).trans
    (by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith))

private lemma hwCondSurvival_ge_exp_of_bounds (p : HWParams) {x y B : ℝ}
    (hnum : 0 ≤ Real.log y - hwMu p x)
    (hz : ((Real.log y - hwMu p x) / (Real.sqrt 2 * hwSigma p x) + 1) ^ 2 ≤ B) :
    (Real.sqrt Real.pi)⁻¹ * Real.exp (-B) ≤ hwCondSurvival p x y := by
  set z : ℝ := (Real.log y - hwMu p x) / (Real.sqrt 2 * hwSigma p x)
  have hz_nn : 0 ≤ z := div_nonneg hnum (mul_nonneg (Real.sqrt_nonneg 2) (hwSigma_pos p x).le)
  rw [hwCondSurvival_def]
  change (Real.sqrt Real.pi)⁻¹ * Real.exp (-B) ≤ (1 / 2) * TauCeti.Real.erfc z
  calc (Real.sqrt Real.pi)⁻¹ * Real.exp (-B)
      ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(z + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = (1 / 2) * (2 / Real.sqrt Real.pi * Real.exp (-(z + 1) ^ 2)) := by ring
    _ ≤ (1 / 2) * TauCeti.Real.erfc z :=
        mul_le_mul_of_nonneg_left (erfc_ge_of_nonneg hz_nn) (by norm_num)

private lemma integrable_hwIntegrand (p : HWParams) (y : ℝ) :
    Integrable (hwIntegrand p y) volume := by
  rw [show hwIntegrand p y = fun x ↦ hwCondSurvival p x y * hwMarginalPDFReal p x from
    funext (hwIntegrand_def p y)]
  refine (integrable_hwMarginalPDFReal p).bdd_mul (c := 1) ?_ (ae_of_all _ fun x ↦ ?_)
  · have hmu : Measurable (hwMu p) :=
      measurable_const.add (measurable_const.mul (measurable_id.pow_const p.μ₂))
    have hsig : Measurable (hwSigma p) :=
      (measurable_const.add (measurable_const.mul (measurable_const.mul measurable_id).exp)).sqrt
    exact (measurable_const.mul (TauCeti.Real.continuous_erfc.measurable.comp
      ((measurable_const.sub hmu).div (measurable_const.mul hsig)))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (hwCondSurvival_nonneg p x y)]
    exact hwCondSurvival_le_one p x y

private lemma setIntegral_hwIntegrand_le_const_mul_pdf (p : HWParams) (y C : ℝ) (hC : 0 ≤ C)
    {s : Set ℝ} (hs : MeasurableSet s)
    (hpt : ∀ x ∈ s, hwIntegrand p y x ≤ C * hwMarginalPDFReal p x) :
    ∫ x in s, hwIntegrand p y x ≤ C := by
  have hpdf_le : ∫ x in s, hwMarginalPDFReal p x ≤ 1 := by
    rw [← integral_hwMarginalPDFReal p]
    exact setIntegral_le_integral (integrable_hwMarginalPDFReal p)
      (ae_of_all _ (hwMarginalPDFReal_nonneg p))
  calc ∫ x in s, hwIntegrand p y x
      ≤ ∫ x in s, C * hwMarginalPDFReal p x :=
        setIntegral_mono_on (integrable_hwIntegrand p y).integrableOn
          ((integrable_hwMarginalPDFReal p).integrableOn.const_mul _) hs hpt
    _ = C * ∫ x in s, hwMarginalPDFReal p x := integral_const_mul _ _
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpdf_le hC
    _ = C := mul_one _

private lemma setIntegral_hwIntegrand_le_pdf (p : HWParams) (y : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∫ x in s, hwIntegrand p y x ≤ ∫ x in s, hwMarginalPDFReal p x :=
  setIntegral_mono_on (integrable_hwIntegrand p y).integrableOn
    (integrable_hwMarginalPDFReal p).integrableOn hs fun x _ ↦ by
      rw [hwIntegrand_def]
      exact mul_le_of_le_one_left (hwMarginalPDFReal_nonneg p x) (hwCondSurvival_le_one p x _)

/-! ### 2. Marginal Survival Bounds (`hw_marginal_survival_bounds`) -/

private lemma log_hwMarginalPDF_interval_lower (p : HWParams) {a : ℝ} (ha : 0 < a) :
    ∃ K_ln : ℝ, ∀ L : ℝ, 1 ≤ L → 2 * L ^ (-a) ≤ p.u →
      ∀ x ∈ Set.Ioc (L ^ (-a)) (2 * L ^ (-a)),
        -K_ln * L ≤ Real.log (hwMarginalPDFReal p x) := by
  let K_ln : ℝ := |Real.log (2 * Real.sqrt (2 * Real.pi) * p.α)| +
    (2 * (|p.θ| + Real.log 2) ^ 2 + 8 * a ^ 2) / (2 * p.α ^ 2)
  refine ⟨K_ln, fun L hL1 hxu x hx ↦ ?_⟩
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hx₁_pos : 0 < L ^ (-a) := Real.rpow_pos_of_pos hL_pos _
  have hx_pos : 0 < x := hx₁_pos.trans hx.1
  let vα : ℝ≥0 := ⟨p.α ^ 2, sq_nonneg p.α⟩
  have hvα : (vα : ℝ) = p.α ^ 2 := rfl
  rw [hwMarginalPDFReal_of_mem_Ioc p ⟨hx_pos, hx.2.trans hxu⟩]
  change -K_ln * L ≤ Real.log (TauCeti.Probability.logNormalPDFReal p.θ vα x)
  rw [TauCeti.Probability.logNormalPDFReal_of_pos hx_pos p.θ vα, hvα]
  have hsqrt_v : √(2 * Real.pi * p.α ^ 2) = Real.sqrt (2 * Real.pi) * p.α := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq p.hα.le]
  rw [hsqrt_v, Real.log_mul (inv_ne_zero (mul_pos hx_pos
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) p.hα)).ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]
  have hlogL_nonneg : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogL_sq : (Real.log L) ^ 2 ≤ 4 * L := by
    have hsq_eq : Real.log L = 2 * Real.log (Real.sqrt L) := by
      have h1 : Real.log (Real.sqrt L ^ 2) = Real.log L := by rw [Real.sq_sqrt hL_pos.le]
      rw [← h1, Real.log_pow]; norm_num
    have hle : Real.log (Real.sqrt L) ≤ Real.sqrt L := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)]
    have hsqrt_nn : 0 ≤ Real.log (Real.sqrt L) := Real.log_nonneg (Real.one_le_sqrt.mpr hL1)
    nlinarith [Real.sq_sqrt hL_pos.le]
  have hlogx_lo : -(a * Real.log L) ≤ Real.log x := by
    simpa [Real.log_rpow hL_pos, neg_mul] using Real.log_le_log hx₁_pos hx.1.le
  have hlogx_hi : Real.log x ≤ Real.log 2 - a * Real.log L := by
    have hhi := Real.log_le_log hx_pos hx.2
    rw [Real.log_mul two_ne_zero hx₁_pos.ne', Real.log_rpow hL_pos, neg_mul] at hhi; linarith
  have habs_sub : |Real.log x - p.θ| ≤ (|p.θ| + Real.log 2) + a * Real.log L :=
    abs_le.mpr ⟨by linarith [le_abs_self p.θ, Real.log_nonneg one_le_two],
      by linarith [neg_abs_le p.θ, mul_nonneg ha.le hlogL_nonneg]⟩
  have hquad_le : (Real.log x - p.θ) ^ 2 ≤ (2 * (|p.θ| + Real.log 2) ^ 2 + 8 * a ^ 2) * L := by
    have hsq1 : (Real.log x - p.θ) ^ 2 ≤ ((|p.θ| + Real.log 2) + a * Real.log L) ^ 2 := by
      rw [← sq_abs (Real.log x - p.θ)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_sub 2
    have h1 : (|p.θ| + Real.log 2) ^ 2 ≤ (|p.θ| + Real.log 2) ^ 2 * L :=
      le_mul_of_one_le_right (sq_nonneg _) hL1
    nlinarith [sq_nonneg ((|p.θ| + Real.log 2) - a * Real.log L), sq_nonneg a]
  have hfirst_ge : -|Real.log (2 * Real.sqrt (2 * Real.pi) * p.α)| * L ≤
      -Real.log (x * (Real.sqrt (2 * Real.pi) * p.α)) := by
    have hconst_pos : 0 < 2 * Real.sqrt (2 * Real.pi) * p.α :=
      mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))) p.hα
    have hlog_le := Real.log_le_log (mul_pos hx_pos (mul_pos (Real.sqrt_pos.mpr (by positivity))
      p.hα)) (show x * (Real.sqrt (2 * Real.pi) * p.α) ≤
        (2 * Real.sqrt (2 * Real.pi) * p.α) * L ^ (-a) by
          nlinarith [hx.2, mul_pos (Real.sqrt_pos.mpr (by positivity)) p.hα])
    rw [Real.log_mul hconst_pos.ne' hx₁_pos.ne', Real.log_rpow hL_pos] at hlog_le
    nlinarith [abs_nonneg (Real.log (2 * Real.sqrt (2 * Real.pi) * p.α)),
      neg_le_neg (le_abs_self (Real.log (2 * Real.sqrt (2 * Real.pi) * p.α))),
      mul_nonneg ha.le hlogL_nonneg]
  have hdiv_le : -((2 * (|p.θ| + Real.log 2) ^ 2 + 8 * a ^ 2) / (2 * p.α ^ 2)) * L ≤
      -(Real.log x - p.θ) ^ 2 / (2 * p.α ^ 2) := by
    have hdiv := div_le_div_of_nonneg_right hquad_le (mul_pos two_pos (sq_pos_of_pos p.hα)).le
    rw [neg_div]
    linarith [show ((2 * (|p.θ| + Real.log 2) ^ 2 + 8 * a ^ 2) * L) / (2 * p.α ^ 2) =
      ((2 * (|p.θ| + Real.log 2) ^ 2 + 8 * a ^ 2) / (2 * p.α ^ 2)) * L by ring]
  dsimp only [K_ln]; rw [neg_add_rev, add_mul]; linarith

private lemma log_hwCondSurvival_interval_lower (p : HWParams) {a : ℝ} (ha : 2 < a) :
    ∃ K_s : ℝ, ∀ L : ℝ, 1 ≤ L →
      p.σ₁ * p.σ₂ * (2 * L ^ (-a)) ≤ (p.σ₀ + p.σ₁) / 2 →
      |p.μ₀| + p.μ₁ * (2 * L ^ (-a)) ^ p.μ₂ ≤ L →
      ∀ x ∈ Set.Ioc (L ^ (-a)) (2 * L ^ (-a)),
        -(L ^ 2 / (2 * (p.σ₀ + p.σ₁))) - K_s * L ≤
          Real.log (hwCondSurvival p x (Real.exp L)) := by
  let S : ℝ := p.σ₀ + p.σ₁
  have hS_pos : 0 < S := add_pos p.hσ₀ p.hσ₁
  let D : ℝ := p.σ₁ * p.σ₂
  have hD_pos : 0 < D := mul_pos p.hσ₁ p.hσ₂
  let M₀ : ℝ := |p.μ₀|
  let K_z : ℝ := 4 / Real.sqrt (2 * p.σ₀) + 1
  let K_sq : ℝ := (2 * M₀ + M₀ ^ 2) / (2 * S) + (2 * D * (1 + 2 * M₀ + M₀ ^ 2)) / S ^ 2
  refine ⟨Real.log Real.pi + K_z + K_sq, fun L hL1 hDx hmuL x hx ↦ ?_⟩
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hx₁_pos : 0 < L ^ (-a) := Real.rpow_pos_of_pos hL_pos _
  have hx_pos : 0 < x := hx₁_pos.trans hx.1
  let x₂ : ℝ := 2 * L ^ (-a)
  have hmu_ge : -M₀ ≤ hwMu p x := by
    rw [hwMu_def]; linarith [neg_abs_le p.μ₀, mul_nonneg p.hμ₁.le (Real.rpow_nonneg hx_pos.le p.μ₂)]
  have hmu_le : hwMu p x ≤ L := by
    rw [hwMu_def]
    have hmul := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx_pos.le hx.2 p.hμ₂_pos.le) p.hμ₁.le
    linarith [le_abs_self p.μ₀]
  have hnum_nonneg : 0 ≤ Real.log (Real.exp L) - hwMu p x := by rw [Real.log_exp]; linarith
  set z : ℝ := (Real.log (Real.exp L) - hwMu p x) / (Real.sqrt 2 * hwSigma p x)
  have hz_le : z ≤ 2 / Real.sqrt (2 * p.σ₀) * L := by
    have hnum_le : L - hwMu p x ≤ 2 * L := by
      have : M₀ ≤ L := (le_add_of_nonneg_right
        (mul_nonneg p.hμ₁.le (Real.rpow_nonneg (mul_pos two_pos hx₁_pos).le _))).trans hmuL
      linarith
    dsimp only [z]; rw [Real.log_exp]
    exact (div_le_div₀ (mul_nonneg zero_le_two hL_pos.le) hnum_le
      (Real.sqrt_pos.mpr (mul_pos two_pos p.hσ₀)) (sqrt_two_mul_hwSigma_ge p x)).trans_eq
      (by ring)
  have hz_sq_le : z ^ 2 ≤ L ^ 2 / (2 * S) + K_sq * L := by
    have hnum_sq : (L - hwMu p x) ^ 2 ≤ L ^ 2 + (2 * M₀ + M₀ ^ 2) * L := by
      have h2 : (L - hwMu p x) ^ 2 ≤ (L + M₀) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr hmu_le),
          abs_of_nonneg (add_nonneg hL_pos.le (abs_nonneg p.μ₀))]; linarith)
      nlinarith [le_mul_of_one_le_right (sq_nonneg M₀) hL1]
    have hsig_sq_ge : S - D * x₂ ≤ hwSigmaSq p x := by
      rw [hwSigmaSq_def]
      nlinarith [Real.add_one_le_exp (-p.σ₂ * x), mul_le_mul_of_nonneg_left hx.2 hD_pos.le, p.hσ₁]
    have hSD_pos : 0 < S - D * x₂ := by dsimp only [x₂, S, D]; linarith
    have hinv_le : 1 / (S - D * x₂) ≤ 1 / S + (2 * D / S ^ 2) * x₂ := by
      rw [div_le_iff₀ hSD_pos]
      have hmul : (1 / S + 2 * D / S ^ 2 * x₂) * (S - D * x₂) =
          1 + (D * x₂ * (S - 2 * D * x₂)) / S ^ 2 := by field_simp [hS_pos.ne']; ring
      have hnonneg : 0 ≤ D * x₂ * (S - 2 * D * x₂) / S ^ 2 := by
        dsimp only [x₂, S, D] at hDx ⊢
        exact div_nonneg (mul_nonneg (mul_nonneg hD_pos.le (by positivity)) (by linarith))
          (sq_nonneg S)
      linarith
    have hL2x₂ : L ^ 2 * x₂ ≤ 2 * L := by
      have hpow : L ^ 2 * L ^ (-a) ≤ L := by
        calc L ^ 2 * L ^ (-a) = L ^ ((2 : ℝ) + (-a)) := by
              rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]; norm_num
          _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          _ = L := Real.rpow_one L
      dsimp only [x₂]; linarith
    have hLx₂ : L * x₂ ≤ 2 * L := by
      have hpow : L ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
      dsimp only [x₂]; nlinarith
    have hterm_le : (D / S ^ 2) * (L ^ 2 * x₂ + (2 * M₀ + M₀ ^ 2) * (L * x₂)) ≤
        (D / S ^ 2) * (2 * L + (2 * M₀ + M₀ ^ 2) * (2 * L)) := by
      have : 0 ≤ 2 * M₀ + M₀ ^ 2 := add_nonneg (mul_nonneg zero_le_two (abs_nonneg p.μ₀))
        (sq_nonneg M₀)
      gcongr
    have hquad_nn : 0 ≤ L ^ 2 + (2 * M₀ + M₀ ^ 2) * L :=
      add_nonneg (sq_nonneg L) (mul_nonneg (add_nonneg (mul_nonneg zero_le_two
        (abs_nonneg p.μ₀)) (sq_nonneg M₀)) hL_pos.le)
    dsimp only [z]; rw [Real.log_exp]
    calc ((L - hwMu p x) / (Real.sqrt 2 * hwSigma p x)) ^ 2
        = (L - hwMu p x) ^ 2 / (2 * hwSigmaSq p x) := by rw [div_pow, sqrt_two_mul_hwSigma_sq]
      _ ≤ (L ^ 2 + (2 * M₀ + M₀ ^ 2) * L) / (2 * (S - D * x₂)) :=
          div_le_div₀ hquad_nn hnum_sq (mul_pos two_pos hSD_pos) (by linarith)
      _ = (1 / 2) * (L ^ 2 + (2 * M₀ + M₀ ^ 2) * L) * (1 / (S - D * x₂)) := by
          field_simp [hSD_pos.ne']
      _ ≤ (1 / 2) * (L ^ 2 + (2 * M₀ + M₀ ^ 2) * L) * (1 / S + (2 * D / S ^ 2) * x₂) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = L ^ 2 / (2 * S) + (2 * M₀ + M₀ ^ 2) / (2 * S) * L +
            (D / S ^ 2) * (L ^ 2 * x₂ + (2 * M₀ + M₀ ^ 2) * (L * x₂)) := by ring_nf
      _ ≤ L ^ 2 / (2 * S) + (2 * M₀ + M₀ ^ 2) / (2 * S) * L +
            (D / S ^ 2) * (2 * L + (2 * M₀ + M₀ ^ 2) * (2 * L)) := by linarith
      _ = L ^ 2 / (2 * S) + K_sq * L := by dsimp only [K_sq]; ring
  have hsq_bound : (z + 1) ^ 2 ≤ L ^ 2 / (2 * S) + (K_z + K_sq) * L := by
    have h2z : 2 * z ≤ 4 / Real.sqrt (2 * p.σ₀) * L := by
      have hmul : 2 * (2 / Real.sqrt (2 * p.σ₀) * L) = 4 / Real.sqrt (2 * p.σ₀) * L := by ring
      linarith
    have h2z1 : 2 * z + 1 ≤ K_z * L := by
      dsimp only [K_z]; rw [add_mul, one_mul]; linarith
    have hsq_id : (z + 1) ^ 2 = z ^ 2 + (2 * z + 1) := by ring
    have hadd_id : (K_z + K_sq) * L = K_z * L + K_sq * L := add_mul K_z K_sq L
    linarith
  have hlog_ge := Real.log_le_log (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
    (Real.exp_pos _)) (hwCondSurvival_ge_exp_of_bounds p hnum_nonneg hsq_bound)
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt Real.pi_pos.le, Real.log_exp] at hlog_ge
  have hpi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hpi_le : Real.log Real.pi / 2 ≤ Real.log Real.pi * L := by nlinarith
  have hmul_sum : (Real.log Real.pi + K_z + K_sq) * L =
      Real.log Real.pi * L + (K_z + K_sq) * L := by ring
  rw [hmul_sum]; linarith

private lemma hw_marginal_survival_lower (p : HWParams) :
    ∃ C_minus > 0, ∀ᶠ y in Filter.atTop,
      Real.exp (-(Real.log y) ^ 2 / (2 * (p.σ₀ + p.σ₁)) - C_minus * Real.log y) ≤
        (hwJointMeasure p).snd.real (Set.Ioi y) := by
  let a : ℝ := 2 / (1 - p.μ₂)
  have ha_gt_two : 2 < a := by
    rw [lt_div_iff₀ (by linarith [p.hμ₂_lt])]; linarith [p.hμ₂_pos]
  rcases log_hwMarginalPDF_interval_lower p (zero_lt_two.trans ha_gt_two) with ⟨K_ln, h_pdf⟩
  rcases log_hwCondSurvival_interval_lower p ha_gt_two with ⟨K_s, h_surv⟩
  have hx₂_tendsto : Filter.Tendsto (fun L : ℝ ↦ 2 * L ^ (-a)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (zero_lt_two.trans ha_gt_two))
  have h_ev3 : ∀ᶠ L : ℝ in Filter.atTop, p.σ₁ * p.σ₂ * (2 * L ^ (-a)) ≤ (p.σ₀ + p.σ₁) / 2 :=
    (by simpa using tendsto_const_nhds.mul hx₂_tendsto :
      Tendsto (fun L : ℝ ↦ p.σ₁ * p.σ₂ * (2 * L ^ (-a))) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (half_pos (add_pos p.hσ₀ p.hσ₁)))
  have h_ev4 : ∀ᶠ L : ℝ in Filter.atTop, |p.μ₀| + p.μ₁ * (2 * L ^ (-a)) ^ p.μ₂ ≤ L := by
    have hlt : |p.μ₀| + p.μ₁ * (0 : ℝ) ^ p.μ₂ < |p.μ₀| + 1 := by
      rw [Real.zero_rpow p.hμ₂_pos.ne', mul_zero, add_zero]; linarith
    have hmu := (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (hx₂_tendsto.rpow_const (Or.inr p.hμ₂_pos.le)))).eventually (Iic_mem_nhds hlt)
    filter_upwards [hmu, Filter.eventually_ge_atTop (|p.μ₀| + 1)] with L hL1 hL2 using hL1.trans hL2
  let C_minus : ℝ := max 1 (K_s + K_ln + a)
  refine ⟨C_minus, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have h_ev_L : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁)) - C_minus * L) ≤
        (hwJointMeasure p).snd.real (Set.Ioi (Real.exp L)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      hx₂_tendsto.eventually (Iic_mem_nhds p.hu), h_ev3, h_ev4] with L hL1 hxu hDx hmuL
    have hL_pos : 0 < L := zero_lt_one.trans_le hL1
    set x₁ : ℝ := L ^ (-a)
    set x₂ : ℝ := 2 * L ^ (-a)
    have hx₁_pos : 0 < x₁ := Real.rpow_pos_of_pos hL_pos _
    have hsub : Set.Ioc x₁ x₂ ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ hx₁_pos.trans hx.1
    have hpt : ∀ x ∈ Set.Ioc x₁ x₂,
        Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁)) - (K_s + K_ln) * L) ≤
          hwIntegrand p (Real.exp L) x := fun x hx ↦ by
      have hx_pos : 0 < x := hx₁_pos.trans hx.1
      have hlog_ge : -L ^ 2 / (2 * (p.σ₀ + p.σ₁)) - (K_s + K_ln) * L ≤
          Real.log (hwIntegrand p (Real.exp L) x) := by
        rw [hwIntegrand_def, Real.log_mul (hwCondSurvival_pos p x (Real.exp L)).ne'
          ((hwMarginalPDFReal_pos_iff p).mpr hx_pos).ne', neg_div]
        linarith [h_surv L hL1 hDx hmuL x hx, h_pdf L hL1 hxu x hx, add_mul K_s K_ln L]
      exact (Real.exp_le_exp.mpr hlog_ge).trans_eq
        (Real.exp_log (hwIntegrand_pos p (Real.exp L) hx_pos))
    have hint := (integrable_hwIntegrand p (Real.exp L)).integrableOn (s := Set.Ioi (0 : ℝ))
    have hvol : ENNReal.ofReal (x₂ - x₁) = volume (Set.Ioc x₁ x₂) :=
      (Real.volume_Ioc (a := x₁) (b := x₂)).symm
    have hvol_ne : volume (Set.Ioc x₁ x₂) ≠ ⊤ := by rw [← hvol]; exact ENNReal.ofReal_ne_top
    have hint_const : ∫ _x in Set.Ioc x₁ x₂,
        Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁)) - (K_s + K_ln) * L) =
          x₁ * Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁)) - (K_s + K_ln) * L) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, ← hvol,
        ENNReal.toReal_ofReal (by dsimp only [x₁, x₂]; linarith),
        show x₂ - x₁ = x₁ by dsimp only [x₁, x₂]; ring]
    have hx₁_ge : Real.exp (-a * L) ≤ x₁ := by
      dsimp only [x₁]; rw [Real.rpow_def_of_pos hL_pos]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.log_le_sub_one_of_pos hL_pos])
    rw [hwJointMeasure_snd_real_Ioi p (Real.exp_pos L)]
    simp_rw [← hwIntegrand_def]
    calc Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁)) - C_minus * L)
        ≤ Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁)) - (K_s + K_ln + a) * L) :=
          Real.exp_le_exp.mpr (by nlinarith [le_max_right (1 : ℝ) (K_s + K_ln + a)])
      _ = Real.exp (-a * L) * Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁)) - (K_s + K_ln) * L) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ x₁ * Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁)) - (K_s + K_ln) * L) :=
          mul_le_mul_of_nonneg_right hx₁_ge (Real.exp_pos _).le
      _ = ∫ _x in Set.Ioc x₁ x₂, Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁)) - (K_s + K_ln) * L) :=
          hint_const.symm
      _ ≤ ∫ x in Set.Ioc x₁ x₂, hwIntegrand p (Real.exp L) x :=
          setIntegral_mono_on (integrableOn_const hvol_ne) (hint.mono_set hsub)
            measurableSet_Ioc hpt
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), hwIntegrand p (Real.exp L) x :=
          setIntegral_mono_set hint (ae_of_all _ (hwIntegrand_nonneg p (Real.exp L)))
            hsub.eventuallySubset
  filter_upwards [Real.tendsto_log_atTop.eventually h_ev_L,
    Filter.eventually_gt_atTop (0 : ℝ)] with y hy_log hy_pos
  simpa [Real.exp_log hy_pos] using hy_log

private lemma hw_marginal_survival_upper_Ioc_one (p : HWParams) :
    ∃ C₁ > 0, ∀ L : ℝ, |p.μ₀| + p.μ₁ ≤ L →
      ∫ x in Set.Ioc (0 : ℝ) 1, hwIntegrand p (Real.exp L) x ≤
        Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁)) + C₁ * L) := by
  let S : ℝ := p.σ₀ + p.σ₁
  have hS_pos : 0 < S := add_pos p.hσ₀ p.hσ₁
  let M₁ : ℝ := |p.μ₀| + p.μ₁
  refine ⟨M₁ / S, div_pos (by linarith [abs_nonneg p.μ₀, p.hμ₁]) hS_pos, fun L hL ↦ ?_⟩
  refine setIntegral_hwIntegrand_le_const_mul_pdf p _ _ (Real.exp_pos _).le measurableSet_Ioc
    fun x hx ↦ ?_
  have hmu_le : hwMu p x ≤ M₁ := by
    rw [hwMu_def]
    have := mul_le_mul_of_nonneg_left (Real.rpow_le_one hx.1.le hx.2 p.hμ₂_pos.le) p.hμ₁.le
    dsimp only [M₁]; linarith [le_abs_self p.μ₀]
  have hsig_le : hwSigmaSq p x ≤ S := hwSigmaSq_le_of_nonneg p hx.1.le
  have hnum_nn : 0 ≤ Real.log (Real.exp L) - hwMu p x := by rw [Real.log_exp]; linarith
  have hz_sq_ge : L ^ 2 / (2 * S) - (M₁ / S) * L ≤
      (Real.log (Real.exp L) - hwMu p x) ^ 2 / (2 * hwSigmaSq p x) := by
    rw [Real.log_exp]
    have hnum_sq : (L - M₁) ^ 2 ≤ (L - hwMu p x) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
    have hexpand : L ^ 2 / (2 * S) - (M₁ / S) * L ≤ (L - M₁) ^ 2 / (2 * S) := by
      have hid : (L - M₁) ^ 2 / (2 * S) = L ^ 2 / (2 * S) - (M₁ / S) * L + M₁ ^ 2 / (2 * S) := by
        field_simp [hS_pos.ne']; ring
      linarith [show 0 ≤ M₁ ^ 2 / (2 * S) by positivity]
    exact hexpand.trans (div_le_div₀ (sq_nonneg _) hnum_sq (mul_pos two_pos (hwSigmaSq_pos p x))
      (by linarith))
  have hsurv_le := hwCondSurvival_le_exp_of_bounds p hnum_nn hz_sq_ge
  rw [show -(L ^ 2 / (2 * S) - M₁ / S * L) = -L ^ 2 / (2 * S) + M₁ / S * L by ring] at hsurv_le
  rw [hwIntegrand_def]; exact mul_le_mul_of_nonneg_right hsurv_le (hwMarginalPDFReal_nonneg p x)

private lemma hw_marginal_survival_upper_Ioc_split (p : HWParams) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ L in Filter.atTop,
      ∫ x in Set.Ioc (1 : ℝ) (M * L ^ (2 / p.k)), hwIntegrand p (Real.exp L) x ≤
        Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁))) := by
  let S : ℝ := p.σ₀ + p.σ₁
  have hS_pos : 0 < S := add_pos p.hσ₀ p.hσ₁
  let S₁ : ℝ := p.σ₀ + p.σ₁ * Real.exp (-p.σ₂)
  have hS₁_pos : 0 < S₁ := by linarith [p.hσ₀, mul_pos p.hσ₁ (Real.exp_pos (-p.σ₂))]
  have hS₁_lt : S₁ < S := by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p.hσ₂); dsimp only [S₁, S]; nlinarith [p.hσ₁]
  let r₀ : ℝ := 1 / (2 * S)
  have hr_lt : r₀ < 1 / (2 * S₁) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hcont_r : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ 2 / (2 * S₁)) 0 :=
    ((continuous_const.sub continuous_id).pow 2).div_const _ |>.continuousAt
  rcases Metric.mem_nhds_iff.mp
    (hcont_r.preimage_mem_nhds (Ioi_mem_nhds (by simpa using hr_lt))) with ⟨δ, hδ_pos, hδ_sub⟩
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hr₀_le : r₀ ≤ (1 - ε) ^ 2 / (2 * S₁) := by
    refine (hδ_sub ?_).le
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hexp_lt_one : 2 * p.μ₂ / p.k < 1 := by rw [div_lt_one p.hk]; exact p.hk_gt
  have hratio_tendsto : Filter.Tendsto
      (fun L : ℝ ↦ |p.μ₀| * L ^ (-1 : ℝ) + (p.μ₁ * M ^ p.μ₂) * L ^ (2 * p.μ₂ / p.k - 1))
      Filter.atTop (𝓝 0) := by
    have ht1 : Tendsto (fun L : ℝ ↦ |p.μ₀| * L ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop zero_lt_one)
    have ht2 : Tendsto (fun L : ℝ ↦ (p.μ₁ * M ^ p.μ₂) * L ^ (2 * p.μ₂ / p.k - 1)) atTop (𝓝 0) := by
      rw [show (fun L : ℝ ↦ (p.μ₁ * M ^ p.μ₂) * L ^ (2 * p.μ₂ / p.k - 1)) =
        fun L : ℝ ↦ (p.μ₁ * M ^ p.μ₂) * L ^ (-(1 - 2 * p.μ₂ / p.k)) by funext L; ring_nf]
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hexp_lt_one))
    simpa using ht1.add ht2
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    hratio_tendsto.eventually (Iic_mem_nhds hε_pos)] with L hL1 hrat
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  set x_split : ℝ := M * L ^ (2 / p.k)
  have hmu_bound : |p.μ₀| + p.μ₁ * x_split ^ p.μ₂ ≤ ε * L := by
    have hpow_eq : x_split ^ p.μ₂ = M ^ p.μ₂ * L ^ (2 * p.μ₂ / p.k) := by
      dsimp only [x_split]
      rw [Real.mul_rpow hM.le (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_mul hL_pos.le]
      congr 2; ring
    have hident : (|p.μ₀| * L ^ (-1 : ℝ) + (p.μ₁ * M ^ p.μ₂) * L ^ (2 * p.μ₂ / p.k - 1)) * L =
        |p.μ₀| + p.μ₁ * x_split ^ p.μ₂ := by
      rw [hpow_eq, add_mul, mul_assoc, ← Real.rpow_add_one hL_pos.ne', neg_add_cancel,
        Real.rpow_zero, mul_one, mul_assoc, ← Real.rpow_add_one hL_pos.ne', sub_add_cancel]; ring
    linarith [mul_le_mul_of_nonneg_right hrat hL_pos.le]
  refine setIntegral_hwIntegrand_le_const_mul_pdf p _ _ (Real.exp_pos _).le measurableSet_Ioc
    fun x hx ↦ ?_
  have hx_pos : 0 < x := zero_lt_one.trans hx.1
  have hmu_le : hwMu p x ≤ ε * L := by
    rw [hwMu_def]
    have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx_pos.le hx.2 p.hμ₂_pos.le) p.hμ₁.le
    linarith [le_abs_self p.μ₀]
  have hsig_le : hwSigmaSq p x ≤ S₁ := by
    rw [hwSigmaSq_def]
    have := Real.exp_le_exp.mpr (by nlinarith [p.hσ₂, hx.1] : -p.σ₂ * x ≤ -p.σ₂)
    dsimp only [S₁]; nlinarith [p.hσ₁]
  have hnum_ge : (1 - ε) * L ≤ L - hwMu p x := by linarith
  have hnum_nn : 0 ≤ Real.log (Real.exp L) - hwMu p x := by
    rw [Real.log_exp]; exact le_trans (mul_nonneg (by linarith) hL_pos.le) hnum_ge
  have hz_sq_ge : L ^ 2 / (2 * S) ≤
      (Real.log (Real.exp L) - hwMu p x) ^ 2 / (2 * hwSigmaSq p x) := by
    rw [Real.log_exp]
    have hnum_sq : ((1 - ε) * L) ^ 2 ≤ (L - hwMu p x) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg (by linarith) hL_pos.le),
        abs_of_nonneg (le_trans (mul_nonneg (by linarith) hL_pos.le) hnum_ge)]; exact hnum_ge)
    calc L ^ 2 / (2 * S) = r₀ * L ^ 2 := by dsimp only [r₀]; ring
      _ ≤ ((1 - ε) ^ 2 / (2 * S₁)) * L ^ 2 := mul_le_mul_of_nonneg_right hr₀_le (sq_nonneg L)
      _ = ((1 - ε) * L) ^ 2 / (2 * S₁) := by ring
      _ ≤ (L - hwMu p x) ^ 2 / (2 * hwSigmaSq p x) :=
          div_le_div₀ (sq_nonneg _) hnum_sq (mul_pos two_pos (hwSigmaSq_pos p x)) (by linarith)
  have hsurv_le : hwCondSurvival p x (Real.exp L) ≤ Real.exp (-L ^ 2 / (2 * S)) := by
    simpa only [neg_div] using hwCondSurvival_le_exp_of_bounds p hnum_nn hz_sq_ge
  rw [hwIntegrand_def]; exact mul_le_mul_of_nonneg_right hsurv_le (hwMarginalPDFReal_nonneg p x)

private lemma hw_marginal_survival_upper_Ioi_split (p : HWParams) :
    ∃ M > 0, ∀ᶠ L in Filter.atTop,
      1 < M * L ^ (2 / p.k) ∧
      ∫ x in Set.Ioi (M * L ^ (2 / p.k)), hwIntegrand p (Real.exp L) x ≤
        Real.exp (-L ^ 2 / (2 * (p.σ₀ + p.σ₁))) := by
  let S : ℝ := p.σ₀ + p.σ₁
  have hS_pos : 0 < S := add_pos p.hσ₀ p.hσ₁
  have hlamk_pos : 0 < p.lam ^ p.k := Real.rpow_pos_of_pos p.hlam p.k
  let c_m : ℝ := p.lam ^ p.k / (2 * S) + 1
  have hc_m_pos : 0 < c_m := add_pos (div_pos hlamk_pos (mul_pos two_pos hS_pos)) zero_lt_one
  let M : ℝ := c_m ^ (1 / p.k)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hc_m_pos _
  have hM_pow : (M / p.lam) ^ p.k = c_m / p.lam ^ p.k := by
    rw [Real.div_rpow hM_pos.le p.hlam.le]; dsimp only [M]
    rw [← Real.rpow_mul hc_m_pos.le, one_div_mul_cancel p.hk.ne', Real.rpow_one]
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    (Tendsto.const_mul_atTop hM_pos (tendsto_rpow_atTop (div_pos two_pos p.hk))).eventually
      (Filter.eventually_gt_atTop (max 1 p.u))] with L hL_pos hx_gt
  set x_split : ℝ := M * L ^ (2 / p.k)
  have hpdf_eq : ∫ x in Set.Ioi x_split, hwMarginalPDFReal p x =
      Real.exp (-(x_split / p.lam) ^ p.k) := by
    rw [← hwMarginalMeasure_real_Ioi_of_ge p (le_of_lt ((le_max_right 1 p.u).trans_lt hx_gt)),
      hwMarginalMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ (hwMarginalPDFReal_nonneg p)) measurableSet_Ioi
        (integrable_hwMarginalPDFReal p).integrableOn.aemeasurable]
  have hexp_ge : L ^ 2 / (2 * S) ≤ (x_split / p.lam) ^ p.k := by
    rw [show x_split / p.lam = (M / p.lam) * L ^ (2 / p.k) by dsimp only [x_split]; ring,
      Real.mul_rpow (div_nonneg hM_pos.le p.hlam.le) (Real.rpow_nonneg hL_pos.le _),
      hM_pow, ← Real.rpow_mul hL_pos.le, div_mul_cancel₀ _ p.hk.ne', Real.rpow_two]
    have hc_ge : 1 / (2 * S) ≤ c_m / p.lam ^ p.k := by
      have hid : c_m / p.lam ^ p.k = 1 / (2 * S) + 1 / p.lam ^ p.k := by
        dsimp only [c_m]; field_simp [hlamk_pos.ne', hS_pos.ne']
      linarith [one_div_pos.mpr hlamk_pos]
    calc L ^ 2 / (2 * S) = (1 / (2 * S)) * L ^ 2 := by ring
      _ ≤ (c_m / p.lam ^ p.k) * L ^ 2 := mul_le_mul_of_nonneg_right hc_ge (sq_nonneg L)
  refine ⟨(le_max_left 1 p.u).trans_lt hx_gt,
    (setIntegral_hwIntegrand_le_pdf p _ measurableSet_Ioi).trans ?_⟩
  rw [hpdf_eq, neg_div]; exact Real.exp_le_exp.mpr (by linarith)

private lemma hw_marginal_survival_upper (p : HWParams) :
    ∃ C_plus > 0, ∀ᶠ y in Filter.atTop,
      (hwJointMeasure p).snd.real (Set.Ioi y) ≤
        Real.exp (-(Real.log y) ^ 2 / (2 * (p.σ₀ + p.σ₁)) + C_plus * Real.log y) := by
  let S : ℝ := p.σ₀ + p.σ₁
  rcases hw_marginal_survival_upper_Ioc_one p with ⟨C₁, hC₁_pos, h_part1⟩
  rcases hw_marginal_survival_upper_Ioi_split p with ⟨M, hM_pos, h_part3⟩
  refine ⟨C₁ + 2, by linarith, ?_⟩
  have h_ev_L : ∀ᶠ L : ℝ in Filter.atTop,
      (hwJointMeasure p).snd.real (Set.Ioi (Real.exp L)) ≤
        Real.exp (-L ^ 2 / (2 * S) + (C₁ + 2) * L) := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 (|p.μ₀| + p.μ₁)),
      hw_marginal_survival_upper_Ioc_split p hM_pos, h_part3] with L hL hp2 ⟨h1_lt, hp3⟩
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hp1 := h_part1 L (le_trans (le_max_right _ _) hL)
    set x_split : ℝ := M * L ^ (2 / p.k)
    have hint := integrable_hwIntegrand p (Real.exp L)
    have hsplit : ∫ x in Set.Ioi (0 : ℝ), hwIntegrand p (Real.exp L) x =
        (∫ x in Set.Ioc (0 : ℝ) 1, hwIntegrand p (Real.exp L) x) +
        ((∫ x in Set.Ioc (1 : ℝ) x_split, hwIntegrand p (Real.exp L) x) +
          ∫ x in Set.Ioi x_split, hwIntegrand p (Real.exp L) x) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint.integrableOn hint.integrableOn,
        ← Set.Ioc_union_Ioi_eq_Ioi h1_lt.le,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint.integrableOn hint.integrableOn]
    have hbase_le : Real.exp (-L ^ 2 / (2 * S)) ≤ Real.exp (-L ^ 2 / (2 * S) + C₁ * L) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hthree : (3 : ℝ) ≤ Real.exp (2 * L) := by
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
      rw [← Real.exp_nat_mul] at hsq
      exact (by norm_num at hsq; linarith : (3 : ℝ) ≤ Real.exp 2).trans
        (Real.exp_le_exp.mpr (by linarith))
    rw [hwJointMeasure_snd_real_Ioi p (Real.exp_pos L)]
    simp_rw [← hwIntegrand_def]; rw [hsplit]
    calc (∫ x in Set.Ioc (0 : ℝ) 1, hwIntegrand p (Real.exp L) x) +
          ((∫ x in Set.Ioc (1 : ℝ) x_split, hwIntegrand p (Real.exp L) x) +
            ∫ x in Set.Ioi x_split, hwIntegrand p (Real.exp L) x)
        ≤ 3 * Real.exp (-L ^ 2 / (2 * S) + C₁ * L) := by linarith
      _ ≤ Real.exp (2 * L) * Real.exp (-L ^ 2 / (2 * S) + C₁ * L) :=
          mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
      _ = Real.exp (-L ^ 2 / (2 * S) + (C₁ + 2) * L) := by rw [← Real.exp_add]; congr 1; ring
  filter_upwards [Real.tendsto_log_atTop.eventually h_ev_L,
    Filter.eventually_gt_atTop (0 : ℝ)] with y hy_log hy_pos
  simpa [Real.exp_log hy_pos] using hy_log

/-- Two-sided logarithmic tail bounds for the second marginal survival probability
$\mathbb{P}(Y > y) = \exp\{-\log^2 y / (2(\sigma_0 + \sigma_1)) + O(\log y)\}$
as $y \to \infty$ (`paper3_extremes.tex:450–456`). -/
theorem hw_marginal_survival_bounds (p : HWParams) :
    ∃ C_minus > 0, ∃ C_plus > 0, ∀ᶠ y in Filter.atTop,
      Real.exp (-(Real.log y) ^ 2 / (2 * (p.σ₀ + p.σ₁)) - C_minus * Real.log y) ≤
        (hwJointMeasure p).snd.real (Set.Ioi y) ∧
      (hwJointMeasure p).snd.real (Set.Ioi y) ≤
        Real.exp (-(Real.log y) ^ 2 / (2 * (p.σ₀ + p.σ₁)) + C_plus * Real.log y) := by
  rcases hw_marginal_survival_lower p with ⟨C_minus, hCm, h_lo⟩
  rcases hw_marginal_survival_upper p with ⟨C_plus, hCp, h_hi⟩
  refine ⟨C_minus, hCm, C_plus, hCp, ?_⟩
  filter_upwards [h_lo, h_hi] with y hlo hhi using ⟨hlo, hhi⟩

/-! ### 3. Exponential-Scale Quantile Inversion (`hw_quantile_snd_bounds`) -/

private lemma isProbabilityMeasure_hwJointMeasure_snd (p : HWParams) :
    IsProbabilityMeasure (hwJointMeasure p).snd := by
  have := isProbabilityMeasure_hwJointMeasure p; infer_instance

private lemma hwJointMeasure_snd_quantile_le_iff (p : HWParams) {u y : ℝ} (hu : 0 < u) :
    (hwJointMeasure p).snd.quantile (1 - Real.exp (-u)) ≤ y ↔
      (hwJointMeasure p).snd.real (Set.Ioi y) ≤ Real.exp (-u) := by
  have := isProbabilityMeasure_hwJointMeasure_snd p
  rw [Measure.quantile_le_iff (hwJointMeasure p).snd
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)))
      (sub_lt_self 1 (Real.exp_pos (-u))),
    Measure.measureReal_Ioi_eq_one_sub_cdf]
  constructor <;> intro h <;> linarith

private lemma lt_hwJointMeasure_snd_quantile_iff (p : HWParams) {u y : ℝ} (hu : 0 < u) :
    y < (hwJointMeasure p).snd.quantile (1 - Real.exp (-u)) ↔
      Real.exp (-u) < (hwJointMeasure p).snd.real (Set.Ioi y) := by
  have := isProbabilityMeasure_hwJointMeasure_snd p
  rw [Measure.lt_quantile_iff (hwJointMeasure p).snd
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)))
      (sub_lt_self 1 (Real.exp_pos (-u))),
    Measure.measureReal_Ioi_eq_one_sub_cdf]
  constructor <;> intro h <;> linarith

/-- Quantile inversion on standard exponential margins for the second marginal $Y$:
$\log F_Y^{-1}(1 - \mathrm{e}^{-u}) = \sqrt{2(\sigma_0 + \sigma_1) u} + O(1)$ as $u \to \infty$
(`paper3_extremes.tex:463–465`). -/
theorem hw_quantile_snd_bounds (p : HWParams) :
    ∃ C_q > 0, ∀ᶠ u in Filter.atTop,
      Real.sqrt (2 * (p.σ₀ + p.σ₁) * u) - C_q ≤
        Real.log ((hwJointMeasure p).snd.quantile (1 - Real.exp (-u))) ∧
      Real.log ((hwJointMeasure p).snd.quantile (1 - Real.exp (-u))) ≤
        Real.sqrt (2 * (p.σ₀ + p.σ₁) * u) + C_q := by
  let S : ℝ := p.σ₀ + p.σ₁
  have hS_pos : 0 < S := add_pos p.hσ₀ p.hσ₁
  rcases hw_marginal_survival_bounds p with ⟨C_minus, hCm, C_plus, hCp, h_surv⟩
  let C_q : ℝ := 2 * S * (C_plus + C_minus) + 1
  have hCq_pos : 0 < C_q := by positivity
  have hR_atTop : Filter.Tendsto (fun u : ℝ ↦ Real.sqrt (2 * S * u)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (mul_pos two_pos hS_pos) tendsto_id)
  refine ⟨C_q, hCq_pos, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    hR_atTop.eventually (Filter.eventually_ge_atTop (C_q ^ 2 + 1)),
    (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right atTop (-C_q) hR_atTop)).eventually
      h_surv,
    (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right atTop C_q hR_atTop)).eventually
      h_surv] with u hu hR_large h_slo h_shi
  set R : ℝ := Real.sqrt (2 * S * u)
  have hR_sq : R ^ 2 = 2 * S * u := Real.sq_sqrt (by positivity)
  set y_lo : ℝ := Real.exp (R - C_q)
  set y_hi : ℝ := Real.exp (R + C_q)
  have hcq_def : C_q = 2 * S * (C_plus + C_minus) + 1 := rfl
  have hexp_lt : Real.exp (-u) < (hwJointMeasure p).snd.real (Set.Ioi y_lo) := by
    have hquad_lo : -u < -(Real.log y_lo) ^ 2 / (2 * S) - C_minus * Real.log y_lo := by
      rw [Real.log_exp]
      have hid : -(R - C_q) ^ 2 / (2 * S) - C_minus * (R - C_q) =
          -u + (C_q / S - C_minus) * R + C_q * (C_minus - C_q / (2 * S)) := by
        rw [show -(R - C_q) ^ 2 = -(R ^ 2) + 2 * R * C_q - C_q ^ 2 by ring, hR_sq]
        field_simp [hS_pos.ne']; ring
      rw [hid]
      have hslope : 1 / S ≤ C_q / S - C_minus := by
        rw [hcq_def]; field_simp [hS_pos.ne']; nlinarith
      have hterm1 : (1 / S) * R ≤ (C_q / S - C_minus) * R :=
        mul_le_mul_of_nonneg_right hslope (Real.sqrt_nonneg _)
      have hterm2 : -(C_q ^ 2 / (2 * S)) ≤ C_q * (C_minus - C_q / (2 * S)) := by
        have hprod : C_q * (C_minus - C_q / (2 * S)) = -(C_q ^ 2 / (2 * S)) + C_q * C_minus := by
          ring
        linarith [mul_pos hCq_pos hCm]
      have hR_div : C_q ^ 2 / S + 1 / S ≤ (1 / S) * R := by
        have hm := mul_le_mul_of_nonneg_left hR_large (one_div_nonneg.mpr hS_pos.le)
        have hdist : 1 / S * (C_q ^ 2 + 1) = C_q ^ 2 / S + 1 / S := by ring
        linarith
      have hhalf_le : C_q ^ 2 / (2 * S) ≤ C_q ^ 2 / S :=
        div_le_div_of_nonneg_left (sq_nonneg C_q) hS_pos (by linarith)
      linarith [one_div_pos.mpr hS_pos]
    exact (Real.exp_lt_exp.mpr hquad_lo).trans_le h_slo.1
  have hsurv_hi : (hwJointMeasure p).snd.real (Set.Ioi y_hi) ≤ Real.exp (-u) := by
    have hquad_hi : -(Real.log y_hi) ^ 2 / (2 * S) + C_plus * Real.log y_hi ≤ -u := by
      rw [Real.log_exp]
      have hid : -(R + C_q) ^ 2 / (2 * S) + C_plus * (R + C_q) =
          -u - (C_q / S - C_plus) * R - C_q * (C_q / (2 * S) - C_plus) := by
        rw [show -(R + C_q) ^ 2 = -(R ^ 2) - 2 * R * C_q - C_q ^ 2 by ring, hR_sq]
        field_simp [hS_pos.ne']; ring
      rw [hid]
      have hslope : 0 ≤ C_q / S - C_plus := by rw [hcq_def]; field_simp [hS_pos.ne']; nlinarith
      have hconst : 0 ≤ C_q / (2 * S) - C_plus := by
        rw [hcq_def]; field_simp [hS_pos.ne']; nlinarith
      linarith [mul_nonneg hslope (Real.sqrt_nonneg (2 * S * u)), mul_nonneg hCq_pos.le hconst]
    exact h_shi.2.trans (Real.exp_le_exp.mpr hquad_hi)
  have hq_gt := (lt_hwJointMeasure_snd_quantile_iff p hu).mpr hexp_lt
  have hq_le := (hwJointMeasure_snd_quantile_le_iff p hu).mpr hsurv_hi
  exact ⟨by simpa [y_lo, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hq_gt.le,
    by simpa [y_hi, Real.log_exp] using Real.log_le_log ((Real.exp_pos _).trans hq_gt) hq_le⟩

/-! ### 4. Joint Exponential-Scale Survival Bounds (`hw_expScaleJointSurvival_bounds`) -/

private lemma integral_hwMarginalPDFReal_Ioi_weibull (p : HWParams) {c : ℝ}
    (hc : (p.u / p.lam) ^ p.k < c) :
    ∫ x in Set.Ioi (p.lam * c ^ (1 / p.k)), hwMarginalPDFReal p x = Real.exp (-c) := by
  have hc_pos : 0 < c := (Real.rpow_pos_of_pos (div_pos p.hu p.hlam) p.k).trans hc
  have hu_le : p.u ≤ p.lam * c ^ (1 / p.k) := by
    have h1 : p.u / p.lam ≤ c ^ (1 / p.k) := by
      calc
        p.u / p.lam = ((p.u / p.lam) ^ p.k) ^ (1 / p.k) := by
          rw [← Real.rpow_mul (div_pos p.hu p.hlam).le, mul_one_div_cancel p.hk.ne', Real.rpow_one]
        _ ≤ c ^ (1 / p.k) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (div_pos p.hu p.hlam).le _) hc.le
            (one_div_nonneg.mpr p.hk.le)
    exact (div_le_iff₀' p.hlam).mp h1
  rw [← TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (hwMarginalPDFReal_nonneg p)) measurableSet_Ioi
      (integrable_hwMarginalPDFReal p).integrableOn.aemeasurable,
    ← hwMarginalMeasure_def, hwMarginalMeasure_real_Ioi_of_ge p hu_le]
  congr 1
  rw [mul_div_cancel_left₀ _ p.hlam.ne', ← Real.rpow_mul hc_pos.le,
    one_div_mul_cancel p.hk.ne', Real.rpow_one]

private lemma eventually_mul_exp_neg_x₀_le_one (p : HWParams) :
    ∀ᶠ u in Filter.atTop, u * Real.exp (-p.σ₂ * (p.lam * u ^ (1 / p.k))) ≤ 1 := by
  let m : ℕ := ⌈2 * p.k⌉₊ + 1
  have hm_ge : 2 * p.k ≤ (m : ℝ) := (Nat.le_ceil (2 * p.k)).trans (by norm_cast; omega)
  let c : ℝ := p.σ₂ * p.lam
  have hc_pos : 0 < c := mul_pos p.hσ₂ p.hlam
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  filter_upwards [Filter.eventually_ge_atTop (max 1 ((m.factorial : ℝ) / c ^ m))] with u hu
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  set t : ℝ := c * u ^ (1 / p.k)
  have hterm_le : t ^ m / (m.factorial : ℝ) ≤ Real.exp t :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (mul_pos hc_pos (Real.rpow_pos_of_pos hu_pos _)).le (m + 1))
  have hu_le_tm : c ^ m * u ^ 2 ≤ t ^ m := by
    have hu_le_rpow : u ^ 2 ≤ u ^ ((m : ℝ) / p.k) := by
      rw [← Real.rpow_two u]
      exact Real.rpow_le_rpow_of_exponent_le hu1 ((le_div_iff₀ p.hk).mpr (by linarith))
    have ht_pow : t ^ m = c ^ m * u ^ ((m : ℝ) / p.k) := by
      dsimp only [t]; rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / p.k)) m,
        ← Real.rpow_mul hu_pos.le]
      congr 2; ring
    rw [ht_pow]; exact mul_le_mul_of_nonneg_left hu_le_rpow (pow_nonneg hc_pos.le m)
  have hu_le_exp : u ≤ Real.exp t := by
    have h2 : (m.factorial : ℝ) ≤ c ^ m * u := by
      have := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hu) (pow_pos hc_pos m).le
      rwa [mul_div_cancel₀ _ (pow_pos hc_pos m).ne'] at this
    exact ((le_div_iff₀' hfact_pos).mpr
      (calc (m.factorial : ℝ) * u ≤ (c ^ m * u) * u := mul_le_mul_of_nonneg_right h2 hu_pos.le
        _ = c ^ m * u ^ 2 := by ring
        _ ≤ t ^ m := hu_le_tm)).trans hterm_le
  rw [show -p.σ₂ * (p.lam * u ^ (1 / p.k)) = -t by dsimp only [t, c]; ring,
    Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
  exact hu_le_exp

private lemma hwMu_le_const_mul_rpow (p : HWParams) {x c u : ℝ} (hx_pos : 0 < x) (hu_pos : 0 < u)
    (hu1 : 1 ≤ u) (hc : 0 < c) (hxc : x ≤ p.lam * (c * u) ^ (1 / p.k)) :
    hwMu p x ≤ (|p.μ₀| + p.μ₁ * p.lam ^ p.μ₂ * c ^ (p.μ₂ / p.k)) * u ^ (p.μ₂ / p.k) := by
  have h1 : |p.μ₀| ≤ |p.μ₀| * u ^ (p.μ₂ / p.k) :=
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hu1 (div_pos p.hμ₂_pos p.hk).le)
  have hxrpow : x ^ p.μ₂ ≤ p.lam ^ p.μ₂ * c ^ (p.μ₂ / p.k) * u ^ (p.μ₂ / p.k) := by
    calc x ^ p.μ₂ ≤ (p.lam * (c * u) ^ (1 / p.k)) ^ p.μ₂ :=
          Real.rpow_le_rpow hx_pos.le hxc p.hμ₂_pos.le
      _ = p.lam ^ p.μ₂ * ((c * u) ^ (1 / p.k)) ^ p.μ₂ :=
          Real.mul_rpow p.hlam.le (Real.rpow_nonneg (by positivity) _)
      _ = p.lam ^ p.μ₂ * (c * u) ^ (p.μ₂ / p.k) := by
          rw [← Real.rpow_mul (by positivity)]; congr 2; ring
      _ = p.lam ^ p.μ₂ * c ^ (p.μ₂ / p.k) * u ^ (p.μ₂ / p.k) := by
          rw [Real.mul_rpow hc.le hu_pos.le, mul_assoc]
  rw [hwMu_def]
  have hmul : p.μ₁ * x ^ p.μ₂ ≤ p.μ₁ * p.lam ^ p.μ₂ * c ^ (p.μ₂ / p.k) * u ^ (p.μ₂ / p.k) := by
    nlinarith [mul_le_mul_of_nonneg_left hxrpow p.hμ₁.le]
  linarith [le_abs_self p.μ₀]

private lemma hw_expScaleJointSurvival_eq_setIntegral (p : HWParams) :
    ∀ᶠ u in Filter.atTop,
      0 < (hwJointMeasure p).snd.quantile (1 - Real.exp (-u)) ∧
      ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u =
        ∫ x in Set.Ioi (p.lam * u ^ (1 / p.k)),
          hwIntegrand p ((hwJointMeasure p).snd.quantile (1 - Real.exp (-u))) x := by
  let S : ℝ := p.σ₀ + p.σ₁
  have hS_pos : 0 < S := add_pos p.hσ₀ p.hσ₁
  rcases hw_quantile_snd_bounds p with ⟨C_q, _hCq, hq_bounds⟩
  have hR_atTop : Filter.Tendsto (fun u : ℝ ↦ Real.sqrt (2 * S * u)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (mul_pos two_pos hS_pos) tendsto_id)
  let u₀ : ℝ := max 1 ((p.u / p.lam) ^ p.k + 1)
  filter_upwards [Filter.eventually_gt_atTop u₀,
    hR_atTop.eventually (Filter.eventually_ge_atTop (C_q + 1)), hq_bounds] with u hu hR_ge hq_b
  have hu_pos : 0 < u := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hu.le
  have hu_tail : (p.u / p.lam) ^ p.k < u := by
    have := lt_of_le_of_lt (le_max_right 1 ((p.u / p.lam) ^ p.k + 1)) hu; linarith
  set q_Y : ℝ := (hwJointMeasure p).snd.quantile (1 - Real.exp (-u))
  have hlog_ge_one : 1 ≤ Real.log q_Y := by
    have := hq_b.1; dsimp only [S] at hR_ge; linarith
  have hqY_pos : 0 < q_Y := by
    by_contra hnonpos; push Not at hnonpos
    have hq_nonneg : 0 ≤ q_Y := by
      have := isProbabilityMeasure_hwJointMeasure_snd p
      dsimp only [q_Y]; rw [Measure.quantile_def]
      refine Real.sInf_nonneg fun x hx ↦ ?_
      simp only [Set.mem_ofPred_eq] at hx
      by_contra hx_neg; push Not at hx_neg
      have hcdf0 : cdf (hwJointMeasure p).snd x = 0 := by
        rw [cdf_eq_real, measureReal_def, Measure.snd_apply measurableSet_Iic]
        have hnull : (hwJointMeasure p) (Prod.snd ⁻¹' Set.Iic x) = 0 := by
          rw [hwJointMeasure_def, withDensity_apply _ (measurable_snd measurableSet_Iic)]
          refine setLIntegral_eq_zero (measurable_snd measurableSet_Iic) fun z hz ↦ ?_
          rw [Set.mem_preimage, Set.mem_Iic] at hz
          rw [hwJointPDFReal_def, ite_eq_right_iff.mpr (fun h : 0 < z.1 ∧ 0 < z.2 ↦
            absurd (hz.trans_lt hx_neg) (not_lt.mpr h.2.le)), ENNReal.ofReal_zero]; rfl
        rw [hnull, ENNReal.toReal_zero]
      linarith [sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos))]
    rw [le_antisymm hnonpos hq_nonneg, Real.log_zero] at hlog_ge_one; linarith
  have hfst_q : (hwJointMeasure p).fst.quantile (1 - Real.exp (-u)) = p.lam * u ^ (1 / p.k) := by
    rw [hwJointMeasure_fst p, quantile_hwMarginalMeasure_one_sub_exp p hu_tail]
  refine ⟨hqY_pos, ?_⟩
  rw [ProbabilityTheory.expScaleJointSurvival_def, hfst_q,
    hwJointMeasure_real_Ioi_prod_Ioi p
      (mul_nonneg p.hlam.le (Real.rpow_nonneg hu_pos.le _)) hqY_pos]
  simp_rw [← hwIntegrand_def]

private lemma hw_log_qY_sub_hwMu_ge {S C_q C_mu u b lqy mu : ℝ}
    (hu_pos : 0 < u) (hS_pos : 0 < S) (hCq_pos : 0 < C_q) (humin : 1 ≤ u ^ b)
    (hrat : (C_q + C_mu) / Real.sqrt (2 * S) * u ^ (-(1 / 2 - b)) ≤ 1)
    (hlqy : Real.sqrt (2 * S * u) - C_q ≤ lqy) (hmu : mu ≤ C_mu * u ^ b) :
    0 ≤ Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) - (C_q + C_mu) * u ^ b ∧
      Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) - (C_q + C_mu) * u ^ b ≤ lqy - mu := by
  have hsqrt_pos : 0 < Real.sqrt (2 * S) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_eq : Real.sqrt (2 * S * u) = Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by positivity) u, Real.sqrt_eq_rpow u]
  have hmul := mul_le_mul_of_nonneg_right hrat
    (mul_nonneg hsqrt_pos.le (Real.rpow_nonneg hu_pos.le (1 / 2 : ℝ)))
  have hident : (((C_q + C_mu) / Real.sqrt (2 * S)) * u ^ (-(1 / 2 - b))) *
      (Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ)) = (C_q + C_mu) * u ^ b := by
    calc _ = ((C_q + C_mu) / Real.sqrt (2 * S) * Real.sqrt (2 * S)) *
          (u ^ (-(1 / 2 - b)) * u ^ (1 / 2 : ℝ)) := by ring
      _ = (C_q + C_mu) * u ^ b := by
          rw [div_mul_cancel₀ _ hsqrt_pos.ne', rpow_neg_half_sub_mul_half hu_pos]
  have hcq_le : C_q ≤ C_q * u ^ b := le_mul_of_one_le_right hCq_pos.le humin
  exact ⟨by linarith, by linarith⟩

private lemma hw_expScaleJointSurvival_upper (p : HWParams) :
    ∃ C_hi > 0, ∀ᶠ u in Filter.atTop,
      ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u ≤
        Real.exp (-(2 + p.σ₁ / p.σ₀) * u + C_hi * u ^ (1 / 2 + p.μ₂ / p.k)) := by
  let S : ℝ := p.σ₀ + p.σ₁
  have hS_pos : 0 < S := add_pos p.hσ₀ p.hσ₁
  let r : ℝ := 2 + p.σ₁ / p.σ₀
  have hr_sub_one : r - 1 = S / p.σ₀ := by dsimp only [r, S]; field_simp [p.hσ₀.ne']; ring
  let α : ℝ := 1 / 2 + p.μ₂ / p.k
  have hμk_pos : 0 < p.μ₂ / p.k := div_pos p.hμ₂_pos p.hk
  have hμk_lt : p.μ₂ / p.k < 1 / 2 := by rw [div_lt_div_iff₀ p.hk two_pos]; linarith [p.hk_gt]
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  rcases hw_quantile_snd_bounds p with ⟨C_q, hCq_pos, hq_bounds⟩
  let C_mu : ℝ := |p.μ₀| + p.μ₁ * p.lam ^ p.μ₂ * (r + 1) ^ (p.μ₂ / p.k)
  let K_σ : ℝ := (S * p.σ₁) / p.σ₀ ^ 2
  have hKσ_pos : 0 < K_σ := div_pos (mul_pos hS_pos p.hσ₁) (sq_pos_of_pos p.hσ₀)
  let C_2 : ℝ := (Real.sqrt (2 * S) * (C_q + C_mu)) / p.σ₀
  have hCmu_pos : 0 < C_mu := by
    have : 0 < p.μ₁ * p.lam ^ p.μ₂ * (r + 1) ^ (p.μ₂ / p.k) :=
      mul_pos (mul_pos p.hμ₁ (Real.rpow_pos_of_pos p.hlam p.μ₂))
        (Real.rpow_pos_of_pos (by dsimp only [r]; linarith [div_pos p.hσ₁ p.hσ₀]) _)
    linarith [abs_nonneg p.μ₀]
  have hC2_pos : 0 < C_2 :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)) p.hσ₀
  let C_tot : ℝ := K_σ + C_2
  have hCtot_pos : 0 < C_tot := add_pos hKσ_pos hC2_pos
  have hratio_tendsto : Filter.Tendsto
      (fun u : ℝ ↦ ((C_q + C_mu) / Real.sqrt (2 * S)) * u ^ (-(1 / 2 - p.μ₂ / p.k)))
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hμk_lt))
  let u₀ : ℝ := max 1 ((p.u / p.lam) ^ p.k + 1)
  refine ⟨C_tot + 1, by linarith, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop u₀, Filter.eventually_ge_atTop (K_σ / (r - 1)),
    hq_bounds, hratio_tendsto.eventually (Iic_mem_nhds zero_lt_one),
    eventually_mul_exp_neg_x₀_le_one p,
    hw_expScaleJointSurvival_eq_setIntegral p] with u hu hu_kσ hq_b hrat hexp_u ⟨_, hsurv_eq⟩
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu.le
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hu_tail : (p.u / p.lam) ^ p.k < u := by
    have := lt_of_le_of_lt (le_max_right 1 ((p.u / p.lam) ^ p.k + 1)) hu; linarith
  set x₀ : ℝ := p.lam * u ^ (1 / p.k)
  set x_hi : ℝ := p.lam * ((r + 1) * u) ^ (1 / p.k)
  set q_Y : ℝ := (hwJointMeasure p).snd.quantile (1 - Real.exp (-u))
  have hx₀_lt_hi : x₀ < x_hi := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu_pos.le
    (by dsimp only [r]; nlinarith [div_pos p.hσ₁ p.hσ₀]) (one_div_pos.mpr p.hk)) p.hlam
  have hpdf_Ioc : ∫ x in Set.Ioc x₀ x_hi, hwMarginalPDFReal p x ≤ Real.exp (-u) := by
    rw [← integral_hwMarginalPDFReal_Ioi_weibull p hu_tail]
    exact setIntegral_mono_set (integrable_hwMarginalPDFReal p).integrableOn
      (ae_of_all _ (hwMarginalPDFReal_nonneg p)) Set.Ioc_subset_Ioi_self.eventuallySubset
  have humin_ge_one : 1 ≤ u ^ (p.μ₂ / p.k) := Real.one_le_rpow hu1 hμk_pos.le
  have hualpha_ge_one : 1 ≤ u ^ α := Real.one_le_rpow hu1 hα_pos.le
  have hpt_Ioc : ∀ x ∈ Set.Ioc x₀ x_hi, hwIntegrand p q_Y x ≤
      Real.exp (-(r - 1) * u + C_tot * u ^ α) * hwMarginalPDFReal p x := fun x hx ↦ by
    have hx_pos : 0 < x := (mul_pos p.hlam (Real.rpow_pos_of_pos hu_pos _)).trans hx.1
    have hmu_le : hwMu p x ≤ C_mu * u ^ (p.μ₂ / p.k) :=
      hwMu_le_const_mul_rpow p hx_pos hu_pos hu1
        (by dsimp only [r]; linarith [div_pos p.hσ₁ p.hσ₀]) hx.2
    obtain ⟨hdiff_nn, hnum_ge⟩ :=
      hw_log_qY_sub_hwMu_ge hu_pos hS_pos hCq_pos humin_ge_one hrat hq_b.1 hmu_le
    have hsig_le : hwSigmaSq p x ≤ p.σ₀ + p.σ₁ * u⁻¹ := by
      rw [hwSigmaSq_def]
      have hexp_x := Real.exp_le_exp.mpr (by nlinarith [p.hσ₂, hx.1] : -p.σ₂ * x ≤ -p.σ₂ * x₀)
      have hexp_inv : Real.exp (-p.σ₂ * x₀) ≤ u⁻¹ := by
        have hneg_eq : -p.σ₂ * x₀ = -(p.σ₂ * x₀) := by ring
        rw [hneg_eq, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hu_pos]
        have hmul := mul_le_mul_of_nonneg_right hexp_u (Real.exp_pos (p.σ₂ * x₀)).le
        rwa [hneg_eq, Real.exp_neg, one_mul, mul_assoc,
          inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one] at hmul
      nlinarith [p.hσ₁]
    have hz_sq_ge : (r - 1) * u - C_tot * u ^ α ≤
        (Real.log q_Y - hwMu p x) ^ 2 / (2 * hwSigmaSq p x) := by
      have hnum_sq : (Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) - (C_q + C_mu) * u ^ (p.μ₂ / p.k)) ^ 2 ≤
          (Real.log q_Y - hwMu p x) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg hdiff_nn, abs_of_nonneg (hdiff_nn.trans hnum_ge)]; exact hnum_ge)
      have hnum_expand : 2 * S * u - 2 * Real.sqrt (2 * S) * (C_q + C_mu) * u ^ α ≤
          (Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) - (C_q + C_mu) * u ^ (p.μ₂ / p.k)) ^ 2 := by
        have hexp_id : (Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) - (C_q + C_mu) * u ^ (p.μ₂ / p.k)) ^ 2 =
            (Real.sqrt (2 * S)) ^ 2 * (u ^ (1 / 2 : ℝ)) ^ 2 -
              2 * Real.sqrt (2 * S) * (C_q + C_mu) * (u ^ (1 / 2 : ℝ) * u ^ (p.μ₂ / p.k)) +
              ((C_q + C_mu) * u ^ (p.μ₂ / p.k)) ^ 2 := by ring
        rw [hexp_id, Real.sq_sqrt (by positivity), rpow_half_sq hu_pos.le,
          rpow_half_mul_rpow hu_pos]
        linarith [sq_nonneg ((C_q + C_mu) * u ^ (p.μ₂ / p.k))]
      have hlead : (r - 1) * u - K_σ ≤ (2 * S * u) / (2 * hwSigmaSq p x) := by
        rw [show (2 * S * u) / (2 * hwSigmaSq p x) = (S * u) / hwSigmaSq p x by ring,
          le_div_iff₀ (hwSigmaSq_pos p x)]
        have hmul1 := mul_le_mul_of_nonneg_left hsig_le (sub_nonneg.mpr
          ((div_le_iff₀' (by dsimp only [r]; linarith [div_pos p.hσ₁ p.hσ₀] : 0 < r - 1)).mp
            hu_kσ))
        have hprod_id : ((r - 1) * u - K_σ) * (p.σ₀ + p.σ₁ * u⁻¹) =
            S * u - (K_σ * p.σ₁) * u⁻¹ := by
          rw [hr_sub_one]; dsimp only [K_σ]; field_simp [p.hσ₀.ne', hu_pos.ne']; ring
        linarith [mul_nonneg (mul_nonneg hKσ_pos.le p.hσ₁.le) (inv_nonneg.mpr hu_pos.le)]
      have hsub_term : (2 * Real.sqrt (2 * S) * (C_q + C_mu) * u ^ α) / (2 * hwSigmaSq p x) ≤
          C_2 * u ^ α := by
        have hdiv_eq :
            (2 * Real.sqrt (2 * S) * (C_q + C_mu) * u ^ α) / (2 * p.σ₀) = C_2 * u ^ α := by
          dsimp only [C_2]; field_simp [p.hσ₀.ne']
        rw [← hdiv_eq]
        exact div_le_div₀ (by positivity) le_rfl (mul_pos two_pos p.hσ₀)
          (mul_le_mul_of_nonneg_left (hwSigmaSq_ge_sigma0 p x) zero_le_two)
      have hKσ_le : K_σ ≤ K_σ * u ^ α := le_mul_of_one_le_right hKσ_pos.le hualpha_ge_one
      have hCtot_id : C_tot * u ^ α = K_σ * u ^ α + C_2 * u ^ α := by dsimp only [C_tot]; ring
      calc (r - 1) * u - C_tot * u ^ α ≤ ((r - 1) * u - K_σ) - C_2 * u ^ α := by linarith
        _ ≤ (2 * S * u) / (2 * hwSigmaSq p x) -
              (2 * Real.sqrt (2 * S) * (C_q + C_mu) * u ^ α) / (2 * hwSigmaSq p x) := by linarith
        _ = (2 * S * u - 2 * Real.sqrt (2 * S) * (C_q + C_mu) * u ^ α) /
              (2 * hwSigmaSq p x) := by rw [sub_div]
        _ ≤ (Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) - (C_q + C_mu) * u ^ (p.μ₂ / p.k)) ^ 2 /
              (2 * hwSigmaSq p x) :=
            div_le_div_of_nonneg_right hnum_expand (mul_pos two_pos (hwSigmaSq_pos p x)).le
        _ ≤ (Real.log q_Y - hwMu p x) ^ 2 / (2 * hwSigmaSq p x) :=
            div_le_div_of_nonneg_right hnum_sq (mul_pos two_pos (hwSigmaSq_pos p x)).le
    have hsurv_le : hwCondSurvival p x q_Y ≤ Real.exp (-(r - 1) * u + C_tot * u ^ α) := by
      simpa only [show -((r - 1) * u - C_tot * u ^ α) = -(r - 1) * u + C_tot * u ^ α by ring]
        using hwCondSurvival_le_exp_of_bounds p (hdiff_nn.trans hnum_ge) hz_sq_ge
    rw [hwIntegrand_def]; exact mul_le_mul_of_nonneg_right hsurv_le (hwMarginalPDFReal_nonneg p x)
  have hint_full := (integrable_hwIntegrand p q_Y).integrableOn (s := Set.Ioi x₀)
  have hint_Ioc : ∫ x in Set.Ioc x₀ x_hi, hwIntegrand p q_Y x ≤
      Real.exp (-r * u + C_tot * u ^ α) := by
    calc ∫ x in Set.Ioc x₀ x_hi, hwIntegrand p q_Y x
        ≤ ∫ x in Set.Ioc x₀ x_hi,
            Real.exp (-(r - 1) * u + C_tot * u ^ α) * hwMarginalPDFReal p x :=
          setIntegral_mono_on (hint_full.mono_set Set.Ioc_subset_Ioi_self)
            ((integrable_hwMarginalPDFReal p).integrableOn.const_mul _) measurableSet_Ioc hpt_Ioc
      _ = Real.exp (-(r - 1) * u + C_tot * u ^ α) *
            ∫ x in Set.Ioc x₀ x_hi, hwMarginalPDFReal p x := integral_const_mul _ _
      _ ≤ Real.exp (-(r - 1) * u + C_tot * u ^ α) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left hpdf_Ioc (Real.exp_pos _).le
      _ = Real.exp (-r * u + C_tot * u ^ α) := by rw [← Real.exp_add]; congr 1; ring
  have hint_Ioi : ∫ x in Set.Ioi x_hi, hwIntegrand p q_Y x ≤
      Real.exp (-r * u + C_tot * u ^ α) := by
    calc ∫ x in Set.Ioi x_hi, hwIntegrand p q_Y x ≤ ∫ x in Set.Ioi x_hi, hwMarginalPDFReal p x :=
          setIntegral_hwIntegrand_le_pdf p q_Y measurableSet_Ioi
      _ = Real.exp (-((r + 1) * u)) :=
          integral_hwMarginalPDFReal_Ioi_weibull p
            (by dsimp only [r]; nlinarith [div_pos p.hσ₁ p.hσ₀])
      _ ≤ Real.exp (-r * u + C_tot * u ^ α) :=
          Real.exp_le_exp.mpr (by linarith [mul_nonneg hCtot_pos.le (Real.rpow_nonneg hu_pos.le α)])
  have htwo_le : (2 : ℝ) ≤ Real.exp (u ^ α) := by
    linarith [Real.one_le_rpow hu1 hα_pos.le, Real.add_one_le_exp (u ^ α)]
  rw [hsurv_eq, ← Set.Ioc_union_Ioi_eq_Ioi hx₀_lt_hi.le,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_full.mono_set Set.Ioc_subset_Ioi_self)
      (hint_full.mono_set (Set.Ioi_subset_Ioi hx₀_lt_hi.le))]
  calc (∫ x in Set.Ioc x₀ x_hi, hwIntegrand p q_Y x) +
        ∫ x in Set.Ioi x_hi, hwIntegrand p q_Y x
      ≤ 2 * Real.exp (-r * u + C_tot * u ^ α) := by linarith
    _ ≤ Real.exp (u ^ α) * Real.exp (-r * u + C_tot * u ^ α) :=
        mul_le_mul_of_nonneg_right htwo_le (Real.exp_pos _).le
    _ = Real.exp (-r * u + (C_tot + 1) * u ^ α) := by rw [← Real.exp_add]; congr 1; ring

private lemma hw_expScaleJointSurvival_lower (p : HWParams) :
    ∃ C_lo > 0, ∀ᶠ u in Filter.atTop,
      Real.exp (-(2 + p.σ₁ / p.σ₀) * u - C_lo * u ^ (1 / 2 + p.μ₂ / p.k)) ≤
        ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u := by
  let S : ℝ := p.σ₀ + p.σ₁
  have hS_pos : 0 < S := add_pos p.hσ₀ p.hσ₁
  let r : ℝ := 2 + p.σ₁ / p.σ₀
  have hr_sub_one : r - 1 = S / p.σ₀ := by dsimp only [r, S]; field_simp [p.hσ₀.ne']; ring
  let α : ℝ := 1 / 2 + p.μ₂ / p.k
  have hμk_pos : 0 < p.μ₂ / p.k := div_pos p.hμ₂_pos p.hk
  have hμk_lt : p.μ₂ / p.k < 1 / 2 := by rw [div_lt_div_iff₀ p.hk two_pos]; linarith [p.hk_gt]
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  rcases hw_quantile_snd_bounds p with ⟨C_q, hCq_pos, hq_bounds⟩
  let A_num : ℝ := C_q + |p.μ₀|
  have hAnum_pos : 0 < A_num := by linarith [abs_nonneg p.μ₀]
  let C_mu_mid : ℝ := |p.μ₀| + p.μ₁ * p.lam ^ p.μ₂ * (2 : ℝ) ^ (p.μ₂ / p.k)
  let C_z : ℝ := (Real.sqrt (2 * S) + A_num) / Real.sqrt (2 * p.σ₀)
  let K_quad : ℝ := (2 * Real.sqrt (2 * S) * A_num + A_num ^ 2) / (2 * p.σ₀)
  let C_3 : ℝ := K_quad + (2 * C_z + 1)
  have hC3_pos : 0 < C_3 := by
    have h1 : 0 < K_quad := div_pos (by positivity) (mul_pos two_pos p.hσ₀)
    have h2 : 0 < C_z := div_pos (by linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * S)])
      (Real.sqrt_pos.mpr (mul_pos two_pos p.hσ₀))
    linarith
  let c_w : ℝ := (1 - Real.exp (-1)) / Real.sqrt Real.pi
  have hcw_pos : 0 < c_w := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
    (Real.sqrt_pos.mpr Real.pi_pos)
  have hratio_tendsto : Filter.Tendsto
      (fun u : ℝ ↦ ((C_q + C_mu_mid) / Real.sqrt (2 * S)) * u ^ (-(1 / 2 - p.μ₂ / p.k)))
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hμk_lt))
  let u₀ : ℝ := max 1 ((p.u / p.lam) ^ p.k + 1)
  let C_lo : ℝ := C_3 + |Real.log c_w|
  refine ⟨C_lo, by linarith [abs_nonneg (Real.log c_w)], ?_⟩
  filter_upwards [Filter.eventually_gt_atTop u₀, hq_bounds,
    hratio_tendsto.eventually (Iic_mem_nhds zero_lt_one),
    hw_expScaleJointSurvival_eq_setIntegral p] with u hu hq_b hrat ⟨_, hsurv_eq⟩
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu.le
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hu_tail : (p.u / p.lam) ^ p.k < u := by
    have := lt_of_le_of_lt (le_max_right 1 ((p.u / p.lam) ^ p.k + 1)) hu; linarith
  set x₀ : ℝ := p.lam * u ^ (1 / p.k)
  set x_mid : ℝ := p.lam * (u + 1) ^ (1 / p.k)
  set q_Y : ℝ := (hwJointMeasure p).snd.quantile (1 - Real.exp (-u))
  have hx₀_lt_mid : x₀ < x_mid := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hu_pos.le (by linarith) (one_div_pos.mpr p.hk)) p.hlam
  have hpdf_Ioc : ∫ x in Set.Ioc x₀ x_mid, hwMarginalPDFReal p x =
      (1 - Real.exp (-1)) * Real.exp (-u) := by
    have hsplit : ∫ x in Set.Ioi x₀, hwMarginalPDFReal p x =
        (∫ x in Set.Ioc x₀ x_mid, hwMarginalPDFReal p x) +
          ∫ x in Set.Ioi x_mid, hwMarginalPDFReal p x := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hx₀_lt_mid.le,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (integrable_hwMarginalPDFReal p).integrableOn
          (integrable_hwMarginalPDFReal p).integrableOn]
    have h1 := integral_hwMarginalPDFReal_Ioi_weibull p hu_tail
    have h2 := integral_hwMarginalPDFReal_Ioi_weibull p
      (show (p.u / p.lam) ^ p.k < u + 1 by linarith)
    rw [show -(u + 1) = -1 + (-u) by ring, Real.exp_add] at h2; linarith
  have humin_ge_one : 1 ≤ u ^ (p.μ₂ / p.k) := Real.one_le_rpow hu1 hμk_pos.le
  have hualpha_ge_one : 1 ≤ u ^ α := Real.one_le_rpow hu1 hα_pos.le
  have huhalf_le_alpha : u ^ (1 / 2 : ℝ) ≤ u ^ α :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by dsimp only [α]; linarith)
  have hsqrt_eq : Real.sqrt (2 * S * u) = Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by positivity) u, Real.sqrt_eq_rpow u]
  have hpt_Ioc : ∀ x ∈ Set.Ioc x₀ x_mid,
      ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(r - 1) * u - C_3 * u ^ α)) *
          hwMarginalPDFReal p x ≤ hwIntegrand p q_Y x := fun x hx ↦ by
    have hx_pos : 0 < x := (mul_pos p.hlam (Real.rpow_pos_of_pos hu_pos _)).trans hx.1
    have hmu_ge : -|p.μ₀| ≤ hwMu p x := by
      rw [hwMu_def]
      linarith [neg_abs_le p.μ₀, mul_nonneg p.hμ₁.le (Real.rpow_nonneg hx_pos.le p.μ₂)]
    have hx_le_two : x ≤ p.lam * (2 * u) ^ (1 / p.k) :=
      hx.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) (one_div_nonneg.mpr p.hk.le)) p.hlam.le)
    have hmu_le : hwMu p x ≤ C_mu_mid * u ^ (p.μ₂ / p.k) :=
      hwMu_le_const_mul_rpow p hx_pos hu_pos hu1 zero_lt_two hx_le_two
    have hnum_nn : 0 ≤ Real.log q_Y - hwMu p x := by
      obtain ⟨hdiff, hge⟩ :=
        hw_log_qY_sub_hwMu_ge hu_pos hS_pos hCq_pos humin_ge_one hrat hq_b.1 hmu_le
      exact hdiff.trans hge
    have hnum_le : Real.log q_Y - hwMu p x ≤
        Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) + A_num * u ^ (p.μ₂ / p.k) := by
      have hA_le : A_num ≤ A_num * u ^ (p.μ₂ / p.k) :=
        le_mul_of_one_le_right hAnum_pos.le humin_ge_one
      have h2 := hq_b.2; dsimp only [S, A_num] at hsqrt_eq hA_le ⊢; linarith
    set z : ℝ := (Real.log q_Y - hwMu p x) / (Real.sqrt 2 * hwSigma p x)
    have hz_le : z ≤ C_z * u ^ (1 / 2 : ℝ) := by
      have hmin_le_half : u ^ (p.μ₂ / p.k) ≤ u ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1 hμk_lt.le
      have hnum_half : Real.log q_Y - hwMu p x ≤
          (Real.sqrt (2 * S) + A_num) * u ^ (1 / 2 : ℝ) := by nlinarith [hAnum_pos]
      exact (div_le_div₀ (by positivity) hnum_half
        (Real.sqrt_pos.mpr (mul_pos two_pos p.hσ₀)) (sqrt_two_mul_hwSigma_ge p x)).trans_eq
        (by dsimp only [C_z]; ring)
    have hz_sq_le : z ^ 2 ≤ (r - 1) * u + K_quad * u ^ α := by
      have hnum_sq : (Real.log q_Y - hwMu p x) ^ 2 ≤
          (Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) + A_num * u ^ (p.μ₂ / p.k)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg hnum_nn, abs_of_nonneg (hnum_nn.trans hnum_le)]; exact hnum_le)
      have hnum_expand : (Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) + A_num * u ^ (p.μ₂ / p.k)) ^ 2 ≤
          2 * S * u + (2 * Real.sqrt (2 * S) * A_num + A_num ^ 2) * u ^ α := by
        have hu_sq_le : (u ^ (p.μ₂ / p.k)) ^ 2 ≤ u ^ α := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hu1 (by dsimp only [α]; linarith)
        have hAsq_le := mul_le_mul_of_nonneg_left hu_sq_le (sq_nonneg A_num)
        have hexp_id : (Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) + A_num * u ^ (p.μ₂ / p.k)) ^ 2 =
            (Real.sqrt (2 * S)) ^ 2 * (u ^ (1 / 2 : ℝ)) ^ 2 +
              2 * Real.sqrt (2 * S) * A_num * (u ^ (1 / 2 : ℝ) * u ^ (p.μ₂ / p.k)) +
              A_num ^ 2 * (u ^ (p.μ₂ / p.k)) ^ 2 := by ring
        rw [hexp_id, Real.sq_sqrt (by positivity), rpow_half_sq hu_pos.le,
          rpow_half_mul_rpow hu_pos]
        linarith
      have hdiv_id : (2 * S * u + (2 * Real.sqrt (2 * S) * A_num + A_num ^ 2) * u ^ α) /
          (2 * p.σ₀) = (r - 1) * u + K_quad * u ^ α := by
        rw [hr_sub_one]; dsimp only [K_quad]; field_simp [p.hσ₀.ne']
      calc z ^ 2 = (Real.log q_Y - hwMu p x) ^ 2 / (2 * hwSigmaSq p x) := by
            rw [div_pow, sqrt_two_mul_hwSigma_sq]
        _ ≤ (Real.sqrt (2 * S) * u ^ (1 / 2 : ℝ) + A_num * u ^ (p.μ₂ / p.k)) ^ 2 / (2 * p.σ₀) :=
            div_le_div₀ (sq_nonneg _) hnum_sq (mul_pos two_pos p.hσ₀)
              (mul_le_mul_of_nonneg_left (hwSigmaSq_ge_sigma0 p x) zero_le_two)
        _ ≤ (2 * S * u + (2 * Real.sqrt (2 * S) * A_num + A_num ^ 2) * u ^ α) / (2 * p.σ₀) :=
            div_le_div_of_nonneg_right hnum_expand (mul_pos two_pos p.hσ₀).le
        _ = (r - 1) * u + K_quad * u ^ α := hdiv_id
    have hz_plus_one : (z + 1) ^ 2 ≤ (r - 1) * u + C_3 * u ^ α := by
      have hCz_nn : 0 ≤ C_z := div_nonneg (by positivity) (Real.sqrt_nonneg _)
      have h1 : 2 * z + 1 ≤ (2 * C_z + 1) * u ^ α := by nlinarith
      have hc3_id : C_3 * u ^ α = K_quad * u ^ α + (2 * C_z + 1) * u ^ α := by
        dsimp only [C_3]; ring
      linarith [show (z + 1) ^ 2 = z ^ 2 + (2 * z + 1) by ring]
    have hsurv_ge : (Real.sqrt Real.pi)⁻¹ * Real.exp (-(r - 1) * u - C_3 * u ^ α) ≤
        hwCondSurvival p x q_Y := by
      simpa only [show -((r - 1) * u + C_3 * u ^ α) = -(r - 1) * u - C_3 * u ^ α by ring]
        using hwCondSurvival_ge_exp_of_bounds p hnum_nn hz_plus_one
    rw [hwIntegrand_def]; exact mul_le_mul_of_nonneg_right hsurv_ge (hwMarginalPDFReal_nonneg p x)
  have hint_full := (integrable_hwIntegrand p q_Y).integrableOn (s := Set.Ioi x₀)
  have hcw_ge : Real.exp (-|Real.log c_w| * u ^ α) ≤ c_w := by
    have h1 : -|Real.log c_w| * u ^ α ≤ Real.log c_w :=
      (by nlinarith [le_mul_of_one_le_right (abs_nonneg (Real.log c_w)) hualpha_ge_one] :
        -|Real.log c_w| * u ^ α ≤ -|Real.log c_w|).trans (neg_abs_le _)
    exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log hcw_pos)
  have hClo_id : -r * u - C_lo * u ^ α =
      (-|Real.log c_w| * u ^ α) + ((-(r - 1) * u - C_3 * u ^ α) + -u) := by
    have hclo_def : C_lo = C_3 + |Real.log c_w| := rfl
    rw [hclo_def]; ring
  rw [hsurv_eq]
  calc Real.exp (-r * u - C_lo * u ^ α)
      = Real.exp (-|Real.log c_w| * u ^ α) *
          (Real.exp (-(r - 1) * u - C_3 * u ^ α) * Real.exp (-u)) := by
        rw [hClo_id, Real.exp_add, Real.exp_add]
    _ ≤ c_w * (Real.exp (-(r - 1) * u - C_3 * u ^ α) * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_right hcw_ge (by positivity)
    _ = ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(r - 1) * u - C_3 * u ^ α)) *
          ∫ x in Set.Ioc x₀ x_mid, hwMarginalPDFReal p x := by
        rw [hpdf_Ioc]; dsimp only [c_w]; ring
    _ = ∫ x in Set.Ioc x₀ x_mid,
          ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(r - 1) * u - C_3 * u ^ α)) *
            hwMarginalPDFReal p x := (integral_const_mul _ _).symm
    _ ≤ ∫ x in Set.Ioc x₀ x_mid, hwIntegrand p q_Y x :=
        setIntegral_mono_on ((integrable_hwMarginalPDFReal p).integrableOn.const_mul _)
          (hint_full.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hpt_Ioc
    _ ≤ ∫ x in Set.Ioi x₀, hwIntegrand p q_Y x :=
        setIntegral_mono_set hint_full (ae_of_all _ (hwIntegrand_nonneg p q_Y))
          Set.Ioc_subset_Ioi_self.eventuallySubset

/-- Joint upper-orthant survival bounds on standard exponential margins for the Haver–Winterstein
model:
$\chi(u) = \exp\{-(2 + \sigma_1 / \sigma_0) u + O(u^{1/2 + \mu_2 / k})\}$ as $u \to \infty$
(`paper3_extremes.tex:473`). -/
theorem hw_expScaleJointSurvival_bounds (p : HWParams) :
    ∃ C_joint > 0, ∀ᶠ u in Filter.atTop,
      Real.exp (-(2 + p.σ₁ / p.σ₀) * u - C_joint * u ^ (1 / 2 + p.μ₂ / p.k)) ≤
        ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u ∧
      ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u ≤
        Real.exp (-(2 + p.σ₁ / p.σ₀) * u + C_joint * u ^ (1 / 2 + p.μ₂ / p.k)) := by
  rcases hw_expScaleJointSurvival_lower p with ⟨C_lo, hClo, h_lo⟩
  rcases hw_expScaleJointSurvival_upper p with ⟨C_hi, hChi, h_hi⟩
  refine ⟨max C_lo C_hi, lt_of_lt_of_le hClo (le_max_left _ _), ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), h_lo, h_hi] with u hu hlo hhi
  have hu_nn : 0 ≤ u ^ (1 / 2 + p.μ₂ / p.k) := Real.rpow_nonneg hu.le _
  exact ⟨(Real.exp_le_exp.mpr (by nlinarith [le_max_left C_lo C_hi])).trans hlo,
    hhi.trans (Real.exp_le_exp.mpr (by nlinarith [le_max_right C_lo C_hi]))⟩

/-! ### 5. Main Haver–Winterstein Extremal Dependence Theorems (`paper3_extremes.tex:475–477`) -/

private lemma tendsto_neg_log_one_sub_nhdsLT_one :
    Filter.Tendsto (fun q : ℝ ↦ -Real.log (1 - q)) (𝓝[<] 1) Filter.atTop := by
  have hsub : Filter.Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun q : ℝ ↦ (1 : ℝ) - q) 1 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq; exact sub_pos.mpr hq
  exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)

/-- The upper tail dependence coefficient of the Haver–Winterstein distribution vanishes:
$\chi = 0$ (`paper3_extremes.tex:475`). -/
theorem hw_upperTailDepCoeff_eq_zero (p : HWParams) :
    ProbabilityTheory.upperTailDepCoeff (hwJointMeasure p) = 0 := by
  let r : ℝ := 2 + p.σ₁ / p.σ₀
  have hr_gt_two : 2 < r := by dsimp only [r]; linarith [div_pos p.hσ₁ p.hσ₀]
  let α : ℝ := 1 / 2 + p.μ₂ / p.k
  have hμk_lt : p.μ₂ / p.k < 1 / 2 := by rw [div_lt_div_iff₀ p.hk two_pos]; linarith [p.hk_gt]
  have hα_lt_one : α < 1 := by dsimp only [α]; linarith
  rcases hw_expScaleJointSurvival_bounds p with ⟨C_joint, _, h_bounds⟩
  have hratio_lim : Filter.Tendsto (fun u : ℝ ↦ -(r - 1) + C_joint * u ^ (-(1 - α)))
      Filter.atTop (𝓝 (-(r - 1))) := by
    have h0 : Tendsto (fun u : ℝ ↦ C_joint * u ^ (-(1 - α))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hα_lt_one))
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hexp_lim : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-(r - 1) * u + C_joint * u ^ α))
      Filter.atTop (𝓝 0) := by
    have hbot1 : Tendsto (fun u : ℝ ↦ -(((r - 1) / 2) * u)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by linarith) tendsto_id)
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' _ ?_ hbot1)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hratio_lim.eventually (Iic_mem_nhds (by linarith : -(r - 1) < -(r - 1) / 2))] with u hu hrat
    rw [show -(r - 1) * u + C_joint * u ^ α = u * (-(r - 1) + C_joint * u ^ (-(1 - α))) by
      rw [rpow_eq_mul_rpow_neg_one_sub hu]; ring]; nlinarith
  have hu_lim : Filter.Tendsto (fun u : ℝ ↦
      ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u * Real.exp u)
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun u ↦ mul_nonneg
      (ProbabilityTheory.expScaleJointSurvival_nonneg _ u) (Real.exp_pos u).le) ?_ hexp_lim
    filter_upwards [h_bounds] with u ⟨_, hhi⟩
    calc ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u * Real.exp u
        ≤ Real.exp (-r * u + C_joint * u ^ α) * Real.exp u :=
          mul_le_mul_of_nonneg_right hhi (Real.exp_pos u).le
      _ = Real.exp (-(r - 1) * u + C_joint * u ^ α) := by rw [← Real.exp_add]; congr 1; ring
  refine ProbabilityTheory.upperTailDepCoeff_eq_of_tendsto
    ((hu_lim.comp tendsto_neg_log_one_sub_nhdsLT_one).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq.2
  dsimp only [Function.comp_apply]
  rw [ProbabilityTheory.tailDepLevel_def, ProbabilityTheory.expScaleJointSurvival_def,
    show 1 - Real.exp (-(-Real.log (1 - q))) = q by rw [neg_neg, Real.exp_log h1q_pos]; ring,
    show Real.exp (-Real.log (1 - q)) = (1 - q)⁻¹ by rw [Real.exp_neg, Real.exp_log h1q_pos],
    div_eq_mul_inv]

/-- The Ledford--Tawn coefficient of tail dependence of the Haver–Winterstein distribution
equals $\eta = (2 + \sigma_1 / \sigma_0)^{-1}$
(`paper3_extremes.tex:476`). -/
theorem hw_asympIndepCoeff_eq (p : HWParams) :
    ProbabilityTheory.asympIndepCoeff (hwJointMeasure p) = (2 + p.σ₁ / p.σ₀)⁻¹ := by
  let r : ℝ := 2 + p.σ₁ / p.σ₀
  have hr_pos : 0 < r := by dsimp only [r]; linarith [div_pos p.hσ₁ p.hσ₀]
  let α : ℝ := 1 / 2 + p.μ₂ / p.k
  have hμk_lt : p.μ₂ / p.k < 1 / 2 := by rw [div_lt_div_iff₀ p.hk two_pos]; linarith [p.hk_gt]
  have hα_lt_one : α < 1 := by dsimp only [α]; linarith
  rcases hw_expScaleJointSurvival_bounds p with ⟨C_joint, hCj, h_bounds⟩
  have herr_lim : Filter.Tendsto (fun u : ℝ ↦ C_joint * u ^ (-(1 - α))) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hα_lt_one))
  have hlo_lim : Filter.Tendsto (fun u : ℝ ↦ 1 / (r + C_joint * u ^ (-(1 - α))))
      Filter.atTop (𝓝 (1 / r)) := by
    have h1 : Filter.Tendsto (fun u : ℝ ↦ (1 : ℝ) / (r + C_joint * u ^ (-(1 - α))))
        Filter.atTop (𝓝 ((1 : ℝ) / (r + 0))) :=
      Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add herr_lim) (by linarith)
    rwa [add_zero] at h1
  have hhi_lim : Filter.Tendsto (fun u : ℝ ↦ 1 / (r - C_joint * u ^ (-(1 - α))))
      Filter.atTop (𝓝 (1 / r)) := by
    have h1 : Filter.Tendsto (fun u : ℝ ↦ (1 : ℝ) / (r - C_joint * u ^ (-(1 - α))))
        Filter.atTop (𝓝 ((1 : ℝ) / (r - 0))) :=
      Tendsto.div tendsto_const_nhds (tendsto_const_nhds.sub herr_lim) (by linarith)
    rwa [sub_zero] at h1
  have hlog_neg_fn : ∀ {u : ℝ}, 0 < u →
      Real.exp (-r * u - C_joint * u ^ α) ≤
        ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u →
      Real.log (ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u) < 0 := by
    intro u hu hlo
    have := isProbabilityMeasure_hwJointMeasure p
    have h1 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlo)
      (ProbabilityTheory.expScaleJointSurvival_le_exp_neg _ u)
    rw [Real.log_exp] at h1; linarith
  have hinv_eq : ∀ {u s : ℝ}, 0 < u →
      1 / (r + s * C_joint * u ^ (-(1 - α))) = u / (r * u + s * C_joint * u ^ α) := by
    intro u s hu; rw [rpow_eq_mul_rpow_neg_one_sub (α := α) hu]
    have hfac : r * u + s * C_joint * (u * u ^ (-(1 - α))) =
        u * (r + s * C_joint * u ^ (-(1 - α))) := by ring
    rw [hfac, ← mul_div_mul_left 1 _ hu.ne', mul_one]
  have hneg_div : ∀ u : ℝ,
      (-u) / Real.log (ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u) =
        u / (-Real.log (ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u)) :=
    fun u ↦ by rw [neg_div, ← div_neg]
  have hexp_lim : Filter.Tendsto (fun u : ℝ ↦
      (-u) / Real.log (ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u))
      Filter.atTop (𝓝 (1 / r)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), h_bounds] with u hu ⟨hlo, _⟩
      have hlog_ge : -r * u - C_joint * u ^ α ≤
          Real.log (ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u) := by
        have h1 := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at h1
      have hden_pos : 0 < r * u + C_joint * u ^ α :=
        add_pos (mul_pos hr_pos hu) (mul_pos hCj (Real.rpow_pos_of_pos hu _))
      have hlo_eq : 1 / (r + C_joint * u ^ (-(1 - α))) = u / (r * u + C_joint * u ^ α) := by
        simpa [one_mul] using hinv_eq (u := u) (s := 1) hu
      rw [hneg_div, hlo_eq, div_le_div_iff₀ hden_pos (neg_pos.mpr (hlog_neg_fn hu hlo))]
      nlinarith
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
        herr_lim.eventually (Iic_mem_nhds (half_pos hr_pos)), h_bounds] with u hu herr ⟨hlo, hhi⟩
      have hlog_le : Real.log (ProbabilityTheory.expScaleJointSurvival (hwJointMeasure p) u) ≤
          -r * u + C_joint * u ^ α := by
        have h1 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlo) hhi
        rwa [Real.log_exp] at h1
      have hden_pos : 0 < r * u - C_joint * u ^ α := by
        rw [rpow_eq_mul_rpow_neg_one_sub (α := α) hu]
        rw [show r * u - C_joint * (u * u ^ (-(1 - α))) =
          u * (r - C_joint * u ^ (-(1 - α))) by ring]
        exact mul_pos hu (by linarith)
      have hhi_eq : 1 / (r - C_joint * u ^ (-(1 - α))) = u / (r * u - C_joint * u ^ α) := by
        simpa [neg_mul, sub_eq_add_neg] using hinv_eq (u := u) (s := -1) hu
      rw [hneg_div, hhi_eq, div_le_div_iff₀ (neg_pos.mpr (hlog_neg_fn hu hlo)) hden_pos]
      nlinarith
  have hlim_p :=
    (ProbabilityTheory.tendsto_asympIndepLevel_iff_tendsto_expScale (hwJointMeasure p) (1 / r)).mpr
      hexp_lim
  rw [ProbabilityTheory.asympIndepCoeff_eq_of_tendsto hlim_p, one_div]

/-- For every valid Haver–Winterstein parameter tuple `p : HWParams`, the Ledford--Tawn
coefficient lies strictly in `(0, 1 / 2)`, exhibiting negative asymptotic independence
(`paper3_extremes.tex:477`). -/
theorem hw_asympIndepCoeff_mem_Ioo (p : HWParams) :
    ProbabilityTheory.asympIndepCoeff (hwJointMeasure p) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rw [hw_asympIndepCoeff_eq p]
  have hpos : 0 < p.σ₁ / p.σ₀ := div_pos p.hσ₁ p.hσ₀
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  rw [one_div]; exact (inv_lt_inv₀ (by linarith) two_pos).mpr (by linarith)

end Papers.arxiv_2202_11673
