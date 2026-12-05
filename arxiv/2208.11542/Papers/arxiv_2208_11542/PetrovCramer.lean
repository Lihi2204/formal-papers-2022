module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v1), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11542.BallCubeMoments
public import Papers.arxiv_2208_11542.Defs
public import Papers.arxiv_2208_11542.PetrovSeries

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Moments.Basic

/-!
# Standardized Squared-Distance Law, Cumulant Bounds, and Cramér Non-Lattice Decay

This module establishes the pushforward probability law of the standardized squared Euclidean
distance `(ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U` under `X ~ deltaCubeMeasure d δ`
(`0 < δ`), defines the `K`-term Petrov–Edgeworth ball–cube approximation, and proves the uniform
cumulant bounds, small-frequency quadratic characteristic envelope, and high-frequency van der
Corput / Cramér non-lattice modulus bounds needed for Petrov's expansion in Section 5 of Noonan
and Zhigljavsky, *Improving exploration strategies in large dimensions and rate of convergence of
global random search algorithms*, `arXiv:2208.11542v1`, under standard Lean axioms.

## Main declarations

* `stdBallSqLaw`, `isProbabilityMeasure_stdBallSqLaw`, `cdf_stdBallSqLaw_eq`,
  `ballCubeProb_eq_cdf_stdBallSqLaw`, `charFun_stdBallSqLaw_eq_prod`.
* `petrovBallCubeApprox`, `petrovBallCubeApprox_zero`, `petrovBallCubeApprox_one`.
* `norm_charFun_coordSqDist_le`, `exists_cramer_bound_coordSqDist`,
  `exists_tau0_charFun_coordCentered_le`.
* `exists_coordCumulant_uniform_bound`, `ballSqStd_ge_sqrt_mul`,
  `exists_petrovStdCumulant_uniform_bound`.

## Source correspondence

Corresponds to `global_random_search.tex` (`arXiv:2208.11542v1`),
Section 5 (`\label{Petrov_section}`, lines 1208–1284): `\label{petrov_approx}` (lines 1211–1237).
-/

public section

namespace Papers.arxiv_2208_11542

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal

/-! ### 1. Standardized squared-distance law and Petrov ball–cube approximation -/

/-- Pushforward law of the standardized squared distance
`(ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U` under `X ~ deltaCubeMeasure d δ`. -/
noncomputable def stdBallSqLaw (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  (deltaCubeMeasure d δ).map fun X ↦ (ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U

theorem stdBallSqLaw_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) :
    stdBallSqLaw d δ U =
      (deltaCubeMeasure d δ).map fun X ↦
        (ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U := by
  rfl

/-- Continuity of the standardized squared-distance map on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_stdBallSqMap (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun X : EuclideanSpace ℝ (Fin d) ↦
      (ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U) := by
  have hb : Continuous (ballSqDist U) := by
    rw [funext (ballSqDist_def U)]
    fun_prop
  fun_prop

/-- For `0 < δ`, `stdBallSqLaw d δ U` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_stdBallSqLaw (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (stdBallSqLaw d δ U) := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  rw [stdBallSqLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (continuous_stdBallSqMap d δ U).aemeasurable).mpr
    inferInstance

/-- Cumulative distribution function of `stdBallSqLaw d δ U` (`0 < δ`). -/
theorem cdf_stdBallSqLaw_eq (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    cdf (stdBallSqLaw d δ U) t =
      (deltaCubeMeasure d δ).real
        {X | (ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U ≤ t} := by
  have := isProbabilityMeasure_stdBallSqLaw d hδ U
  rw [cdf_eq_real, stdBallSqLaw_def,
    map_measureReal_apply (continuous_stdBallSqMap d δ U).measurable measurableSet_Iic]
  rfl

/-- Representation of `ballCubeProb d δ U r` (`1 ≤ d`, `0 < δ`, `0 ≤ r`) via the CDF of
`stdBallSqLaw d δ U`. -/
theorem ballCubeProb_eq_cdf_stdBallSqLaw {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    ballCubeProb d δ U r =
      cdf (stdBallSqLaw d δ U) ((r ^ 2 - ballSqMean d δ U) / ballSqStd d δ U) := by
  have hstd : 0 < ballSqStd d δ U := ballSqStd_pos hd hδ U
  rw [cdf_stdBallSqLaw_eq d hδ U, ballCubeProb_eq_sq_prob d δ U hr]
  congr 1
  ext X
  simp only [mem_ofPred_eq, div_le_div_iff_of_pos_right hstd, sub_le_sub_iff_right]

/-- Characteristic function of `stdBallSqLaw d δ U` factored across the `d` independent
coordinates. -/
theorem charFun_stdBallSqLaw_eq_prod (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) :
    charFun (stdBallSqLaw d δ U) ξ =
      ∏ j : Fin d,
        charFun ((coordUniformMeasure δ).map fun z ↦ coordSqDist (U j) z - coordMean δ (U j))
          (ξ / ballSqStd d δ U) := by
  let P := deltaCubeMeasure d δ
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  let σ := ballSqStd d δ U
  let Z (j : Fin d) (X : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (coordSqDist (U j) (X j) - coordMean δ (U j)) / σ
  have hZ_meas (j : Fin d) : Measurable (Z j) := by
    dsimp [Z]
    have hm : Measurable (fun X : EuclideanSpace ℝ (Fin d) ↦ X j) :=
      (EuclideanSpace.proj j).continuous.measurable
    exact (((measurable_coordSqDist (U j)).comp hm).sub measurable_const).div_const σ
  have hZ_indep : iIndepFun Z P :=
    (iIndepFun_coordSqDist_deltaCubeMeasure d hδ U).comp
      (fun j y ↦ (y - coordMean δ (U j)) / σ) (fun _ ↦ by fun_prop)
  have hsum_eq : (fun X : EuclideanSpace ℝ (Fin d) ↦
      (ballSqDist U X - ballSqMean d δ U) / σ) = fun X ↦ ∑ j : Fin d, Z j X := by
    ext X; dsimp [Z]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← ballSqDist_eq_sum_coordSqDist]
    congr 2
    rw [ballSqMean_def,
      ← cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_ballSqDist d hδ U),
      ← ballSqCumulant_def, ballSqCumulant_eq_sum d hδ U 1]
    exact Finset.sum_congr rfl fun j _ ↦ coordCumulant_one_eq hδ (U j)
  have hrestr : iIndepFun ((Finset.univ : Finset (Fin d)).restrict Z) P :=
    (show (Finset.univ : Finset (Fin d)).restrict Z = fun k ↦ Z k.1 from rfl) ▸
      hZ_indep.precomp Subtype.val_injective
  have hprod := congrFun (hrestr.charFun_map_fun_finsetSum_eq_prod
    (fun j _ ↦ (hZ_meas j).aemeasurable)) ξ
  rw [stdBallSqLaw_def, show ballSqStd d δ U = σ from rfl, hsum_eq, hprod, Finset.prod_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hid : IdentDistrib (Z j) (fun z ↦ (coordSqDist (U j) z - coordMean δ (U j)) / σ)
      P (coordUniformMeasure δ) :=
    (identDistrib_coordSqDist_deltaCubeMeasure d hδ U j).comp
      (by fun_prop : Measurable fun y : ℝ ↦ (y - coordMean δ (U j)) / σ)
  rw [hid.map_eq]
  have hc (t : ℝ) : Continuous (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) :=
    by fun_prop
  have hm1 : Measurable (fun z : ℝ ↦ coordSqDist (U j) z - coordMean δ (U j)) :=
    (measurable_coordSqDist (U j)).sub measurable_const
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (hm1.div_const σ).aemeasurable (hc ξ).aestronglyMeasurable,
    integral_map hm1.aemeasurable (hc (ξ / σ)).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; congr 1; push_cast; ring)

/-- `K`-term Petrov–Edgeworth approximation to `ballCubeProb d δ U r`. -/
noncomputable def petrovBallCubeApprox (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (K : ℕ) (r : ℝ) : ℝ :=
  petrovExpansion d δ U K ((r ^ 2 - ballSqMean d δ U) / ballSqStd d δ U)

theorem petrovBallCubeApprox_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (K : ℕ) (r : ℝ) :
    petrovBallCubeApprox d δ U K r =
      petrovExpansion d δ U K ((r ^ 2 - ballSqMean d δ U) / ballSqStd d δ U) := by
  rfl

/-- Zeroth-order Petrov ball–cube approximation coincides with `normalBallCubeApprox`. -/
@[simp]
theorem petrovBallCubeApprox_zero (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    petrovBallCubeApprox d δ U 0 r = normalBallCubeApprox d δ U r := by
  rw [petrovBallCubeApprox_def, petrovExpansion_zero, normalBallCubeApprox_def]

/-- Explicit closed form of the one-term Petrov ball–cube approximation (`1 ≤ d`, `0 < δ`). -/
theorem petrovBallCubeApprox_one {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    petrovBallCubeApprox d δ U 1 r =
      normalBallCubeApprox d δ U r -
        gaussianPDFReal 0 1 ((r ^ 2 - ballSqMean d δ U) / ballSqStd d δ U) *
          (((r ^ 2 - ballSqMean d δ U) / ballSqStd d δ U) ^ 2 - 1) *
          (ballSqThirdCentralMoment d δ U / (6 * (ballSqStd d δ U) ^ 3)) := by
  rw [petrovBallCubeApprox_def, petrovExpansion_one, petrovPoly_one_div_sqrt hd hδ,
    normalBallCubeApprox_def]
  ring

/-! ### 2. Uniform Cramér non-lattice decay for coordinate squared distances -/

private lemma cexp_osc_sq_even (τ w : ℝ) :
    Complex.exp (((τ * (-w) ^ 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((τ * w ^ 2 : ℝ) : ℂ) * Complex.I) := by rw [neg_sq]

private lemma norm_intervalIntegral_cexp_sq_pos_le {τ a b : ℝ} (hτ : τ ≠ 0)
    (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ w in a..b, Complex.exp (((τ * w ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / (|τ| * a) := by
  let f (w : ℝ) : ℂ := Complex.exp (((τ * w ^ 2 : ℝ) : ℂ) * Complex.I)
  let c : ℂ := (2 * Complex.I * (τ : ℂ))⁻¹
  let F (w : ℝ) : ℂ := c * (f w * ((w⁻¹ : ℝ) : ℂ))
  let R (w : ℝ) : ℂ := c * (f w * (((w ^ 2)⁻¹ : ℝ) : ℂ))
  have hc_norm : ‖c‖ = (2 * |τ|)⁻¹ := by
    dsimp [c]; rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_inv]
  have hc_inv : c * (2 * Complex.I * (τ : ℂ)) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hτ))
  have hderiv (w : ℝ) (hw : w ∈ uIcc a b) : HasDerivAt F (f w - R w) w := by
    rw [uIcc_of_le hab] at hw
    have hw_pos : 0 < w := lt_of_lt_of_le ha hw.1
    have hp : HasDerivAt (fun x : ℝ ↦ τ * x ^ 2) (τ * (2 * w)) w :=
      ((hasDerivAt_pow 2 w).const_mul τ).congr_deriv (by push_cast; ring)
    have hf_d : HasDerivAt f (f w * (2 * Complex.I * (τ : ℂ) * (w : ℂ))) w :=
      ((hp.ofReal_comp.mul_const Complex.I).congr_deriv (by push_cast; ring)).cexp
    have hinv_d : HasDerivAt (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) (-(((w ^ 2)⁻¹ : ℝ) : ℂ)) w :=
      (hasDerivAt_inv hw_pos.ne').ofReal_comp.congr_deriv (by push_cast; rfl)
    refine ((hf_d.mul hinv_d).const_mul c).congr_deriv ?_
    dsimp [R]
    have hw_c : (w : ℂ) * ((w⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hw_pos.ne', Complex.ofReal_one]
    calc c * (f w * (2 * Complex.I * (τ : ℂ) * (w : ℂ)) * ((w⁻¹ : ℝ) : ℂ) +
            f w * -(((w ^ 2)⁻¹ : ℝ) : ℂ))
        = (c * (2 * Complex.I * (τ : ℂ))) * ((w : ℂ) * ((w⁻¹ : ℝ) : ℂ)) * f w -
            c * (f w * (((w ^ 2)⁻¹ : ℝ) : ℂ)) := by ring
      _ = f w - c * (f w * (((w ^ 2)⁻¹ : ℝ) : ℂ)) := by rw [hc_inv, hw_c, one_mul, one_mul]
  have hf_cont : Continuous f := by fun_prop
  have hinv_sq_cont : ContinuousOn (fun w : ℝ ↦ (w ^ 2)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ContinuousOn.inv₀ (continuousOn_pow 2) fun w hw ↦
      pow_ne_zero 2 (lt_of_lt_of_le ha hw.1).ne'
  have hR_cont : ContinuousOn R (uIcc a b) :=
    continuousOn_const.mul (hf_cont.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      hinv_sq_cont))
  have hint_f : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable a b
  have hint_R : IntervalIntegrable R volume a b := hR_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_f.sub hint_R)
  rw [intervalIntegral.integral_sub hint_f hint_R] at hftc
  have heq : ∫ w in a..b, f w = (F b - F a) + ∫ w in a..b, R w := by linear_combination hftc
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hFn {x : ℝ} (hx : 0 ≤ x) : ‖F x‖ = (2 * |τ|)⁻¹ * x⁻¹ := by
    dsimp [F, f]; rw [norm_mul, hc_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx)]
  have hint_inv_sq : ∫ w in a..b, (w ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
    have hd_inv (w : ℝ) (hw : w ∈ uIcc a b) : HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((w ^ 2)⁻¹) w := by
      rw [uIcc_of_le hab] at hw
      exact (hasDerivAt_inv (lt_of_lt_of_le ha hw.1).ne').neg.congr_deriv (neg_neg _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_inv hinv_sq_cont.intervalIntegrable]
    ring
  have hR_le : ‖∫ w in a..b, R w‖ ≤ (2 * |τ|)⁻¹ * (a⁻¹ - b⁻¹) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun w _ ↦ ?_)
      (hinv_sq_cont.const_mul (2 * |τ|)⁻¹).intervalIntegrable).trans_eq ?_
    · dsimp [R, f]; rw [norm_mul, hc_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg w))]
    · rw [intervalIntegral.integral_const_mul, hint_inv_sq]
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hR_le).trans ?_)
  rw [hFn hb_pos.le, hFn ha.le]
  have hτ_pos : 0 < |τ| := abs_pos.mpr hτ
  field_simp [hτ_pos.ne', ha.ne', hb_pos.ne']; linarith

private lemma norm_intervalIntegral_cexp_sq_le {τ a b : ℝ} (hτ : τ ≠ 0) (hab : a ≤ b) :
    ‖∫ w in a..b, Complex.exp (((τ * w ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 4 / √|τ| := by
  let f (w : ℝ) : ℂ := Complex.exp (((τ * w ^ 2 : ℝ) : ℂ) * Complex.I)
  have hf_cont : Continuous f := by fun_prop
  have hτ_pos : 0 < |τ| := abs_pos.mpr hτ
  have hsq_pos : 0 < √|τ| := Real.sqrt_pos.mpr hτ_pos
  let ε : ℝ := (√|τ|)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hsq_pos
  let m₁ : ℝ := min b (max a (-ε)); let m₂ : ℝ := min b (max a ε)
  have hm₁_ge : a ≤ m₁ := le_min hab (le_max_left a (-ε))
  have hm₁₂ : m₁ ≤ m₂ := min_le_min_left b (max_le_max_left a (by linarith))
  have hm₂_le : m₂ ≤ b := min_le_left b (max a ε)
  have hsplit : ∫ w in a..b, f w =
      (∫ w in a..m₁, f w) + (∫ w in m₁..m₂, f w) + ∫ w in m₂..b, f w := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable a m₁)
        (hf_cont.intervalIntegrable m₁ m₂),
      intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable a m₂)
        (hf_cont.intervalIntegrable m₂ b)]
  have h1 : ‖∫ w in a..m₁, f w‖ ≤ 1 / (|τ| * ε) := by
    rcases hm₁_ge.eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same, norm_zero]; positivity
    · have ha_neg : a < -ε := by
        by_contra hge
        have : m₁ ≤ a := (min_le_right b _).trans_eq (max_eq_left (not_lt.mp hge))
        linarith
      have hm₁_le : m₁ ≤ -ε := (min_le_right b _).trans_eq (max_eq_right ha_neg.le)
      have hneg := intervalIntegral.integral_comp_neg f (a := -m₁) (b := -a)
      simp only [f, cexp_osc_sq_even, neg_neg] at hneg; rw [← hneg]
      exact (norm_intervalIntegral_cexp_sq_pos_le hτ (by linarith) (by linarith)).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le))
  have h2 : ‖∫ w in m₁..m₂, f w‖ ≤ 2 * ε := by
    rcases hm₁₂.eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same, norm_zero]; positivity
    · have hm₁_lo : -ε ≤ m₁ := by
        have hb_gt : max a (-ε) < b := by
          by_contra hle; linarith [min_eq_left (not_lt.mp hle), min_le_left b (max a ε)]
        rw [show m₁ = max a (-ε) from min_eq_right hb_gt.le]; exact le_max_right a (-ε)
      have hm₂_hi : m₂ ≤ ε := by
        have ha_lt : a < ε := by
          by_contra hge; have hge' := not_lt.mp hge
          have : m₁ = m₂ := congrArg (min b) (by rw [max_eq_left (by linarith), max_eq_left hge'])
          linarith
        exact (min_le_right b _).trans_eq (max_eq_right ha_lt.le)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := m₁)
        (b := m₂) (C := 1) fun w _ ↦ by dsimp [f]; rw [Complex.norm_exp_ofReal_mul_I]
      rw [abs_of_nonneg (sub_nonneg.mpr hm₁₂), one_mul] at hnorm; linarith
  have h3 : ‖∫ w in m₂..b, f w‖ ≤ 1 / (|τ| * ε) := by
    rcases hm₂_le.eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same, norm_zero]; positivity
    · have hm₂_ge : ε ≤ m₂ := by
        have hb_gt : max a ε < b := by
          by_contra hle; have : m₂ = b := min_eq_left (not_lt.mp hle); linarith
        rw [show m₂ = max a ε from min_eq_right hb_gt.le]; exact le_max_right a ε
      exact (norm_intervalIntegral_cexp_sq_pos_le hτ (lt_of_lt_of_le hε_pos hm₂_ge) hm₂_le).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left hm₂_ge hτ_pos.le))
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq ?_)
  have hmul_ε : |τ| * ε = √|τ| := by
    dsimp [ε]
    calc |τ| * (√|τ|)⁻¹ = (√|τ| * √|τ|) * (√|τ|)⁻¹ := by rw [Real.mul_self_sqrt hτ_pos.le]
      _ = √|τ| := by rw [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one]
  rw [hmul_ε]; dsimp [ε]; field_simp [hsq_pos.ne']; ring

private lemma charFun_coordSqDist_eq {δ : ℝ} (hδ : 0 < δ) (u τ : ℝ) :
    charFun ((coordUniformMeasure δ).map (coordSqDist u)) τ =
      ((δ⁻¹ : ℝ) : ℂ) * ∫ z in (1 / 2 - δ / 2)..(1 / 2 + δ / 2),
        Complex.exp (((τ * (z - u) ^ 2 : ℝ) : ℂ) * Complex.I) := by
  have hc : Continuous (fun y : ℝ ↦ Complex.exp ((τ : ℂ) * (y : ℂ) * Complex.I)) := by fun_prop
  rw [charFun_apply_real, integral_map (measurable_coordSqDist u).aemeasurable
    hc.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure (by linarith : 1 / 2 - δ / 2 ≤ 1 / 2 + δ / 2),
    show (1 / 2 + δ / 2) - (1 / 2 - δ / 2) = δ by ring, Complex.real_smul]
  congr 1; refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [coordSqDist_def]; push_cast; rfl

/-- Uniform van der Corput oscillatory bound on the characteristic function of `coordSqDist u`
under `coordUniformMeasure δ` (`0 < δ`, `τ ≠ 0`). -/
theorem norm_charFun_coordSqDist_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ‖charFun ((coordUniformMeasure δ).map (coordSqDist u)) τ‖ ≤ 4 / (δ * √|τ|) := by
  rw [charFun_coordSqDist_eq hδ u τ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), intervalIntegral.integral_comp_sub_right
      (fun w : ℝ ↦ Complex.exp (((τ * w ^ 2 : ℝ) : ℂ) * Complex.I)) u]
  exact (mul_le_mul_of_nonneg_left (norm_intervalIntegral_cexp_sq_le hτ (by linarith))
    (inv_nonneg.mpr hδ.le)).trans_eq (by ring)

private lemma norm_charFun_coordSqDist_lt_one {δ : ℝ} (hδ : 0 < δ) (u : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ‖charFun ((coordUniformMeasure δ).map (coordSqDist u)) τ‖ < 1 := by
  let a : ℝ := 1 / 2 - δ / 2; let b : ℝ := 1 / 2 + δ / 2
  let g (z : ℝ) : ℂ := Complex.exp (((τ * (z - u) ^ 2 : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous g := by fun_prop
  have hg_norm (z : ℝ) : ‖g z‖ = 1 := Complex.norm_exp_ofReal_mul_I (τ * (z - u) ^ 2)
  have hτ_pos : 0 < |τ| := abs_pos.mpr hτ
  let η : ℝ := min (δ / 8) (√(Real.pi / (4 * |τ|)))
  have hη_pos : 0 < η := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hη_δ : η ≤ δ / 8 := min_le_left _ _
  have hη_sq : 2 * |τ| * η ^ 2 ≤ Real.pi / 2 := by
    have hsq : η ^ 2 ≤ Real.pi / (4 * |τ|) :=
      (pow_le_pow_left₀ hη_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
      (by field_simp [hτ_pos.ne']; ring)
  let z₀ : ℝ := a + δ / 4
  have hnot_eq3 : ¬(g z₀ = g (z₀ + η) ∧ g (z₀ + η) = g (z₀ + 2 * η)) := by
    rintro ⟨he1, he2⟩
    let θ (z : ℝ) : ℝ := τ * (z - u) ^ 2
    have hdiv1 : Complex.exp (((θ (z₀ + η) - θ z₀ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr he1.symm
    have hdiv2 : Complex.exp (((θ (z₀ + 2 * η) - θ (z₀ + η) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr he2.symm
    have h2diff : (θ (z₀ + 2 * η) - θ (z₀ + η)) - (θ (z₀ + η) - θ z₀) = 2 * τ * η ^ 2 := by
      dsimp [θ]; ring
    have hexp1 : Complex.exp (((2 * τ * η ^ 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← h2diff, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hdiv2, hdiv1, div_one]
    have hcos1 : Real.cos |2 * τ * η ^ 2| = 1 := by
      rw [Real.cos_abs, ← Complex.exp_ofReal_mul_I_re, hexp1, Complex.one_re]
    have hx_pos : 0 < |2 * τ * η ^ 2| := abs_pos.mpr (by positivity [hη_pos] : 2 * τ * η ^ 2 ≠ 0)
    have hx_lt_pi : |2 * τ * η ^ 2| < Real.pi := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (pow_pos hη_pos 2)]
      linarith [Real.pi_pos]
    have hcs := Real.cos_sq_add_sin_sq |2 * τ * η ^ 2|
    rw [hcos1] at hcs
    nlinarith [Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi]
  obtain ⟨z₁, z₂, hz₁_lo, hz₁₂, hz₂_hi, hne⟩ :
      ∃ z₁ z₂ : ℝ, a + η ≤ z₁ ∧ z₁ + η ≤ z₂ ∧ z₂ + η ≤ b ∧ g z₁ ≠ g z₂ := by
    by_cases h1 : g z₀ = g (z₀ + η)
    · exact ⟨z₀ + η, z₀ + 2 * η, by dsimp [z₀]; linarith, by linarith,
        by dsimp [z₀, a, b]; linarith, fun h2 ↦ hnot_eq3 ⟨h1, h2⟩⟩
    · exact ⟨z₀, z₀ + η, by dsimp [z₀]; linarith, by linarith, by dsimp [z₀, a, b]; linarith, h1⟩
  have hpara : ‖g z₁ + g z₂‖ ^ 2 + ‖g z₁ - g z₂‖ ^ 2 = 4 := by
    have hsq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 := hsq (g z₁); have h2 := hsq (g z₂); rw [hg_norm] at h1 h2
    rw [hsq (g z₁ + g z₂), hsq (g z₁ - g z₂)]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; linarith
  have hsum_lt : ‖g z₁ + g z₂‖ < 2 := by
    by_contra hge; nlinarith [not_lt.mp hge, sq_pos_of_pos (norm_sub_pos_iff.mpr hne)]
  let κ : ℝ := (2 - ‖g z₁ + g z₂‖) / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hcont_pair : Continuous (fun x : ℝ ↦ g (z₁ + x) + g (z₂ + x)) := by fun_prop
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hcont_pair.continuousAt κ hκ_pos
  let r : ℝ := min (η / 3) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_η : r ≤ η / 3 := min_le_left _ _
  have hr_r₀ : r < r₀ := (min_le_right _ _).trans_lt (by linarith)
  have hpair_le (x : ℝ) (hx : x ∈ uIoc (-r) r) : ‖g (z₁ + x) + g (z₂ + x)‖ ≤ 2 - κ := by
    rw [uIoc_of_le (by linarith)] at hx
    have hlt := hr₀ (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr ⟨hx.1.le, hx.2⟩).trans_lt hr_r₀)
    simp only [add_zero, dist_eq_norm] at hlt; dsimp [κ] at hlt ⊢
    linarith [norm_le_norm_add_norm_sub' (g (z₁ + x) + g (z₂ + x)) (g z₁ + g z₂)]
  have hint (p q : ℝ) : IntervalIntegrable g volume p q := hg_cont.intervalIntegrable p q
  have hlen (p q : ℝ) (hpq : p ≤ q) : ‖∫ z in p..q, g z‖ ≤ q - p := by
    simpa [abs_of_nonneg (sub_nonneg.mpr hpq)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := p) (b := q)
        (C := 1) fun z _ ↦ (hg_norm z).le
  have hdecomp : ∫ z in a..b, g z =
      ((∫ z in a..(z₁ - r), g z) + (∫ z in (z₁ + r)..(z₂ - r), g z) +
        ∫ z in (z₂ + r)..b, g z) +
      ((∫ z in (z₁ - r)..(z₁ + r), g z) + ∫ z in (z₂ - r)..(z₂ + r), g z) := by
    linear_combination
      -intervalIntegral.integral_add_adjacent_intervals (hint a (z₁ - r)) (hint (z₁ - r) (z₁ + r)) -
      intervalIntegral.integral_add_adjacent_intervals (hint a (z₁ + r)) (hint (z₁ + r) (z₂ - r)) -
      intervalIntegral.integral_add_adjacent_intervals (hint a (z₂ - r)) (hint (z₂ - r) (z₂ + r)) -
      intervalIntegral.integral_add_adjacent_intervals (hint a (z₂ + r)) (hint (z₂ + r) b)
  have hpair_int : (∫ z in (z₁ - r)..(z₁ + r), g z) + ∫ z in (z₂ - r)..(z₂ + r), g z =
      ∫ x in (-r)..r, (g (z₁ + x) + g (z₂ + x)) := by
    have c1 := intervalIntegral.integral_comp_add_left g z₁ (a := -r) (b := r)
    have c2 := intervalIntegral.integral_comp_add_left g z₂ (a := -r) (b := r)
    simp only [show z₁ + -r = z₁ - r by ring, show z₂ + -r = z₂ - r by ring] at c1 c2
    rw [← c1, ← c2, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦ g (z₁ + x)).intervalIntegrable (-r) r)
      ((by fun_prop : Continuous fun x ↦ g (z₂ + x)).intervalIntegrable (-r) r)]
  have hpair_norm : ‖∫ x in (-r)..r, (g (z₁ + x) + g (z₂ + x))‖ ≤ (2 - κ) * (2 * r) := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ ↦ g (z₁ + x) + g (z₂ + x)) (a := -r) (b := r) (C := 2 - κ) hpair_le
    rwa [show r - -r = 2 * r by ring, abs_of_pos (by positivity)] at hn
  have htot_lt : ‖∫ z in a..b, g z‖ < δ := by
    rw [hdecomp, hpair_int]
    have hb1 := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hlen a (z₁ - r) (by linarith))
        (hlen (z₁ + r) (z₂ - r) (by linarith)))) (hlen (z₂ + r) b (by linarith)))
    have hb_all := (norm_add_le _ _).trans (add_le_add hb1 hpair_norm)
    have hba : b - a = δ := by dsimp [a, b]; ring
    nlinarith
  rw [charFun_coordSqDist_eq hδ u τ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  exact (inv_mul_lt_iff₀ hδ).mpr (by simpa only [mul_one] using htot_lt)

/-- Uniform Cramér non-lattice modulus bound for centered coordinate squared distances (`0 < δ`,
`0 ≤ M`, `0 < τ₀`): away from zero frequency (`τ₀ ≤ |τ|`), the characteristic modulus is bounded
by `q ∈ (0, 1)` uniformly across `|u - 1 / 2| ≤ M`. -/
theorem exists_cramer_bound_coordSqDist {δ : ℝ} (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∀ u : ℝ, |u - 1 / 2| ≤ M → ∀ τ : ℝ, τ₀ ≤ |τ| →
      ‖charFun ((coordUniformMeasure δ).map (fun z ↦ coordSqDist u z - coordMean δ u)) τ‖ ≤ q := by
  have hnorm_eq (u τ : ℝ) :
      ‖charFun ((coordUniformMeasure δ).map (fun z ↦ coordSqDist u z - coordMean δ u)) τ‖ =
        ‖charFun ((coordUniformMeasure δ).map (coordSqDist u)) τ‖ := by
    have hmap : (coordUniformMeasure δ).map (fun z ↦ coordSqDist u z - coordMean δ u) =
        ((coordUniformMeasure δ).map (coordSqDist u)).map (· + (-coordMean δ u)) := by
      rw [Measure.map_map (measurable_add_const _) (measurable_coordSqDist u)]; rfl
    rw [hmap, charFun_map_add_const, norm_mul, real_inner_comm]
    simp only [RCLike.inner_apply, conj_trivial]; rw [Complex.norm_exp_ofReal_mul_I, mul_one]
  let Φ (p : ℝ × ℝ) : ℝ := ‖charFun ((coordUniformMeasure δ).map (coordSqDist p.1)) p.2‖
  have hΦ_cont : Continuous Φ := by
    rw [show Φ = fun p : ℝ × ℝ ↦ ‖((δ⁻¹ : ℝ) : ℂ) * ∫ z in (1 / 2 - δ / 2)..(1 / 2 + δ / 2),
      Complex.exp (((p.2 * (z - p.1) ^ 2 : ℝ) : ℂ) * Complex.I)‖ from
      funext fun p ↦ congrArg Norm.norm (charFun_coordSqDist_eq hδ p.1 p.2)]
    exact continuous_norm.comp (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (z : ℝ) ↦
          Complex.exp (((p.2 * (z - p.1) ^ 2 : ℝ) : ℂ) * Complex.I))
        (by fun_prop) (1 / 2 - δ / 2) (1 / 2 + δ / 2)))
  let R : ℝ := max τ₀ ((8 / δ) ^ 2)
  let Kset : Set (ℝ × ℝ) := Icc (1 / 2 - M) (1 / 2 + M) ×ˢ (Icc (-R) (-τ₀) ∪ Icc τ₀ R)
  have hK_ne : Kset.Nonempty := ⟨(1 / 2, τ₀), ⟨by linarith, by linarith⟩,
    Or.inr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := (isCompact_Icc.prod
    (isCompact_Icc.union isCompact_Icc)).exists_isMaxOn hK_ne hΦ_cont.continuousOn
  have hp₀_ne : p₀.2 ≠ 0 := by rcases hp₀_mem.2 with ⟨_, hhi⟩ | ⟨hlo, _⟩ <;> linarith
  have hΦ_p₀_lt : Φ p₀ < 1 := norm_charFun_coordSqDist_lt_one hδ p₀.1 hp₀_ne
  refine ⟨max (1 / 2) (Φ p₀), ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) hΦ_p₀_lt⟩, fun u hu τ hτ ↦ ?_⟩
  rw [hnorm_eq]
  rcases le_or_gt |τ| R with hle_R | hgt_R
  · refine (hp₀_max (show (u, τ) ∈ Kset from ⟨?_, ?_⟩)).trans (le_max_right (1 / 2) (Φ p₀))
    · rw [abs_le] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rcases le_or_gt τ 0 with hneg | hpos
      · rw [abs_of_nonpos hneg] at hτ hle_R; exact Or.inl ⟨by linarith, by linarith⟩
      · rw [abs_of_pos hpos] at hτ hle_R; exact Or.inr ⟨hτ, hle_R⟩
  · have hsq_ge : 8 / δ ≤ √|τ| := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 / δ)]
      exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hgt_R.le)
    have hτ_ne : τ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hτ; linarith
    refine (norm_charFun_coordSqDist_le hδ u hτ_ne).trans
      ((?_: 4 / (δ * √|τ|) ≤ 1 / 2).trans (le_max_left (1 / 2) (Φ p₀)))
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hsq_ge hδ.le)).trans_eq (by field_simp [hδ.ne']; norm_num)

/-! ### 3. Uniform cumulant bounds and small-frequency quadratic envelope -/

private lemma abs_moment_coordSqDist_le {δ : ℝ} (hδ : 0 < δ) {M : ℝ} (_ : 0 ≤ M)
    {u : ℝ} (hu : |u - 1 / 2| ≤ M) (r : ℕ) :
    |moment (coordSqDist u) r (coordUniformMeasure δ)| ≤ (M + δ / 2) ^ (2 * r) := by
  rw [ProbabilityTheory.moment_def, Pi.pow_def,
    TauCeti.Probability.integral_uniformMeasure (by linarith : 1 / 2 - δ / 2 ≤ 1 / 2 + δ / 2),
    show (1 / 2 + δ / 2) - (1 / 2 - δ / 2) = δ by ring, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hδ)]
  have hc : ∀ z ∈ uIoc (1 / 2 - δ / 2) (1 / 2 + δ / 2),
      ‖coordSqDist u z ^ r‖ ≤ (M + δ / 2) ^ (2 * r) := fun z hz ↦ by
    rw [uIoc_of_le (by linarith)] at hz
    have hz_abs : |z - 1 / 2| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hzu : |z - u| ≤ M + δ / 2 := by
      rw [show z - u = (z - 1 / 2) - (u - 1 / 2) by ring]
      exact (abs_sub _ _).trans (by linarith)
    rw [Real.norm_of_nonneg (pow_nonneg (coordSqDist_nonneg u z) r), coordSqDist_def,
      ← sq_abs (z - u), pow_mul (M + δ / 2) 2 r]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hzu 2) r
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hc
  rw [Real.norm_eq_abs, show (1 / 2 + δ / 2) - (1 / 2 - δ / 2) = δ by ring,
    abs_of_pos hδ] at hint
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hδ.le)).trans_eq
    (by field_simp [hδ.ne'])

/-- Uniform bound on the `m`-th coordinate cumulant `coordCumulant δ u m` across
`|u - 1 / 2| ≤ M`. -/
theorem exists_coordCumulant_uniform_bound {δ : ℝ} (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M)
    (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, |u - 1 / 2| ≤ M → |coordCumulant δ u m| ≤ B := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith : (1 / 2 - δ / 2 : ℝ) < 1 / 2 + δ / 2)
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | n
    · exact ⟨0, le_rfl, fun u _ ↦ by rw [coordCumulant_def, cumulant_zero_right, abs_zero]⟩
    · choose B hB_nn hB using fun k : Fin n ↦ ih (k.1 + 1) (Nat.succ_lt_succ k.2)
      have hB_sum : 0 ≤ ∑ k : Fin n,
          (n.choose k.1 : ℝ) * (M + δ / 2) ^ (2 * (n - k.1)) * B k :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hB_nn k)
      refine ⟨(M + δ / 2) ^ (2 * (n + 1)) +
          ∑ k : Fin n, (n.choose k.1 : ℝ) * (M + δ / 2) ^ (2 * (n - k.1)) * B k,
        add_nonneg (by positivity) hB_sum, fun u hu ↦ ?_⟩
      have hrec := moment_succ_eq_sum_moment_mul_cumulant
        (zero_mem_interior_integrableExpSet_coordSqDist δ u) n
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul,
        show moment (coordSqDist u) 0 (coordUniformMeasure δ) = 1 by
          simp [ProbabilityTheory.moment_def, probReal_univ],
        one_mul, ← coordCumulant_def] at hrec
      have hsub : coordCumulant δ u (n + 1) =
          moment (coordSqDist u) (n + 1) (coordUniformMeasure δ) -
            ∑ k : Fin n, (n.choose k.1 : ℝ) *
              moment (coordSqDist u) (n - k.1) (coordUniformMeasure δ) *
              coordCumulant δ u (k.1 + 1) := by
        have hfin : ∑ k ∈ Finset.range n, (n.choose k : ℝ) *
              moment (coordSqDist u) (n - k) (coordUniformMeasure δ) *
              cumulant (coordSqDist u) (k + 1) (coordUniformMeasure δ) =
            ∑ k : Fin n, (n.choose k.1 : ℝ) *
              moment (coordSqDist u) (n - k.1) (coordUniformMeasure δ) *
              coordCumulant δ u (k.1 + 1) :=
          Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Fin.val h)
            (fun j _ ↦ ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩)
            (fun _ _ ↦ by rw [coordCumulant_def])
        linarith
      rw [hsub]
      refine (abs_sub _ _).trans (add_le_add (abs_moment_coordSqDist_le hδ hM hu (n + 1)) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (abs_moment_coordSqDist_le hδ hM hu (n - k.1)) (Nat.cast_nonneg _))
        (hB k u hu) (abs_nonneg _) (by positivity)

/-- Uniform `Ω(√d)` lower bound `√d * (δ ^ 2 / 16) ≤ ballSqStd d δ U` (`1 ≤ d`, `0 < δ`). -/
theorem ballSqStd_ge_sqrt_mul {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) :
    √(d : ℝ) * (δ ^ 2 / 16) ≤ ballSqStd d δ U := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [ballSqStd_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hd_pos.le, ballSqVar_eq d hδ U]
  have hdδ : 0 ≤ (d : ℝ) * δ ^ 4 := by positivity
  nlinarith [mul_nonneg (by positivity : 0 ≤ δ ^ 2 / 3) (sq_nonneg ‖U - constVec d (1 / 2)‖)]

/-- Dimension-independent uniform bound on `petrovStdCumulant d δ U m` across `1 ≤ d` and
`|U j - 1 / 2| ≤ M`. -/
theorem exists_petrovStdCumulant_uniform_bound {δ : ℝ} (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → ∀ U : EuclideanSpace ℝ (Fin d),
      (∀ j : Fin d, |U j - 1 / 2| ≤ M) → |petrovStdCumulant d δ U m| ≤ C := by
  obtain ⟨B, hB_nn, hB⟩ := exists_coordCumulant_uniform_bound hδ hM m
  refine ⟨B / (δ ^ 2 / 16) ^ m, by positivity, fun d hd U hU ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsum_le : |∑ j : Fin d, coordCumulant δ (U j) m| ≤ (d : ℝ) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hB (U j) (hU j)).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
  have hden_ge : (d : ℝ) ^ ((m : ℝ) / 2) * (δ ^ 2 / 16) ^ m ≤ (ballSqStd d δ U) ^ m := by
    have hsq_pow : (√(d : ℝ)) ^ m = (d : ℝ) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      congr 1; ring
    rw [← hsq_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (ballSqStd_ge_sqrt_mul hd hδ U) m
  have hnum_eq : (d : ℝ) ^ (((m : ℝ) - 2) / 2) * (d : ℝ) = (d : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_add_one hd_pos.ne']
    congr 1; ring
  rw [petrovStdCumulant_def, abs_mul, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hd_pos _),
    abs_of_pos (pow_pos (ballSqStd_pos hd hδ U) m), div_mul_eq_mul_div]
  refine (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hd_pos.le _))
    (by positivity) hden_ge).trans_eq ?_
  rw [← mul_assoc, hnum_eq, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hd_pos _).ne']

/-- Small-frequency sub-Gaussian modulus envelope for centered coordinate squared distances
(`0 < δ`, `0 ≤ M`): on `|τ| ≤ τ₀`, the characteristic modulus is bounded by
`exp(-τ ^ 2 * coordVar δ u / 4)`. -/
theorem exists_tau0_charFun_coordCentered_le {δ : ℝ} (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ u : ℝ, |u - 1 / 2| ≤ M → ∀ τ : ℝ, |τ| ≤ τ₀ →
      ‖charFun ((coordUniformMeasure δ).map fun z ↦ coordSqDist u z - coordMean δ u) τ‖ ≤
        Real.exp (-(τ ^ 2 * coordVar δ u / 4)) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith : (1 / 2 - δ / 2 : ℝ) < 1 / 2 + δ / 2)
  let B₃ : ℝ := (δ * M + δ ^ 2 / 6) ^ 3
  let τ₀ : ℝ := (δ ^ 4 / 720) / ((2 / 3 : ℝ) * B₃ + 1)
  have hτ₀_pos : 0 < τ₀ := by dsimp [τ₀, B₃]; positivity
  refine ⟨τ₀, hτ₀_pos, fun u hu τ hτ ↦ ?_⟩
  let hm : Measurable (fun z ↦ coordSqDist u z - coordMean δ u) :=
    (measurable_coordSqDist u).sub measurable_const
  let μ_u := (coordUniformMeasure δ).map fun z ↦ coordSqDist u z - coordMean δ u
  have : IsProbabilityMeasure μ_u :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ_u :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      hm.aemeasurable).mpr (integrable_abs_coordSqDist_sub_coordMean_pow_three hδ u)
  have hmean : ∫ x : ℝ, x ∂μ_u = 0 := by
    dsimp only [μ_u]
    rw [integral_map hm.aemeasurable (f := fun x : ℝ ↦ x) (by fun_prop),
      integral_sub ((integrable_pow_of_zero_mem_interior_integrableExpSet
        (zero_mem_interior_integrableExpSet_coordSqDist δ u) 1).congr
          (Filter.Eventually.of_forall fun _ ↦ pow_one _)) (integrable_const _),
      integral_const, probReal_univ, one_smul, ← coordMean_def, sub_self]
  have hvar : ∫ x : ℝ, x ^ 2 ∂μ_u = coordVar δ u := by
    dsimp only [μ_u]
    rw [integral_map hm.aemeasurable (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
      coordVar_def, variance_eq_integral (measurable_coordSqDist u).aemeasurable, coordMean_def]
  have hcube : ∫ x : ℝ, |x| ^ 3 ∂μ_u ≤ B₃ := by
    dsimp only [μ_u]
    rw [integral_map hm.aemeasurable (f := fun x : ℝ ↦ |x| ^ 3) (by fun_prop)]
    exact (integral_abs_coordSqDist_sub_coordMean_pow_three_le hδ u).trans
      (pow_le_pow_left₀ (by positivity) (by nlinarith [hδ, hu]) 3)
  have hvar_ge : δ ^ 4 / 180 ≤ coordVar δ u := by
    rw [coordVar_eq hδ u]; nlinarith [sq_nonneg (u - 1 / 2), pow_pos hδ 2]
  refine (norm_charFun_le_exp_of_integral_eq_zero hint3 hmean τ).trans (Real.exp_le_exp.mpr ?_)
  rw [hvar, show |τ| ^ 3 = τ ^ 2 * |τ| by rw [pow_succ, sq_abs]]
  have hrem_le : (2 / 3 : ℝ) * (τ ^ 2 * |τ|) * ∫ x : ℝ, |x| ^ 3 ∂μ_u ≤
      τ ^ 2 * (coordVar δ u / 4) := by
    have h1 : (2 / 3 : ℝ) * ∫ x : ℝ, |x| ^ 3 ∂μ_u ≤ (2 / 3 : ℝ) * B₃ + 1 := by linarith
    have h2 : |τ| * ((2 / 3 : ℝ) * B₃ + 1) ≤ δ ^ 4 / 720 := by
      refine (mul_le_mul_of_nonneg_right hτ (by dsimp [B₃]; positivity)).trans_eq ?_
      dsimp [τ₀]
      exact div_mul_cancel₀ _ (by dsimp [B₃]; positivity)
    have h3 : |τ| * ((2 / 3 : ℝ) * ∫ x : ℝ, |x| ^ 3 ∂μ_u) ≤ coordVar δ u / 4 := by
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg τ)
      linarith
    calc (2 / 3 : ℝ) * (τ ^ 2 * |τ|) * ∫ x : ℝ, |x| ^ 3 ∂μ_u
        = τ ^ 2 * (|τ| * ((2 / 3 : ℝ) * ∫ x : ℝ, |x| ^ 3 ∂μ_u)) := by ring
      _ ≤ τ ^ 2 * (coordVar δ u / 4) := mul_le_mul_of_nonneg_left h3 (sq_nonneg τ)
  linarith

end Papers.arxiv_2208_11542
