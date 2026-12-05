module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Jurečková, Jan Kalina, Jan Večeř,
   "Estimation of Expected Shortfall under Various Experimental Conditions", arXiv:2212.12419
   (v1), https://arxiv.org/abs/2212.12419. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_12419.ChoquetShortfall
public import PaperLib.Probability.SublinearExpectation.Capacity
public import PaperLib.Probability.Distributions.Unimodal.Basic
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Group.Convolution
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Expected Shortfall under Additive Measurement Errors (Section 4)

This module formalizes Section 4 of Jurečková, Kalina, and Večeř (`arXiv:2212.12419v1`):

* **Additive measurement error convolution and differentiation**:
  - `measurementErrorCdf_cdf_eq_cdf_conv` bridging `measurementErrorCdf` (eq. (2.6) `\label{3}`)
    to measure convolution `(μV.map (fun v ↦ √δ * v)) ∗ μX`.
  - `exists_abs_le_of_integrable_deriv` and `hasDerivAt_measurementErrorCdf` (with bounded-CDF,
    `IsCdf`, and integrable-derivative corollaries).
* **Ibragimov (1956) log-concave convolution stability** (`main.tex` line 222):
  - `isUnimodalPDF_of_logConcave_of_isMaxOn`, `isSymmUnimodalPDF_of_logConcave_of_even`,
    `logConcave_conv_ofReal`, `isUnimodalPDF_measurementErrorDensity_of_logConcave`, and
    `isSymmUnimodalPDF_measurementErrorDensity_of_logConcave`.
* **Lemma 4.1** (equations (4.1) `\label{G54}` and (4.2) `\label{G54a}`):
  - `isLittleO_measurementErrorDensity` and `isLittleO_measurementErrorCdf` (together with
    negation-invariant versions `isLittleO_measurementErrorDensity_of_isNegInvariant` and
    `isLittleO_measurementErrorCdf_of_isNegInvariant`) establishing the fourth-order `o(δ²)`
    expansion without artificial global fourth-derivative bounds.
* **Fourth-order density approximation and printed (4.7) counterexample**:
  - `hasDerivAt_approxCdf`, `approxDensity_neg_of_even`, `abs_approxDensity_sub_le`, and
    `printed_eq_4_7_counterexample` refuting the `O(Δ²)` remainder claim in printed (4.7).
* **Credal upper capacity, quantile/CVaR order reversal, and submodularity failure** (equations
  (4.4) `\label{33}`, (4.8) `\label{32}`, (4.9), and (4.10) `\label{35}`):
  - `upperProb_eq_ite`, `tendsto_upperProb_iUnion`, `upperCdfEnvelope_eq_upperProb_Iic`,
    `le_upperCdfEnvelope`, `genInvCdf_le_of_cdf_le`, `genInvCdf_upperCdfEnvelope_le`, and
    `cvar_le_of_cdf_le`.
  - `upperProb_gaussianScale_not_isPseudoCapacity`: counterexample showing that the credal upper
    probability of centered Gaussian scale families `N(0, 1 + δ)` (`δ ∈ [0, Δ]`, any `Δ > 0`)
    violates the 2-alternating submodularity axiom (2.1)(e).
-/

public section

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2212_12419

section Section4

/-! ### Convolution bridge, derivative formulas, and global boundedness from integrable deriv -/

/-- Convolution bridge for the additive measurement error model `Z_δ = X + √δ V`: for any Borel
probability measures `μX` and `μV` on `ℝ`, `measurementErrorCdf (cdf μX) μV δ z` equals the
cumulative distribution function of `(μV.map (fun v ↦ √δ * v)) ∗ μX` at `z`. -/
theorem measurementErrorCdf_cdf_eq_cdf_conv (μX μV : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μV] (δ z : ℝ) :
    measurementErrorCdf (cdf μX) μV δ z = cdf ((μV.map (fun v ↦ √δ * v)) ∗ μX) z := by
  have hm : Measurable (fun v : ℝ ↦ √δ * v) := by fun_prop
  have : IsProbabilityMeasure (μV.map (fun v ↦ √δ * v)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr ‹_›
  rw [Measure.cdf_conv (μV.map (fun v ↦ √δ * v)) μX z, measurementErrorCdf_def]
  have hcdf_meas : AEStronglyMeasurable (fun y : ℝ ↦ cdf μX (z - y))
      (μV.map (fun v ↦ √δ * v)) :=
    ((monotone_cdf μX).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact (integral_map hm.aemeasurable hcdf_meas).symm

private lemma hasDerivAt_iteratedDeriv {φ : ℝ → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ)
    {k : ℕ} (hk : (k : WithTop ℕ∞) < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ x) x := by
  rw [iteratedDeriv_succ]
  exact ((hφ.differentiable_iteratedDeriv k hk).differentiableAt).hasDerivAt

/-- The derivative of `approxCdf F₀ f₀ δ κ` is `approxDensity f₀ δ κ`. -/
theorem hasDerivAt_approxCdf {F₀ f₀ : ℝ → ℝ} {z : ℝ} (hF₀ : HasDerivAt F₀ (f₀ z) z)
    (hf₀ : ContDiff ℝ 4 f₀) (δ κ : ℝ) :
    HasDerivAt (approxCdf F₀ f₀ δ κ) (approxDensity f₀ δ κ z) z := by
  have hd1 : HasDerivAt (deriv f₀) (iteratedDeriv 2 f₀ z) z := by
    rw [← iteratedDeriv_one]
    exact hasDerivAt_iteratedDeriv hf₀ (by norm_num) z
  have hd3 : HasDerivAt (iteratedDeriv 3 f₀) (iteratedDeriv 4 f₀ z) z :=
    hasDerivAt_iteratedDeriv hf₀ (by norm_num) z
  have heq : approxCdf F₀ f₀ δ κ =
      fun y ↦ F₀ y + (δ / 2) * deriv f₀ y + κ * (δ ^ 2 / 24) * iteratedDeriv 3 f₀ y :=
    funext (approxCdf_def F₀ f₀ δ κ)
  rw [heq, approxDensity_def]
  exact (hF₀.add (hd1.const_mul (δ / 2))).add (hd3.const_mul (κ * (δ ^ 2 / 24)))

/-- Any differentiable real function with an integrable derivative is globally bounded on `ℝ`. -/
theorem exists_abs_le_of_integrable_deriv {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Integrable g') :
    ∃ M : ℝ, ∀ x, |g x| ≤ M := by
  refine ⟨|g 0| + ∫ t, |g' t|, fun x ↦ ?_⟩
  have hftc : g x - g 0 = ∫ t in (0 : ℝ)..x, g' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hg y) hg'.intervalIntegrable).symm
  have hnorm : |g x - g 0| ≤ ∫ t, |g' t| := by
    rw [hftc, ← Real.norm_eq_abs]
    have hint_norm : ∫ t, ‖g' t‖ = ∫ t, |g' t| := by simp [Real.norm_eq_abs]
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_le_integral hg'.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans_eq
          hint_norm)
    · rw [intervalIntegral.integral_of_ge hx, norm_neg]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_le_integral hg'.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans_eq
          hint_norm)
  have htri : |g x| ≤ |g 0| + |g x - g 0| := by
    simpa [add_sub_cancel] using abs_add_le (g 0) (g x - g 0)
  linarith

/-- Differentiation under the integral sign for `measurementErrorCdf F μV δ` at `z` when `F` has a
bounded derivative `f` and `v ↦ F (z - √δ * v)` is `μV`-integrable. -/
theorem hasDerivAt_measurementErrorCdf {F f : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (f x) x)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) {μV : Measure ℝ} [IsProbabilityMeasure μV] {δ z : ℝ}
    (hF_int : Integrable (fun v ↦ F (z - √δ * v)) μV) :
    HasDerivAt (measurementErrorCdf F μV δ) (measurementErrorDensity f μV δ z) z := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hf_meas : Measurable f :=
    (funext fun x ↦ (hF x).deriv.symm : f = deriv F) ▸ measurable_deriv F
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μV)
    (F := fun x v ↦ F (x - √δ * v)) (F' := fun x v ↦ f (x - √δ * v)) Filter.univ_mem
    (Eventually.of_forall fun x ↦ (hF_cont.comp (continuous_const.sub
      (continuous_const.mul continuous_id))).aestronglyMeasurable)
    hF_int
    (hf_meas.comp (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun v x _ ↦ hM (x - √δ * v))
    (integrable_const M)
    (ae_of_all _ fun v x _ ↦ by
      simpa [Function.comp_def] using (hF (x - √δ * v)).comp x ((hasDerivAt_id x).sub_const _))
  have heq : measurementErrorCdf F μV δ = fun x ↦ ∫ v, F (x - √δ * v) ∂μV :=
    funext (measurementErrorCdf_def F μV δ)
  rw [heq, measurementErrorDensity_def]
  exact key.2

/-- Corollary of `hasDerivAt_measurementErrorCdf` when `F` is globally bounded on `ℝ`. -/
theorem hasDerivAt_measurementErrorCdf_of_bdd {F f : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (f x) x)
    (hF_bdd : ∃ C, ∀ x, |F x| ≤ C) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    {μV : Measure ℝ} [IsProbabilityMeasure μV] (δ z : ℝ) :
    HasDerivAt (measurementErrorCdf F μV δ) (measurementErrorDensity f μV δ z) z := by
  obtain ⟨C, hC⟩ := hF_bdd
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  exact hasDerivAt_measurementErrorCdf hF hf_bdd <|
    (integrable_const C).mono' (hF_cont.comp (continuous_const.sub
      (continuous_const.mul continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun v ↦ hC (z - √δ * v))

/-- Corollary of `hasDerivAt_measurementErrorCdf` for any differentiable cumulative distribution
function `[IsCdf F]` with bounded density `f`. -/
theorem hasDerivAt_measurementErrorCdf_of_isCdf {F f : ℝ → ℝ} (hFcdf : IsCdf F)
    (hF : ∀ x, HasDerivAt F (f x) x) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    {μV : Measure ℝ} [IsProbabilityMeasure μV] (δ z : ℝ) :
    HasDerivAt (measurementErrorCdf F μV δ) (measurementErrorDensity f μV δ z) z :=
  hasDerivAt_measurementErrorCdf_of_bdd hF
    ⟨1, fun x ↦ abs_le.mpr ⟨by linarith [hFcdf.nonneg x], hFcdf.le_one x⟩⟩ hf_bdd δ z

/-- Corollary of `hasDerivAt_measurementErrorCdf` deriving global boundedness of both `F` and `f`
from integrability of `f` and `deriv f`. -/
theorem hasDerivAt_measurementErrorCdf_of_integrable {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (f x) x) (hf_diff : Differentiable ℝ f) (hf_int : Integrable f)
    (hf'_int : Integrable (deriv f)) {μV : Measure ℝ} [IsProbabilityMeasure μV] (δ z : ℝ) :
    HasDerivAt (measurementErrorCdf F μV δ) (measurementErrorDensity f μV δ z) z :=
  hasDerivAt_measurementErrorCdf_of_bdd hF (exists_abs_le_of_integrable_deriv hF hf_int)
    (exists_abs_le_of_integrable_deriv (fun x ↦ (hf_diff x).hasDerivAt) hf'_int) δ z

/-! ### Ibragimov (1956) log-concave convolution stability -/

private lemma measurable_of_logConcave {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hlc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (g x))) :
    Measurable g := by
  refine measurable_of_Ici fun r ↦ ?_
  change MeasurableSet {x : ℝ | r ≤ g x}
  rcases le_or_gt r 0 with hr | hr
  · have huniv : {x : ℝ | r ≤ g x} = Set.univ := eq_univ_of_forall fun x ↦ hr.trans (hg_nn x)
    rw [huniv]
    exact MeasurableSet.univ
  · rw [show {x : ℝ | r ≤ g x} = {x : ℝ | ENNReal.ofReal r ≤ ENNReal.ofReal (g x)} from
      Set.ext fun x ↦ (ENNReal.ofReal_le_ofReal_iff (hg_nn x)).symm]
    exact (hlc.convex_ge (ENNReal.ofReal r)).ordConnected.measurableSet

private lemma logConcave_min_le_of_mem_uIcc {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hlc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) {a b y : ℝ}
    (hy : y ∈ Set.uIcc a b) :
    min (f a) (f b) ≤ f y := by
  have hord := (hlc.convex_ge (ENNReal.ofReal (min (f a) (f b)))).ordConnected
  have hmem := hord.uIcc_subset
    (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hy
  exact (ENNReal.ofReal_le_ofReal_iff (hf_nn y)).mp hmem

/-- Any nonnegative integrable log-concave function on `ℝ` attaining a global maximum at `m` is a
unimodal probability density (`IsUnimodalPDF`) with mode `m`. -/
theorem isUnimodalPDF_of_logConcave_of_isMaxOn {h : ℝ → ℝ}
    (hlc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (h x)))
    (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h) (hint1 : ∫ x, h x = 1)
    {m : ℝ} (hmax : IsMaxOn h Set.univ m) :
    IsUnimodalPDF h m := by
  rw [isUnimodalPDF_iff]
  refine ⟨hnn, hint, hint1, fun x _ y hy hxy ↦ ?_, fun x hx y _ hxy ↦ ?_⟩
  · have hmin : min (h x) (h m) = h x := min_eq_left (hmax (mem_univ x))
    exact hmin ▸ logConcave_min_le_of_mem_uIcc hnn hlc (Set.mem_uIcc.mpr (Or.inl ⟨hxy, hy⟩))
  · have hmin : min (h m) (h y) = h y := min_eq_right (hmax (mem_univ y))
    exact hmin ▸ logConcave_min_le_of_mem_uIcc hnn hlc (Set.mem_uIcc.mpr (Or.inl ⟨hx, hxy⟩))

/-- Measure corollary of `isUnimodalPDF_of_logConcave_of_isMaxOn`. -/
theorem isUnimodalMeasure_of_logConcave_of_isMaxOn {h : ℝ → ℝ}
    (hlc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (h x)))
    (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h) (hint1 : ∫ x, h x = 1)
    {m : ℝ} (hmax : IsMaxOn h Set.univ m) :
    IsUnimodalMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (h x))) m :=
  (isUnimodalPDF_of_logConcave_of_isMaxOn hlc hnn hint hint1 hmax).isUnimodalMeasure

/-- Any even nonnegative integrable log-concave probability density on `ℝ` is a symmetric unimodal
probability density (`IsSymmUnimodalPDF`). -/
theorem isSymmUnimodalPDF_of_logConcave_of_even {h : ℝ → ℝ}
    (hlc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (h x)))
    (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h) (hint1 : ∫ x, h x = 1)
    (heven : ∀ x, h (-x) = h x) :
    IsSymmUnimodalPDF h := by
  have hmax : IsMaxOn h Set.univ 0 := fun x _ ↦
    (ENNReal.ofReal_le_ofReal_iff (hnn 0)).mp
      (hlc.apply_le_apply_zero (fun y ↦ congrArg ENNReal.ofReal (heven y)) x)
  rw [isSymmUnimodalPDF_iff]
  exact ⟨isUnimodalPDF_of_logConcave_of_isMaxOn hlc hnn hint hint1 hmax, heven⟩

/-- Every nonnegative integrable log-concave function on `ℝ` is bounded above globally. -/
theorem exists_le_of_logConcave_of_integrable {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hlc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) :
    ∃ M : ℝ, ∀ x, f x ≤ M := by
  by_cases hpair : ∃ x₀ x₁ : ℝ, x₀ < x₁ ∧ 0 < f x₀ ∧ 0 < f x₁
  · obtain ⟨x₀, x₁, hx₀₁, hf₀, hf₁⟩ := hpair
    set c : ℝ := min 1 (min (f x₀) (f x₁))
    have hc : 0 < c := lt_min zero_lt_one (lt_min hf₀ hf₁)
    have hc1 : c ≤ 1 := min_le_left _ _
    set L₀ : ℝ := (x₁ - x₀) / 2
    have hL₀ : 0 < L₀ := by dsimp [L₀]; linarith
    set I : ℝ := ∫ t, f t
    refine ⟨max 1 ((2 * I / (L₀ * √c)) ^ 2), fun z ↦ ?_⟩
    rcases le_or_gt (f z) 1 with hz1 | hz1
    · exact hz1.trans (le_max_left _ _)
    · have hp_ex : ∃ p : ℝ, c ≤ f p ∧ L₀ ≤ |z - p| := by
        have htri : x₁ - x₀ ≤ |z - x₀| + |z - x₁| := by
          calc
            x₁ - x₀ = (z - x₀) + (x₁ - z) := by ring
            _ ≤ |z - x₀| + |x₁ - z| := add_le_add (le_abs_self _) (le_abs_self _)
            _ = |z - x₀| + |z - x₁| := by rw [abs_sub_comm x₁ z]
        rcases le_or_gt L₀ |z - x₀| with h0 | h0
        · exact ⟨x₀, (min_le_right _ _).trans (min_le_left _ _), h0⟩
        · exact ⟨x₁, (min_le_right _ _).trans (min_le_right _ _), by dsimp [L₀] at h0 ⊢; linarith⟩
      obtain ⟨p, hfp, hzp⟩ := hp_ex
      set m : ℝ := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • p
      have hm_ge : √(f z) * √c ≤ f m := by
        have hlc_mid := hlc.rpow_mul_rpow_le (x := z) (y := p) (a := 1 / 2) (b := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num)
        have hlhs : ENNReal.ofReal (√(f z) * √c) ≤
            ENNReal.ofReal (f z) ^ (1 / 2 : ℝ) * ENNReal.ofReal (f p) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_rpow_of_nonneg (hf_nn z) (by norm_num),
            ← ENNReal.ofReal_rpow_of_nonneg hc.le (by norm_num)]
          exact mul_le_mul_of_nonneg_left
            (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hfp) (by norm_num)) (by positivity)
        exact (ENNReal.ofReal_le_ofReal_iff (hf_nn m)).mp (hlhs.trans hlc_mid)
      have hz_ge : √(f z) * √c ≤ f z := by
        have hsq : √(f z) ≤ f z := by
          nlinarith [Real.mul_self_sqrt (hf_nn z), Real.sqrt_nonneg (f z)]
        exact (mul_le_of_le_one_right (Real.sqrt_nonneg _)
          (Real.sqrt_le_one.mpr hc1)).trans hsq
      have hsub_ge : ∀ y ∈ Set.Icc (min z m) (max z m), √(f z) * √c ≤ f y := fun y hy ↦
        (le_min hz_ge hm_ge).trans (logConcave_min_le_of_mem_uIcc hf_nn hlc hy)
      have hlen : max z m - min z m = |z - p| / 2 := by
        have heq : z - m = (z - p) / 2 := by dsimp [m]; ring
        rw [max_sub_min_eq_abs, abs_sub_comm m z, heq, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hint_Icc : (L₀ / 2) * (√(f z) * √c) ≤ I := by
        have hl : L₀ / 2 ≤ max z m - min z m := by rw [hlen]; linarith
        calc
          (L₀ / 2) * (√(f z) * √c) ≤ (max z m - min z m) * (√(f z) * √c) :=
            mul_le_mul_of_nonneg_right hl (by positivity)
          _ = ∫ _ in Set.Icc (min z m) (max z m), √(f z) * √c := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), smul_eq_mul]
          _ ≤ ∫ y in Set.Icc (min z m) (max z m), f y := setIntegral_mono_on
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) hf_int.integrableOn
            measurableSet_Icc hsub_ge
          _ ≤ I := setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
      have hsqrt_le : √(f z) ≤ 2 * I / (L₀ * √c) := by
        rw [le_div_iff₀ (mul_pos hL₀ (Real.sqrt_pos.mpr hc))]
        linarith
      have hsq : f z ≤ (2 * I / (L₀ * √c)) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        rwa [Real.sq_sqrt (hf_nn z)] at this
      exact hsq.trans (le_max_right _ _)
  · push Not at hpair
    by_cases hex : ∃ x₀ : ℝ, 0 < f x₀
    · obtain ⟨x₀, _⟩ := hex
      refine ⟨f x₀, fun x ↦ ?_⟩
      rcases lt_trichotomy x x₀ with hlt | rfl | hgt
      · by_cases hx : 0 < f x
        · exact False.elim ((hpair x x₀ hlt hx).not_gt ‹_›)
        · exact (not_lt.mp hx).trans (hf_nn x₀)
      · exact le_rfl
      · by_cases hx : 0 < f x
        · exact False.elim ((hpair x₀ x hgt ‹_›).not_gt hx)
        · exact (not_lt.mp hx).trans (hf_nn x₀)
    · push Not at hex
      exact ⟨0, fun x ↦ hex x⟩

private lemma tendsto_zero_cocompact_of_logConcave_of_integrable {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hlc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) :
    Tendsto f (cocompact ℝ) (𝓝 0) := by
  by_cases hex : ∃ x₀ : ℝ, 0 < f x₀
  · obtain ⟨x₀, hx₀⟩ := hex
    set I : ℝ := ∫ t, f t
    have hbound : ∀ z : ℝ, |z - x₀| * min (f z) (f x₀) ≤ I := fun z ↦ by
      have hsub_ge : ∀ y ∈ Set.Icc (min z x₀) (max z x₀), min (f z) (f x₀) ≤ f y := fun y hy ↦
        logConcave_min_le_of_mem_uIcc hf_nn hlc hy
      calc
        |z - x₀| * min (f z) (f x₀) = (max z x₀ - min z x₀) * min (f z) (f x₀) := by
          rw [max_sub_min_eq_abs, abs_sub_comm x₀ z]
        _ = ∫ _ in Set.Icc (min z x₀) (max z x₀), min (f z) (f x₀) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), smul_eq_mul]
        _ ≤ ∫ y in Set.Icc (min z x₀) (max z x₀), f y := setIntegral_mono_on
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) hf_int.integrableOn
          measurableSet_Icc hsub_ge
        _ ≤ I := setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
    have hnorm : Tendsto (fun z : ℝ ↦ |z - x₀|) (cocompact ℝ) atTop := by
      rw [cocompact_eq_atBot_atTop, tendsto_sup]
      refine ⟨Filter.tendsto_atTop.mpr fun b ↦ eventually_atBot.mpr
          ⟨x₀ - b, fun z hz ↦ by linarith [neg_le_abs (z - x₀)]⟩,
        Filter.tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
          ⟨x₀ + b, fun z hz ↦ by linarith [le_abs_self (z - x₀)]⟩⟩
    have hdiv : Tendsto (fun z : ℝ ↦ I / |z - x₀|) (cocompact ℝ) (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop hnorm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Eventually.of_forall hf_nn) ?_
    filter_upwards [hnorm.eventually (eventually_gt_atTop (0 : ℝ)),
      hdiv.eventually (eventually_lt_nhds hx₀)] with z hz_pos hlt
    have hmin : min (f z) (f x₀) ≤ I / |z - x₀| := (le_div_iff₀' hz_pos).mpr (hbound z)
    rcases le_total (f z) (f x₀) with hle | hge
    · rwa [min_eq_left hle] at hmin
    · exact False.elim ((min_eq_right hge ▸ hmin).not_gt hlt)
  · push Not at hex
    rw [show f = fun _ ↦ 0 from funext fun x ↦ le_antisymm (hex x) (hf_nn x)]
    exact tendsto_const_nhds

private lemma logConcave_congr {φ ψ : ℝ → ℝ≥0∞} (h : ∀ x, φ x = ψ x)
    (hφ : TauCeti.LogConcave φ) : TauCeti.LogConcave ψ :=
  (funext h : φ = ψ) ▸ hφ

/-- **Prékopa–Leindler log-concavity stability under convolution**: for nonnegative measurable
integrable log-concave functions `f, g : ℝ → ℝ`, their additive convolution
`z ↦ ∫ y, f (z - y) * g y` is log-concave. -/
theorem logConcave_conv_ofReal {f g : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f) (hlc_f : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g)
    (hlc_g : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (g x))) :
    TauCeti.LogConcave (fun z ↦ ENNReal.ofReal (∫ y, f (z - y) * g y)) := by
  obtain ⟨M, hM⟩ := exists_le_of_logConcave_of_integrable hf_nn hf_int hlc_f
  have hint_conv : ∀ z : ℝ, Integrable (fun y ↦ f (z - y) * g y) := fun z ↦ by
    refine (hg_int.const_mul M).mono'
      ((hf_meas.comp (measurable_const.sub measurable_id)).mul hg_meas).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn _), abs_of_nonneg (hg_nn _)]
    exact mul_le_mul_of_nonneg_right (hM (z - y)) (hg_nn y)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (f (p.1 - p.2)) * ENNReal.ofReal (g p.2)
  have hF_meas : Measurable F :=
    ((hf_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).mul
      ((hg_meas.comp measurable_snd).ennreal_ofReal)
  have hF_lc : TauCeti.LogConcave F :=
    (hlc_f.comp_linearMap (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ)).mul
      (hlc_g.comp_linearMap (LinearMap.snd ℝ ℝ ℝ))
  have hmarg := hF_lc.lintegral_prod_right
    (fun _ h0 h1 ↦ TauCeti.Real.hasPrekopaLeindler_volume h0 h1) hF_meas
  refine logConcave_congr (fun z ↦ ?_) hmarg
  dsimp only [F]
  rw [ofReal_integral_eq_lintegral_ofReal (hint_conv z)
    (Eventually.of_forall fun y ↦ mul_nonneg (hf_nn _) (hg_nn _))]
  exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hf_nn (z - y))).symm

private lemma exists_isMaxOn_of_continuous_of_tendsto_zero {h : ℝ → ℝ} (hcont : Continuous h)
    (hnn : ∀ x, 0 ≤ h x) (htend : Tendsto h (cocompact ℝ) (𝓝 0)) :
    ∃ m : ℝ, IsMaxOn h Set.univ m := by
  by_cases hex : ∃ z₀ : ℝ, 0 < h z₀
  · obtain ⟨z₀, hz₀⟩ := hex
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      ((htend.mono_left atTop_le_cocompact).eventually (eventually_lt_nhds hz₀))
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp
      ((htend.mono_left atBot_le_cocompact).eventually (eventually_lt_nhds hz₀))
    have hz₀_mem : z₀ ∈ Set.Icc (min z₀ R₂) (max z₀ R₁) := ⟨min_le_left _ _, le_max_left _ _⟩
    obtain ⟨m, _, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨z₀, hz₀_mem⟩ hcont.continuousOn
    refine ⟨m, fun x _ ↦ ?_⟩
    by_cases hx : x ∈ Set.Icc (min z₀ R₂) (max z₀ R₁)
    · exact hm_max hx
    · rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hxa | hbx
      · exact (hR₂ x (hxa.le.trans (min_le_right _ _))).le.trans (hm_max hz₀_mem)
      · exact (hR₁ x ((le_max_right _ _).trans hbx.le)).le.trans (hm_max hz₀_mem)
  · push Not at hex
    refine ⟨0, fun x _ ↦ ?_⟩
    change h x ≤ h 0
    rw [le_antisymm (hex x) (hnn x), le_antisymm (hex 0) (hnn 0)]

/-- **Ibragimov (1956) log-concave convolution stability** (`main.tex` line 222): if `f` is a
continuous log-concave probability density and `g` is a log-concave probability density, then for
every `δ ≥ 0` the contaminated density
`measurementErrorDensity f (volume.withDensity (fun v ↦ ENNReal.ofReal (g v))) δ` is
log-concave and unimodal (`∃ m, IsUnimodalPDF ... m`). -/
theorem isUnimodalPDF_measurementErrorDensity_of_logConcave {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_one : ∫ x, f x = 1) (hlc_f : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g) (hg_one : ∫ x, g x = 1)
    (hlc_g : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (g x))) {δ : ℝ} (hδ : 0 ≤ δ) :
    TauCeti.LogConcave (fun z ↦ ENNReal.ofReal
      (measurementErrorDensity f (volume.withDensity (fun v ↦ ENNReal.ofReal (g v))) δ z)) ∧
    ∃ m : ℝ, IsUnimodalPDF
      (measurementErrorDensity f (volume.withDensity (fun v ↦ ENNReal.ofReal (g v))) δ)
      m := by
  set μV := volume.withDensity (fun v ↦ ENNReal.ofReal (g v))
  set h := measurementErrorDensity f μV δ
  have hg_meas : Measurable g := measurable_of_logConcave hg_nn hlc_g
  have hprob : IsProbabilityMeasure μV := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn), hg_one,
      ENNReal.ofReal_one]⟩
  have h_eq : ∀ z : ℝ, h z = ∫ v, g v * f (z - √δ * v) := fun z ↦ by
    dsimp only [h]
    rw [measurementErrorDensity_def,
      integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hg_nn v), smul_eq_mul])
  have hnn : ∀ z : ℝ, 0 ≤ h z := fun z ↦
    (h_eq z).symm ▸ integral_nonneg fun v ↦ mul_nonneg (hg_nn v) (hf_nn _)
  have hlc_h : TauCeti.LogConcave (fun z ↦ ENNReal.ofReal (h z)) := by
    rcases hδ.eq_or_lt with rfl | hδ_pos
    · exact logConcave_congr (fun z ↦ by simp [h, measurementErrorDensity_zero]) hlc_f
    · set s : ℝ := √δ
      have hs : 0 < s := Real.sqrt_pos.mpr hδ_pos
      let g_δ : ℝ → ℝ := fun y ↦ s⁻¹ * g (y / s)
      have hgδ_meas : Measurable g_δ :=
        measurable_const.mul (hg_meas.comp (measurable_id.div_const s))
      have hgδ_nn : ∀ y, 0 ≤ g_δ y := fun y ↦ mul_nonneg (by positivity) (hg_nn _)
      have hgδ_int : Integrable g_δ := (hg_int.comp_div hs.ne').const_mul s⁻¹
      have hgδ_lc : TauCeti.LogConcave (fun y ↦ ENNReal.ofReal (g_δ y)) := by
        have heq : (fun y ↦ ENNReal.ofReal (g_δ y)) =
            (fun _ ↦ ENNReal.ofReal s⁻¹) *
              ((fun y ↦ ENNReal.ofReal (g y)) ∘ (s⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))) := by
          ext y
          simp only [g_δ, Pi.mul_apply, Function.comp_apply, LinearMap.smul_apply,
            LinearMap.id_apply, smul_eq_mul, div_eq_inv_mul, mul_comm s⁻¹ y,
            ENNReal.ofReal_mul (by positivity : 0 ≤ s⁻¹)]
        rw [heq]
        exact (TauCeti.logConcave_const _).mul
          (hlc_g.comp_linearMap (s⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
      have hconv_eq : ∀ z, h z = ∫ y, f (z - y) * g_δ y := fun z ↦ by
        rw [h_eq z]
        have hcomp : ∫ y, f (z - y) * g_δ y =
            |s| * ∫ v, f (z - s * v) * (s⁻¹ * g v) := by
          simpa [g_δ, smul_eq_mul, mul_div_cancel₀ _ hs.ne'] using
            Measure.integral_comp_div (fun v ↦ f (z - s * v) * (s⁻¹ * g v)) s
        rw [hcomp, abs_of_pos hs, show (∫ v, f (z - s * v) * (s⁻¹ * g v)) =
            s⁻¹ * ∫ v, g v * f (z - s * v) from by
          rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun v ↦ by ring),
          ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      exact logConcave_congr (fun z ↦ congrArg ENNReal.ofReal (hconv_eq z).symm)
        (logConcave_conv_ofReal hf_cont.measurable hf_nn hf_int hlc_f hgδ_meas hgδ_nn hgδ_int
          hgδ_lc)
  obtain ⟨M, hM⟩ := exists_le_of_logConcave_of_integrable hf_nn hf_int hlc_f
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun z₀ ↦ by
    have hlim : Tendsto (fun z ↦ ∫ v, g v * f (z - √δ * v)) (𝓝 z₀)
        (𝓝 (∫ v, g v * f (z₀ - √δ * v))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ M * g v)
        (Eventually.of_forall fun z ↦ (hg_meas.mul (hf_cont.measurable.comp
          (measurable_const.sub (measurable_const.mul measurable_id)))).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ae_of_all _ fun v ↦ ?_) (hg_int.const_mul M)
        (ae_of_all _ fun v ↦
          (continuous_const.mul (hf_cont.comp (continuous_id.sub continuous_const))).continuousAt)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn v), abs_of_nonneg (hf_nn _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (hg_nn v)
    rw [← h_eq z₀] at hlim
    exact hlim.congr fun z ↦ (h_eq z).symm
  have hlint_one : ∫⁻ z, ENNReal.ofReal (h z) = 1 := by
    have h_ae_int : ∀ z, Integrable (fun v ↦ f (z - √δ * v)) μV := fun z ↦
      (integrable_const M).mono' ((hf_cont.comp (continuous_const.sub
        (continuous_const.mul continuous_id))).aestronglyMeasurable)
        (ae_of_all _ fun v ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]; exact hM _)
    have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f (p.1 - √δ * p.2))) :=
      (hf_cont.measurable.comp
        (measurable_fst.sub (measurable_const.mul measurable_snd))).ennreal_ofReal
    have hstep : (fun z ↦ ENNReal.ofReal (h z)) =
        fun z ↦ ∫⁻ v, ENNReal.ofReal (f (z - √δ * v)) ∂μV := funext fun z ↦ by
      dsimp only [h]
      rw [measurementErrorDensity_def, ofReal_integral_eq_lintegral_ofReal (h_ae_int z)
        (Eventually.of_forall fun _ ↦ hf_nn _)]
    rw [hstep, lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hinner : ∀ v : ℝ, ∫⁻ z, ENNReal.ofReal (f (z - √δ * v)) = 1 := fun v ↦ by
      rw [lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (f z)) (√δ * v),
        ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn), hf_one,
        ENNReal.ofReal_one]
    simp_rw [hinner, lintegral_const, measure_univ, one_mul]
  have hint : Integrable h := ⟨hcont.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hlint_one]
    exact ENNReal.one_lt_top⟩
  have hint1 : ∫ z, h z = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hcont.aestronglyMeasurable,
      hlint_one, ENNReal.toReal_one]
  obtain ⟨m, hm⟩ := exists_isMaxOn_of_continuous_of_tendsto_zero hcont hnn
    (tendsto_zero_cocompact_of_logConcave_of_integrable hnn hint hlc_h)
  exact ⟨hlc_h, m, isUnimodalPDF_of_logConcave_of_isMaxOn hlc_h hnn hint hint1 hm⟩

/-- Measure-level corollary of `isUnimodalPDF_measurementErrorDensity_of_logConcave`. -/
theorem isUnimodalMeasure_measurementErrorDensity_of_logConcave {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_one : ∫ x, f x = 1) (hlc_f : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g) (hg_one : ∫ x, g x = 1)
    (hlc_g : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (g x))) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ m : ℝ, IsUnimodalMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal
      (measurementErrorDensity f (volume.withDensity (fun v ↦ ENNReal.ofReal (g v))) δ z)))
      m :=
  let ⟨m, hm⟩ := (isUnimodalPDF_measurementErrorDensity_of_logConcave hf_cont hf_nn hf_int hf_one
    hlc_f hg_nn hg_int hg_one hlc_g hδ).2
  ⟨m, hm.isUnimodalMeasure⟩

/-- Symmetric unimodality (`IsSymmUnimodalPDF`) corollary of
`isUnimodalPDF_measurementErrorDensity_of_logConcave` when both `f` and `g` are even. -/
theorem isSymmUnimodalPDF_measurementErrorDensity_of_logConcave {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_one : ∫ x, f x = 1) (hlc_f : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_even : ∀ x, f (-x) = f x)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g) (hg_one : ∫ x, g x = 1)
    (hlc_g : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (g x))) (hg_even : ∀ x, g (-x) = g x)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IsSymmUnimodalPDF
      (measurementErrorDensity f (volume.withDensity (fun v ↦ ENNReal.ofReal (g v))) δ) := by
  have ⟨hlc_h, _, hm⟩ := isUnimodalPDF_measurementErrorDensity_of_logConcave hf_cont hf_nn hf_int
    hf_one hlc_f hg_nn hg_int hg_one hlc_g hδ
  have hg_meas : Measurable g := measurable_of_logConcave hg_nn hlc_g
  have heven_h : ∀ z, measurementErrorDensity f (volume.withDensity (fun v ↦ ENNReal.ofReal (g v)))
      δ (-z) =
      measurementErrorDensity f (volume.withDensity (fun v ↦ ENNReal.ofReal (g v))) δ z := by
    intro z
    simp only [measurementErrorDensity_def,
      integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), smul_eq_mul]
    rw [← integral_neg_eq_self (fun v ↦ (ENNReal.ofReal (g v)).toReal * f (z - √δ * v))]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg_nn (-v)), ENNReal.toReal_ofReal (hg_nn v), hg_even,
      show -z - √δ * v = -(z - √δ * (-v)) by ring, hf_even]
  exact isSymmUnimodalPDF_of_logConcave_of_even hlc_h hm.nonneg hm.integrable hm.integral_eq_one
    heven_h

/-! ### Lemma 4.1: Fourth-order Taylor expansion in `𝓝[>] 0` -/

private lemma exists_abs_le_of_hasDerivAt_zero {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (h0 : g 0 = 0) (t : ℝ) :
    ∃ ξ, |ξ| ≤ |t| ∧ |g t| ≤ |t| * |g' ξ| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht
      (fun x _ ↦ (hg x).continuousAt.continuousWithinAt) (fun x _ ↦ hg x)
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_of_neg hξ.2, abs_of_neg ht]; linarith [hξ.1]
    · have h1 : g t = t * g' ξ := by
        rw [h0, zero_sub, zero_sub, neg_div_neg_eq, eq_div_iff ht.ne] at hslope; linarith
      rw [h1, abs_mul]
  · exact ⟨0, le_rfl, by simp [h0]⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht
      (fun x _ ↦ (hg x).continuousAt.continuousWithinAt) (fun x _ ↦ hg x)
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_of_pos hξ.1, abs_of_pos ht]; exact hξ.2.le
    · have h1 : g t = t * g' ξ := by
        rw [h0, sub_zero, sub_zero, eq_div_iff ht.ne'] at hslope; linarith
      rw [h1, abs_mul]

private noncomputable def taylorPoly4 (φ : ℝ → ℝ) (z t : ℝ) : ℝ :=
  φ z - t * deriv φ z + (t ^ 2 / 2) * iteratedDeriv 2 φ z -
    (t ^ 3 / 6) * iteratedDeriv 3 φ z + (t ^ 4 / 24) * iteratedDeriv 4 φ z

private lemma exists_taylorPoly4_remainder_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) (z t : ℝ) :
    ∃ ξ, |ξ| ≤ |t| ∧
      |φ (z - t) - taylorPoly4 φ z t| ≤
        t ^ 4 * |iteratedDeriv 4 φ (z - ξ) - iteratedDeriv 4 φ z| := by
  let g₀ : ℝ → ℝ := fun u ↦ φ (z - u) - taylorPoly4 φ z u
  let g₁ : ℝ → ℝ := fun u ↦
    -deriv φ (z - u) + deriv φ z - u * iteratedDeriv 2 φ z +
      (u ^ 2 / 2) * iteratedDeriv 3 φ z - (u ^ 3 / 6) * iteratedDeriv 4 φ z
  let g₂ : ℝ → ℝ := fun u ↦
    iteratedDeriv 2 φ (z - u) - iteratedDeriv 2 φ z + u * iteratedDeriv 3 φ z -
      (u ^ 2 / 2) * iteratedDeriv 4 φ z
  let g₃ : ℝ → ℝ := fun u ↦
    -iteratedDeriv 3 φ (z - u) + iteratedDeriv 3 φ z - u * iteratedDeriv 4 φ z
  let g₄ : ℝ → ℝ := fun u ↦ iteratedDeriv 4 φ (z - u) - iteratedDeriv 4 φ z
  have hsub : ∀ u, HasDerivAt (fun s ↦ z - s) (-1) u := fun u ↦ by
    simpa using (hasDerivAt_id u).const_sub z
  have hd0 : ∀ y, HasDerivAt φ (deriv φ y) y := fun y ↦ by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hφ (k := 0) (by norm_num) y
  have hd1 : ∀ y, HasDerivAt (deriv φ) (iteratedDeriv 2 φ y) y := fun y ↦ by
    rw [← iteratedDeriv_one]
    exact hasDerivAt_iteratedDeriv hφ (k := 1) (by norm_num) y
  have hd2 := hasDerivAt_iteratedDeriv hφ (k := 2) (by norm_num)
  have hd3 := hasDerivAt_iteratedDeriv hφ (k := 3) (by norm_num)
  have hg₀ : ∀ u, HasDerivAt g₀ (g₁ u) u := fun u ↦ by
    have hp1 := (hasDerivAt_id u).mul_const (deriv φ z)
    have hp2 := ((hasDerivAt_pow 2 u).div_const 2).mul_const (iteratedDeriv 2 φ z)
    have hp3 := ((hasDerivAt_pow 3 u).div_const 6).mul_const (iteratedDeriv 3 φ z)
    have hp4 := ((hasDerivAt_pow 4 u).div_const 24).mul_const (iteratedDeriv 4 φ z)
    convert ((hd0 (z - u)).comp u (hsub u)).sub
      ((((hasDerivAt_const u (φ z)).sub hp1).add hp2).sub hp3 |>.add hp4) using 1
    · ext y; dsimp [g₀, taylorPoly4]
    · dsimp [g₁]; ring
  have hg₁ : ∀ u, HasDerivAt g₁ (g₂ u) u := fun u ↦ by
    have hp1 := (hasDerivAt_id u).mul_const (iteratedDeriv 2 φ z)
    have hp2 := ((hasDerivAt_pow 2 u).div_const 2).mul_const (iteratedDeriv 3 φ z)
    have hp3 := ((hasDerivAt_pow 3 u).div_const 6).mul_const (iteratedDeriv 4 φ z)
    convert (((((hd1 (z - u)).comp u (hsub u)).neg.add
      (hasDerivAt_const u (deriv φ z))).sub hp1).add hp2).sub hp3 using 1
    · ext y; dsimp [g₁]
    · dsimp [g₂]; ring
  have hg₂ : ∀ u, HasDerivAt g₂ (g₃ u) u := fun u ↦ by
    have hp1 := (hasDerivAt_id u).mul_const (iteratedDeriv 3 φ z)
    have hp2 := ((hasDerivAt_pow 2 u).div_const 2).mul_const (iteratedDeriv 4 φ z)
    convert ((((hd2 (z - u)).comp u (hsub u)).sub
      (hasDerivAt_const u (iteratedDeriv 2 φ z))).add hp1).sub hp2 using 1
    · ext y; dsimp [g₂]
    · dsimp [g₃]; ring
  have hg₃ : ∀ u, HasDerivAt g₃ (g₄ u) u := fun u ↦ by
    have hp1 := (hasDerivAt_id u).mul_const (iteratedDeriv 4 φ z)
    convert (((hd3 (z - u)).comp u (hsub u)).neg.add
      (hasDerivAt_const u (iteratedDeriv 3 φ z))).sub hp1 using 1
    · ext y; dsimp [g₃]
    · dsimp [g₄]; ring
  obtain ⟨ξ₁, hξ₁, hb₁⟩ := exists_abs_le_of_hasDerivAt_zero hg₀ (by simp [g₀, taylorPoly4]) t
  obtain ⟨ξ₂, hξ₂, hb₂⟩ := exists_abs_le_of_hasDerivAt_zero hg₁ (by simp [g₁]) ξ₁
  obtain ⟨ξ₃, hξ₃, hb₃⟩ := exists_abs_le_of_hasDerivAt_zero hg₂ (by simp [g₂]) ξ₂
  obtain ⟨ξ₄, hξ₄, hb₄⟩ := exists_abs_le_of_hasDerivAt_zero hg₃ (by simp [g₃]) ξ₃
  refine ⟨ξ₄, ((hξ₄.trans hξ₃).trans hξ₂).trans hξ₁, ?_⟩
  have h3 : |g₃ ξ₃| ≤ |t| * |g₄ ξ₄| :=
    hb₄.trans (mul_le_mul_of_nonneg_right ((hξ₃.trans hξ₂).trans hξ₁) (abs_nonneg _))
  have h2 : |g₂ ξ₂| ≤ |t| * (|t| * |g₄ ξ₄|) :=
    hb₃.trans ((mul_le_mul_of_nonneg_right (hξ₂.trans hξ₁) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)))
  have h1 : |g₁ ξ₁| ≤ |t| * (|t| * (|t| * |g₄ ξ₄|)) :=
    hb₂.trans ((mul_le_mul_of_nonneg_right hξ₁ (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))
  have h0 : |g₀ t| ≤ |t| * (|t| * (|t| * (|t| * |g₄ ξ₄|))) :=
    hb₁.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  exact h0.trans_eq (by
    calc |t| * (|t| * (|t| * (|t| * |g₄ ξ₄|))) = (|t| ^ 2) ^ 2 * |g₄ ξ₄| := by ring
      _ = t ^ 4 * |g₄ ξ₄| := by rw [sq_abs]; ring)

private lemma integrable_pow_of_integrable_pow_four {μV : Measure ℝ} [IsProbabilityMeasure μV]
    (hV4 : Integrable (fun v : ℝ ↦ v ^ 4) μV) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun v : ℝ ↦ v ^ k) μV := by
  refine ((integrable_const (1 : ℝ)).add hV4).mono'
    ((continuous_pow k).aestronglyMeasurable) (ae_of_all _ fun v ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, abs_pow]
  rcases le_or_gt |v| 1 with hv | hv
  · have hp1 : |v| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
    have hp4 : (0 : ℝ) ≤ v ^ 4 := by positivity
    linarith
  · have h4 : |v| ^ 4 = v ^ 4 := by
      calc |v| ^ 4 = (|v| ^ 2) ^ 2 := by ring
        _ = v ^ 4 := by rw [sq_abs]; ring
    linarith [pow_le_pow_right₀ hv.le hk]

private lemma integral_taylorPoly4 {μV : Measure ℝ} [IsProbabilityMeasure μV]
    (hV4 : Integrable (fun v : ℝ ↦ v ^ 4) μV)
    (hV1 : ∫ v, v ∂μV = 0) (hV2 : ∫ v, v ^ 2 ∂μV = 1) (hV3 : ∫ v, v ^ 3 ∂μV = 0)
    (φ : ℝ → ℝ) (z : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ v, taylorPoly4 φ z (√δ * v) ∂μV) =
      approxDensity φ δ (∫ v, v ^ 4 ∂μV) z := by
  have hi1 : Integrable (fun v : ℝ ↦ v) μV := by
    simpa using integrable_pow_of_integrable_pow_four hV4 (k := 1) (by omega)
  have hi2 := integrable_pow_of_integrable_pow_four hV4 (k := 2) (by omega)
  have hi3 := integrable_pow_of_integrable_pow_four hV4 (k := 3) (by omega)
  have hpoly : ∀ v : ℝ, taylorPoly4 φ z (√δ * v) =
      φ z - (√δ * deriv φ z) * v + ((δ / 2) * iteratedDeriv 2 φ z) * v ^ 2 -
        ((√δ ^ 3 / 6) * iteratedDeriv 3 φ z) * v ^ 3 +
        ((δ ^ 2 / 24) * iteratedDeriv 4 φ z) * v ^ 4 := fun v ↦ by
    dsimp [taylorPoly4]
    have hsq : √δ ^ 2 = δ := Real.sq_sqrt hδ
    have h4 : √δ ^ 4 = δ ^ 2 := by calc √δ ^ 4 = (√δ ^ 2) ^ 2 := by ring
      _ = δ ^ 2 := by rw [hsq]
    rw [mul_pow, mul_pow, mul_pow, hsq, h4]; ring
  simp_rw [hpoly]
  have hint1 : Integrable (fun v ↦ (√δ * deriv φ z) * v) μV := hi1.const_mul _
  have hint2 : Integrable (fun v ↦ ((δ / 2) * iteratedDeriv 2 φ z) * v ^ 2) μV := hi2.const_mul _
  have hint3 : Integrable (fun v ↦ ((√δ ^ 3 / 6) * iteratedDeriv 3 φ z) * v ^ 3) μV :=
    hi3.const_mul _
  have hint4 : Integrable (fun v ↦ ((δ ^ 2 / 24) * iteratedDeriv 4 φ z) * v ^ 4) μV :=
    hV4.const_mul _
  have hsub1 : Integrable (fun v ↦ φ z - (√δ * deriv φ z) * v) μV :=
    (integrable_const (φ z)).sub hint1
  have hadd2 : Integrable (fun v ↦ φ z - (√δ * deriv φ z) * v +
      ((δ / 2) * iteratedDeriv 2 φ z) * v ^ 2) μV := hsub1.add hint2
  have hsub3 : Integrable (fun v ↦ φ z - (√δ * deriv φ z) * v +
      ((δ / 2) * iteratedDeriv 2 φ z) * v ^ 2 -
      ((√δ ^ 3 / 6) * iteratedDeriv 3 φ z) * v ^ 3) μV := hadd2.sub hint3
  rw [integral_add hsub3 hint4, integral_sub hadd2 hint3, integral_add hsub1 hint2,
    integral_sub (integrable_const (φ z)) hint1, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hV1, hV2, hV3, approxDensity_def]
  ring

private lemma isLittleO_measurementErrorDensity_of_unif_rem {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    {C z : ℝ} (hC : ∀ {δ : ℝ}, 0 < δ → ∀ v : ℝ, |φ (z - √δ * v) - taylorPoly4 φ z (√δ * v)| ≤
      δ ^ 2 * (C * v ^ 4))
    {μV : Measure ℝ} [IsProbabilityMeasure μV] (hV4 : Integrable (fun v : ℝ ↦ v ^ 4) μV)
    (hV1 : ∫ v, v ∂μV = 0) (hV2 : ∫ v, v ^ 2 ∂μV = 1) (hV3 : ∫ v, v ^ 3 ∂μV = 0) :
    (fun δ : ℝ ↦
      measurementErrorDensity φ μV δ z -
        (φ z + (δ / 2) * iteratedDeriv 2 φ z +
          (δ ^ 2 / 24) * iteratedDeriv 4 φ z * ∫ v, v ^ 4 ∂μV)) =o[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ ↦ δ ^ 2) := by
  let R : ℝ → ℝ → ℝ := fun δ v ↦ φ (z - √δ * v) - taylorPoly4 φ z (√δ * v)
  have hφ_cont : Continuous φ := hφ.continuous
  have hcont4 : Continuous (iteratedDeriv 4 φ) := hφ.continuous_iteratedDeriv 4 le_rfl
  have hR_int : ∀ {δ : ℝ}, 0 < δ → Integrable (R δ) μV := fun {δ} hδ ↦
    ((hV4.const_mul C).const_mul (δ ^ 2)).mono'
      (Continuous.aestronglyMeasurable (by dsimp [R, taylorPoly4]; fun_prop))
      (ae_of_all _ fun v ↦ by rw [Real.norm_eq_abs]; exact hC hδ v)
  have hpoly_int : ∀ δ : ℝ, Integrable (fun v ↦ taylorPoly4 φ z (√δ * v)) μV := fun δ ↦ by
    have hi1 : Integrable (fun v : ℝ ↦ v) μV := by
      simpa using integrable_pow_of_integrable_pow_four hV4 (k := 1) (by omega)
    have hi2 := integrable_pow_of_integrable_pow_four hV4 (k := 2) (by omega)
    have hi3 := integrable_pow_of_integrable_pow_four hV4 (k := 3) (by omega)
    rw [show (fun v ↦ taylorPoly4 φ z (√δ * v)) = fun v ↦
        φ z - (√δ * deriv φ z) * v + ((√δ ^ 2 / 2) * iteratedDeriv 2 φ z) * v ^ 2 -
          ((√δ ^ 3 / 6) * iteratedDeriv 3 φ z) * v ^ 3 +
          ((√δ ^ 4 / 24) * iteratedDeriv 4 φ z) * v ^ 4 from by
      ext v; dsimp [taylorPoly4]; ring]
    exact ((((integrable_const (φ z)).sub (hi1.const_mul _)).add (hi2.const_mul _)).sub
      (hi3.const_mul _)).add (hV4.const_mul _)
  have hdom : Tendsto (fun δ : ℝ ↦ ∫ v, R δ v / δ ^ 2 ∂μV) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero (α := ℝ) (G := ℝ) (μ := μV)]
    refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ C * v ^ 4)
      (Eventually.of_forall fun δ ↦ Continuous.aestronglyMeasurable
        (by dsimp [R, taylorPoly4]; fun_prop))
      ?_ (hV4.const_mul C) (ae_of_all _ fun v ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      refine ae_of_all _ fun v ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hδ), div_le_iff₀' (sq_pos_of_pos hδ)]
      exact hC hδ v
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont4.continuousAt
        (ε / (v ^ 4 + 1)) (by positivity)
      refine ⟨(r / (|v| + 1)) ^ 2, by positivity, fun δ (hδ : 0 < δ) hdist ↦ ?_⟩
      have hδ_lt : δ < (r / (|v| + 1)) ^ 2 := by
        simpa [Real.dist_eq, abs_of_pos hδ] using hdist
      have hrad : |√δ * v| < r := by
        have hsqrt : √δ < r / (|v| + 1) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ r / (|v| + 1))]
          exact Real.sqrt_lt_sqrt hδ.le hδ_lt
        rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hδ)]
        calc √δ * |v| ≤ √δ * (|v| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
          _ < (r / (|v| + 1)) * (|v| + 1) := mul_lt_mul_of_pos_right hsqrt (by positivity)
          _ = r := div_mul_cancel₀ r (by positivity)
      obtain ⟨ξ, hξ, hrem⟩ := exists_taylorPoly4_remainder_le hφ z (√δ * v)
      have hpow : (√δ * v) ^ 4 = δ ^ 2 * v ^ 4 := by
        calc (√δ * v) ^ 4 = (√δ ^ 2) ^ 2 * v ^ 4 := by ring
          _ = δ ^ 2 * v ^ 4 := by rw [Real.sq_sqrt hδ.le]
      have hosc : |iteratedDeriv 4 φ (z - ξ) - iteratedDeriv 4 φ z| < ε / (v ^ 4 + 1) := by
        simpa [Real.dist_eq] using hr (by simpa [Real.dist_eq] using hξ.trans_lt hrad)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hδ),
        div_lt_iff₀' (sq_pos_of_pos hδ)]
      calc
        |R δ v| ≤ δ ^ 2 * v ^ 4 * |iteratedDeriv 4 φ (z - ξ) - iteratedDeriv 4 φ z| := by
          simpa [R, hpow] using hrem
        _ ≤ δ ^ 2 * (v ^ 4 * (ε / (v ^ 4 + 1))) := by
          have := mul_le_mul_of_nonneg_left hosc.le (by positivity : 0 ≤ δ ^ 2 * v ^ 4)
          linarith
        _ < δ ^ 2 * ε := by
          refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos hδ)
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < v ^ 4 + 1)]
          nlinarith
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) h0
    exact False.elim ((sq_pos_of_pos hδ).ne' h0))]
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [integral_div, measurementErrorDensity_def]
  have hsplit : (∫ v, φ (z - √δ * v) ∂μV) - (∫ v, taylorPoly4 φ z (√δ * v) ∂μV) =
      ∫ v, R δ v ∂μV := by
    rw [show (fun v ↦ φ (z - √δ * v)) = fun v ↦ R δ v + taylorPoly4 φ z (√δ * v) from by
      ext v; dsimp [R]; ring, integral_add (hR_int hδ) (hpoly_int δ), add_sub_cancel_right]
  rw [← hsplit, integral_taylorPoly4 hV4 hV1 hV2 hV3 φ z hδ.le, approxDensity_def]
  ring

/-- **Lemma 4.1, equation (4.2)**: fourth-order Taylor expansion of
`measurementErrorDensity f₀ μV δ z` as `δ → 0⁺` (`𝓝[>] 0`) under integrable derivatives of `f₀`
up to order 4, centered standardized moments `E[V] = 0`, `E[V²] = 1`, `E[V³] = 0`, and
`E[V⁴] < ∞`. -/
theorem isLittleO_measurementErrorDensity {f₀ : ℝ → ℝ} (hf₀ : ContDiff ℝ 4 f₀)
    (hint1 : Integrable (deriv f₀)) (hint2 : Integrable (iteratedDeriv 2 f₀))
    (hint3 : Integrable (iteratedDeriv 3 f₀)) (hint4 : Integrable (iteratedDeriv 4 f₀))
    {μV : Measure ℝ} [IsProbabilityMeasure μV]
    (hV4 : Integrable (fun v : ℝ ↦ v ^ 4) μV)
    (hV1 : ∫ v, v ∂μV = 0) (hV2 : ∫ v, v ^ 2 ∂μV = 1) (hV3 : ∫ v, v ^ 3 ∂μV = 0) (z : ℝ) :
    (fun δ : ℝ ↦
      measurementErrorDensity f₀ μV δ z -
        (f₀ z + (δ / 2) * iteratedDeriv 2 f₀ z +
          (δ ^ 2 / 24) * iteratedDeriv 4 f₀ z * ∫ v, v ^ 4 ∂μV)) =o[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ ↦ δ ^ 2) := by
  obtain ⟨M₀, hM₀⟩ := exists_abs_le_of_integrable_deriv (g := f₀) (g' := deriv f₀)
    (fun x ↦ by simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv hf₀ (k := 0) (by norm_num) x) hint1
  have hd1_fun : ∀ x, HasDerivAt (deriv f₀) (iteratedDeriv 2 f₀ x) x := fun x ↦ by
    rw [← iteratedDeriv_one]
    exact hasDerivAt_iteratedDeriv hf₀ (k := 1) (by norm_num) x
  obtain ⟨M₁, hM₁⟩ := exists_abs_le_of_integrable_deriv hd1_fun hint2
  obtain ⟨M₂, hM₂⟩ := exists_abs_le_of_integrable_deriv
    (hasDerivAt_iteratedDeriv hf₀ (k := 2) (by norm_num)) hint3
  obtain ⟨M₃, hM₃⟩ := exists_abs_le_of_integrable_deriv
    (hasDerivAt_iteratedDeriv hf₀ (k := 3) (by norm_num)) hint4
  have hcont4 : Continuous (iteratedDeriv 4 f₀) := hf₀.continuous_iteratedDeriv 4 le_rfl
  obtain ⟨y₀, _, hy₀_max⟩ := isCompact_Icc (a := z - 1) (b := z + 1) |>.exists_isMaxOn
    ⟨z, by linarith, by linarith⟩ hcont4.abs.continuousOn
  set M₄ : ℝ := |iteratedDeriv 4 f₀ y₀|
  have hM₄ : ∀ y ∈ Set.Icc (z - 1) (z + 1), |iteratedDeriv 4 f₀ y| ≤ M₄ := fun y hy ↦ hy₀_max hy
  have hM₄_z : |iteratedDeriv 4 f₀ z| ≤ M₄ := hM₄ z ⟨by linarith, by linarith⟩
  set C : ℝ := max (2 * M₄) (2 * M₀ + M₁ + M₂ / 2 + M₃ / 6 + M₄ / 24)
  refine isLittleO_measurementErrorDensity_of_unif_rem hf₀ (C := C) (z := z) (fun {δ} hδ v ↦ ?_)
    hV4 hV1 hV2 hV3
  set t : ℝ := √δ * v
  have hpow4 : t ^ 4 = δ ^ 2 * v ^ 4 := by
    calc t ^ 4 = (√δ ^ 2) ^ 2 * v ^ 4 := by dsimp [t]; ring
      _ = δ ^ 2 * v ^ 4 := by rw [Real.sq_sqrt hδ.le]
  rcases le_or_gt |t| 1 with ht | ht
  · obtain ⟨ξ, hξ, hrem⟩ := exists_taylorPoly4_remainder_le hf₀ z t
    obtain ⟨h1, h2⟩ := abs_le.mp (hξ.trans ht)
    have hdiff : |iteratedDeriv 4 f₀ (z - ξ) - iteratedDeriv 4 f₀ z| ≤ 2 * M₄ :=
      (abs_sub _ _).trans (by linarith [hM₄ (z - ξ) ⟨by linarith, by linarith⟩, hM₄_z])
    calc |f₀ (z - t) - taylorPoly4 f₀ z t| ≤ t ^ 4 * (2 * M₄) :=
          hrem.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
      _ ≤ t ^ 4 * C := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = δ ^ 2 * (C * v ^ 4) := by rw [hpow4]; ring
  · have ht1 : 1 ≤ |t| := ht.le
    have h_abs1 : |t| ≤ t ^ 4 := by
      calc |t| = |t| * 1 := (mul_one _).symm
        _ ≤ |t| * |t| ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ ht1) (abs_nonneg _)
        _ = (|t| ^ 2) ^ 2 := by ring
        _ = t ^ 4 := by rw [sq_abs]; ring
    have h_abs2 : t ^ 2 ≤ t ^ 4 := by
      have : 1 ≤ t ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one ht1 2
      nlinarith [sq_nonneg t]
    have h_abs3 : |t| ^ 3 ≤ t ^ 4 := by
      calc |t| ^ 3 = |t| ^ 3 * 1 := (mul_one _).symm
        _ ≤ |t| ^ 3 * |t| := mul_le_mul_of_nonneg_left ht1 (by positivity)
        _ = (|t| ^ 2) ^ 2 := by ring
        _ = t ^ 4 := by rw [sq_abs]; ring
    have h_one : 1 ≤ t ^ 4 := ht1.trans h_abs1
    have htri : |f₀ (z - t) - taylorPoly4 f₀ z t| ≤
        |f₀ (z - t)| + |f₀ z| + |t| * |deriv f₀ z| + (t ^ 2 / 2) * |iteratedDeriv 2 f₀ z| +
          (|t| ^ 3 / 6) * |iteratedDeriv 3 f₀ z| + (t ^ 4 / 24) * |iteratedDeriv 4 f₀ z| := by
      rw [show f₀ (z - t) - taylorPoly4 f₀ z t =
          f₀ (z - t) + (-f₀ z) + t * deriv f₀ z + (-(t ^ 2 / 2) * iteratedDeriv 2 f₀ z) +
            (t ^ 3 / 6) * iteratedDeriv 3 f₀ z + (-(t ^ 4 / 24) * iteratedDeriv 4 f₀ z) from by
        dsimp [taylorPoly4]; ring]
      have ha1 := abs_add_le (f₀ (z - t) + (-f₀ z) + t * deriv f₀ z +
        (-(t ^ 2 / 2) * iteratedDeriv 2 f₀ z) + (t ^ 3 / 6) * iteratedDeriv 3 f₀ z)
        (-(t ^ 4 / 24) * iteratedDeriv 4 f₀ z)
      have ha2 := abs_add_le (f₀ (z - t) + (-f₀ z) + t * deriv f₀ z +
        (-(t ^ 2 / 2) * iteratedDeriv 2 f₀ z)) ((t ^ 3 / 6) * iteratedDeriv 3 f₀ z)
      have ha3 := abs_add_le (f₀ (z - t) + (-f₀ z) + t * deriv f₀ z)
        (-(t ^ 2 / 2) * iteratedDeriv 2 f₀ z)
      have ha4 := abs_add_le (f₀ (z - t) + (-f₀ z)) (t * deriv f₀ z)
      have ha5 := abs_add_le (f₀ (z - t)) (-f₀ z)
      simp only [abs_neg, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)] at ha1 ha2 ha3 ha4 ha5
      linarith
    have hcomb : |f₀ (z - t)| + |f₀ z| + |t| * |deriv f₀ z| + (t ^ 2 / 2) * |iteratedDeriv 2 f₀ z| +
        (|t| ^ 3 / 6) * |iteratedDeriv 3 f₀ z| + (t ^ 4 / 24) * |iteratedDeriv 4 f₀ z| ≤
        t ^ 4 * (2 * M₀ + M₁ + M₂ / 2 + M₃ / 6 + M₄ / 24) := by
      have h0' : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ z)
      have hm0 := mul_le_mul_of_nonneg_right h_one (by positivity : 0 ≤ 2 * M₀)
      have hm1 := mul_le_mul h_abs1 (hM₁ z) (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul h_abs2 (hM₂ z) (abs_nonneg _) (by positivity)
      have hm3 := mul_le_mul h_abs3 (hM₃ z) (abs_nonneg _) (by positivity)
      have hm4 := mul_le_mul_of_nonneg_left hM₄_z (by positivity : 0 ≤ t ^ 4 / 24)
      linarith [hM₀ (z - t), hM₀ z]
    calc |f₀ (z - t) - taylorPoly4 f₀ z t| ≤ t ^ 4 * (2 * M₀ + M₁ + M₂ / 2 + M₃ / 6 + M₄ / 24) :=
          htri.trans hcomb
      _ ≤ t ^ 4 * C := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = δ ^ 2 * (C * v ^ 4) := by rw [hpow4]; ring

/-- **Lemma 4.1, equation (4.1)**: fourth-order Taylor expansion of
`measurementErrorCdf F μV δ z` as `δ → 0⁺` (`𝓝[>] 0`) when `F` has density `f₀` (`ContDiff ℝ 4 f₀`
with integrable `iteratedDeriv 4 f₀`), under `E[V] = 0`, `E[V²] = 1`, `E[V³] = 0`, and
`E[V⁴] < ∞`. -/
theorem isLittleO_measurementErrorCdf {F f₀ : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (f₀ x) x)
    (hf₀ : ContDiff ℝ 4 f₀) (hint4 : Integrable (iteratedDeriv 4 f₀))
    {μV : Measure ℝ} [IsProbabilityMeasure μV]
    (hV4 : Integrable (fun v : ℝ ↦ v ^ 4) μV)
    (hV1 : ∫ v, v ∂μV = 0) (hV2 : ∫ v, v ^ 2 ∂μV = 1) (hV3 : ∫ v, v ^ 3 ∂μV = 0) (z : ℝ) :
    (fun δ : ℝ ↦
      measurementErrorCdf F μV δ z -
        (F z + (δ / 2) * deriv f₀ z +
          (δ ^ 2 / 24) * iteratedDeriv 3 f₀ z * ∫ v, v ^ 4 ∂μV)) =o[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ ↦ δ ^ 2) := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_integrable_deriv
    (hasDerivAt_iteratedDeriv hf₀ (k := 3) (by norm_num)) hint4
  have hderivF : deriv F = f₀ := funext fun x ↦ (hF x).deriv
  have hF4 : ContDiff ℝ 4 F := by
    change ContDiff ℝ ((3 : ℕ) + 1) F
    rw [contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hF x).differentiableAt, by simp, hderivF.symm ▸ hf₀.of_le (by norm_num)⟩
  have hit2 : iteratedDeriv 2 F = deriv f₀ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hderivF, iteratedDeriv_one]
  have hit4 : iteratedDeriv 4 F = iteratedDeriv 3 f₀ := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ', hderivF]
  have hunif : ∀ {δ : ℝ}, 0 < δ → ∀ v : ℝ,
      |F (z - √δ * v) - taylorPoly4 F z (√δ * v)| ≤ δ ^ 2 * (2 * M * v ^ 4) := fun {δ} hδ v ↦ by
    obtain ⟨ξ, _, hrem⟩ := exists_taylorPoly4_remainder_le hF4 z (√δ * v)
    have hpow : (√δ * v) ^ 4 = δ ^ 2 * v ^ 4 := by
      calc (√δ * v) ^ 4 = (√δ ^ 2) ^ 2 * v ^ 4 := by ring
        _ = δ ^ 2 * v ^ 4 := by rw [Real.sq_sqrt hδ.le]
    have hdiff : |iteratedDeriv 4 F (z - ξ) - iteratedDeriv 4 F z| ≤ 2 * M :=
      (abs_sub _ _).trans (by rw [hit4]; linarith [hM (z - ξ), hM z])
    calc |F (z - √δ * v) - taylorPoly4 F z (√δ * v)| ≤
          δ ^ 2 * v ^ 4 * |iteratedDeriv 4 F (z - ξ) - iteratedDeriv 4 F z| := by
          simpa [hpow] using hrem
      _ ≤ δ ^ 2 * (2 * M * v ^ 4) := by
          have := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ δ ^ 2 * v ^ 4); linarith
  simpa only [measurementErrorCdf_def, measurementErrorDensity_def, hit2, hit4] using
    isLittleO_measurementErrorDensity_of_unif_rem hF4 hunif hV4 hV1 hV2 hV3

/-- Symmetry helper for Lemma 4.1: for any negation-invariant measure `μV` on `ℝ`, every odd power
`v ↦ v ^ (2 * m + 1)` has zero integral `∫ v, v ^ (2 * m + 1) ∂μV = 0`. -/
theorem integral_pow_odd_eq_zero_of_isNegInvariant (μV : Measure ℝ) [μV.IsNegInvariant] (m : ℕ) :
    ∫ v, v ^ (2 * m + 1) ∂μV = 0 := by
  have hodd : ∀ v : ℝ, (-v) ^ (2 * m + 1) = -(v ^ (2 * m + 1)) := fun v ↦
    Odd.neg_pow ⟨m, rfl⟩ v
  have hinv := integral_neg_eq_self (fun v : ℝ ↦ v ^ (2 * m + 1)) μV
  simp_rw [hodd, integral_neg] at hinv
  linarith

/-- Symmetric-noise (`[μV.IsNegInvariant]`) version of `isLittleO_measurementErrorDensity`. -/
theorem isLittleO_measurementErrorDensity_of_isNegInvariant {f₀ : ℝ → ℝ} (hf₀ : ContDiff ℝ 4 f₀)
    (hint1 : Integrable (deriv f₀)) (hint2 : Integrable (iteratedDeriv 2 f₀))
    (hint3 : Integrable (iteratedDeriv 3 f₀)) (hint4 : Integrable (iteratedDeriv 4 f₀))
    {μV : Measure ℝ} [IsProbabilityMeasure μV] [μV.IsNegInvariant]
    (hV4 : Integrable (fun v : ℝ ↦ v ^ 4) μV) (hV2 : ∫ v, v ^ 2 ∂μV = 1) (z : ℝ) :
    (fun δ : ℝ ↦
      measurementErrorDensity f₀ μV δ z -
        (f₀ z + (δ / 2) * iteratedDeriv 2 f₀ z +
          (δ ^ 2 / 24) * iteratedDeriv 4 f₀ z * ∫ v, v ^ 4 ∂μV)) =o[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ ↦ δ ^ 2) :=
  isLittleO_measurementErrorDensity hf₀ hint1 hint2 hint3 hint4 hV4
    (by simpa using integral_pow_odd_eq_zero_of_isNegInvariant μV 0)
    hV2
    (by simpa using integral_pow_odd_eq_zero_of_isNegInvariant μV 1)
    z

/-- Symmetric-noise (`[μV.IsNegInvariant]`) version of `isLittleO_measurementErrorCdf`. -/
theorem isLittleO_measurementErrorCdf_of_isNegInvariant {F f₀ : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (f₀ x) x) (hf₀ : ContDiff ℝ 4 f₀)
    (hint4 : Integrable (iteratedDeriv 4 f₀)) {μV : Measure ℝ} [IsProbabilityMeasure μV]
    [μV.IsNegInvariant] (hV4 : Integrable (fun v : ℝ ↦ v ^ 4) μV)
    (hV2 : ∫ v, v ^ 2 ∂μV = 1) (z : ℝ) :
    (fun δ : ℝ ↦
      measurementErrorCdf F μV δ z -
        (F z + (δ / 2) * deriv f₀ z +
          (δ ^ 2 / 24) * iteratedDeriv 3 f₀ z * ∫ v, v ^ 4 ∂μV)) =o[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ ↦ δ ^ 2) :=
  isLittleO_measurementErrorCdf hF hf₀ hint4 hV4
    (by simpa using integral_pow_odd_eq_zero_of_isNegInvariant μV 0)
    hV2
    (by simpa using integral_pow_odd_eq_zero_of_isNegInvariant μV 1)
    z

/-! ### Approximated density symmetry, bound, and printed (4.7) counterexample -/

private lemma deriv_comp_neg (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ g (-y)) x = -deriv g (-x) := by
  by_cases hd : DifferentiableAt ℝ g (-x)
  · have h := (hd.hasDerivAt.comp x (hasDerivAt_neg x)).deriv
    change deriv (fun y ↦ g (-y)) x = deriv g (-x) * -1 at h
    linarith
  · have hd' : ¬ DifferentiableAt ℝ (fun y ↦ g (-y)) x := fun h ↦ by
      have hx : DifferentiableAt ℝ (fun y ↦ g (-y)) (- -x) := (neg_neg x).symm ▸ h
      have hcomp := hx.comp (-x) (hasDerivAt_neg (-x)).differentiableAt
      rw [show ((fun y ↦ g (-y)) ∘ fun y ↦ -y) = g from by ext y; simp] at hcomp
      exact hd hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', neg_zero]

private lemma deriv_neg_of_even {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x) (x : ℝ) :
    deriv g (-x) = -deriv g x := by
  have h1 : deriv (fun y ↦ g (-y)) x = deriv g x := congrFun (congrArg deriv (funext hg)) x
  rw [deriv_comp_neg] at h1; linarith

private lemma deriv_neg_of_odd {g : ℝ → ℝ} (hg : ∀ x, g (-x) = -g x) (x : ℝ) :
    deriv g (-x) = deriv g x := by
  have h1 : deriv (fun y ↦ g (-y)) x = deriv (-g) x := congrFun (congrArg deriv (funext hg)) x
  rw [deriv_comp_neg, deriv.neg'] at h1; linarith

/-- If the baseline density `f₀` is symmetric (`∀ x, f₀ (-x) = f₀ x`), then every approximated
density `approxDensity f₀ δ κ` in equation (4.6) `\label{34}` is also symmetric. -/
theorem approxDensity_neg_of_even {f₀ : ℝ → ℝ} (hf₀ : ∀ x, f₀ (-x) = f₀ x) (δ κ z : ℝ) :
    approxDensity f₀ δ κ (-z) = approxDensity f₀ δ κ z := by
  have hd1 := deriv_neg_of_even hf₀
  have hd2 : ∀ x, iteratedDeriv 2 f₀ (-x) = iteratedDeriv 2 f₀ x := fun x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact deriv_neg_of_odd hd1 x
  have hd3 : ∀ x, iteratedDeriv 3 f₀ (-x) = -iteratedDeriv 3 f₀ x := fun x ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]; exact deriv_neg_of_even hd2 x
  have hd4 : ∀ x, iteratedDeriv 4 f₀ (-x) = iteratedDeriv 4 f₀ x := fun x ↦ by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ]; exact deriv_neg_of_odd hd3 x
  simp only [approxDensity_def, hf₀ z, hd2 z, hd4 z]

/-- **Pointwise uniform approximation bound** (repaired form of (4.7)): for `0 ≤ δ ≤ Δ` and
`0 ≤ κ ≤ K`,
`|approxDensity f₀ δ κ z - f₀ z| ≤ (Δ / 2) |f₀''(z)| + K (Δ² / 24) |f₀^{(4)}(z)|`. -/
theorem abs_approxDensity_sub_le (f₀ : ℝ → ℝ) {δ Δ κ K : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ Δ)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ K) (z : ℝ) :
    |approxDensity f₀ δ κ z - f₀ z| ≤
      (Δ / 2) * |iteratedDeriv 2 f₀ z| + K * (Δ ^ 2 / 24) * |iteratedDeriv 4 f₀ z| := by
  rw [show approxDensity f₀ δ κ z - f₀ z =
      (δ / 2) * iteratedDeriv 2 f₀ z + κ * (δ ^ 2 / 24) * iteratedDeriv 4 f₀ z from by
    rw [approxDensity_def]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ / 2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · rw [abs_mul, abs_mul, abs_of_nonneg hκ0, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 24)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hκ
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ0 hδ 2) (by norm_num))
      (by positivity) (hκ0.trans hκ)) (abs_nonneg _)

private lemma abs_approxDensity_stdNormal_zero_ge {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    (3 / 8 : ℝ) * gaussianPDFReal 0 1 0 * Δ ≤
      |approxDensity (gaussianPDFReal 0 1) Δ 1 0 - gaussianPDFReal 0 1 0| := by
  have hψ : ∀ x, HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := fun x ↦ by
    simpa [sub_zero, NNReal.coe_one, div_one, neg_div] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  have hmul : ∀ {p : ℝ → ℝ} {d x : ℝ}, HasDerivAt p d x →
      HasDerivAt (fun t ↦ p t * gaussianPDFReal 0 1 t)
        ((d - p x * x) * gaussianPDFReal 0 1 x) x := fun {p d x} hp ↦
    (hp.mul (hψ x)).congr_deriv (by ring)
  have hd1 : deriv (gaussianPDFReal 0 1) = fun x ↦ -x * gaussianPDFReal 0 1 x :=
    funext fun x ↦ (hψ x).deriv
  have hd2 : iteratedDeriv 2 (gaussianPDFReal 0 1) =
      fun x ↦ (x ^ 2 - 1) * gaussianPDFReal 0 1 x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; ext x
    have hp : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have hderiv := (hmul hp).deriv
    rw [hderiv]; ring
  have hd3 : iteratedDeriv 3 (gaussianPDFReal 0 1) =
      fun x ↦ (-x ^ 3 + 3 * x) * gaussianPDFReal 0 1 x := by
    rw [iteratedDeriv_succ, hd2]; ext x
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (1 : ℝ)
    have hderiv := (hmul hp).deriv
    rw [hderiv]; ring
  have hd4 : iteratedDeriv 4 (gaussianPDFReal 0 1) =
      fun x ↦ (x ^ 4 - 6 * x ^ 2 + 3) * gaussianPDFReal 0 1 x := by
    rw [iteratedDeriv_succ, hd3]; ext x
    have hp : HasDerivAt (fun t : ℝ ↦ -t ^ 3 + 3 * t) (-3 * x ^ 2 + 3) x :=
      (((hasDerivAt_pow 3 x).neg).add ((hasDerivAt_id x).const_mul (3 : ℝ))).congr_deriv (by ring)
    have hderiv := (hmul hp).deriv
    rw [hderiv]; ring
  have heq : approxDensity (gaussianPDFReal 0 1) Δ 1 0 - gaussianPDFReal 0 1 0 =
      -((Δ / 2 - Δ ^ 2 / 8) * gaussianPDFReal 0 1 0) := by
    rw [approxDensity_def, hd2, hd4]; norm_num; ring
  have hψ0 : 0 ≤ gaussianPDFReal 0 1 0 := gaussianPDFReal_nonneg 0 1 0
  rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by nlinarith) hψ0)]
  calc
    (3 / 8 : ℝ) * gaussianPDFReal 0 1 0 * Δ = ((3 / 8 : ℝ) * Δ) * gaussianPDFReal 0 1 0 := by
      ring
    _ ≤ (Δ / 2 - Δ ^ 2 / 8) * gaussianPDFReal 0 1 0 :=
      mul_le_mul_of_nonneg_right (by nlinarith) hψ0

/-- **Counterexample to printed equation (4.7)** (`main.tex` lines 275–277): for the standard
Gaussian density `f₀ = gaussianPDFReal 0 1` (which is symmetric, strongly unimodal, and smooth with
integrable derivatives of all orders) and any `K ≥ 1`, the first-order term `(Δ / 2) f₀''(0)` is
proportional to `Δ` rather than `Δ²`, so `|approxDensity f₀ Δ 1 0 - f₀ 0|` cannot be bounded by
`(C * K / 12) * Δ² + o(Δ²)` as `Δ → 0⁺`. -/
theorem printed_eq_4_7_counterexample {K : ℝ} (hK : 1 ≤ K) :
    (∀ C : ℝ, ∀ r : ℝ → ℝ, r =o[𝓝[>] (0 : ℝ)] (fun Δ ↦ Δ ^ 2) →
      ∃ Δ ∈ Set.Ioc (0 : ℝ) 1, ∃ κ ∈ Set.Icc (1 : ℝ) K,
        (C * K / 12) * Δ ^ 2 + r Δ <
          |approxDensity (gaussianPDFReal 0 1) Δ κ 0 - gaussianPDFReal 0 1 0|) ∧
    ¬ ((fun Δ : ℝ ↦ |approxDensity (gaussianPDFReal 0 1) Δ 1 0 - gaussianPDFReal 0 1 0|)
        =O[𝓝[>] (0 : ℝ)] (fun Δ ↦ Δ ^ 2)) := by
  have hψ0_pos : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  set c : ℝ := (3 / 8 : ℝ) * gaussianPDFReal 0 1 0
  have hc_pos : 0 < c := mul_pos (by norm_num) hψ0_pos
  refine ⟨fun C r hr ↦ ?_, fun hO ↦ ?_⟩
  · obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp (hr.bound zero_lt_one)
    set B : ℝ := |C * K| / 12 + 1
    set Δ : ℝ := min 1 (min (η / 2) (c / (2 * B)))
    have hΔ_pos : 0 < Δ := lt_min zero_lt_one (lt_min (half_pos hη_pos) (by positivity))
    have hΔ1 : Δ ≤ 1 := min_le_left _ _
    have hΔ_dist : dist Δ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hΔ_pos]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη_pos))
    have hrΔ : r Δ ≤ Δ ^ 2 := by
      have hb := hη ⟨Metric.mem_ball.mpr hΔ_dist, hΔ_pos⟩
      rw [mem_ofPred_eq, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (sq_nonneg Δ)] at hb
      exact (le_abs_self (r Δ)).trans hb
    have hCΔ : (C * K / 12) * Δ ^ 2 ≤ (|C * K| / 12) * Δ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self (C * K)]) (sq_nonneg Δ)
    have hΔ_B : B * Δ < c := by
      have hB : 0 < B := by positivity
      calc B * Δ ≤ B * (c / (2 * B)) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hB.le
        _ = c / 2 := by field_simp [hB.ne']
        _ < c := half_lt_self hc_pos
    have hleft : (C * K / 12) * Δ ^ 2 + r Δ < c * Δ :=
      (add_le_add hCΔ hrΔ).trans_lt (by
        calc (|C * K| / 12) * Δ ^ 2 + Δ ^ 2 = (B * Δ) * Δ := by dsimp [B]; ring
          _ < c * Δ := mul_lt_mul_of_pos_right hΔ_B hΔ_pos)
    exact ⟨Δ, ⟨hΔ_pos, hΔ1⟩, 1, ⟨le_rfl, hK⟩,
      hleft.trans_le (abs_approxDensity_stdNormal_zero_ge hΔ_pos hΔ1)⟩
  · obtain ⟨K, hK⟩ := hO.bound
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp hK
    set K' : ℝ := max K 1
    set Δ : ℝ := min 1 (min (η / 2) (c / (2 * K')))
    have hΔ_pos : 0 < Δ := lt_min zero_lt_one (lt_min (half_pos hη_pos) (by positivity))
    have hΔ1 : Δ ≤ 1 := min_le_left _ _
    have hΔ_dist : dist Δ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hΔ_pos]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη_pos))
    have hb := hη ⟨Metric.mem_ball.mpr hΔ_dist, hΔ_pos⟩
    rw [mem_ofPred_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
      abs_of_nonneg (sq_nonneg Δ)] at hb
    have hle : c * Δ ≤ K' * Δ ^ 2 :=
      (abs_approxDensity_stdNormal_zero_ge hΔ_pos hΔ1).trans
        (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg Δ)))
    have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hc_le : c ≤ K' * Δ := by nlinarith
    have hΔ_K : K' * Δ ≤ c / 2 := calc
      K' * Δ ≤ K' * (c / (2 * K')) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hK'.le
      _ = c / 2 := by field_simp [hK'.ne']
    linarith

/-! ### Credal upper capacity, quantile/CVaR order reversal, and submodularity failure -/

/-- Bridge for equations (4.4) `\label{33}` and (4.8) `\label{32}`: because
`ProbabilityTheory.upperProb 𝓗 ∅ = 0`, the piecewise empty-set convention in equations (4.4) and
(4.8) agrees identically with `ProbabilityTheory.upperProb 𝓗 B`. -/
theorem upperProb_eq_ite {Ω : Type*} [MeasurableSpace Ω] (𝓗 : Set (Measure Ω)) (B : Set Ω) :
    (if B = ∅ then (0 : ℝ) else upperProb 𝓗 B) = upperProb 𝓗 B := by
  split_ifs with hB
  · subst hB; exact (upperProb_empty 𝓗).symm
  · rfl

/-- Upward continuity (2.1)(c) for `upperProb 𝓗` holds unconditionally for any nonempty family `𝓗`
of probability measures along any monotone sequence of sets. -/
theorem tendsto_upperProb_iUnion {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Measure Ω)}
    (hne : 𝓗.Nonempty) (hprob : ∀ P ∈ 𝓗, IsProbabilityMeasure P) {A : ℕ → Set Ω}
    (hmono : Monotone A) :
    Tendsto (fun n : ℕ ↦ upperProb 𝓗 (A n)) atTop (𝓝 (upperProb 𝓗 (⋃ n : ℕ, A n))) := by
  have hmonoProb : Monotone (fun n : ℕ ↦ upperProb 𝓗 (A n)) :=
    fun _ _ hmn ↦ upperProb_mono_set hne hprob (hmono hmn)
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ upperProb 𝓗 (A n)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact upperProb_le_one hne hprob (A n)⟩
  have hsup : upperProb 𝓗 (⋃ n : ℕ, A n) = ⨆ n : ℕ, upperProb 𝓗 (A n) := by
    refine le_antisymm ?_ (ciSup_le fun n ↦ upperProb_mono_set hne hprob (subset_iUnion A n))
    rw [upperProb_apply]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have := hprob P hP
    have ht : Tendsto (fun n : ℕ ↦ P.real (A n)) atTop (𝓝 (P.real (⋃ n : ℕ, A n))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hmono)
    exact le_of_tendsto ht (Eventually.of_forall fun n ↦
      (le_upperProb_of_mem hprob hP (A n)).trans (le_ciSup hbdd n))
  rw [hsup]
  exact tendsto_atTop_ciSup hmonoProb hbdd

/-- The upper cumulative distribution envelope of `(fun P : Measure ℝ ↦ (cdf P : ℝ → ℝ)) '' 𝓗`
agrees everywhere with the credal upper probability of `Set.Iic x`:
`upperCdfEnvelope ((fun P : Measure ℝ ↦ (cdf P : ℝ → ℝ)) '' 𝓗) x = upperProb 𝓗 (Set.Iic x)`. -/
theorem upperCdfEnvelope_eq_upperProb_Iic {𝓗 : Set (Measure ℝ)}
    (hprob : ∀ P ∈ 𝓗, IsProbabilityMeasure P) (x : ℝ) :
    upperCdfEnvelope ((fun P : Measure ℝ ↦ (cdf P : ℝ → ℝ)) '' 𝓗) x =
      upperProb 𝓗 (Set.Iic x) := by
  rw [upperCdfEnvelope_def, upperProb_apply]
  congr 1; ext r
  simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor <;> rintro ⟨P, hP, rfl⟩ <;> refine ⟨P, hP, ?_⟩
  · have := hprob P hP; exact (cdf_eq_real P x).symm
  · have := hprob P hP; exact cdf_eq_real P x

/-- Every cumulative distribution function `F ∈ 𝓗` is bounded above pointwise by
`upperCdfEnvelope 𝓗` (`w(-∞, x] ≥ F(x)` before equation (4.9)). -/
theorem le_upperCdfEnvelope {𝓗 : Set (ℝ → ℝ)} {F : ℝ → ℝ} (hF : F ∈ 𝓗) {x : ℝ}
    (hbdd : BddAbove ((fun G : ℝ → ℝ ↦ G x) '' 𝓗)) :
    F x ≤ upperCdfEnvelope 𝓗 x := by
  rw [upperCdfEnvelope_def]
  exact le_csSup hbdd ⟨F, hF, rfl⟩

/-- **Equation (4.9) (quantile order reversal)**: if cumulative distribution functions `F, W`
satisfy `F x ≤ W x` for all `x ∈ ℝ` (`W` stochastically dominated by `F`), then their generalized
inverse quantile functions satisfy `genInvCdf W u ≤ genInvCdf F u` for every `u ∈ (0, 1)`. -/
theorem genInvCdf_le_of_cdf_le {F W : ℝ → ℝ} (hF : IsCdf F) (hW : IsCdf W)
    (hFW : ∀ x, F x ≤ W x) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    genInvCdf W u ≤ genInvCdf F u :=
  hW.genInvCdf_le_of_le hu.1 ((hF.le_apply_genInvCdf hu.2).trans (hFW (genInvCdf F u)))

/-- **Equation (4.9) for `upperCdfEnvelope`**: if `F ∈ 𝓗`, `IsCdf F`, and
`IsCdf (upperCdfEnvelope 𝓗)` with pointwise upper boundedness, then
`genInvCdf (upperCdfEnvelope 𝓗) u ≤ genInvCdf F u` for all `u ∈ (0, 1)`. -/
theorem genInvCdf_upperCdfEnvelope_le {𝓗 : Set (ℝ → ℝ)} {F : ℝ → ℝ} (hF_mem : F ∈ 𝓗)
    (hbdd : ∀ x, BddAbove ((fun G : ℝ → ℝ ↦ G x) '' 𝓗))
    (hF : IsCdf F) (hW : IsCdf (upperCdfEnvelope 𝓗)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    genInvCdf (upperCdfEnvelope 𝓗) u ≤ genInvCdf F u :=
  genInvCdf_le_of_cdf_le hF hW (fun x ↦ le_upperCdfEnvelope hF_mem (hbdd x)) hu

/-- **Equation (4.10) (`\label{35}`, Expected Shortfall order reversal)**: if cumulative
distribution functions `F, W` satisfy `F x ≤ W x` for all `x ∈ ℝ`, then for any confidence level
`α ∈ (0, 1)` with integrable upper tail quantiles on `(α, 1)`,
`(1 - α)⁻¹ ∫_α^1 W⁻¹(u) du ≤ (1 - α)⁻¹ ∫_α^1 F⁻¹(u) du`. -/
theorem cvar_le_of_cdf_le {F W : ℝ → ℝ} (hF : IsCdf F) (hW : IsCdf W)
    (hFW : ∀ x, F x ≤ W x) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hintW : IntegrableOn (genInvCdf W) (Set.Ioo α 1))
    (hintF : IntegrableOn (genInvCdf F) (Set.Ioo α 1)) :
    (1 - α)⁻¹ * (∫ u in Set.Ioo α 1, genInvCdf W u) ≤
      (1 - α)⁻¹ * ∫ u in Set.Ioo α 1, genInvCdf F u :=
  mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hintW hintF measurableSet_Ioo fun _ hu ↦
      genInvCdf_le_of_cdf_le hF hW hFW ⟨hα.1.trans hu.1, hu.2⟩)
    (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le))

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).continuousAt

private lemma exp_three_eighths_lt_two : Real.exp (3 / 8 : ℝ) < 2 := by
  refine lt_of_pow_lt_pow_left₀ 8 (by norm_num) ?_
  rw [← Real.exp_nat_mul, show (8 : ℕ) * (3 / 8 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have h1 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  exact lt_trans h1 (by norm_num)

private lemma gaussian_scale_events_diff {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussianReal 0 (1 + Real.toNNReal δ)).real (Set.Iio (-1)) -
        (gaussianReal 0 1).real (Set.Iio (-1)) =
      ∫ u in (√(1 + δ))⁻¹..1, gaussianPDFReal 0 1 u ∧
    (gaussianReal 0 (1 + Real.toNNReal δ)).real (Set.Ioi 1) -
        (gaussianReal 0 1).real (Set.Ioi 1) =
      ∫ u in (√(1 + δ))⁻¹..1, gaussianPDFReal 0 1 u ∧
    (gaussianReal 0 1).real (Set.Ioo (-1 / 2) (1 / 2)) -
        (gaussianReal 0 (1 + Real.toNNReal δ)).real (Set.Ioo (-1 / 2) (1 / 2)) =
      ∫ u in (√(1 + δ))⁻¹..1, gaussianPDFReal 0 1 (u / 2) := by
  set v : ℝ≥0 := 1 + Real.toNNReal δ
  set s : ℝ := (√(1 + δ))⁻¹
  have hv_coe : (v : ℝ) = 1 + δ := by simp [v, Real.coe_toNNReal _ hδ]
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp (by rw [hv_coe]; linarith)
  have hs_def : s = 1 / √(v : ℝ) := by rw [hv_coe, one_div]
  have hΦ : ∀ a b : ℝ, ∫ u in a..b, gaussianPDFReal 0 1 u =
      cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u)
      (continuous_gaussianPDFReal_zero_one.intervalIntegrable a b)
  have hE₁ : (gaussianReal 0 v).real (Set.Iio (-1)) - (gaussianReal 0 1).real (Set.Iio (-1)) =
      ∫ u in s..1, gaussianPDFReal 0 1 u := by
    have h1 : (gaussianReal 0 v).real (Set.Iio (-1)) = cdf (gaussianReal 0 1) (-s) := by
      have := nullSingletonClass_gaussianReal (μ := 0) hv_ne
      rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne, sub_zero, hs_def,
        neg_div, one_div]
    have h0 : (gaussianReal 0 1).real (Set.Iio (-1)) = cdf (gaussianReal 0 1) (-1) := by
      have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), ← cdf_eq_real]
    rw [h1, h0, TauCeti.Probability.cdf_gaussianReal_zero_one_neg s,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg 1, hΦ s 1]; ring
  have hE₃ : (gaussianReal 0 v).real (Set.Ioi 1) - (gaussianReal 0 1).real (Set.Ioi 1) =
      ∫ u in s..1, gaussianPDFReal 0 1 u := by
    have h1 : (gaussianReal 0 v).real (Set.Ioi 1) = cdf (gaussianReal 0 1) (-s) := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne 1, zero_sub, hs_def,
        neg_div, one_div]
    have h0 : (gaussianReal 0 1).real (Set.Ioi 1) = cdf (gaussianReal 0 1) (-1) := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 1, zero_sub,
        NNReal.coe_one, Real.sqrt_one, div_one]
    rw [h1, h0, TauCeti.Probability.cdf_gaussianReal_zero_one_neg s,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg 1, hΦ s 1]; ring
  have hE₂ : (gaussianReal 0 1).real (Set.Ioo (-1 / 2) (1 / 2)) -
      (gaussianReal 0 v).real (Set.Ioo (-1 / 2) (1 / 2)) =
      ∫ u in s..1, gaussianPDFReal 0 1 (u / 2) := by
    have h1 : (gaussianReal 0 v).real (Set.Ioo (-1 / 2) (1 / 2)) =
        2 * cdf (gaussianReal 0 1) (s / 2) - 1 := by
      rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv_ne (l := -1 / 2)
        (r := 1 / 2) (by norm_num) subset_rfl Ioo_subset_Icc_self,
        show (1 / 2 - 0) / √(v : ℝ) = s / 2 from by rw [hs_def]; ring,
        show (-1 / 2 - 0) / √(v : ℝ) = -(s / 2) from by rw [hs_def]; ring,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg (s / 2)]
      ring
    have h0 : (gaussianReal 0 1).real (Set.Ioo (-1 / 2) (1 / 2)) =
        2 * cdf (gaussianReal 0 1) (1 / 2) - 1 := by
      rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (l := -1 / 2)
        (r := 1 / 2) (by norm_num) subset_rfl Ioo_subset_Icc_self]
      simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
      rw [show (-1 / 2 : ℝ) = -(1 / 2) from by norm_num,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg (1 / 2)]
      ring
    rw [h0, h1, show 2 * cdf (gaussianReal 0 1) (1 / 2) - 1 -
        (2 * cdf (gaussianReal 0 1) (s / 2) - 1) =
        2 * ∫ t in (s / 2)..(1 / 2), gaussianPDFReal 0 1 t from by rw [hΦ (s / 2) (1 / 2)]; ring,
      intervalIntegral.integral_comp_div (f := gaussianPDFReal 0 1) (a := s) (b := 1)
        (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul]
  exact ⟨hE₁, hE₃, hE₂⟩

/-- **Submodularity failure for Gaussian scale families (equations (4.4) and (4.8))**: for every
`Δ > 0`, the credal upper probability `upperProb` over the centered Gaussian scale family
`𝓗 = { gaussianReal 0 (1 + Real.toNNReal δ) | δ ∈ [0, Δ] }` violates the 2-alternating
submodularity axiom (2.1)(e) on `A = (-∞, -1) ∪ (-1/2, 1/2)` and `B = (-1/2, 1/2) ∪ (1, ∞)`, so
`upperProb 𝓗` is NOT a pseudo-capacity (`IsPseudoCapacity`). -/
theorem upperProb_gaussianScale_not_isPseudoCapacity {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ IsPseudoCapacity
      (upperProb {P : Measure ℝ | ∃ δ ∈ Set.Icc (0 : ℝ) Δ,
        P = gaussianReal 0 (1 + Real.toNNReal δ)}) := by
  intro hw
  set 𝓗 : Set (Measure ℝ) := {P : Measure ℝ | ∃ δ ∈ Set.Icc (0 : ℝ) Δ,
    P = gaussianReal 0 (1 + Real.toNNReal δ)}
  set P₀ : Measure ℝ := gaussianReal 0 1
  set PΔ : Measure ℝ := gaussianReal 0 (1 + Real.toNNReal Δ)
  set E₁ : Set ℝ := Set.Iio (-1)
  set E₂ : Set ℝ := Set.Ioo (-1 / 2) (1 / 2)
  set E₃ : Set ℝ := Set.Ioi 1
  set A : Set ℝ := E₁ ∪ E₂
  set B : Set ℝ := E₂ ∪ E₃
  have hdisj12 : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    by linarith [mem_Iio.mp h₁, (mem_Ioo.mp h₂).1]
  have hdisj23 : Disjoint E₂ E₃ := Set.disjoint_left.mpr fun _ h₂ h₃ ↦
    by linarith [(mem_Ioo.mp h₂).2, mem_Ioi.mp h₃]
  have hdisj13 : Disjoint E₁ E₃ := Set.disjoint_left.mpr fun _ h₁ h₃ ↦
    by linarith [mem_Iio.mp h₁, mem_Ioi.mp h₃]
  have hAB_inter : A ∩ B = E₂ := by
    ext x; simp only [A, B, mem_inter_iff, mem_union]
    refine ⟨?_, fun hx ↦ ⟨Or.inr hx, Or.inl hx⟩⟩
    rintro ⟨hx₁ | hx₂, hx₂' | hx₃⟩ <;>
      first | exact hx₂' | exact hx₂ | exact False.elim (hdisj13.notMem_of_mem_left hx₁ hx₃)
  have hprob : ∀ P ∈ 𝓗, IsProbabilityMeasure P := by rintro _ ⟨δ, _, rfl⟩; infer_instance
  have hP₀_mem : P₀ ∈ 𝓗 := ⟨0, ⟨le_rfl, hΔ.le⟩, by simp [P₀]⟩
  have hPΔ_mem : PΔ ∈ 𝓗 := ⟨Δ, ⟨hΔ.le, le_rfl⟩, rfl⟩
  have hne : 𝓗.Nonempty := ⟨P₀, hP₀_mem⟩
  have hs_pos : ∀ {δ : ℝ}, 0 ≤ δ → 0 < (√(1 + δ))⁻¹ := fun hδ ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hs_le1 : ∀ {δ : ℝ}, 0 ≤ δ → (√(1 + δ))⁻¹ ≤ 1 := fun hδ ↦
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hle_int : ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      (∫ u in s..1, gaussianPDFReal 0 1 u) ≤ ∫ u in s..1, gaussianPDFReal 0 1 (u / 2) :=
    fun {s} hs_pos hs_le1 ↦ intervalIntegral.integral_mono_on hs_le1
      (continuous_gaussianPDFReal_zero_one.intervalIntegrable s 1)
      ((continuous_gaussianPDFReal_zero_one.comp
        (continuous_id.div_const 2)).intervalIntegrable s 1)
      fun u hu ↦ TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
        (show (0 : ℝ) ≤ u / 2 by linarith [hs_pos, hu.1]) (hs_pos.le.trans hu.1)
        (by linarith [hs_pos, hu.1])
  have hsup_eq : ∀ {S : Set ℝ}, (∀ P ∈ 𝓗, P.real S ≤ P₀.real S) → upperProb 𝓗 S = P₀.real S :=
    fun hle ↦ le_antisymm (by
      rw [upperProb_apply]; exact csSup_le (hne.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hle P hP))
      (le_upperProb_of_mem hprob hP₀_mem _)
  have hA_eq : upperProb 𝓗 A = P₀.real A := hsup_eq <| by
    rintro _ ⟨δ, hδ, rfl⟩; obtain ⟨h1, _, h2⟩ := gaussian_scale_events_diff hδ.1
    rw [show A = E₁ ∪ E₂ from rfl, measureReal_union hdisj12 measurableSet_Ioo,
      measureReal_union hdisj12 measurableSet_Ioo]
    simp only [P₀, E₁, E₂]; linarith [hle_int (hs_pos hδ.1) (hs_le1 hδ.1)]
  have hB_eq : upperProb 𝓗 B = P₀.real B := hsup_eq <| by
    rintro _ ⟨δ, hδ, rfl⟩; obtain ⟨_, h3, h2⟩ := gaussian_scale_events_diff hδ.1
    rw [show B = E₂ ∪ E₃ from rfl, measureReal_union hdisj23 measurableSet_Ioi,
      measureReal_union hdisj23 measurableSet_Ioi]
    simp only [P₀, E₂, E₃]; linarith [hle_int (hs_pos hδ.1) (hs_le1 hδ.1)]
  have hE₂_eq : upperProb 𝓗 E₂ = P₀.real E₂ := hsup_eq <| by
    rintro _ ⟨δ, hδ, rfl⟩; obtain ⟨_, _, h2⟩ := gaussian_scale_events_diff hδ.1
    have hnn := intervalIntegral.integral_nonneg (μ := volume) (hs_le1 hδ.1)
      fun u _ ↦ gaussianPDFReal_nonneg 0 1 (u / 2)
    simp only [P₀, E₂]; linarith
  obtain ⟨h1Δ, h3Δ, h2Δ⟩ := gaussian_scale_events_diff hΔ.le
  set sΔ : ℝ := (√(1 + Δ))⁻¹
  have hsΔ_lt1 : sΔ < 1 := inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by linarith))
  have hsΔ_pos : 0 < sΔ := hs_pos hΔ.le
  have hpt : ∀ u ∈ Set.Icc sΔ 1, gaussianPDFReal 0 1 (u / 2) < 2 * gaussianPDFReal 0 1 u :=
    fun u hu ↦ by
      have hexp : Real.exp (-((u / 2) ^ 2 / 2)) < 2 * Real.exp (-(u ^ 2 / 2)) := by
        rw [show Real.exp (-((u / 2) ^ 2 / 2)) =
            Real.exp (3 * u ^ 2 / 8) * Real.exp (-(u ^ 2 / 2)) from by
          rw [← Real.exp_add]; congr 1; ring]
        exact mul_lt_mul_of_pos_right ((Real.exp_le_exp.mpr
          (by nlinarith [hu.1, hu.2, hsΔ_pos])).trans_lt exp_three_eighths_lt_two) (Real.exp_pos _)
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        TauCeti.Probability.gaussianPDFReal_zero_one]
      have hcoef : 0 < (Real.sqrt (2 * π))⁻¹ := by positivity
      nlinarith
  have hAB_pos : 0 < ∫ u in sΔ..1, (2 * gaussianPDFReal 0 1 u - gaussianPDFReal 0 1 (u / 2)) :=
    intervalIntegral.integral_pos hsΔ_lt1
      ((continuous_const.mul continuous_gaussianPDFReal_zero_one).sub
        (continuous_gaussianPDFReal_zero_one.comp (continuous_id.div_const 2))).continuousOn
      (fun u hu ↦ le_of_lt (sub_pos.mpr (hpt u ⟨hu.1.le, hu.2⟩)))
      ⟨(sΔ + 1) / 2, ⟨by linarith, by linarith⟩, sub_pos.mpr (hpt _ ⟨by linarith, by linarith⟩)⟩
  have hPΔ_gt : P₀.real (A ∪ B) < PΔ.real (A ∪ B) := by
    have hunion_split : ∀ P : Measure ℝ, IsProbabilityMeasure P →
        P.real (A ∪ B) = P.real E₁ + P.real E₂ + P.real E₃ := fun P _ ↦ by
      rw [show A ∪ B = (E₁ ∪ E₂) ∪ E₃ from by ext x; simp only [A, B, mem_union]; tauto,
        measureReal_union (Disjoint.union_left hdisj13 hdisj23) measurableSet_Ioi,
        measureReal_union hdisj12 measurableSet_Ioo]
    rw [hunion_split P₀ inferInstance, hunion_split PΔ inferInstance]
    have hint1 : IntervalIntegrable (fun u ↦ 2 * gaussianPDFReal 0 1 u) volume sΔ 1 :=
      (continuous_const.mul continuous_gaussianPDFReal_zero_one).intervalIntegrable sΔ 1
    have hint2 : IntervalIntegrable (fun u ↦ gaussianPDFReal 0 1 (u / 2)) volume sΔ 1 :=
      (continuous_gaussianPDFReal_zero_one.comp (continuous_id.div_const 2)).intervalIntegrable
        sΔ 1
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hAB_pos
    simp only [P₀, PΔ, E₁, E₂, E₃]; linarith
  have hAm : MeasurableSet A := measurableSet_Iio.union measurableSet_Ioo
  have hBm : MeasurableSet B := measurableSet_Ioo.union measurableSet_Ioi
  have hsubmod := hw.union_add_inter_le hAm hBm
  have hP₀_eq := measureReal_union_add_inter hBm (measure_ne_top P₀ A) (measure_ne_top P₀ B)
  have hup_AB : P₀.real (A ∪ B) < upperProb 𝓗 (A ∪ B) :=
    hPΔ_gt.trans_le (le_upperProb_of_mem hprob hPΔ_mem (A ∪ B))
  rw [hAB_inter, hA_eq, hB_eq, hE₂_eq] at hsubmod; rw [hAB_inter] at hP₀_eq; linarith

/-- Pushforward-scaled corollary of `upperProb_gaussianScale_not_isPseudoCapacity`: the family
`{ (gaussianReal 0 1).map (fun x ↦ √(1 + δ) * x) | δ ∈ [0, Δ] }` (`Δ > 0`) violates (2.1)(e). -/
theorem upperProb_gaussianScale_map_not_isPseudoCapacity {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ IsPseudoCapacity
      (upperProb {P : Measure ℝ | ∃ δ ∈ Set.Icc (0 : ℝ) Δ,
        P = (gaussianReal 0 1).map (fun x ↦ √(1 + δ) * x)}) := by
  have heq : {P : Measure ℝ | ∃ δ ∈ Set.Icc (0 : ℝ) Δ,
      P = (gaussianReal 0 1).map (fun x ↦ √(1 + δ) * x)} =
      {P : Measure ℝ | ∃ δ ∈ Set.Icc (0 : ℝ) Δ, P = gaussianReal 0 (1 + Real.toNNReal δ)} := by
    ext P; simp only [mem_ofPred_eq]
    have hvar : ∀ {δ : ℝ}, 0 ≤ δ →
        NNReal.mk (√(1 + δ) ^ 2) (sq_nonneg _) * 1 = 1 + Real.toNNReal δ := fun {δ} hδ ↦ by
      ext; simp only [NNReal.coe_mk, mul_one, NNReal.coe_add, NNReal.coe_one,
        Real.coe_toNNReal _ hδ]
      exact Real.sq_sqrt (by linarith)
    constructor <;> rintro ⟨δ, hδ, rfl⟩ <;> refine ⟨δ, hδ, ?_⟩
    · simpa only [mul_zero, hvar hδ.1] using
        ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (√(1 + δ))
    · simpa only [mul_zero, hvar hδ.1] using
        (ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (√(1 + δ))).symm
  rw [heq]; exact upperProb_gaussianScale_not_isPseudoCapacity hΔ

/-- Literal additive measurement-error convolution corollary (`X + √δ V` with `X, V ~ N(0, 1)`):
`upperProb` over `{ ((gaussianReal 0 1).map (fun v ↦ √δ * v)) ∗ gaussianReal 0 1 | δ ∈ [0, Δ] }`
(`Δ > 0`) violates (2.1)(e), refuting equation (4.4) directly on the Section 4
convolution model. -/
theorem upperProb_gaussianScale_conv_not_isPseudoCapacity {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ IsPseudoCapacity
      (upperProb {P : Measure ℝ | ∃ δ ∈ Set.Icc (0 : ℝ) Δ,
        P = ((gaussianReal 0 1).map (fun v ↦ √δ * v)) ∗ gaussianReal 0 1}) := by
  have heq : {P : Measure ℝ | ∃ δ ∈ Set.Icc (0 : ℝ) Δ,
      P = ((gaussianReal 0 1).map (fun v ↦ √δ * v)) ∗ gaussianReal 0 1} =
      {P : Measure ℝ | ∃ δ ∈ Set.Icc (0 : ℝ) Δ, P = gaussianReal 0 (1 + Real.toNNReal δ)} := by
    ext P; simp only [mem_ofPred_eq]
    have hconv : ∀ {δ : ℝ}, 0 ≤ δ →
        ((gaussianReal 0 1).map (fun v ↦ √δ * v)) ∗ gaussianReal 0 1 =
          gaussianReal 0 (1 + Real.toNNReal δ) := fun {δ} hδ ↦ by
      have hvar : NNReal.mk (√δ ^ 2) (sq_nonneg _) * 1 = Real.toNNReal δ := by
        ext; simp only [NNReal.coe_mk, mul_one, Real.coe_toNNReal _ hδ]; exact Real.sq_sqrt hδ
      rw [ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (√δ), mul_zero, hvar,
        ProbabilityTheory.gaussianReal_conv_gaussianReal, zero_add, add_comm (Real.toNNReal δ) 1]
    constructor <;> rintro ⟨δ, hδ, rfl⟩ <;> exact ⟨δ, hδ, by simp [hconv hδ.1]⟩
  rw [heq]; exact upperProb_gaussianScale_not_isPseudoCapacity hΔ

end Section4

end Papers.arxiv_2212_12419
