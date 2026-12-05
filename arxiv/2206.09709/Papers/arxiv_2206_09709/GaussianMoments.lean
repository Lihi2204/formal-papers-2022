module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Standard Gaussian Moments, Initial KL Divergence Bounds, and Stirling Gamma-Ratio Estimates

This module formalizes the complexity-analysis helper results in Appendix C.1 and Appendix D of
`arXiv:2206.09709v1`:

1. **Standard Gaussian radial moments and Wasserstein distance to Dirac at zero**:
   For `d > 0` and `-(d : ℝ) < q`, the real power `‖x‖ ^ q` is integrable under the standard
   Gaussian measure `stdGaussian (EuclideanSpace ℝ (Fin d))` with closed-form value
   `2 ^ (q / 2) * Real.Gamma ((q + d) / 2) / Real.Gamma ((d : ℝ) / 2)`, giving the `p + 1`
   moment identity and the `p`-Wasserstein distance to `Measure.dirac 0` for `1 ≤ p`.
2. **Initial KL divergence formula and upper bound**:
   For a differentiable potential `V : EuclideanSpace ℝ (Fin d) → ℝ` with polynomial gradient
   growth `∀ x, ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1)` (`1 ≤ p`) whose Gibbs measure
   `πBar = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))` is a probability
   measure, `klDiv (stdGaussian _) πBar` is finite and satisfies the explicit Gamma-function upper
   bound in terms of `d`, `p`, `C_p`, and `V 0`.
3. **Explicit and asymptotic Stirling Gamma-ratio bounds**:
   Using continuous Stirling bounds (`PaperLib.Analysis.SpecialFunctions.StirlingGamma`), for
   every `q ≥ 0` the ratio `Real.Gamma ((q + d) / 2) / Real.Gamma ((d : ℝ) / 2)` admits explicit
   non-asymptotic two-sided bounds of order `(d : ℝ) ^ (q / 2)` for all `d ≥ 1`, hence
   `=Θ[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ (q / 2))`, and its square at `q = p + 1` is
   `=Θ[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ (p + 1))`.

## Main declarations

* `integrable_norm_rpow_stdGaussian`: integrability of `x ↦ ‖x‖ ^ q` under the standard
  Gaussian measure on `EuclideanSpace ℝ (Fin d)` for `0 < d` and `-(d : ℝ) < q`.
* `integral_norm_rpow_stdGaussian`: exact closed form of `∫ x, ‖x‖ ^ q ∂(stdGaussian _)`
  for `0 < d` and `-(d : ℝ) < q`.
* `integral_norm_rpow_add_one_stdGaussian`: exact closed form of
  `∫ x, ‖x‖ ^ (p + 1) ∂(stdGaussian _)` for `0 < d` and `-(d : ℝ) - 1 < p`.
* `wassersteinEDist_stdGaussian_dirac_zero` and
  `toReal_wassersteinEDist_stdGaussian_dirac_zero`: `p`-Wasserstein distance between
  `stdGaussian (EuclideanSpace ℝ (Fin d))` and `Measure.dirac 0` for `0 < d` and `1 ≤ p`.
* `klDiv_stdGaussian_withDensity_exp_ne_top` and
  `toReal_klDiv_stdGaussian_withDensity_exp`: finiteness and exact formula for the KL
  divergence between `stdGaussian` and `volume.withDensity (fun x ↦ ENNReal.ofReal (exp (-V x)))`.
* `toReal_klDiv_stdGaussian_le`: explicit Gamma-function upper bound on the initial KL
  divergence under polynomial gradient growth.
* `gamma_ratio_le_mul_rpow`, `mul_rpow_le_gamma_ratio`, `isTheta_gamma_ratio`, and
  `isTheta_gamma_ratio_sq_add_one`: explicit two-sided and asymptotic Stirling estimates for
  `Real.Gamma ((q + d) / 2) / Real.Gamma ((d : ℝ) / 2)`.

## Source correspondence

* `arxiv.tex` (`arXiv:2206.09709v1`):
  * `\label{lem:calcu}` (lines 1162–1182): `integrable_norm_rpow_stdGaussian`,
    `integral_norm_rpow_stdGaussian`, `integral_norm_rpow_add_one_stdGaussian`,
    `wassersteinEDist_stdGaussian_dirac_zero`, `toReal_wassersteinEDist_stdGaussian_dirac_zero`
  * `\label{lem:upperboundmu0}` (lines 1184–1215):
    `klDiv_stdGaussian_withDensity_exp_ne_top`,
    `toReal_klDiv_stdGaussian_withDensity_exp`, `toReal_klDiv_stdGaussian_le`
  * `\label{eq:firstdimbound}` (lines 1266–1275) and `\label{eq:kkllbound}` (lines 1397–1411):
    `gamma_ratio_le_mul_rpow`, `mul_rpow_le_gamma_ratio`,
    `isTheta_gamma_ratio`, `isTheta_gamma_ratio_sq_add_one`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09709

open MeasureTheory ProbabilityTheory InformationTheory Real Asymptotics Filter
open scoped ENNReal RealInnerProductSpace

/-! ### Standard Gaussian radial moments and Wasserstein distance to `Measure.dirac 0` -/

section GaussianMoments

variable {d : ℕ}

/-- For `0 < d` and `-(d : ℝ) < q`, the real power `‖x‖ ^ q` is integrable with respect to the
standard Gaussian measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_norm_rpow_stdGaussian (hd : 0 < d) {q : ℝ} (hq : -(d : ℝ) < q) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hmap := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin d))
  simp only [finrank_euclideanSpace_fin] at hmap
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hchi : Integrable (fun r : ℝ ↦ r ^ q) (TauCeti.Probability.chiMeasure (d : ℝ) 1) :=
    (TauCeti.Probability.integrable_rpow_chiMeasure_iff hd_pos zero_lt_one q).mpr hq
  rw [← hmap] at hchi
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hchi

/-- For `0 < d` and `-(d : ℝ) < q`, the `q`-th radial moment of the standard Gaussian measure on
`EuclideanSpace ℝ (Fin d)` equals `2 ^ (q / 2) * Γ((q + d) / 2) / Γ(d / 2)`. -/
theorem integral_norm_rpow_stdGaussian (hd : 0 < d) {q : ℝ} (hq : -(d : ℝ) < q) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      2 ^ (q / 2) * Real.Gamma ((q + d) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hmap := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin d))
  simp only [finrank_euclideanSpace_fin] at hmap
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hchi := TauCeti.Probability.integral_rpow_chiMeasure hd_pos zero_lt_one hq
  rw [← hmap, integral_map (by fun_prop) (by fun_prop), Real.one_rpow, one_mul, add_comm (d : ℝ) q]
    at hchi
  exact hchi

/-- For `0 < d` and `-(d : ℝ) - 1 < p`, the `(p + 1)`-th radial moment of the standard Gaussian
measure on `EuclideanSpace ℝ (Fin d)` equals
`2 ^ ((p + 1) / 2) * Γ((p + d + 1) / 2) / Γ(d / 2)`. -/
theorem integral_norm_rpow_add_one_stdGaussian (hd : 0 < d) {p : ℝ} (hp : -(d : ℝ) - 1 < p) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ (p + 1) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      2 ^ ((p + 1) / 2) * Real.Gamma ((p + d + 1) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hq : -(d : ℝ) < p + 1 := by linarith
  simpa only [show p + 1 + (d : ℝ) = p + (d : ℝ) + 1 by ring] using
    integral_norm_rpow_stdGaussian hd hq

/-- For `0 < d` and `1 ≤ p`, the `p`-Wasserstein extended distance between the standard Gaussian
measure on `EuclideanSpace ℝ (Fin d)` and `Measure.dirac 0` is given in closed form by the
`p`-th root of the `p`-th radial Gaussian moment. -/
theorem wassersteinEDist_stdGaussian_dirac_zero (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (Measure.dirac 0) =
      ENNReal.ofReal
        ((2 ^ (p / 2) * Real.Gamma ((p + d) / 2) / Real.Gamma ((d : ℝ) / 2)) ^ p⁻¹) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hq : -(d : ℝ) < p := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    linarith
  have hint := integrable_norm_rpow_stdGaussian hd hq
  have hval := integral_norm_rpow_stdGaussian hd hq
  have hmeas_edist : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2) :=
    continuous_edist.measurable
  rw [TauCeti.wassersteinEDist_dirac_right hmeas_edist,
    TauCeti.eLpNorm_eq_lintegral_rpow hp0 hp_top (measurable_edist_left.aemeasurable),
    hp_toReal, one_div]
  have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin d), edist x 0 ^ p
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ p
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) p)]
    refine lintegral_congr fun x ↦ ?_
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hp_pos.le]
  rw [hlint, hval, ENNReal.ofReal_rpow_of_nonneg _ (inv_nonneg.mpr hp_pos.le)]
  have hpos1 : 0 < Real.Gamma ((p + d) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpos2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Real-valued version of `wassersteinEDist_stdGaussian_dirac_zero`: for `0 < d` and
`1 ≤ p`, `(W_p(N(0, I_d), δ_0)).toReal = (2 ^ (p / 2) * Γ((p + d) / 2) / Γ(d / 2)) ^ p⁻¹`. -/
theorem toReal_wassersteinEDist_stdGaussian_dirac_zero (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (Measure.dirac 0)).toReal =
      (2 ^ (p / 2) * Real.Gamma ((p + d) / 2) / Real.Gamma ((d : ℝ) / 2)) ^ p⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpos1 : 0 < Real.Gamma ((p + d) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpos2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [wassersteinEDist_stdGaussian_dirac_zero hd hp, ENNReal.toReal_ofReal (by positivity)]

end GaussianMoments

/-! ### Initial KL divergence formula and upper bound under polynomial gradient growth -/

section InitialKL

variable {d : ℕ}

/-- Pointwise growth bound on a differentiable potential `V` with polynomial gradient growth:
if `‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1)` with `1 ≤ p`, then
`|V x - V 0| ≤ C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖)`. -/
private lemma abs_sub_le_of_norm_gradient_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Differentiable ℝ V) {C_p p : ℝ} (hp : 1 ≤ p)
    (hgrad : ∀ x, ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    |V x - V 0| ≤ C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖) := by
  have hCp : 0 ≤ C_p := by
    have h0 := hgrad 0
    have h1 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
    rw [norm_zero, h1, zero_add, mul_one] at h0
    exact le_trans (norm_nonneg _) h0
  set g : ℝ → ℝ := fun t ↦ V (t • x)
  set h : ℝ → ℝ := fun t ↦ C_p * (t ^ (p + 1) * ‖x‖ ^ (p + 1) / (p + 1) + t * ‖x‖)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ⟪gradient V (t • x), x⟫ t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h2 : HasFDerivAt V (fderiv ℝ V (t • x)) (t • x) := (hV (t • x)).hasFDerivAt
    have h3 : HasDerivAt g (fderiv ℝ V (t • x) x) t := h2.comp_hasDerivAt t h1
    rwa [← inner_gradient_left] at h3
  have hh_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt h (C_p * (t ^ p * ‖x‖ ^ (p + 1) + ‖x‖)) t := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (p + 1)) ((p + 1) * t ^ p) t := by
      simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := p + 1)
    have hmul : HasDerivAt (fun s : ℝ ↦ s ^ (p + 1) * ‖x‖ ^ (p + 1) / (p + 1))
        (((p + 1) * t ^ p) * ‖x‖ ^ (p + 1) / (p + 1)) t :=
      (hrpow.mul_const _).div_const _
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖x‖) (1 * ‖x‖) t := (hasDerivAt_id t).mul_const ‖x‖
    have hsum := (hmul.add hlin).const_mul C_p
    have hp1 : p + 1 ≠ 0 := by linarith
    convert hsum using 1
    field_simp [hp1]
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := by
    have hcont1 : ContinuousOn (fun t : ℝ ↦ t ^ (p + 1)) (Set.Icc 0 1) :=
      ContinuousOn.rpow_const continuousOn_id (fun t _ ↦ Or.inr (by linarith))
    exact ((((hcont1.mul continuousOn_const).div_const _).add
      (continuousOn_id.mul continuousOn_const)).const_mul C_p)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |⟪gradient V (t • x), x⟫| ≤
      C_p * (t ^ p * ‖x‖ ^ (p + 1) + ‖x‖) := fun t ht ↦ by
    have hcs : |⟪gradient V (t • x), x⟫| ≤ ‖gradient V (t • x)‖ * ‖x‖ :=
      abs_real_inner_le_norm _ _
    have hgr : ‖gradient V (t • x)‖ ≤ C_p * (‖t • x‖ ^ p + 1) := hgrad (t • x)
    have hnorm : ‖t • x‖ ^ p = t ^ p * ‖x‖ ^ p := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, Real.mul_rpow ht.1.le (norm_nonneg x)]
    have hpow : ‖x‖ ^ p * ‖x‖ = ‖x‖ ^ (p + 1) := by
      by_cases hx : ‖x‖ = 0
      · rw [hx, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
      · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
        rw [Real.rpow_add hxpos, Real.rpow_one]
    calc |⟪gradient V (t • x), x⟫|
        ≤ ‖gradient V (t • x)‖ * ‖x‖ := hcs
      _ ≤ (C_p * (‖t • x‖ ^ p + 1)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hgr (norm_nonneg x)
      _ = C_p * (t ^ p * (‖x‖ ^ p * ‖x‖) + ‖x‖) := by rw [hnorm]; ring
      _ = C_p * (t ^ p * ‖x‖ ^ (p + 1) + ‖x‖) := by rw [hpow]
  have hupper : g 1 - g 0 ≤ h 1 - h 0 := by
    have hmono : MonotoneOn (fun t ↦ h t - g t) (Set.Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t ↦ C_p * (t ^ p * ‖x‖ ^ (p + 1) + ‖x‖) - ⟪gradient V (t • x), x⟫)
        (convex_Icc 0 1) (hh_cont.sub hg_cont) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Icc] at ht
        exact ((hh_deriv t ht.1).sub (hg_deriv t)).hasDerivWithinAt
      · rw [interior_Icc] at ht
        linarith [(abs_le.mp (hbound t ht)).2]
    have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    linarith
  have hlower : -(h 1 - h 0) ≤ g 1 - g 0 := by
    have hmono : MonotoneOn (fun t ↦ h t + g t) (Set.Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t ↦ C_p * (t ^ p * ‖x‖ ^ (p + 1) + ‖x‖) + ⟪gradient V (t • x), x⟫)
        (convex_Icc 0 1) (hh_cont.add hg_cont) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Icc] at ht
        exact ((hh_deriv t ht.1).add (hg_deriv t)).hasDerivWithinAt
      · rw [interior_Icc] at ht
        linarith [(abs_le.mp (hbound t ht)).1]
    have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    linarith
  have hg1 : g 1 = V x := by simp [g]
  have hg0 : g 0 = V 0 := by simp [g]
  have hh1 : h 1 = C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖) := by
    simp [h]
  have hh0 : h 0 = 0 := by
    simp [h, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  rw [hg1, hg0, hh1, hh0, sub_zero] at hupper hlower
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- A differentiable potential `V` with polynomial gradient growth is integrable under the
standard Gaussian measure on `EuclideanSpace ℝ (Fin d)`. -/
private lemma integrable_of_norm_gradient_le (hd : 0 < d) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Differentiable ℝ V) {C_p p : ℝ} (hp : 1 ≤ p)
    (hgrad : ∀ x, ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1)) :
    Integrable V (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p + 1))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_norm_rpow_stdGaussian hd (by linarith)
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa only [Real.rpow_one] using
      integrable_norm_rpow_stdGaussian hd (q := 1) (by linarith)
  have hdom : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        |V 0| + C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_const |V 0|).add (((h1.div_const (p + 1)).add h2).const_mul C_p)
  refine hdom.mono' hV.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsub := abs_sub_le_of_norm_gradient_le hV hp hgrad x
  calc |V x| = |(V x - V 0) + V 0| := by ring_nf
    _ ≤ |V x - V 0| + |V 0| := abs_add_le _ _
    _ ≤ |V 0| + C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖) := by linarith

/-- The standard Gaussian measure on `EuclideanSpace ℝ (Fin d)` has log-likelihood ratio
`-(d / 2) * log (2 * π) - ‖x‖ ^ 2 / 2 + V x` against the Gibbs measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (exp (-V x)))`. -/
private lemma llr_stdGaussian_withDensity_exp {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Continuous V) :
    let μ₀ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let πBar := volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Real.exp (-V x))
    μ₀ ≪ πBar ∧
      llr μ₀ πBar =ᵐ[μ₀] fun x ↦
        -((d : ℝ) / 2) * Real.log (2 * Real.pi) - ‖x‖ ^ 2 / 2 + V x := by
  intro μ₀ πBar
  have hμ₀_dens : μ₀ = volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Real.exp (-((d : ℝ) / 2) * Real.log (2 * Real.pi) - ‖x‖ ^ 2 / 2)) := by
    rw [show μ₀ = stdGaussian (EuclideanSpace ℝ (Fin d)) from rfl,
      TauCeti.Probability.stdGaussian_eq_withDensity]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ congrArg ENNReal.ofReal ?_)
    simp only [Fintype.card_fin, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      ← Real.exp_add]
    congr 1
    ring
  have hμ₀_ac_vol : μ₀ ≪ volume := by
    rw [hμ₀_dens]
    exact withDensity_absolutelyContinuous _ _
  have hvol_ac_πBar : (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪ πBar :=
    absolutelyContinuous_withDensity_ofReal (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ Real.exp_pos (-V x))
  have hμ₀_ac_πBar : μ₀ ≪ πBar := hμ₀_ac_vol.trans hvol_ac_πBar
  refine ⟨hμ₀_ac_πBar, ?_⟩
  have hchain := TauCeti.llr_add_llr hμ₀_ac_πBar hμ₀_ac_vol
  have hllr_μ₀_vol : llr μ₀ volume =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦
        -((d : ℝ) / 2) * Real.log (2 * Real.pi) - ‖x‖ ^ 2 / 2 := by
    rw [hμ₀_dens]
    exact TauCeti.llr_withDensity_exp (by fun_prop)
  have hllr_πBar_vol : llr πBar volume =ᵐ[volume] fun x ↦ -V x :=
    TauCeti.llr_withDensity_exp (hV.neg.measurable.aemeasurable)
  filter_upwards [hchain, hμ₀_ac_vol.ae_le hllr_μ₀_vol, hμ₀_ac_vol.ae_le hllr_πBar_vol]
    with x hx h1 h2
  simp only [Pi.add_apply] at hx
  linarith

/-- The expected squared norm of the standard Gaussian on `EuclideanSpace ℝ (Fin d)` equals `d`. -/
private lemma integral_norm_sq_stdGaussian (hd : 0 < d) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h := integral_norm_rpow_stdGaussian hd (q := 2) (by linarith)
  have h2 : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 : ℝ)) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 : ℕ) := by
    funext x
    exact Real.rpow_two ‖x‖
  rw [h2] at h
  rw [h, show (2 + (d : ℝ)) / 2 = (d : ℝ) / 2 + 1 by ring,
    Real.Gamma_add_one (by positivity), show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2)).ne']

/-- Under polynomial gradient growth on `V`, the KL divergence between the standard Gaussian
measure `stdGaussian (EuclideanSpace ℝ (Fin d))` and the Gibbs measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))` is finite. -/
theorem klDiv_stdGaussian_withDensity_exp_ne_top (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Differentiable ℝ V)
    {C_p p : ℝ} (hp : 1 ≤ p) (hgrad : ∀ x, ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1)) :
    klDiv (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (Real.exp (-V x))) ≠
      ⊤ := by
  obtain ⟨hac, hllr⟩ := llr_stdGaussian_withDensity_exp hV.continuous
  refine klDiv_ne_top hac ?_
  rw [integrable_congr hllr]
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      integrable_norm_rpow_stdGaussian hd (q := 2) (by linarith)
  have hV_int := integrable_of_norm_gradient_le hd hV hp hgrad
  exact ((integrable_const _).sub (hsq.div_const 2)).add hV_int

/-- Exact formula for the KL divergence between `stdGaussian (EuclideanSpace ℝ (Fin d))` and
the Gibbs probability measure `volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))`:
`(klDiv μ₀ πBar).toReal = (d / 2) * log (1 / (2 * π * e)) + ∫ x, V x ∂μ₀`. -/
theorem toReal_klDiv_stdGaussian_withDensity_exp (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Differentiable ℝ V)
    {C_p p : ℝ} (hp : 1 ≤ p) (hgrad : ∀ x, ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1))
    [IsProbabilityMeasure
      (volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (Real.exp (-V x)))] :
    (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-V x)))).toReal =
      (d : ℝ) / 2 * Real.log (1 / (2 * Real.pi * Real.exp 1)) +
        ∫ x : EuclideanSpace ℝ (Fin d), V x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨hac, hllr⟩ := llr_stdGaussian_withDensity_exp hV.continuous
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      integrable_norm_rpow_stdGaussian hd (q := 2) (by linarith)
  have hV_int := integrable_of_norm_gradient_le hd hV hp hgrad
  have hsub_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ -((d : ℝ) / 2) * Real.log (2 * Real.pi) - ‖x‖ ^ 2 / 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_const _).sub (hsq.div_const 2)
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
    integral_add hsub_int hV_int, integral_sub (integrable_const _) (hsq.div_const 2),
    integral_const, probReal_univ, one_smul, integral_div, integral_norm_sq_stdGaussian hd]
  have hlog : Real.log (1 / (2 * Real.pi * Real.exp 1)) = -(Real.log (2 * Real.pi) + 1) := by
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog]
  ring

/-- Upper bound on the initial KL divergence between `stdGaussian (EuclideanSpace ℝ (Fin d))`
and the Gibbs probability measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))` under the polynomial gradient
growth assumption `∀ x, ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1)` with `1 ≤ p`. -/
theorem toReal_klDiv_stdGaussian_le (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Differentiable ℝ V)
    {C_p p : ℝ} (hp : 1 ≤ p) (hgrad : ∀ x, ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1))
    [IsProbabilityMeasure
      (volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (Real.exp (-V x)))] :
    (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-V x)))).toReal ≤
      (d : ℝ) / 2 * Real.log (1 / (2 * Real.pi * Real.exp 1)) + V 0 +
        (C_p / (p + 1)) *
          (2 ^ ((p + 1) / 2) * Real.Gamma ((p + d + 1) / 2) / Real.Gamma ((d : ℝ) / 2) +
            (p + 1) * Real.sqrt 2 * Real.Gamma (((d : ℝ) + 1) / 2) /
              Real.Gamma ((d : ℝ) / 2)) := by
  rw [toReal_klDiv_stdGaussian_withDensity_exp hd hV hp hgrad]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hV_int := integrable_of_norm_gradient_le hd hV hp hgrad
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p + 1))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_norm_rpow_stdGaussian hd (by linarith)
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa only [Real.rpow_one] using
      integrable_norm_rpow_stdGaussian hd (q := 1) (by linarith)
  have hdom_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        V 0 + C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_const (V 0)).add (((h1.div_const (p + 1)).add h2).const_mul C_p)
  have hV_le : ∫ x : EuclideanSpace ℝ (Fin d), V x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∫ x : EuclideanSpace ℝ (Fin d), (V 0 + C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine integral_mono hV_int hdom_int fun x ↦ ?_
    have hsub := (abs_le.mp (abs_sub_le_of_norm_gradient_le hV hp hgrad x)).2
    linarith
  have hnorm1 : ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      Real.sqrt 2 * Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    have h := integral_norm_rpow_stdGaussian hd (q := 1) (by linarith)
    simpa only [Real.rpow_one, ← Real.sqrt_eq_rpow, add_comm (1 : ℝ) (d : ℝ)] using h
  have hnormp1 := integral_norm_rpow_add_one_stdGaussian hd (p := p) (by linarith)
  have hdom_eval :
      ∫ x : EuclideanSpace ℝ (Fin d), (V 0 + C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      V 0 + (C_p / (p + 1)) *
        (2 ^ ((p + 1) / 2) * Real.Gamma ((p + d + 1) / 2) / Real.Gamma ((d : ℝ) / 2) +
          (p + 1) * Real.sqrt 2 * Real.Gamma (((d : ℝ) + 1) / 2) /
            Real.Gamma ((d : ℝ) / 2)) := by
    have hmul_int : Integrable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      ((h1.div_const (p + 1)).add h2).const_mul C_p
    rw [integral_add (integrable_const _) hmul_int,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_add (h1.div_const (p + 1)) h2, integral_div, hnormp1, hnorm1]
    have hp1 : p + 1 ≠ 0 := by linarith
    field_simp [hp1]
  linarith

end InitialKL

/-! ### Explicit and asymptotic Stirling bounds for Gamma ratios -/

section StirlingGammaRatio

/-- Elementary logarithmic bound: for `a > 0` and `b ≥ 0`,
`(a + b) ^ (a + b - 1 / 2) / a ^ (a - 1 / 2) ≤ exp b * (a + b) ^ b`. -/
private lemma rpow_ratio_le_exp_mul {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a + b) ^ (a + b - 1 / 2) / a ^ (a - 1 / 2) ≤ Real.exp b * (a + b) ^ b := by
  have hab : 0 < a + b := by linarith
  have hsplit : (a + b) ^ (a + b - 1 / 2) = (a + b) ^ (a - 1 / 2) * (a + b) ^ b := by
    rw [← Real.rpow_add hab]
    congr 1
    ring
  rw [hsplit, mul_div_right_comm, ← Real.div_rpow hab.le ha.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hab.le b)
  rw [Real.rpow_def_of_pos (div_pos hab ha)]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log ((a + b) / a) ≤ b / a := by
    have h := Real.log_le_sub_one_of_pos (div_pos hab ha)
    have heq : (a + b) / a - 1 = b / a := by
      field_simp [ha.ne']
      ring
    linarith
  have hlog_nonneg : 0 ≤ Real.log ((a + b) / a) :=
    Real.log_nonneg ((one_le_div ha).mpr (by linarith))
  have h1 : Real.log ((a + b) / a) * (a - 1 / 2) ≤ Real.log ((a + b) / a) * a := by
    nlinarith
  have h2 : Real.log ((a + b) / a) * a ≤ b := by
    calc Real.log ((a + b) / a) * a
        ≤ (b / a) * a := mul_le_mul_of_nonneg_right hlog ha.le
      _ = b := div_mul_cancel₀ b ha.ne'
  linarith

/-- Elementary lower bound: for `a ≥ 1 / 2` and `b ≥ 0`,
`a ^ b ≤ (a + b) ^ (a + b - 1 / 2) / a ^ (a - 1 / 2)`. -/
private lemma rpow_le_rpow_ratio {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 0 ≤ b) :
    a ^ b ≤ (a + b) ^ (a + b - 1 / 2) / a ^ (a - 1 / 2) := by
  have ha_pos : 0 < a := by linarith
  have hab : 0 < a + b := by linarith
  have hsplit : (a + b) ^ (a + b - 1 / 2) = (a + b) ^ (a - 1 / 2) * (a + b) ^ b := by
    rw [← Real.rpow_add hab]
    congr 1
    ring
  rw [hsplit, mul_div_right_comm, ← Real.div_rpow hab.le ha_pos.le]
  have h1 : (1 : ℝ) ≤ ((a + b) / a) ^ (a - 1 / 2) :=
    Real.one_le_rpow ((one_le_div ha_pos).mpr (by linarith)) (by linarith)
  have h2 : a ^ b ≤ (a + b) ^ b := Real.rpow_le_rpow ha_pos.le (by linarith) hb
  calc a ^ b = 1 * a ^ b := (one_mul _).symm
    _ ≤ ((a + b) / a) ^ (a - 1 / 2) * (a + b) ^ b :=
        mul_le_mul h1 h2 (Real.rpow_nonneg ha_pos.le b) (by positivity)

/-- **Explicit non-asymptotic Stirling upper bound for Gamma ratios**: for every `q ≥ 0` and
every `d : ℕ` with `1 ≤ d`,
`Γ((q + d) / 2) / Γ(d / 2) ≤ exp (1 / 6) * ((1 + q) / 2) ^ (q / 2) * (d : ℝ) ^ (q / 2)`. -/
theorem gamma_ratio_le_mul_rpow {q : ℝ} (hq : 0 ≤ q) {d : ℕ} (hd : 1 ≤ d) :
    Real.Gamma ((q + d) / 2) / Real.Gamma ((d : ℝ) / 2) ≤
      Real.exp (1 / 6) * ((1 + q) / 2) ^ (q / 2) * (d : ℝ) ^ (q / 2) := by
  have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set a : ℝ := (d : ℝ) / 2
  set b : ℝ := q / 2
  have ha : 1 / 2 ≤ a := by simp only [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hb : 0 ≤ b := by positivity
  have hab : 0 < a + b := by linarith
  have hsum : (q + (d : ℝ)) / 2 = a + b := by simp only [a, b]; ring
  rw [hsum]
  have hup := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hab
  have hlo := Real.sqrt_two_pi_mul_rpow_lt_Gamma ha_pos
  have hlo_pos : 0 < Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a) := by positivity
  have hdiv : Real.Gamma (a + b) / Real.Gamma a ≤
      (Real.sqrt (2 * Real.pi) * (a + b) ^ (a + b - 1 / 2) * Real.exp (-(a + b)) *
        Real.exp (1 / (12 * (a + b)))) /
      (Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a)) :=
    div_le_div₀ (by positivity) hup.le hlo_pos hlo.le
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_ne : Real.exp (-a) ≠ 0 := (Real.exp_pos _).ne'
  have hrpow_ne : a ^ (a - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
  have hsimp :
      (Real.sqrt (2 * Real.pi) * (a + b) ^ (a + b - 1 / 2) * Real.exp (-(a + b)) *
        Real.exp (1 / (12 * (a + b)))) /
      (Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a)) =
      ((a + b) ^ (a + b - 1 / 2) / a ^ (a - 1 / 2)) *
        Real.exp (-b) * Real.exp (1 / (12 * (a + b))) := by
    have hexp_split : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    field_simp [hsqrt_ne, hexp_ne, hrpow_ne]
  rw [hsimp] at hdiv
  have hrat := rpow_ratio_le_exp_mul ha_pos hb
  have hexp_b : Real.exp b * Real.exp (-b) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h12 : Real.exp (1 / (12 * (a + b))) ≤ Real.exp (1 / 6) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hab_le : a + b ≤ ((1 + q) / 2) * (d : ℝ) := by
    simp only [a, b]
    nlinarith
  have hpow_le : (a + b) ^ b ≤ ((1 + q) / 2) ^ b * (d : ℝ) ^ b := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow hab.le hab_le hb
  calc Real.Gamma (a + b) / Real.Gamma a
      ≤ ((a + b) ^ (a + b - 1 / 2) / a ^ (a - 1 / 2)) *
          Real.exp (-b) * Real.exp (1 / (12 * (a + b))) := hdiv
    _ ≤ (Real.exp b * (a + b) ^ b) * Real.exp (-b) * Real.exp (1 / 6) := by
        gcongr
    _ = Real.exp (1 / 6) * (a + b) ^ b := by
        calc (Real.exp b * (a + b) ^ b) * Real.exp (-b) * Real.exp (1 / 6)
            = (Real.exp b * Real.exp (-b)) * Real.exp (1 / 6) * (a + b) ^ b := by ring
          _ = Real.exp (1 / 6) * (a + b) ^ b := by rw [hexp_b, one_mul]
    _ ≤ Real.exp (1 / 6) * (((1 + q) / 2) ^ b * (d : ℝ) ^ b) := by
        gcongr
    _ = Real.exp (1 / 6) * ((1 + q) / 2) ^ (q / 2) * (d : ℝ) ^ (q / 2) := by
        simp only [b]; ring

/-- **Explicit non-asymptotic Stirling lower bound for Gamma ratios**: for every `q ≥ 0` and
every `d : ℕ` with `1 ≤ d`,
`exp (-(q / 2 + 1 / 6)) * (1 / 2) ^ (q / 2) * (d : ℝ) ^ (q / 2) ≤ Γ((q + d) / 2) / Γ(d / 2)`. -/
theorem mul_rpow_le_gamma_ratio {q : ℝ} (hq : 0 ≤ q) {d : ℕ} (hd : 1 ≤ d) :
    Real.exp (-(q / 2 + 1 / 6)) * (1 / 2 : ℝ) ^ (q / 2) * (d : ℝ) ^ (q / 2) ≤
      Real.Gamma ((q + d) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set a : ℝ := (d : ℝ) / 2
  set b : ℝ := q / 2
  have ha : 1 / 2 ≤ a := by simp only [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hb : 0 ≤ b := by positivity
  have hab : 0 < a + b := by linarith
  have hsum : (q + (d : ℝ)) / 2 = a + b := by simp only [a, b]; ring
  rw [hsum]
  have hlo := Real.sqrt_two_pi_mul_rpow_lt_Gamma hab
  have hup := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ha_pos
  have hdiv :
      (Real.sqrt (2 * Real.pi) * (a + b) ^ (a + b - 1 / 2) * Real.exp (-(a + b))) /
      (Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a) * Real.exp (1 / (12 * a))) ≤
      Real.Gamma (a + b) / Real.Gamma a :=
    div_le_div₀ (Real.Gamma_pos_of_pos hab).le hlo.le (Real.Gamma_pos_of_pos ha_pos) hup.le
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_ne : Real.exp (-a) ≠ 0 := (Real.exp_pos _).ne'
  have hrpow_ne : a ^ (a - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
  have hexp12_ne : Real.exp (1 / (12 * a)) ≠ 0 := (Real.exp_pos _).ne'
  have hsimp :
      (Real.sqrt (2 * Real.pi) * (a + b) ^ (a + b - 1 / 2) * Real.exp (-(a + b))) /
      (Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a) * Real.exp (1 / (12 * a))) =
      ((a + b) ^ (a + b - 1 / 2) / a ^ (a - 1 / 2)) *
        Real.exp (-(b + 1 / (12 * a))) := by
    have hexp_split : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_comb : Real.exp (-b) / Real.exp (1 / (12 * a)) =
        Real.exp (-(b + 1 / (12 * a))) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hexp_split]
    calc (Real.sqrt (2 * Real.pi) * (a + b) ^ (a + b - 1 / 2) * (Real.exp (-a) * Real.exp (-b))) /
          (Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a) * Real.exp (1 / (12 * a)))
        = ((a + b) ^ (a + b - 1 / 2) / a ^ (a - 1 / 2)) *
            (Real.exp (-b) / Real.exp (1 / (12 * a))) := by
          field_simp [hsqrt_ne, hexp_ne, hrpow_ne, hexp12_ne]
      _ = ((a + b) ^ (a + b - 1 / 2) / a ^ (a - 1 / 2)) *
            Real.exp (-(b + 1 / (12 * a))) := by rw [hexp_comb]
  rw [hsimp] at hdiv
  have hrat := rpow_le_rpow_ratio ha hb
  have h12 : Real.exp (-(b + 1 / 6)) ≤ Real.exp (-(b + 1 / (12 * a))) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : 1 / (12 * a) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
      linarith
    linarith
  have ha_rpow : a ^ b = (1 / 2 : ℝ) ^ b * (d : ℝ) ^ b := by
    rw [show a = (1 / 2 : ℝ) * (d : ℝ) by simp only [a]; ring,
      Real.mul_rpow (by norm_num) (by positivity)]
  calc Real.exp (-(q / 2 + 1 / 6)) * (1 / 2 : ℝ) ^ (q / 2) * (d : ℝ) ^ (q / 2)
      = a ^ b * Real.exp (-(b + 1 / 6)) := by
        rw [ha_rpow]; simp only [b]; ring
    _ ≤ ((a + b) ^ (a + b - 1 / 2) / a ^ (a - 1 / 2)) * Real.exp (-(b + 1 / (12 * a))) := by
        exact mul_le_mul hrat h12 (Real.exp_pos _).le (by positivity)
    _ ≤ Real.Gamma (a + b) / Real.Gamma a := hdiv

/-- **Asymptotic Theta estimate for Gamma ratios**: for every `q ≥ 0`,
`Γ((q + d) / 2) / Γ(d / 2) =Θ[atTop] d ^ (q / 2)` as `d → ∞`. -/
theorem isTheta_gamma_ratio {q : ℝ} (hq : 0 ≤ q) :
    (fun d : ℕ ↦ Real.Gamma ((q + d) / 2) / Real.Gamma ((d : ℝ) / 2)) =Θ[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ (q / 2)) := by
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound (Real.exp (1 / 6) * ((1 + q) / 2) ^ (q / 2)) ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hnum_pos : 0 < Real.Gamma ((q + d) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hden_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [Real.norm_of_nonneg (div_nonneg hnum_pos.le hden_pos.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
    exact gamma_ratio_le_mul_rpow hq hd
  · set c : ℝ := Real.exp (-(q / 2 + 1 / 6)) * (1 / 2 : ℝ) ^ (q / 2)
    have hc : 0 < c := by positivity
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hnum_pos : 0 < Real.Gamma ((q + d) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hden_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _),
      Real.norm_of_nonneg (div_nonneg hnum_pos.le hden_pos.le),
      inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact mul_rpow_le_gamma_ratio hq hd

/-- **Squared Gamma-ratio dimension scaling**: for every `1 ≤ p`,
`(Γ((p + d + 1) / 2) / Γ(d / 2)) ^ 2 =Θ[atTop] d ^ (p + 1)` as `d → ∞`. -/
theorem isTheta_gamma_ratio_sq_add_one {p : ℝ} (hp : 1 ≤ p) :
    (fun d : ℕ ↦ (Real.Gamma ((p + d + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) ^ 2) =Θ[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ (p + 1)) := by
  have h1 := (isTheta_gamma_ratio (q := p + 1) (by linarith)).pow 2
  have hlhs : (fun d : ℕ ↦ (Real.Gamma ((p + d + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) ^ 2) =
      (fun d : ℕ ↦ (Real.Gamma ((p + 1 + d) / 2) / Real.Gamma ((d : ℝ) / 2)) ^ 2) := by
    funext d
    congr 2
    ring_nf
  have hrhs : (fun d : ℕ ↦ ((d : ℝ) ^ ((p + 1) / 2)) ^ 2) =ᶠ[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ (p + 1)) := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_nonneg]
    congr 1
    norm_num
  rw [hlhs]
  exact ⟨h1.1.congr' EventuallyEq.rfl hrhs, h1.2.congr' hrhs EventuallyEq.rfl⟩

end StirlingGammaRatio

end Papers.arxiv_2206_09709

end
