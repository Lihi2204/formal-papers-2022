

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy, Antonio J. Ureña, "An
   antimaximum principle for periodic solutions of a forced oscillator", arXiv:2201.09272,
   https://arxiv.org/abs/2201.09272, DOI: https://doi.org/10.1142/S0219199722500419. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2201_09272.OscillatorODE
public import Papers.arxiv_2201_09272.PiecewiseCounterexample

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Higher Eigenvalues and Failure of the Antimaximum Principle for $\omega \ge 3$

This module completes the formalization of Section 4 (`\label{sec4}`) of Alain Albouy and
Antonio J. Ureña, *An antimaximum principle for periodic solutions of a forced oscillator*
(`arXiv:2201.09272`), establishing:

1. **Smooth mollification and Proposition 2 (`\label{prop2}`)**: regularizing
   `piecewiseCounterexample` by convolution with a symmetric smooth bump `mollifierKernel` produces
   for every integer $\omega \ge 3$ a $C^\infty$ $2\pi$-periodic strictly positive nonresonant
   forcing `mollifiedForcing` whose forced oscillator equation $u'' + \omega^2 u = h$ admits no
   everywhere-positive (or everywhere-nonnegative) $C^2$ solution
   (`Oscillator.exists_smooth_pos_nonresonant_no_pos_solution`).
2. **Subharmonic nonresonance for $\omega = 3$**: inheriting evenness and symmetry about $\pi/2$
   yields nonresonance at frequency $1$ simultaneously
   (`Oscillator.mollifiedForcing_three_subharmonic_nonresonant`,
   `Oscillator.exists_smooth_pos_nonresonant_subharmonic_three`).
3. **Explicit trigonometric polynomial counterexample for $\omega = 3$**:
   $u_*(\theta) = 1 - 2\cos(2\theta) - \cos(4\theta)$ and $h = u_*'' + 9 u_* = 9 - 10\cos(2\theta) +
   7\cos(4\theta)$ (`Oscillator.trigPolyCounterexampleU`, `Oscillator.trigPolyCounterexampleH`).

## Main declarations

* `Oscillator.symmetricBump`, `Oscillator.mollifierKernel`, `Oscillator.mollifierKernel_def`,
  `Oscillator.contDiff_mollifierKernel`, `Oscillator.mollifierKernel_nonneg`,
  `Oscillator.hasCompactSupport_mollifierKernel`, `Oscillator.integral_mollifierKernel`,
  `Oscillator.mollifierKernel_neg`.
* `Oscillator.mollifiedCounterexample`, `Oscillator.mollifiedForcing`,
  `Oscillator.contDiff_mollifiedCounterexample`, `Oscillator.contDiff_mollifiedForcing`,
  `Oscillator.periodic_mollifiedCounterexample`, `Oscillator.periodic_mollifiedForcing`,
  `Oscillator.mollifiedForcing_eq_convolution`, `Oscillator.half_sq_le_mollifiedForcing`,
  `Oscillator.mollifiedForcing_pos`, `Oscillator.mollifiedCounterexample_zero_lt_zero`,
  `Oscillator.mollifiedCounterexample_three_pi_div_lt_zero`,
  `Oscillator.mollifiedForcing_nonresonant`,
  `Oscillator.sum_at_zero_three_pi_div_eq_of_ode`,
  `Oscillator.no_nonneg_solution_mollifiedForcing`,
  `Oscillator.no_pos_solution_mollifiedForcing`,
  `Oscillator.exists_smooth_pos_nonresonant_no_pos_solution`.
* `Oscillator.mollifiedCounterexample_neg`, `Oscillator.mollifiedForcing_neg`,
  `Oscillator.mollifiedCounterexample_three_pi_div_two_symm`,
  `Oscillator.mollifiedForcing_three_pi_div_two_symm`,
  `Oscillator.mollifiedForcing_three_subharmonic_nonresonant`,
  `Oscillator.exists_smooth_pos_nonresonant_subharmonic_three`.
* `Oscillator.trigPolyCounterexampleU`, `Oscillator.trigPolyCounterexampleH`,
  `Oscillator.trigPolyCounterexampleH_eq`, `Oscillator.contDiff_trigPolyCounterexampleU`,
  `Oscillator.contDiff_trigPolyCounterexampleH`, `Oscillator.periodic_trigPolyCounterexampleU`,
  `Oscillator.periodic_trigPolyCounterexampleH`,
  `Oscillator.three_div_fourteen_le_trigPolyCounterexampleH`,
  `Oscillator.trigPolyCounterexampleH_pos`,
  `Oscillator.trigPolyCounterexampleH_nonresonant_three`,
  `Oscillator.trigPolyCounterexampleH_nonresonant_one`,
  `Oscillator.trigPolyCounterexampleH_no_nonneg_solution`,
  `Oscillator.trigPolyCounterexampleH_no_pos_solution`.

## Source correspondence

Corresponds to Section 4 (`\label{sec4}`, `\label{h}`, `\label{prop2}`, and Final Remarks 1–2,
lines 305–307) of `main.tex` (`arXiv:2201.09272`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_09272.Oscillator

open MeasureTheory Set Filter Function
open scoped Convolution NNReal Topology

/-! ### 1. Smooth mollification and Proposition 2 (`\label{prop2}`) -/

private lemma hasDerivAt_convolution_of_ac {φ u : ℝ → ℝ}
    (hφ_cs : HasCompactSupport φ) (hφ_c1 : ContDiff ℝ 1 φ)
    (hu : ∀ a b : ℝ, AbsolutelyContinuousOnInterval u a b) (x : ℝ) :
    HasDerivAt (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv u) x) x := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun y ↦ by
    have hc := (hu (y - 1) (y + 1)).continuousOn
    rw [uIcc_of_le (by linarith)] at hc
    exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hderiv_left : HasDerivAt (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ((deriv φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) x :=
    hφ_cs.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c1
      hu_cont.locallyIntegrable x
  suffices heq : (deriv φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv u) x by
    rwa [heq] at hderiv_left
  obtain ⟨R, hR_sub⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + |x| + 1
  have hM_pos : 0 < M := by positivity
  have hle_M : -M ≤ M := by linarith
  have hφ_out : ∀ z : ℝ, z ∉ Ioo (-M) M → φ (x - z) = 0 ∧ deriv φ (x - z) = 0 := by
    intro z hz
    have hxz_gt : R < |x - z| := by
      have hRM : R ≤ max R 0 := le_max_left R 0
      by_contra! hle
      rw [abs_le] at hle
      exact hz ⟨by dsimp [M]; linarith [neg_le_abs x], by dsimp [M]; linarith [le_abs_self x]⟩
    have hnot_tsupp : x - z ∉ tsupport φ := fun hmem ↦ by
      have hc := hR_sub hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hc
      linarith
    exact ⟨image_eq_zero_of_notMem_tsupport hnot_tsupp, deriv_of_notMem_tsupport hnot_tsupp⟩
  let ψ : ℝ → ℝ := fun z ↦ φ (x - z)
  have hψ_c1 : ContDiff ℝ 1 ψ := hφ_c1.comp (contDiff_const.sub contDiff_id)
  have hψ_deriv : ∀ z : ℝ, deriv ψ z = -deriv φ (x - z) := fun z ↦ by
    have hd := ((hφ_c1.differentiable one_ne_zero (x - z)).hasDerivAt.comp_const_sub x z)
    exact hd.deriv
  have hibp := (hψ_c1.contDiffOn.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul
    (hu (-M) M)
  have hψ_negM : ψ (-M) = 0 := (hφ_out (-M) (fun h ↦ lt_irrefl _ h.1)).1
  have hψ_posM : ψ M = 0 := (hφ_out M (fun h ↦ lt_irrefl _ h.2)).1
  rw [hψ_negM, hψ_posM, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hlhs : (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv u) x =
      ∫ z in (-M)..M, ψ z * deriv u z := by
    rw [convolution_eq_swap, intervalIntegral.integral_of_le hle_M, integral_Ioc_eq_integral_Ioo]
    have hswap : (∫ t : ℝ, (ContinuousLinearMap.lsmul ℝ ℝ) (φ (x - t)) (deriv u t)) =
        ∫ z : ℝ, ψ z * deriv u z :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by simp [ψ])
    rw [hswap]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [ψ, (hφ_out z hz).1]).symm
  have hrhs : (deriv φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      -∫ z in (-M)..M, deriv ψ z * u z := by
    rw [convolution_eq_swap, intervalIntegral.integral_of_le hle_M, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ z in Ioo (-M) M, deriv ψ z * u z =
        -∫ z in Ioo (-M) M, deriv φ (x - z) * u z := by
      simp_rw [hψ_deriv, neg_mul, integral_neg]
    rw [hcongr, neg_neg]
    have hswap : (∫ t : ℝ, (ContinuousLinearMap.lsmul ℝ ℝ) (deriv φ (x - t)) (u t)) =
        ∫ z : ℝ, deriv φ (x - z) * u z :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by simp)
    rw [hswap]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [(hφ_out z hz).2]).symm
  linarith [hibp, hlhs, hrhs]

/-- Smooth symmetric bump centered at $0$ with outer radius $\varepsilon$ when $\varepsilon > 0$. -/
def symmetricBump (ε : ℝ) : ContDiffBump (0 : ℝ) :=
  if hε : 0 < ε then ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  else ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Definitional formula for `Oscillator.symmetricBump`. -/
theorem symmetricBump_def (ε : ℝ) :
    symmetricBump ε = if hε : 0 < ε then ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
      else ⟨1, 2, zero_lt_one, one_lt_two⟩ := rfl

private lemma rOut_symmetricBump {ε : ℝ} (hε : 0 < ε) : (symmetricBump ε).rOut = ε := by
  simp [symmetricBump_def, hε]

/-- Unit-mass smooth even compactly supported mollifier kernel $\varphi_\varepsilon$. -/
def mollifierKernel (ε : ℝ) : ℝ → ℝ := (symmetricBump ε).normed volume

/-- Definitional formula for `Oscillator.mollifierKernel`. -/
theorem mollifierKernel_def (ε : ℝ) :
    mollifierKernel ε = (symmetricBump ε).normed volume := rfl

/-- `mollifierKernel ε` is $C^\infty$ for every $\varepsilon$. -/
theorem contDiff_mollifierKernel (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifierKernel ε) :=
  (symmetricBump ε).contDiff_normed

/-- `mollifierKernel ε` is nonnegative. -/
theorem mollifierKernel_nonneg (ε x : ℝ) : 0 ≤ mollifierKernel ε x :=
  (symmetricBump ε).nonneg_normed x

/-- `mollifierKernel ε` has compact support. -/
theorem hasCompactSupport_mollifierKernel (ε : ℝ) : HasCompactSupport (mollifierKernel ε) :=
  (symmetricBump ε).hasCompactSupport_normed

/-- `mollifierKernel ε` has unit integral $\int_{\mathbb{R}} \varphi_\varepsilon = 1$. -/
theorem integral_mollifierKernel (ε : ℝ) : ∫ x : ℝ, mollifierKernel ε x = 1 :=
  (symmetricBump ε).integral_normed

/-- `mollifierKernel ε` is even: $\varphi_\varepsilon(-x) = \varphi_\varepsilon(x)$. -/
theorem mollifierKernel_neg (ε x : ℝ) : mollifierKernel ε (-x) = mollifierKernel ε x :=
  (symmetricBump ε).normed_neg x

private lemma mollifierKernel_eq_zero_of_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    mollifierKernel ε x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (mollifierKernel ε) := hne
  rw [mollifierKernel_def, (symmetricBump ε).support_normed_eq, Metric.mem_ball, dist_zero_right,
    Real.norm_eq_abs, rOut_symmetricBump hε] at hmem
  linarith

/-- Mollified counterexample profile $u_\varepsilon = \varphi_\varepsilon * u_*$. -/
def mollifiedCounterexample (ω ε : ℝ) : ℝ → ℝ :=
  mollifierKernel ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] piecewiseCounterexample ω

/-- Definitional formula for `Oscillator.mollifiedCounterexample`. -/
theorem mollifiedCounterexample_def (ω ε : ℝ) :
    mollifiedCounterexample ω ε =
      mollifierKernel ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] piecewiseCounterexample ω := rfl

/-- Mollified forcing term $h_\varepsilon = u_\varepsilon'' + \omega^2 u_\varepsilon$. -/
def mollifiedForcing (ω ε θ : ℝ) : ℝ :=
  deriv (deriv (mollifiedCounterexample ω ε)) θ + ω ^ 2 * mollifiedCounterexample ω ε θ

/-- Definitional formula for `Oscillator.mollifiedForcing`. -/
theorem mollifiedForcing_def (ω ε : ℝ) :
    mollifiedForcing ω ε =
      fun θ ↦ deriv (deriv (mollifiedCounterexample ω ε)) θ +
        ω ^ 2 * mollifiedCounterexample ω ε θ := rfl

/-- `mollifiedCounterexample ω ε` is $C^\infty$. -/
theorem contDiff_mollifiedCounterexample {ω : ℤ} (hω : 3 ≤ ω) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedCounterexample ω ε) :=
  (hasCompactSupport_mollifierKernel ε).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (contDiff_mollifierKernel ε)
    ((contDiff_one_piecewiseCounterexample hω).continuous.locallyIntegrable)

/-- `mollifiedForcing ω ε` is $C^\infty$. -/
theorem contDiff_mollifiedForcing {ω : ℤ} (hω : 3 ≤ ω) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedForcing ω ε) := by
  have hu := contDiff_mollifiedCounterexample hω ε
  have hd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv (mollifiedCounterexample ω ε)) :=
    (contDiff_infty_iff_deriv.mp hu).2
  have hd2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (mollifiedCounterexample ω ε))) :=
    (contDiff_infty_iff_deriv.mp hd1).2
  rw [mollifiedForcing_def]
  exact hd2.add (contDiff_const.mul hu)

private lemma periodic_convolution_left {φ u : ℝ → ℝ} {T : ℝ}
    (hu : Function.Periodic u T) :
    Function.Periodic (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) T := fun θ ↦ by
  simp only [convolution_lsmul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [show θ + T - y = (θ - y) + T by ring, hu (θ - y)]

/-- `mollifiedCounterexample ω ε` is $2\pi$-periodic. -/
theorem periodic_mollifiedCounterexample (ω ε : ℝ) :
    Function.Periodic (mollifiedCounterexample ω ε) (2 * Real.pi) :=
  periodic_convolution_left (periodic_piecewiseCounterexample ω)

/-- `mollifiedForcing ω ε` is $2\pi$-periodic. -/
theorem periodic_mollifiedForcing (ω ε : ℝ) :
    Function.Periodic (mollifiedForcing ω ε) (2 * Real.pi) := by
  have hp1 := periodic_deriv (periodic_mollifiedCounterexample ω ε)
  have hp2 := periodic_deriv hp1
  intro θ
  simp only [mollifiedForcing_def, hp2 θ, periodic_mollifiedCounterexample ω ε θ]

private lemma integrable_mollifierKernel_mul_secondDeriv {ω : ℤ} (ε θ : ℝ) :
    Integrable (fun y ↦ mollifierKernel ε y * piecewiseCounterexampleSecondDeriv ω (θ - y))
      volume := by
  refine ((symmetricBump ε).integrable_normed.mul_const ((ω : ℝ) ^ 2)).mono' ?_ ?_
  · exact (contDiff_mollifierKernel ε).continuous.aestronglyMeasurable.mul
      ((measurable_piecewiseCounterexampleSecondDeriv ω).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifierKernel_nonneg ε y)]
    exact mul_le_mul_of_nonneg_left (abs_piecewiseCounterexampleSecondDeriv_le ω (θ - y))
      (mollifierKernel_nonneg ε y)

/-- Convolution representation of `mollifiedForcing ω ε`:
$h_\varepsilon = \varphi_\varepsilon * (g + \omega^2 u_*)$, where $g$ is the a.e. second
derivative `piecewiseCounterexampleSecondDeriv ω`. -/
theorem mollifiedForcing_eq_convolution {ω : ℤ} (hω : 3 ≤ ω) (ε θ : ℝ) :
    mollifiedForcing ω ε θ =
      (mollifierKernel ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun x ↦ piecewiseCounterexampleSecondDeriv ω x +
          (ω : ℝ) ^ 2 * piecewiseCounterexample ω x)) θ := by
  have hφ_cs := hasCompactSupport_mollifierKernel ε
  have hφ_c1 : ContDiff ℝ 1 (mollifierKernel ε) :=
    (contDiff_mollifierKernel ε).of_le (WithTop.coe_le_coe.mpr le_top)
  have hu_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (piecewiseCounterexample ω) a b :=
    fun a b ↦ (contDiff_one_piecewiseCounterexample hω).contDiffOn.absolutelyContinuousOnInterval
  have hdu_ac : ∀ a b : ℝ,
      AbsolutelyContinuousOnInterval (deriv (piecewiseCounterexample ω)) a b :=
    absolutelyContinuousOnInterval_deriv_piecewiseCounterexample hω
  have h1 : deriv (mollifiedCounterexample ω ε) =
      mollifierKernel ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        deriv (piecewiseCounterexample ω) :=
    funext fun x ↦ (hasDerivAt_convolution_of_ac hφ_cs hφ_c1 hu_ac x).deriv
  have h2 : deriv (deriv (mollifiedCounterexample ω ε)) θ =
      (mollifierKernel ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        deriv (deriv (piecewiseCounterexample ω))) θ := by
    rw [h1]
    exact (hasDerivAt_convolution_of_ac hφ_cs hφ_c1 hdu_ac θ).deriv
  have h3 : (mollifierKernel ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      deriv (deriv (piecewiseCounterexample ω))) θ =
      (mollifierKernel ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        piecewiseCounterexampleSecondDeriv ω) θ := by
    simp only [convolution_lsmul]
    refine integral_congr_ae ?_
    have hae := (volume.measurePreserving_sub_left θ).quasiMeasurePreserving.ae
      (ae_deriv_deriv_piecewiseCounterexample hω)
    filter_upwards [hae] with y hy
    rw [hy]
  have hint_g := integrable_mollifierKernel_mul_secondDeriv (ω := ω) ε θ
  have hint_u : Integrable (fun y ↦ mollifierKernel ε y *
      ((ω : ℝ) ^ 2 * piecewiseCounterexample ω (θ - y))) volume := by
    have hcont := (contDiff_one_piecewiseCounterexample hω).continuous
    have hbase := (hφ_cs.convolutionExists_left (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_mollifierKernel ε).continuous hcont.locallyIntegrable θ).integrable
    simpa [mul_left_comm, mul_comm, mul_assoc] using hbase.const_mul ((ω : ℝ) ^ 2)
  rw [mollifiedForcing_def]
  dsimp only
  rw [h2, h3, mollifiedCounterexample_def, convolution_lsmul, convolution_lsmul, convolution_lsmul]
  simp only [smul_eq_mul]
  have hcmul : (ω : ℝ) ^ 2 * ∫ y : ℝ, mollifierKernel ε y * piecewiseCounterexample ω (θ - y) =
      ∫ y : ℝ, mollifierKernel ε y * ((ω : ℝ) ^ 2 * piecewiseCounterexample ω (θ - y)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [hcmul, ← integral_add hint_g hint_u]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)

/-- Uniform positivity lower bound $h_\varepsilon(\theta) \ge \omega^2 / 2 > 0$. -/
theorem half_sq_le_mollifiedForcing {ω : ℤ} (hω : 3 ≤ ω) (ε θ : ℝ) :
    (ω : ℝ) ^ 2 / 2 ≤ mollifiedForcing ω ε θ := by
  rw [mollifiedForcing_eq_convolution hω ε θ, convolution_lsmul]
  have hint_const : Integrable (fun y : ℝ ↦ mollifierKernel ε y * ((ω : ℝ) ^ 2 / 2)) volume :=
    (symmetricBump ε).integrable_normed.mul_const _
  have hint_rhs : Integrable (fun y : ℝ ↦ mollifierKernel ε y *
      (piecewiseCounterexampleSecondDeriv ω (θ - y) +
        (ω : ℝ) ^ 2 * piecewiseCounterexample ω (θ - y))) volume := by
    have hint_g := integrable_mollifierKernel_mul_secondDeriv (ω := ω) ε θ
    have hcont := (contDiff_one_piecewiseCounterexample hω).continuous
    have hint_u : Integrable (fun y ↦ mollifierKernel ε y *
        ((ω : ℝ) ^ 2 * piecewiseCounterexample ω (θ - y))) volume := by
      have hbase := ((hasCompactSupport_mollifierKernel ε).convolutionExists_left (μ := volume)
        (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_mollifierKernel ε).continuous
        hcont.locallyIntegrable θ).integrable
      simpa [mul_left_comm, mul_comm, mul_assoc] using hbase.const_mul ((ω : ℝ) ^ 2)
    exact (hint_g.add hint_u).congr (Eventually.of_forall fun y ↦ by
      dsimp only [Pi.add_apply]; ring)
  have hconst_val : ∫ y : ℝ, mollifierKernel ε y * ((ω : ℝ) ^ 2 / 2) = (ω : ℝ) ^ 2 / 2 := by
    rw [integral_mul_const, integral_mollifierKernel, one_mul]
  rw [← hconst_val]
  refine integral_mono hint_const hint_rhs fun y ↦ ?_
  dsimp only
  exact mul_le_mul_of_nonneg_left (half_sq_le_piecewiseCounterexampleSecondDeriv_add_sq_mul hω _)
    (mollifierKernel_nonneg ε y)

/-- Strict positivity $h_\varepsilon(\theta) > 0$ everywhere for all $\varepsilon$. -/
theorem mollifiedForcing_pos {ω : ℤ} (hω : 3 ≤ ω) (ε θ : ℝ) :
    0 < mollifiedForcing ω ε θ := by
  have hωpos : (0 : ℝ) < ω := by positivity
  exact lt_of_lt_of_le (by positivity) (half_sq_le_mollifiedForcing hω ε θ)

private lemma half_sub_sqrt_three_div_two_neg : 1 / 2 - Real.sqrt 3 / 2 < 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

private lemma neg_bound_of_mollifier_ball {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ)
    (hf_cont : Continuous f)
    (hf_le : ∀ y : ℝ, |y| < ε → f y ≤ 1 / 2 - Real.sqrt 3 / 2) :
    ∫ y : ℝ, mollifierKernel ε y * f y < 0 := by
  have hint_const : Integrable (fun y : ℝ ↦ mollifierKernel ε y * (1 / 2 - Real.sqrt 3 / 2))
      volume := (symmetricBump ε).integrable_normed.mul_const _
  have hint_lhs : Integrable (fun y : ℝ ↦ mollifierKernel ε y * f y) volume :=
    ((contDiff_mollifierKernel ε).continuous.mul hf_cont).integrable_of_hasCompactSupport
      ((hasCompactSupport_mollifierKernel ε).mul_right)
  have hmono : ∫ y : ℝ, mollifierKernel ε y * f y ≤
      ∫ y : ℝ, mollifierKernel ε y * (1 / 2 - Real.sqrt 3 / 2) := by
    refine integral_mono hint_lhs hint_const fun y ↦ ?_
    by_cases hy : |y| < ε
    · exact mul_le_mul_of_nonneg_left (hf_le y hy) (mollifierKernel_nonneg ε y)
    · push Not at hy
      rw [mollifierKernel_eq_zero_of_le hε hy, zero_mul, zero_mul]
  have hval : ∫ y : ℝ, mollifierKernel ε y * (1 / 2 - Real.sqrt 3 / 2) =
      1 / 2 - Real.sqrt 3 / 2 := by
    rw [integral_mul_const, integral_mollifierKernel, one_mul]
  linarith [hmono, hval, half_sub_sqrt_three_div_two_neg]

private lemma half_sub_cos_le_of_abs_le {ω : ℤ} (hω : 3 ≤ ω) {y : ℝ}
    (hy : |y| ≤ Real.pi / (6 * ω)) :
    1 / 2 - Real.cos ((ω : ℝ) * y) ≤ 1 / 2 - Real.sqrt 3 / 2 := by
  have hωpos : (0 : ℝ) < ω := by positivity
  have harg : |(ω : ℝ) * y| ≤ Real.pi / 6 := by
    rw [abs_mul, abs_of_pos hωpos]
    calc
      (ω : ℝ) * |y| ≤ (ω : ℝ) * (Real.pi / (6 * ω)) :=
        mul_le_mul_of_nonneg_left hy hωpos.le
      _ = Real.pi / 6 := by field_simp [hωpos.ne']
  have hcos_le : Real.sqrt 3 / 2 ≤ Real.cos ((ω : ℝ) * y) := by
    rw [← Real.cos_pi_div_six, ← Real.cos_abs ((ω : ℝ) * y)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
  linarith

/-- For $0 < \varepsilon \le \pi / (6\omega)$, `mollifiedCounterexample ω ε 0 < 0`. -/
theorem mollifiedCounterexample_zero_lt_zero {ω : ℤ} (hω : 3 ≤ ω) {ε : ℝ} (hε : 0 < ε)
    (hεle : ε ≤ Real.pi / (6 * ω)) :
    mollifiedCounterexample ω ε 0 < 0 := by
  have hωpos : (0 : ℝ) < ω := by positivity
  have hω3 : (3 : ℝ) ≤ ω := by exact_mod_cast hω
  rw [mollifiedCounterexample_def, convolution_lsmul]
  refine neg_bound_of_mollifier_ball hε _
    ((contDiff_one_piecewiseCounterexample hω).continuous.comp (continuous_sub_left 0)) ?_
  intro y hy
  have hy6 : |y| ≤ Real.pi / (6 * ω) := hy.le.trans hεle
  have hy_mem : 0 - y ∈ Ico (-Real.pi) Real.pi := by
    have hpi6 : Real.pi / (6 * (ω : ℝ)) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    rw [zero_sub]
    have h1 := abs_le.mp (hy6.trans hpi6.le)
    exact ⟨by linarith, by linarith [abs_le.mp hy6]⟩
  rw [piecewiseCounterexample_eq_of_mem_Ico _ hy_mem, zero_sub, abs_neg, mul_neg, Real.cos_neg]
  have hy_a : |y| ≤ Real.pi / (ω : ℝ) := hy6.trans
    (div_le_div_of_nonneg_left Real.pi_pos.le hωpos (by linarith))
  rw [ite_eq_left hy_a]
  exact half_sub_cos_le_of_abs_le hω hy6

/-- For $0 < \varepsilon \le \pi / (6\omega)$, `mollifiedCounterexample ω ε (3 * π / ω) < 0`. -/
theorem mollifiedCounterexample_three_pi_div_lt_zero {ω : ℤ} (hω : 3 ≤ ω) {ε : ℝ} (hε : 0 < ε)
    (hεle : ε ≤ Real.pi / (6 * ω)) :
    mollifiedCounterexample ω ε (3 * Real.pi / ω) < 0 := by
  have hωpos : (0 : ℝ) < ω := by positivity
  have hω3 : (3 : ℝ) ≤ ω := by exact_mod_cast hω
  rw [mollifiedCounterexample_def, convolution_lsmul]
  refine neg_bound_of_mollifier_ball hε _
    ((contDiff_one_piecewiseCounterexample hω).continuous.comp (continuous_sub_left _)) ?_
  intro y hy
  have hy6 : |y| ≤ Real.pi / (6 * ω) := hy.le.trans hεle
  have hy_abs := abs_le.mp hy6
  have h1 : 2 * Real.pi / (ω : ℝ) < 3 * Real.pi / (ω : ℝ) - y := by
    have hdiff : 3 * Real.pi / (ω : ℝ) - Real.pi / (6 * (ω : ℝ)) - 2 * Real.pi / (ω : ℝ) =
        5 * Real.pi / (6 * (ω : ℝ)) := by ring
    have hpos : 0 < 5 * Real.pi / (6 * (ω : ℝ)) := by positivity
    linarith [hy_abs.2]
  have h2 : 3 * Real.pi / (ω : ℝ) - y < 2 * Real.pi - 2 * Real.pi / (ω : ℝ) := by
    have hlt : 19 * Real.pi / (6 * (ω : ℝ)) < 2 * Real.pi - 2 * Real.pi / (ω : ℝ) := by
      have hdiff : 2 * Real.pi - 2 * Real.pi / (ω : ℝ) - 19 * Real.pi / (6 * (ω : ℝ)) =
          (12 * (ω : ℝ) - 31) * Real.pi / (6 * (ω : ℝ)) := by
        field_simp [hωpos.ne']; ring
      have hnum : 0 < 12 * (ω : ℝ) - 31 := by linarith
      have hpos : 0 < (12 * (ω : ℝ) - 31) * Real.pi / (6 * (ω : ℝ)) := by positivity
      linarith
    have hsum : 3 * Real.pi / (ω : ℝ) + Real.pi / (6 * (ω : ℝ)) =
        19 * Real.pi / (6 * (ω : ℝ)) := by ring
    linarith [hy_abs.1]
  rw [piecewiseCounterexample_eq_outer_near_pi hω h1 h2]
  have harg : (ω : ℝ) * (3 * Real.pi / (ω : ℝ) - y) =
      (Real.pi - (ω : ℝ) * y) + 2 * Real.pi := by
    field_simp [hωpos.ne']; ring
  rw [harg, Real.cos_add_two_pi, Real.cos_pi_sub]
  exact half_sub_cos_le_of_abs_le hω hy6

/-- Nonresonance of `mollifiedForcing ω ε` at frequency $\omega$. -/
theorem mollifiedForcing_nonresonant {ω : ℤ} (hω : 3 ≤ ω) (ε : ℝ) :
    IsNonresonant (ω : ℝ) (mollifiedForcing ω ε) := by
  have hu : IsOscillatorSolution (ω : ℝ) (mollifiedForcing ω ε) (mollifiedCounterexample ω ε) :=
    ⟨(contDiff_mollifiedCounterexample hω ε).of_le (WithTop.coe_le_coe.mpr le_top),
      fun _ ↦ rfl⟩
  exact isNonresonant_of_isOscillatorSolution_of_periodic hu (periodic_mollifiedCounterexample ω ε)

/-- Any two $C^2$ solutions $u_1, u_2$ of $u'' + \omega^2 u = h$ ($\omega \in \mathbb{Z} \setminus
\{0\}$) satisfy $u_1(0) + u_1(3\pi/\omega) = u_2(0) + u_2(3\pi/\omega)$. -/
theorem sum_at_zero_three_pi_div_eq_of_ode {ω : ℤ} (hω : ω ≠ 0) {u₁ u₂ h : ℝ → ℝ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hode₁ : ∀ θ, deriv (deriv u₁) θ + (ω : ℝ) ^ 2 * u₁ θ = h θ)
    (hode₂ : ∀ θ, deriv (deriv u₂) θ + (ω : ℝ) ^ 2 * u₂ θ = h θ) :
    u₁ 0 + u₁ (3 * Real.pi / ω) = u₂ 0 + u₂ (3 * Real.pi / ω) := by
  have hωR : (ω : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hω
  obtain ⟨α, β, heq⟩ := exists_eq_add_cos_sin_of_isOscillatorSolution hωR ⟨hu₂, hode₂⟩ ⟨hu₁, hode₁⟩
  have h0 := heq 0
  have h3 := heq (3 * Real.pi / ω)
  have harg : (ω : ℝ) * (3 * Real.pi / (ω : ℝ)) = 3 * Real.pi := by field_simp [hωR]
  have hcos3 : Real.cos ((ω : ℝ) * (3 * Real.pi / (ω : ℝ))) = -1 := by
    rw [harg, show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi]
  have hsin3 : Real.sin ((ω : ℝ) * (3 * Real.pi / (ω : ℝ))) = 0 := by
    rw [harg, show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero] at h0
  rw [hcos3, hsin3] at h3
  linarith

/-- For $0 < \varepsilon \le \pi/(6\omega)$, the equation $u'' + \omega^2 u = h_\varepsilon$ has
no everywhere-nonnegative $C^2$ solution. -/
theorem no_nonneg_solution_mollifiedForcing {ω : ℤ} (hω : 3 ≤ ω) {ε : ℝ} (hε : 0 < ε)
    (hεle : ε ≤ Real.pi / (6 * ω)) :
    ¬ ∃ u : ℝ → ℝ, IsOscillatorSolution (ω : ℝ) (mollifiedForcing ω ε) u ∧ ∀ θ, 0 ≤ u θ := by
  rintro ⟨u, hu, hu_nn⟩
  have hω_ne : ω ≠ 0 := by omega
  have hsum := sum_at_zero_three_pi_div_eq_of_ode hω_ne hu.1
    ((contDiff_mollifiedCounterexample hω ε).of_le (WithTop.coe_le_coe.mpr le_top)) hu.2
    (fun θ ↦ by rw [mollifiedForcing_def])
  have h0 := mollifiedCounterexample_zero_lt_zero hω hε hεle
  have h3 := mollifiedCounterexample_three_pi_div_lt_zero hω hε hεle
  linarith [hu_nn 0, hu_nn (3 * Real.pi / ω)]

/-- For $0 < \varepsilon \le \pi/(6\omega)$, the equation $u'' + \omega^2 u = h_\varepsilon$ has
no everywhere-positive $C^2$ solution. -/
theorem no_pos_solution_mollifiedForcing {ω : ℤ} (hω : 3 ≤ ω) {ε : ℝ} (hε : 0 < ε)
    (hεle : ε ≤ Real.pi / (6 * ω)) :
    ¬ ∃ u : ℝ → ℝ, IsOscillatorSolution (ω : ℝ) (mollifiedForcing ω ε) u ∧ ∀ θ, 0 < u θ := by
  rintro ⟨u, hu, hu_pos⟩
  exact no_nonneg_solution_mollifiedForcing hω hε hεle ⟨u, hu, fun θ ↦ (hu_pos θ).le⟩

/-- Failure of the antimaximum principle for integers $\omega \ge 3$: there exists a $C^\infty$
$2\pi$-periodic forcing term $h : \mathbb{R} \to \mathbb{R}$ that is nonresonant at frequency
$\omega$ and strictly positive everywhere, yet $u'' + \omega^2 u = h$ admits no everywhere-positive
$C^2$ solution. -/
theorem exists_smooth_pos_nonresonant_no_pos_solution {ω : ℤ} (hω : 3 ≤ ω) :
    ∃ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧ Function.Periodic h (2 * Real.pi) ∧
      IsNonresonant (ω : ℝ) h ∧ (∀ θ, 0 < h θ) ∧
      ¬ ∃ u : ℝ → ℝ, IsOscillatorSolution (ω : ℝ) h u ∧ ∀ θ, 0 < u θ := by
  have hωpos : (0 : ℝ) < ω := by positivity
  let ε : ℝ := Real.pi / (6 * ω)
  have hε : 0 < ε := div_pos Real.pi_pos (by positivity)
  exact ⟨mollifiedForcing ω ε, contDiff_mollifiedForcing hω ε, periodic_mollifiedForcing (ω : ℝ) ε,
    mollifiedForcing_nonresonant hω ε, mollifiedForcing_pos hω ε,
    no_pos_solution_mollifiedForcing hω hε le_rfl⟩

/-! ### 2. Final remarks: subharmonic nonresonance and trigonometric polynomial for $\omega = 3$ -/

/-- Evenness $u_\varepsilon(-\theta) = u_\varepsilon(\theta)$ inherited from $u_*$ and the even
bump kernel $\varphi_\varepsilon$. -/
theorem mollifiedCounterexample_neg (ω ε θ : ℝ) :
    mollifiedCounterexample ω ε (-θ) = mollifiedCounterexample ω ε θ := by
  simp only [mollifiedCounterexample_def, convolution_lsmul]
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [mollifierKernel_neg, show -θ - -y = -(θ - y) by ring, piecewiseCounterexample_neg]

private lemma deriv_neg_of_even {f : ℝ → ℝ} (heven : ∀ θ, f (-θ) = f θ) (θ : ℝ) :
    deriv f (-θ) = -deriv f θ := by
  have heq : (fun x ↦ f (-x)) = f := funext heven
  have hd : deriv (fun x ↦ f (-x)) θ = deriv f θ := by rw [heq]
  rw [deriv_comp_neg] at hd
  linarith

private lemma deriv_deriv_neg_of_even {f : ℝ → ℝ} (heven : ∀ θ, f (-θ) = f θ) (θ : ℝ) :
    deriv (deriv f) (-θ) = deriv (deriv f) θ := by
  have heven1 : ∀ x, deriv f (-x) = -deriv f x := deriv_neg_of_even heven
  have h2 : deriv (fun x ↦ deriv f (-x)) θ = -deriv (deriv f) θ := by
    have heq : (fun x ↦ deriv f (-x)) = -deriv f := funext heven1
    rw [heq, deriv.neg]
  rw [deriv_comp_neg] at h2
  linarith

/-- Evenness $h_\varepsilon(-\theta) = h_\varepsilon(\theta)$ of the mollified forcing term. -/
theorem mollifiedForcing_neg (ω ε θ : ℝ) :
    mollifiedForcing ω ε (-θ) = mollifiedForcing ω ε θ := by
  simp only [mollifiedForcing_def]
  rw [deriv_deriv_neg_of_even (mollifiedCounterexample_neg ω ε) θ, mollifiedCounterexample_neg]

/-- Symmetry around $\pi/2$ inherited by $u_\varepsilon$ when $\omega = 3$:
$u_\varepsilon(\pi/2 + \theta) = u_\varepsilon(\pi/2 - \theta)$. -/
theorem mollifiedCounterexample_three_pi_div_two_symm (ε θ : ℝ) :
    mollifiedCounterexample 3 ε (Real.pi / 2 + θ) =
      mollifiedCounterexample 3 ε (Real.pi / 2 - θ) := by
  simp only [mollifiedCounterexample_def, convolution_lsmul]
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [mollifierKernel_neg, show Real.pi / 2 + θ - -y = Real.pi / 2 + (θ + y) by ring,
    piecewiseCounterexample_three_pi_div_two_symm,
    show Real.pi / 2 - (θ + y) = Real.pi / 2 - θ - y by ring]

private lemma deriv_deriv_pi_div_two_symm {f : ℝ → ℝ}
    (hsymm : ∀ θ, f (Real.pi / 2 + θ) = f (Real.pi / 2 - θ)) (θ : ℝ) :
    deriv (deriv f) (Real.pi / 2 + θ) = deriv (deriv f) (Real.pi / 2 - θ) := by
  have h1 : ∀ x : ℝ, deriv f (Real.pi / 2 + x) = -deriv f (Real.pi / 2 - x) := fun x ↦ by
    have ha : deriv (fun t ↦ f (Real.pi / 2 + t)) x = deriv f (Real.pi / 2 + x) := by
      simpa only [add_comm] using deriv_comp_add_const f (Real.pi / 2) x
    have hb : deriv (fun t ↦ f (Real.pi / 2 - t)) x = -deriv f (Real.pi / 2 - x) :=
      deriv_comp_const_sub f (Real.pi / 2) x
    have hfun : (fun t ↦ f (Real.pi / 2 + t)) = fun t ↦ f (Real.pi / 2 - t) := funext hsymm
    rw [hfun] at ha
    linarith
  have ha2 : deriv (fun t ↦ deriv f (Real.pi / 2 + t)) θ =
      deriv (deriv f) (Real.pi / 2 + θ) := by
    simpa only [add_comm] using deriv_comp_add_const (deriv f) (Real.pi / 2) θ
  have hb2 : deriv (fun t ↦ -deriv f (Real.pi / 2 - t)) θ =
      deriv (deriv f) (Real.pi / 2 - θ) := by
    rw [show (fun t ↦ -deriv f (Real.pi / 2 - t)) = -fun t ↦ deriv f (Real.pi / 2 - t) by rfl,
      deriv.neg, deriv_comp_const_sub]
    ring
  have hfun2 : (fun t ↦ deriv f (Real.pi / 2 + t)) = fun t ↦ -deriv f (Real.pi / 2 - t) :=
    funext h1
  rw [hfun2] at ha2
  linarith

/-- Symmetry around $\pi/2$ of $h_\varepsilon$ when $\omega = 3$:
$h_\varepsilon(\pi/2 + \theta) = h_\varepsilon(\pi/2 - \theta)$. -/
theorem mollifiedForcing_three_pi_div_two_symm (ε θ : ℝ) :
    mollifiedForcing 3 ε (Real.pi / 2 + θ) = mollifiedForcing 3 ε (Real.pi / 2 - θ) := by
  simp only [mollifiedForcing_def]
  rw [deriv_deriv_pi_div_two_symm (mollifiedCounterexample_three_pi_div_two_symm ε) θ,
    mollifiedCounterexample_three_pi_div_two_symm]

private lemma isNonresonant_one_of_even_pi_div_two_symm {h : ℝ → ℝ}
    (hc : Continuous h) (hper : Function.Periodic h (2 * Real.pi))
    (heven : ∀ θ, h (-θ) = h θ)
    (hsymm : ∀ θ, h (Real.pi / 2 + θ) = h (Real.pi / 2 - θ)) :
    IsNonresonant 1 h := by
  have hper_cos : Function.Periodic (fun θ ↦ h θ * Real.cos θ) (2 * Real.pi) := fun θ ↦ by
    simp only [hper θ, Real.cos_add_two_pi]
  have hper_sin : Function.Periodic (fun θ ↦ h θ * Real.sin θ) (2 * Real.pi) := fun θ ↦ by
    simp only [hper θ, Real.sin_add_two_pi]
  have hint_cos : ∀ a b : ℝ,
      IntervalIntegrable (fun θ ↦ h θ * Real.cos θ) volume a b := fun a b ↦
    (hc.mul Real.continuous_cos).intervalIntegrable a b
  have hint_sin : ∀ a b : ℝ,
      IntervalIntegrable (fun θ ↦ h θ * Real.sin θ) volume a b := fun a b ↦
    (hc.mul Real.continuous_sin).intervalIntegrable a b
  rw [isNonresonant_iff]
  simp only [one_mul]
  constructor
  · have hshift := hper_cos.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
    rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_cos (-Real.pi) 0) (hint_cos 0 Real.pi)]
    have hneg_half : (∫ θ in (-Real.pi)..0, h θ * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi, h θ * Real.cos θ := by
      have hcneg := intervalIntegral.integral_comp_neg (fun θ ↦ h θ * Real.cos θ) (a := 0)
        (b := Real.pi)
      simp only [neg_zero] at hcneg
      rw [← hcneg]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [heven θ, Real.cos_neg]
    have hhalf_zero : (∫ θ in (0 : ℝ)..Real.pi, h θ * Real.cos θ) = 0 := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun θ ↦ h θ * Real.cos θ) Real.pi
        (a := 0) (b := Real.pi)
      simp only [sub_self, sub_zero] at hsub
      have hanti : (∫ θ in (0 : ℝ)..Real.pi, h (Real.pi - θ) * Real.cos (Real.pi - θ)) =
          -(∫ θ in (0 : ℝ)..Real.pi, h θ * Real.cos θ) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hsym := hsymm (Real.pi / 2 - θ)
        rw [show Real.pi / 2 + (Real.pi / 2 - θ) = Real.pi - θ by ring,
          show Real.pi / 2 - (Real.pi / 2 - θ) = θ by ring] at hsym
        rw [hsym, Real.cos_pi_sub]
        ring
      linarith
    linarith
  · have hshift := hper_sin.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
    rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_sin (-Real.pi) 0) (hint_sin 0 Real.pi)]
    have hneg_half : (∫ θ in (-Real.pi)..0, h θ * Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, h θ * Real.sin θ) := by
      have hcneg := intervalIntegral.integral_comp_neg (fun θ ↦ h θ * Real.sin θ) (a := 0)
        (b := Real.pi)
      simp only [neg_zero] at hcneg
      rw [← hcneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [heven θ, Real.sin_neg]
    linarith

/-- Subharmonic nonresonance at frequency $1$ for $\omega = 3$:
$\int_0^{2\pi} h_\varepsilon(\theta)\cos\theta\,d\theta =
\int_0^{2\pi} h_\varepsilon(\theta)\sin\theta\,d\theta = 0$. -/
theorem mollifiedForcing_three_subharmonic_nonresonant (ε : ℝ) :
    IsNonresonant 1 (mollifiedForcing 3 ε) := by
  have h3 : (3 : ℤ) ≤ 3 := le_rfl
  exact isNonresonant_one_of_even_pi_div_two_symm
    (contDiff_mollifiedForcing h3 ε).continuous
    (periodic_mollifiedForcing 3 ε)
    (mollifiedForcing_neg 3 ε)
    (mollifiedForcing_three_pi_div_two_symm ε)

/-- For $\omega = 3$, there exists a $C^\infty$ $2\pi$-periodic everywhere-positive forcing term
$h$ that is nonresonant at both frequencies $3$ and $1$, yet $u'' + 9 u = h$ admits no
everywhere-positive $C^2$ solution. -/
theorem exists_smooth_pos_nonresonant_subharmonic_three :
    ∃ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧ Function.Periodic h (2 * Real.pi) ∧
      IsNonresonant 3 h ∧ IsNonresonant 1 h ∧ (∀ θ, 0 < h θ) ∧
      ¬ ∃ u : ℝ → ℝ, IsOscillatorSolution 3 h u ∧ ∀ θ, 0 < u θ := by
  have h3 : (3 : ℤ) ≤ 3 := le_rfl
  let ε : ℝ := Real.pi / 18
  have hε : 0 < ε := div_pos Real.pi_pos (by norm_num)
  exact ⟨mollifiedForcing 3 ε, contDiff_mollifiedForcing h3 ε, periodic_mollifiedForcing 3 ε,
    by simpa using mollifiedForcing_nonresonant h3 ε,
    mollifiedForcing_three_subharmonic_nonresonant ε, mollifiedForcing_pos h3 ε,
    by simpa using no_pos_solution_mollifiedForcing h3 hε (by norm_num [ε])⟩

/-- Explicit trigonometric polynomial profile $u_*(\theta) = 1 - 2\cos(2\theta) - \cos(4\theta)$
for $\omega = 3$. -/
def trigPolyCounterexampleU (θ : ℝ) : ℝ :=
  1 - 2 * Real.cos (2 * θ) - Real.cos (4 * θ)

/-- Definitional formula for `Oscillator.trigPolyCounterexampleU`. -/
theorem trigPolyCounterexampleU_def :
    trigPolyCounterexampleU = fun θ ↦ 1 - 2 * Real.cos (2 * θ) - Real.cos (4 * θ) := rfl

/-- Explicit trigonometric polynomial forcing $h(\theta) = u_*''(\theta) + 9 u_*(\theta)$ for
$\omega = 3$. -/
def trigPolyCounterexampleH (θ : ℝ) : ℝ :=
  deriv (deriv trigPolyCounterexampleU) θ + 9 * trigPolyCounterexampleU θ

/-- Definitional formula for `Oscillator.trigPolyCounterexampleH`. -/
theorem trigPolyCounterexampleH_def :
    trigPolyCounterexampleH = fun θ ↦
      deriv (deriv trigPolyCounterexampleU) θ + 9 * trigPolyCounterexampleU θ := rfl

/-- Explicit closed form $h(\theta) = 9 - 10\cos(2\theta) + 7\cos(4\theta)$ for
`trigPolyCounterexampleH`. -/
theorem trigPolyCounterexampleH_eq (θ : ℝ) :
    trigPolyCounterexampleH θ = 9 - 10 * Real.cos (2 * θ) + 7 * Real.cos (4 * θ) := by
  have hd1 : ∀ x : ℝ, HasDerivAt trigPolyCounterexampleU
      (4 * Real.sin (2 * x) + 4 * Real.sin (4 * x)) x := fun x ↦ by
    have hc2 := (((hasDerivAt_id' x).const_mul 2).cos).const_mul 2
    have hc4 := ((hasDerivAt_id' x).const_mul 4).cos
    have hsub := ((hasDerivAt_const x 1).sub hc2).sub hc4
    exact hsub.congr_deriv (by ring)
  have hderiv1 : deriv trigPolyCounterexampleU =
      fun x ↦ 4 * Real.sin (2 * x) + 4 * Real.sin (4 * x) :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : HasDerivAt (fun x ↦ 4 * Real.sin (2 * x) + 4 * Real.sin (4 * x))
      (8 * Real.cos (2 * θ) + 16 * Real.cos (4 * θ)) θ := by
    have hs2 := (((hasDerivAt_id' θ).const_mul 2).sin).const_mul 4
    have hs4 := (((hasDerivAt_id' θ).const_mul 4).sin).const_mul 4
    exact (hs2.add hs4).congr_deriv (by ring)
  rw [trigPolyCounterexampleH_def]
  dsimp only
  rw [hderiv1, hd2.deriv, trigPolyCounterexampleU_def]
  ring

/-- `trigPolyCounterexampleU` is $C^\infty$. -/
theorem contDiff_trigPolyCounterexampleU : ContDiff ℝ (⊤ : ℕ∞) trigPolyCounterexampleU := by
  rw [trigPolyCounterexampleU_def]
  exact (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_id)))).sub
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- `trigPolyCounterexampleH` is $C^\infty$. -/
theorem contDiff_trigPolyCounterexampleH : ContDiff ℝ (⊤ : ℕ∞) trigPolyCounterexampleH := by
  have heq : trigPolyCounterexampleH =
      fun θ ↦ 9 - 10 * Real.cos (2 * θ) + 7 * Real.cos (4 * θ) :=
    funext trigPolyCounterexampleH_eq
  rw [heq]
  exact (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_id)))).add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- `trigPolyCounterexampleU` is $2\pi$-periodic. -/
theorem periodic_trigPolyCounterexampleU :
    Function.Periodic trigPolyCounterexampleU (2 * Real.pi) := fun θ ↦ by
  simp only [trigPolyCounterexampleU_def]
  have h2 : Real.cos (2 * (θ + 2 * Real.pi)) = Real.cos (2 * θ) := by
    rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have h4 : Real.cos (4 * (θ + 2 * Real.pi)) = Real.cos (4 * θ) := by
    rw [show 4 * (θ + 2 * Real.pi) = 4 * θ + ((4 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  rw [h2, h4]

/-- `trigPolyCounterexampleH` is $2\pi$-periodic. -/
theorem periodic_trigPolyCounterexampleH :
    Function.Periodic trigPolyCounterexampleH (2 * Real.pi) := fun θ ↦ by
  simp only [trigPolyCounterexampleH_eq]
  have h2 : Real.cos (2 * (θ + 2 * Real.pi)) = Real.cos (2 * θ) := by
    rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have h4 : Real.cos (4 * (θ + 2 * Real.pi)) = Real.cos (4 * θ) := by
    rw [show 4 * (θ + 2 * Real.pi) = 4 * θ + ((4 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  rw [h2, h4]

/-- Uniform positivity lower bound $3/14 \le h(\theta)$ for `trigPolyCounterexampleH`. -/
theorem three_div_fourteen_le_trigPolyCounterexampleH (θ : ℝ) :
    3 / 14 ≤ trigPolyCounterexampleH θ := by
  rw [trigPolyCounterexampleH_eq, show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul (2 * θ)]
  have hsq : 0 ≤ (Real.cos (2 * θ) - 5 / 14) ^ 2 := sq_nonneg _
  nlinarith

/-- Strict positivity $0 < h(\theta)$ everywhere for `trigPolyCounterexampleH`. -/
theorem trigPolyCounterexampleH_pos (θ : ℝ) : 0 < trigPolyCounterexampleH θ :=
  lt_of_lt_of_le (by norm_num) (three_div_fourteen_le_trigPolyCounterexampleH θ)

/-- Nonresonance at $\omega = 3$ for `trigPolyCounterexampleH`. -/
theorem trigPolyCounterexampleH_nonresonant_three :
    IsNonresonant 3 trigPolyCounterexampleH := by
  have hu : IsOscillatorSolution ((3 : ℤ) : ℝ) trigPolyCounterexampleH trigPolyCounterexampleU :=
    ⟨contDiff_trigPolyCounterexampleU.of_le (WithTop.coe_le_coe.mpr le_top), fun θ ↦ by
      norm_num; rfl⟩
  simpa using isNonresonant_of_isOscillatorSolution_of_periodic hu periodic_trigPolyCounterexampleU

/-- Subharmonic nonresonance at $\omega = 1$ for `trigPolyCounterexampleH`. -/
theorem trigPolyCounterexampleH_nonresonant_one :
    IsNonresonant 1 trigPolyCounterexampleH := by
  refine isNonresonant_one_of_even_pi_div_two_symm
    contDiff_trigPolyCounterexampleH.continuous periodic_trigPolyCounterexampleH ?_ ?_
  · intro θ
    simp only [trigPolyCounterexampleH_eq, mul_neg, Real.cos_neg]
  · intro θ
    simp only [trigPolyCounterexampleH_eq]
    have h2 : Real.cos (2 * (Real.pi / 2 + θ)) = Real.cos (2 * (Real.pi / 2 - θ)) := by
      rw [show 2 * (Real.pi / 2 + θ) = 2 * θ + Real.pi by ring,
        show 2 * (Real.pi / 2 - θ) = Real.pi - 2 * θ by ring,
        Real.cos_add_pi, Real.cos_pi_sub]
    have h4 : Real.cos (4 * (Real.pi / 2 + θ)) = Real.cos (4 * (Real.pi / 2 - θ)) := by
      rw [show 4 * (Real.pi / 2 + θ) = 4 * θ + 2 * Real.pi by ring,
        show 4 * (Real.pi / 2 - θ) = 2 * Real.pi - 4 * θ by ring,
        Real.cos_add_two_pi, Real.cos_two_pi_sub]
    rw [h2, h4]

/-- No everywhere-nonnegative $C^2$ solution exists for
$u'' + 9 u = \text{trigPolyCounterexampleH}$. -/
theorem trigPolyCounterexampleH_no_nonneg_solution :
    ¬ ∃ u : ℝ → ℝ, IsOscillatorSolution 3 trigPolyCounterexampleH u ∧ ∀ θ, 0 ≤ u θ := by
  rintro ⟨u, hu, hu_nn⟩
  have h9 : ((3 : ℤ) : ℝ) ^ 2 = 9 := by norm_num
  have hsum := sum_at_zero_three_pi_div_eq_of_ode (ω := 3) (by decide) hu.1
    (contDiff_trigPolyCounterexampleU.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun θ ↦ by simpa [h9] using hu.2 θ)
    (fun θ ↦ by rw [h9]; exact rfl)
  have h0 : trigPolyCounterexampleU 0 = -2 := by simp [trigPolyCounterexampleU_def]
  have hpi : trigPolyCounterexampleU (3 * Real.pi / (3 : ℤ)) = -2 := by
    simp only [trigPolyCounterexampleU_def]
    norm_num
    have h2 : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
    have h4 : Real.cos (4 * Real.pi) = 1 := by
      rw [show (4 : ℝ) * Real.pi = 0 + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_zero]
    linarith [h2, h4]
  linarith [hu_nn 0, hu_nn (3 * Real.pi / (3 : ℤ))]

/-- No everywhere-positive $C^2$ solution exists for
$u'' + 9 u = \text{trigPolyCounterexampleH}$. -/
theorem trigPolyCounterexampleH_no_pos_solution :
    ¬ ∃ u : ℝ → ℝ, IsOscillatorSolution 3 trigPolyCounterexampleH u ∧ ∀ θ, 0 < u θ := by
  rintro ⟨u, hu, hu_pos⟩
  exact trigPolyCounterexampleH_no_nonneg_solution ⟨u, hu, fun θ ↦ (hu_pos θ).le⟩

end Papers.arxiv_2201_09272.Oscillator
