module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2210_09567.ConvexCurve
public import Papers.arxiv_2210_09567.FastCauchyKernel
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.LocallyConstant
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Proximity

/-!
# Near-Best Polynomial Approximation on Compact Convex Sets

This module establishes the existence of near-best polynomial approximant sequences with
exponential interior convergence on any compact convex set $K \subseteq \mathbb{C}$ with nonempty
interior:
1. Winding number `windingNumber_supportEnvelopeCurve_eq_one` and polar angle parameterization
   `supportEnvelopePolarAngle` on smooth strictly convex support-envelope curves.
2. Uniform Ahlfors--David arc-length bounds `arcLength_supportEnvelopeCurve_le` and dyadic
   Shirokov squared-needle boundary remainder estimates
   `exists_norm_integral_fastKernelPoly_sq_le` depending only on the inner/outer radii $(r_0, R_0)$.
3. Linear squared-needle Cauchy kernel polynomials `fastCauchyKernelSqPoly` and the proof of
   `exists_nearBestPolySeq_convex` together with a concrete non-vacuity witness on the closed unit
   disk.

## Main declarations

* `Papers.«arxiv-2210.09567».windingNumber_supportEnvelopeCurve_eq_one`,
  `Papers.«arxiv-2210.09567».supportEnvelopePolarAngle_properties`,
  `Papers.«arxiv-2210.09567».arcLength_supportEnvelopeCurve_le`,
  `Papers.«arxiv-2210.09567».exists_norm_integral_fastKernelPoly_sq_le`,
  `Papers.«arxiv-2210.09567».fastCauchyKernelSqPoly`,
  `Papers.«arxiv-2210.09567».exists_nearBestPolySeq_convex`,
  `Papers.«arxiv-2210.09567».nonvacuous_exists_nearBestPolySeq_convex`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 1, Theorem 1 (`\label{th1}`, lines 85--91) and Section 3, Proof of Theorem 1
  (lines 228--308): `exists_nearBestPolySeq_convex`.
-/

public section

namespace Papers.arxiv_2210_09567

open Bornology Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped Real

/-! ### 1. Winding Number and Polar Angle of Support-Envelope Curves -/

/-- Piecewise `C^1` regularity of `supportEnvelopeCurve H` on `0..(2 * π)`. -/
theorem isPiecewiseC1On_supportEnvelopeCurve {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) :
    TauCeti.IsPiecewiseC1On (supportEnvelopeCurve H) 0 (2 * Real.pi) :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn
    (((contDiff_supportEnvelopeCurve hH).of_le one_le_two).contDiffOn)

/-- The winding number of `supportEnvelopeCurve H` around any point $z \in \Omega_H$ is $1$. -/
theorem windingNumber_supportEnvelopeCurve_eq_one {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ supportEnvelopeDomain H) :
    TauCeti.Contour.windingNumber (supportEnvelopeCurve H) 0 (2 * Real.pi) z = 1 := by
  have hγ_pw : TauCeti.IsPiecewiseC1On (supportEnvelopeCurve H) 0 (2 * Real.pi) :=
    isPiecewiseC1On_supportEnvelopeCurve hH
  have hγ_cl : supportEnvelopeCurve H 0 = supportEnvelopeCurve H (2 * Real.pi) := by
    simpa using ((periodic_supportEnvelopeCurve hH) 0).symm
  let c : ℝ → ℂ := circleMap 0 (r₀ / 4)
  have hc_c1 : ContDiff ℝ 1 c := by
    dsimp [c, circleMap]
    exact (contDiff_const.add (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)))
  have hc_pw : TauCeti.IsPiecewiseC1On c 0 (2 * Real.pi) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn hc_c1.contDiffOn
  have hc_cl : c 0 = c (2 * Real.pi) := by simp [c, circleMap, Complex.exp_two_pi_mul_I]
  have h0_seg : ∀ t ∈ uIcc 0 (2 * Real.pi),
      (0 : ℂ) ∉ segment ℝ (c t) (supportEnvelopeCurve H t) := by
    rintro t - ⟨a, b, ha, hb, hab, heq⟩
    have hre_c : (c t * Complex.exp (-((t : ℂ) * I))).re = r₀ / 4 := by
      dsimp [c, circleMap]
      rw [zero_add, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; simp
    have hre_γ : (supportEnvelopeCurve H t * Complex.exp (-((t : ℂ) * I))).re = H t := by
      rw [supportEnvelopeCurve_def, mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one]; simp
    have hre0 : ((a • c t + b • supportEnvelopeCurve H t) *
        Complex.exp (-((t : ℂ) * I))).re = a * (r₀ / 4) + b * H t := by
      simp only [Complex.real_smul, add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul,
        hre_c, hre_γ]
    rw [heq] at hre0; simp only [zero_mul, Complex.zero_re] at hre0
    nlinarith [(isSupportEnvelope_iff.mp hH).2.2.1 t, hab]
  have hw0 : TauCeti.Contour.windingNumber (supportEnvelopeCurve H) 0 (2 * Real.pi) 0 = 1 := by
    rw [← hγ_pw.windingNumber_eq_of_notMem_segment hc_pw hγ_cl hc_cl
      fun t ht hmem ↦ h0_seg t ht (segment_symm ℝ (c t) (supportEnvelopeCurve H t) ▸ hmem)]
    exact TauCeti.Contour.windingNumber_circleMap_center_eq_one (by positivity)
  have hsub : supportEnvelopeDomain H ⊆ (supportEnvelopeCurve H '' uIcc 0 (2 * Real.pi))ᶜ := by
    intro w hw hmem
    rw [uIcc_of_le Real.two_pi_pos.le, ← frontier_supportEnvelopeDomain_eq_image hH hr₀ hδ,
      (isOpen_supportEnvelopeDomain hH).frontier_eq] at hmem
    exact hmem.2 hw
  have hconn : z ∈ connectedComponentIn ((supportEnvelopeCurve H '' uIcc 0 (2 * Real.pi))ᶜ) 0 :=
    (convex_supportEnvelopeDomain H).isPreconnected.subset_connectedComponentIn
      (zero_mem_supportEnvelopeDomain hH hr₀) hsub hz
  exact (hγ_pw.windingNumber_eq_of_mem_connectedComponentIn hγ_cl hconn).trans hw0

/-- Smooth strictly increasing polar-angle lift $\psi(\theta)$ of `supportEnvelopeCurve H`. -/
noncomputable def supportEnvelopePolarAngle (H : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (supportEnvelopeCurve H 0).arg +
    ∫ t in (0 : ℝ)..θ, (deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t).im

/-- Definitional formula for `supportEnvelopePolarAngle`. -/
theorem supportEnvelopePolarAngle_def (H : ℝ → ℝ) (θ : ℝ) :
    supportEnvelopePolarAngle H θ = (supportEnvelopeCurve H 0).arg +
      ∫ t in (0 : ℝ)..θ, (deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t).im := by rfl

/-- Fundamental differential, polar, periodicity, monotonicity, and surjectivity properties of
`supportEnvelopePolarAngle H`. -/
theorem supportEnvelopePolarAngle_properties {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    (∀ θ : ℝ, HasDerivAt (supportEnvelopePolarAngle H)
      (H θ * (H θ + deriv (deriv H) θ) / ‖supportEnvelopeCurve H θ‖ ^ 2) θ) ∧
    (∀ θ : ℝ, supportEnvelopeCurve H θ =
      (‖supportEnvelopeCurve H θ‖ : ℂ) *
        Complex.exp ((supportEnvelopePolarAngle H θ : ℂ) * I)) ∧
    (∀ θ : ℝ, supportEnvelopePolarAngle H (θ + 2 * Real.pi) =
      supportEnvelopePolarAngle H θ + 2 * Real.pi) ∧
    StrictMono (supportEnvelopePolarAngle H) ∧
    Function.Surjective (supportEnvelopePolarAngle H) := by
  have hγ_c2 := contDiff_supportEnvelopeCurve hH
  have hγ_ne : ∀ t, supportEnvelopeCurve H t ≠ 0 := fun t h0 ↦ by
    have hb := (norm_supportEnvelopeCurve_bounds hH hr₀ t).1
    rw [h0, norm_zero] at hb; linarith
  have hq_cont : Continuous fun t ↦ deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t :=
    (hγ_c2.continuous_deriv one_le_two).div hγ_c2.continuous hγ_ne
  have hq_eq : ∀ t : ℝ, deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t =
      ((deriv H t * (H t + deriv (deriv H) t) / ‖supportEnvelopeCurve H t‖ ^ 2 : ℝ) : ℂ) +
        ((H t * (H t + deriv (deriv H) t) / ‖supportEnvelopeCurve H t‖ ^ 2 : ℝ) : ℂ) * I := by
    intro t
    let D : ℝ := H t ^ 2 + deriv H t ^ 2
    have hD_pos : 0 < D := by
      have hlo := (isSupportEnvelope_iff.mp hH).2.2.1 t
      have : 0 < H t := by linarith
      dsimp [D]; positivity
    have hnorm_sq : ‖supportEnvelopeCurve H t‖ ^ 2 = D := by
      dsimp [D]; rw [supportEnvelopeCurve_def, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, sq]
    rw [hnorm_sq, div_eq_iff (hγ_ne t), deriv_supportEnvelopeCurve hH t, supportEnvelopeCurve_def]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hD_pos.ne']; ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hD_pos.ne']; ring
  have him_eq : ∀ t : ℝ, (deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t).im =
      H t * (H t + deriv (deriv H) t) / ‖supportEnvelopeCurve H t‖ ^ 2 := fun t ↦ by
    rw [hq_eq t]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have hd_ψ : ∀ θ : ℝ, HasDerivAt (supportEnvelopePolarAngle H)
      (H θ * (H θ + deriv (deriv H) θ) / ‖supportEnvelopeCurve H θ‖ ^ 2) θ := fun θ ↦ by
    have hcont_im : Continuous fun t ↦
        (deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t).im :=
      Complex.continuous_im.comp hq_cont
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hcont_im.intervalIntegrable 0 θ)
      (hcont_im.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont_im.continuousAt
    exact (hint.const_add (supportEnvelopeCurve H 0).arg).congr_deriv (him_eq θ)
  have hψ_pos : ∀ θ : ℝ, 0 < deriv (supportEnvelopePolarAngle H) θ := fun θ ↦ by
    rw [(hd_ψ θ).deriv]
    have hlo := (isSupportEnvelope_iff.mp hH).2.2.1 θ
    have hcurv := (isSupportEnvelope_iff.mp hH).2.2.2.2.2 θ
    have hpos : 0 < ‖supportEnvelopeCurve H θ‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (half_pos hr₀)
      (norm_supportEnvelopeCurve_bounds hH hr₀ θ).1)
    exact div_pos (mul_pos (by linarith) (by linarith)) hpos
  have hψ_mono : StrictMono (supportEnvelopePolarAngle H) := strictMono_of_deriv_pos hψ_pos
  have hpolar : ∀ θ : ℝ, supportEnvelopeCurve H θ =
      (‖supportEnvelopeCurve H θ‖ : ℂ) *
        Complex.exp ((supportEnvelopePolarAngle H θ : ℂ) * I) := by
    obtain ⟨hc3, _, _, _, _, _⟩ := isSupportEnvelope_iff.mp hH
    have hc2_H' : ContDiff ℝ 2 (deriv H) := (contDiff_succ_iff_deriv (n := 2) |>.mp hc3).2.2
    let S : ℝ → ℝ := fun t ↦ H t ^ 2 + deriv H t ^ 2
    have hS_eq : ∀ t, S t = ‖supportEnvelopeCurve H t‖ ^ 2 := fun t ↦ by
      dsimp [S]; rw [supportEnvelopeCurve_def, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, sq]
    have hnorm_eq : ∀ t, ‖supportEnvelopeCurve H t‖ = Real.sqrt (S t) := fun t ↦ by
      rw [hS_eq t, Real.sqrt_sq (norm_nonneg _)]
    have hd_norm : ∀ t, HasDerivAt (fun s ↦ ‖supportEnvelopeCurve H s‖)
        (deriv H t * (H t + deriv (deriv H) t) / ‖supportEnvelopeCurve H t‖) t := fun t ↦ by
      rw [funext hnorm_eq]
      have hdH := (hc3.differentiable (by simp) t).hasDerivAt
      have hdH' := (hc2_H'.differentiable (by simp) t).hasDerivAt
      have hdS : HasDerivAt S (2 * H t * deriv H t + 2 * deriv H t * deriv (deriv H) t) t :=
        ((hdH.pow 2).add (hdH'.pow 2)).congr_deriv (by ring)
      have hS_pos : 0 < S t := by
        rw [hS_eq t]
        exact sq_pos_of_pos (lt_of_lt_of_le (half_pos hr₀)
          (norm_supportEnvelopeCurve_bounds hH hr₀ t).1)
      have hgn : ‖supportEnvelopeCurve H t‖ ≠ 0 := norm_ne_zero_iff.mpr (hγ_ne t)
      refine (hdS.sqrt hS_pos.ne').congr_deriv ?_
      rw [← hnorm_eq t]; field_simp [hgn]
    let U : ℝ → ℂ := fun t ↦ supportEnvelopeCurve H t *
      ((‖supportEnvelopeCurve H t‖ : ℂ) *
        Complex.exp ((supportEnvelopePolarAngle H t : ℂ) * I))⁻¹
    have hdU : ∀ t, HasDerivAt U 0 t := fun t ↦ by
      let D : ℝ → ℂ := fun s ↦ (‖supportEnvelopeCurve H s‖ : ℂ) *
        Complex.exp ((supportEnvelopePolarAngle H s : ℂ) * I)
      have hD_ne : D t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr (hγ_ne t))) (Complex.exp_ne_zero _)
      have hd_exp : HasDerivAt (fun s ↦ Complex.exp ((supportEnvelopePolarAngle H s : ℂ) * I))
          (((H t * (H t + deriv (deriv H) t) / ‖supportEnvelopeCurve H t‖ ^ 2 : ℝ) : ℂ) * I *
            Complex.exp ((supportEnvelopePolarAngle H t : ℂ) * I)) t :=
        (((hd_ψ t).ofReal_comp.mul_const I).cexp).congr_deriv (by ring)
      have hdD : HasDerivAt D
          ((deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t) * D t) t := by
        refine (((hd_norm t).ofReal_comp.mul hd_exp) : HasDerivAt D _ t).congr_deriv ?_
        have hgn : (‖supportEnvelopeCurve H t‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ_ne t))
        dsimp [D]; rw [hq_eq t]; push_cast; field_simp [hgn]
      have hd_γ := hasDerivAt_supportEnvelopeCurve hH t
      refine ((hd_γ.mul (hdD.inv hD_ne)) : HasDerivAt U _ t).congr_deriv ?_
      have hγ_div : deriv (supportEnvelopeCurve H) t =
          (deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t) *
            supportEnvelopeCurve H t := (div_mul_cancel₀ _ (hγ_ne t)).symm
      rw [show (I * ((H t + deriv (deriv H) t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) =
        deriv (supportEnvelopeCurve H) t from (deriv_supportEnvelopeCurve hH t).symm, hγ_div]
      dsimp only [D] at hD_ne ⊢; field_simp [hD_ne]; ring
    have hU_const : ∀ θ, U θ = U 0 := fun θ ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hdU t).differentiableAt) (fun t ↦ (hdU t).deriv) θ 0
    have hU0 : U 0 = 1 := by
      dsimp [U]; rw [supportEnvelopePolarAngle_def, intervalIntegral.integral_same, add_zero,
        Complex.norm_mul_exp_arg_mul_I (supportEnvelopeCurve H 0)]
      exact mul_inv_cancel₀ (hγ_ne 0)
    intro θ
    have hDt_ne : (‖supportEnvelopeCurve H θ‖ : ℂ) *
        Complex.exp ((supportEnvelopePolarAngle H θ : ℂ) * I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ_ne θ)))
        (Complex.exp_ne_zero _)
    exact mul_inv_eq_one₀ hDt_ne |>.mp ((hU_const θ).trans hU0)
  have hper_q : Function.Periodic
      (fun t ↦ (deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t).im)
      (2 * Real.pi) := fun t ↦ by
    have h1 := periodic_supportEnvelopeCurve hH t
    have h2 : deriv (supportEnvelopeCurve H) (t + 2 * Real.pi) =
        deriv (supportEnvelopeCurve H) t := by
      have hd := (hγ_c2.differentiable (by simp) (t + 2 * Real.pi)).hasDerivAt.comp_add_const t
        (2 * Real.pi)
      rw [funext (periodic_supportEnvelopeCurve hH)] at hd; exact hd.deriv.symm
    simp [h1, h2]
  have hint_2pi : ∫ t in (0 : ℝ)..(2 * Real.pi),
      (deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t).im = 2 * Real.pi := by
    have hw0 := windingNumber_supportEnvelopeCurve_eq_one hH hr₀ hδ
      (zero_mem_supportEnvelopeDomain hH hr₀)
    have hint_c : IntervalIntegrable
        (fun t ↦ (supportEnvelopeCurve H t - 0)⁻¹ * deriv (supportEnvelopeCurve H) t)
        volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      simpa only [sub_zero, inv_mul_eq_div] using hq_cont
    have hw_eq := TauCeti.Contour.windingNumber_eq_integral_of_avoidance
      hγ_c2.continuous.continuousOn (fun t _ ↦ hγ_ne t) hint_c
    rw [hw0] at hw_eq
    have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hint_val : ∫ t in (0 : ℝ)..(2 * Real.pi),
        deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t = 2 * (Real.pi : ℂ) * I := by
      have heq : (∫ t in (0 : ℝ)..(2 * Real.pi),
          deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t) =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (supportEnvelopeCurve H t - 0)⁻¹ * deriv (supportEnvelopeCurve H) t :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [sub_zero, div_eq_inv_mul]
      rw [heq]; exact ((inv_mul_eq_iff_eq_mul₀ h2pi_ne).mp hw_eq.symm).trans (mul_one _)
    have him_int : (∫ t in (0 : ℝ)..(2 * Real.pi),
        deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t).im =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t).im := by
      simpa using (Complex.imCLM.intervalIntegral_comp_comm
        (hq_cont.intervalIntegrable 0 (2 * Real.pi))).symm
    rw [← him_int, hint_val]; simp
  have hψ_shift : ∀ θ : ℝ, supportEnvelopePolarAngle H (θ + 2 * Real.pi) =
      supportEnvelopePolarAngle H θ + 2 * Real.pi := fun θ ↦ by
    have hcont_im : Continuous fun t ↦
        (deriv (supportEnvelopeCurve H) t / supportEnvelopeCurve H t).im :=
      Complex.continuous_im.comp hq_cont
    rw [supportEnvelopePolarAngle_def, supportEnvelopePolarAngle_def, add_assoc]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_im.intervalIntegrable 0 θ) (hcont_im.intervalIntegrable θ (θ + 2 * Real.pi))]
    congr 1
    have hper_eq := hper_q.intervalIntegral_add_eq θ 0
    rw [zero_add] at hper_eq
    exact hper_eq.trans hint_2pi
  have hψ_surj : Function.Surjective (supportEnvelopePolarAngle H) := fun y ↦ by
    have hmul : ∀ m : ℕ, supportEnvelopePolarAngle H (m * (2 * Real.pi)) =
        supportEnvelopePolarAngle H 0 + m * (2 * Real.pi) ∧
        supportEnvelopePolarAngle H (-(m * (2 * Real.pi))) =
          supportEnvelopePolarAngle H 0 - m * (2 * Real.pi) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        push_cast; refine ⟨?_, ?_⟩
        · rw [show ((m : ℝ) + 1) * (2 * Real.pi) = m * (2 * Real.pi) + 2 * Real.pi by ring,
            hψ_shift, ih.1]; ring
        · have hprev := hψ_shift (-(((m : ℝ) + 1) * (2 * Real.pi)))
          rw [show -(((m : ℝ) + 1) * (2 * Real.pi)) + 2 * Real.pi =
            -(m * (2 * Real.pi)) by ring, ih.2] at hprev; linarith
    let m : ℕ := Nat.ceil (|y - supportEnvelopePolarAngle H 0| / (2 * Real.pi)) + 1
    have hm_gt : |y - supportEnvelopePolarAngle H 0| < m * (2 * Real.pi) := by
      have h1 : |y - supportEnvelopePolarAngle H 0| / (2 * Real.pi) < m :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
      rwa [div_lt_iff₀ Real.two_pi_pos] at h1
    have habs := abs_lt.mp hm_gt
    have hm_nn : 0 ≤ (m : ℝ) * (2 * Real.pi) := by positivity
    have ha_le_b : -((m : ℝ) * (2 * Real.pi)) ≤ (m : ℝ) * (2 * Real.pi) := by linarith
    have hy_mem : y ∈ Icc (supportEnvelopePolarAngle H (-((m : ℝ) * (2 * Real.pi))))
        (supportEnvelopePolarAngle H ((m : ℝ) * (2 * Real.pi))) :=
      ⟨by rw [(hmul m).2]; linarith, by rw [(hmul m).1]; linarith⟩
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc ha_le_b
      (Differentiable.continuous fun t ↦ (hd_ψ t).differentiableAt).continuousOn hy_mem
    exact ⟨x, hx⟩
  exact ⟨hd_ψ, hpolar, hψ_shift, hψ_mono, hψ_surj⟩

/-! ### 2. Uniform Ahlfors--David Arc-Length Bound -/

private lemma speed_le_polarAngle_deriv {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ) (θ : ℝ) :
    ‖deriv (supportEnvelopeCurve H) θ‖ ≤
      (8 * R₀ ^ 2 / r₀) * deriv (supportEnvelopePolarAngle H) θ := by
  obtain ⟨hd_ψ, _, _, _, _⟩ := supportEnvelopePolarAngle_properties hH hr₀ hδ
  rw [(hd_ψ θ).deriv, norm_deriv_supportEnvelopeCurve hH hδ θ]
  have hlo := (isSupportEnvelope_iff.mp hH).2.2.1 θ
  have hb := norm_supportEnvelopeCurve_bounds hH hr₀ θ
  have hcurv := (isSupportEnvelope_iff.mp hH).2.2.2.2.2 θ
  have hsq_pos : 0 < ‖supportEnvelopeCurve H θ‖ ^ 2 :=
    sq_pos_of_pos (lt_of_lt_of_le (half_pos hr₀) hb.1)
  have hsq_le : ‖supportEnvelopeCurve H θ‖ ^ 2 ≤ 4 * R₀ ^ 2 := by nlinarith [hb.1, hb.2]
  rw [← mul_div_assoc, le_div_iff₀ hsq_pos, div_mul_eq_mul_div, le_div_iff₀ hr₀]
  have hc_nn : 0 ≤ H θ + deriv (deriv H) θ := by linarith
  calc (H θ + deriv (deriv H) θ) * ‖supportEnvelopeCurve H θ‖ ^ 2 * r₀
      ≤ (H θ + deriv (deriv H) θ) * (4 * R₀ ^ 2) * (2 * H θ) := by gcongr; linarith
    _ = 8 * R₀ ^ 2 * (H θ * (H θ + deriv (deriv H) θ)) := by ring

/-- Total perimeter bound $\int_0^{2\pi} \|\gamma'(\theta)\|\,d\theta \le 64 R_0^2 / r_0$. -/
theorem integral_norm_deriv_supportEnvelopeCurve_le {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hrR : r₀ < R₀) (hδ : 0 < δ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (supportEnvelopeCurve H) θ‖ ≤ 64 * R₀ ^ 2 / r₀ := by
  have hR₀ : 0 < R₀ := hr₀.trans hrR
  obtain ⟨hd_ψ, _, hψ_shift, _, _⟩ := supportEnvelopePolarAngle_properties hH hr₀ hδ
  have hγ_c2 := contDiff_supportEnvelopeCurve hH
  have hψ'_cont : Continuous (deriv (supportEnvelopePolarAngle H)) := by
    rw [show deriv (supportEnvelopePolarAngle H) = _ from funext fun θ ↦ (hd_ψ θ).deriv]
    obtain ⟨hc3, _, _, _, _, _⟩ := isSupportEnvelope_iff.mp hH
    have hH''_cont : Continuous (deriv (deriv H)) := (contDiff_succ_iff_deriv.mp
      (hc3.of_le (by decide) : ContDiff ℝ 2 H)).2.2.continuous_deriv le_rfl
    exact (hc3.continuous.mul (hc3.continuous.add hH''_cont)).div
      (hγ_c2.continuous.norm.pow 2) fun θ ↦
        (sq_pos_of_pos (lt_of_lt_of_le (half_pos hr₀)
          (norm_supportEnvelopeCurve_bounds hH hr₀ θ).1)).ne'
  have hle : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (supportEnvelopeCurve H) θ‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (8 * R₀ ^ 2 / r₀) * deriv (supportEnvelopePolarAngle H) θ :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hγ_c2.continuous_deriv one_le_two).norm.intervalIntegrable _ _)
      ((hψ'_cont.const_mul _).intervalIntegrable _ _) fun θ _ ↦
        speed_le_polarAngle_deriv hH hr₀ hδ θ
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ (hd_ψ θ).congr_deriv (hd_ψ θ).deriv.symm)
      (hψ'_cont.intervalIntegrable _ _)] at hle
  have hsh := hψ_shift 0; rw [zero_add] at hsh; rw [hsh] at hle
  have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (supportEnvelopeCurve H) θ‖
      ≤ (8 * R₀ ^ 2 / r₀) * (supportEnvelopePolarAngle H 0 + 2 * Real.pi -
          supportEnvelopePolarAngle H 0) := hle
    _ = (8 * R₀ ^ 2 / r₀) * (2 * Real.pi) := by ring
    _ ≤ (8 * R₀ ^ 2 / r₀) * 8 := mul_le_mul_of_nonneg_left hpi (by positivity)
    _ = 64 * R₀ ^ 2 / r₀ := by ring

/-- Uniform Ahlfors--David chord-arc length estimate on `supportEnvelopeCurve H`: any closed disk
of radius $r > 0$ intercepts arc length at most $(512 R_0^2 / r_0^2) r$. -/
theorem arcLength_supportEnvelopeCurve_le {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hrR : r₀ < R₀) (hδ : 0 < δ)
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (if ‖supportEnvelopeCurve H θ - z‖ ≤ r then ‖deriv (supportEnvelopeCurve H) θ‖ else 0) ≤
        (512 * R₀ ^ 2 / r₀ ^ 2) * r := by
  have hR₀ : 0 < R₀ := hr₀.trans hrR
  obtain ⟨hd_ψ, hpolar, hψ_shift, hψ_mono, hψ_surj⟩ :=
    supportEnvelopePolarAngle_properties hH hr₀ hδ
  let F : ℝ → ℝ := fun θ ↦
    if ‖supportEnvelopeCurve H θ - z‖ ≤ r then ‖deriv (supportEnvelopeCurve H) θ‖ else 0
  have hγ_c2 := contDiff_supportEnvelopeCurve hH
  have hF_meas : MeasurableSet {θ : ℝ | ‖supportEnvelopeCurve H θ - z‖ ≤ r} :=
    (isClosed_le ((hγ_c2.continuous.sub continuous_const).norm) continuous_const).measurableSet
  have hF_eq_ind : F = {θ : ℝ | ‖supportEnvelopeCurve H θ - z‖ ≤ r}.indicator
      (fun θ ↦ ‖deriv (supportEnvelopeCurve H) θ‖) :=
    funext fun θ ↦ by simp [F, Set.indicator_apply]
  have hγ'_cont : Continuous fun θ ↦ ‖deriv (supportEnvelopeCurve H) θ‖ :=
    (hγ_c2.continuous_deriv one_le_two).norm
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦ by
    rw [intervalIntegrable_iff, hF_eq_ind]; exact hγ'_cont.integrableOn_Ioc.indicator hF_meas
  have hψ'_cont : Continuous (deriv (supportEnvelopePolarAngle H)) := by
    rw [show deriv (supportEnvelopePolarAngle H) = _ from funext fun θ ↦ (hd_ψ θ).deriv]
    obtain ⟨hc3, _, _, _, _, _⟩ := isSupportEnvelope_iff.mp hH
    have hH''_cont : Continuous (deriv (deriv H)) := (contDiff_succ_iff_deriv.mp
      (hc3.of_le (by decide) : ContDiff ℝ 2 H)).2.2.continuous_deriv le_rfl
    exact (hc3.continuous.mul (hc3.continuous.add hH''_cont)).div
      (hγ_c2.continuous.norm.pow 2) fun θ ↦
        (sq_pos_of_pos (lt_of_lt_of_le (half_pos hr₀)
          (norm_supportEnvelopeCurve_bounds hH hr₀ θ).1)).ne'
  rcases le_or_gt (r₀ / 8) r with hr_big | hr_small
  · have htot : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (supportEnvelopeCurve H) θ‖ :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le (hF_int 0 (2 * Real.pi))
        (hγ'_cont.intervalIntegrable _ _) fun θ _ ↦ by
          dsimp [F]; split_ifs <;> [exact le_rfl; exact norm_nonneg _]
    have h2 : 64 * R₀ ^ 2 / r₀ ≤ (512 * R₀ ^ 2 / r₀ ^ 2) * r := by
      have hr8 : 1 ≤ 8 * r / r₀ := (le_div_iff₀ hr₀).mpr (by linarith)
      calc 64 * R₀ ^ 2 / r₀ = (64 * R₀ ^ 2 / r₀) * 1 := (mul_one _).symm
        _ ≤ (64 * R₀ ^ 2 / r₀) * (8 * r / r₀) := mul_le_mul_of_nonneg_left hr8 (by positivity)
        _ = (512 * R₀ ^ 2 / r₀ ^ 2) * r := by field_simp [hr₀.ne']; ring
    exact htot.trans ((integral_norm_deriv_supportEnvelopeCurve_le hH hr₀ hrR hδ).trans h2)
  · by_cases hex : ∃ θ₀ : ℝ, ‖supportEnvelopeCurve H θ₀ - z‖ ≤ r
    · obtain ⟨θ₀, hθ₀⟩ := hex
      let q : ℝ := r / r₀; have hq_pos : 0 < q := div_pos hr hr₀
      obtain ⟨a, ha⟩ := hψ_surj (supportEnvelopePolarAngle H θ₀ - Real.pi)
      have hb_val : supportEnvelopePolarAngle H (a + 2 * Real.pi) =
          supportEnvelopePolarAngle H θ₀ + Real.pi := by rw [hψ_shift a, ha]; ring
      have hF_per : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
        have hp1 := periodic_supportEnvelopeCurve hH θ
        have hp2 : deriv (supportEnvelopeCurve H) (θ + 2 * Real.pi) =
            deriv (supportEnvelopeCurve H) θ := by
          have hd := (hγ_c2.differentiable (by simp) (θ + 2 * Real.pi)).hasDerivAt.comp_add_const
            θ (2 * Real.pi)
          rw [funext (periodic_supportEnvelopeCurve hH)] at hd; exact hd.deriv.symm
        dsimp [F]; rw [hp1, hp2]
      have hshift_F : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ = ∫ θ in a..(a + 2 * Real.pi), F θ := by
        simpa [zero_add] using (hF_per.intervalIntegral_add_eq a 0).symm
      have hwidth : ∀ θ ∈ Icc a (a + 2 * Real.pi), ‖supportEnvelopeCurve H θ - z‖ ≤ r →
          |supportEnvelopePolarAngle H θ - supportEnvelopePolarAngle H θ₀| ≤ 16 * q := by
        intro θ hθ hdist
        have hdiff_γ : ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H θ₀‖ ≤ 2 * r :=
          (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by rw [norm_sub_rev z]; linarith)
        have hbθ := (norm_supportEnvelopeCurve_bounds hH hr₀ θ).1
        have hunit_diff : ‖Complex.exp ((supportEnvelopePolarAngle H θ : ℂ) * I) -
            Complex.exp ((supportEnvelopePolarAngle H θ₀ : ℂ) * I)‖ ≤ 8 * q := by
          have hid : (‖supportEnvelopeCurve H θ‖ : ℂ) *
              (Complex.exp ((supportEnvelopePolarAngle H θ : ℂ) * I) -
                Complex.exp ((supportEnvelopePolarAngle H θ₀ : ℂ) * I)) =
              (supportEnvelopeCurve H θ - supportEnvelopeCurve H θ₀) +
                ((‖supportEnvelopeCurve H θ₀‖ - ‖supportEnvelopeCurve H θ‖ : ℝ) : ℂ) *
                  Complex.exp ((supportEnvelopePolarAngle H θ₀ : ℂ) * I) := by
            have hp1 := hpolar θ; have hp2 := hpolar θ₀
            push_cast; linear_combination -hp1 + hp2
          have hnorm_id := congrArg norm hid
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hnorm_id
          have hrhs : ‖(supportEnvelopeCurve H θ - supportEnvelopeCurve H θ₀) +
              ((‖supportEnvelopeCurve H θ₀‖ - ‖supportEnvelopeCurve H θ‖ : ℝ) : ℂ) *
                Complex.exp ((supportEnvelopePolarAngle H θ₀ : ℂ) * I)‖ ≤ 4 * r := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_sub_comm]
            linarith [abs_norm_sub_norm_le (supportEnvelopeCurve H θ) (supportEnvelopeCurve H θ₀)]
          have hle1 : (r₀ / 2) * ‖Complex.exp ((supportEnvelopePolarAngle H θ : ℂ) * I) -
              Complex.exp ((supportEnvelopePolarAngle H θ₀ : ℂ) * I)‖ ≤ 4 * r :=
            (mul_le_mul_of_nonneg_right hbθ (norm_nonneg _)).trans (hnorm_id.le.trans hrhs)
          dsimp [q]; rw [mul_div_assoc', le_div_iff₀ hr₀]; linarith
        let x : ℝ := supportEnvelopePolarAngle H θ - supportEnvelopePolarAngle H θ₀
        have hx_bdd : |x| ≤ Real.pi := abs_le.mpr
          ⟨by dsimp [x]; linarith [hψ_mono.monotone hθ.1, ha],
           by dsimp [x]; linarith [hψ_mono.monotone hθ.2, hb_val]⟩
        have hexp_norm : ‖Complex.exp ((supportEnvelopePolarAngle H θ : ℂ) * I) -
            Complex.exp ((supportEnvelopePolarAngle H θ₀ : ℂ) * I)‖ =
            2 * Real.sin (|x| / 2) := by
          have h1 : Complex.exp ((supportEnvelopePolarAngle H θ : ℂ) * I) -
              Complex.exp ((supportEnvelopePolarAngle H θ₀ : ℂ) * I) =
              Complex.exp ((supportEnvelopePolarAngle H θ₀ : ℂ) * I) *
                (Complex.exp ((x : ℂ) * I) - 1) := by
            rw [mul_sub, mul_one, ← Complex.exp_add]
            rw [show (supportEnvelopePolarAngle H θ₀ : ℂ) * I + (x : ℂ) * I =
              (supportEnvelopePolarAngle H θ : ℂ) * I by dsimp [x]; push_cast; ring]
          rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          have hsq : ‖Complex.exp ((x : ℂ) * I) - 1‖ ^ 2 = (2 * Real.sin (|x| / 2)) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I, ← Complex.ofReal_cos,
              ← Complex.ofReal_sin]
            simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
            have hcos_x : Real.cos x = Real.cos (2 * (|x| / 2)) := by
              rcases le_total 0 x with hx0 | hx0
              · rw [abs_of_nonneg hx0]; ring_nf
              · rw [abs_of_nonpos hx0, ← Real.cos_neg x]; ring_nf
            have hsc := Real.sin_sq_add_cos_sq x
            have hc2 := Real.cos_two_mul' (|x| / 2)
            rw [Real.cos_sq'] at hc2; nlinarith
          have hsin_nn : 0 ≤ 2 * Real.sin (|x| / 2) :=
            mul_nonneg (by norm_num)
              (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
          exact (sq_eq_sq₀ (norm_nonneg _) hsin_nn).mp hsq
        have hj := Real.mul_le_sin (by positivity : 0 ≤ |x| / 2)
          (by linarith : |x| / 2 ≤ Real.pi / 2)
        have hpi4 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
        have hsin_ge : |x| / 4 ≤ Real.sin (|x| / 2) :=
          (by linarith [mul_le_mul_of_nonneg_right hpi4 (by positivity : 0 ≤ |x| / 2)] :
            |x| / 4 ≤ 2 / Real.pi * (|x| / 2)).trans hj
        dsimp [x] at hsin_ge; linarith [hexp_norm ▸ hunit_diff, hsin_ge]
      let v₁ : ℝ := max (supportEnvelopePolarAngle H a)
        (supportEnvelopePolarAngle H θ₀ - 17 * q)
      let v₂ : ℝ := min (supportEnvelopePolarAngle H (a + 2 * Real.pi))
        (supportEnvelopePolarAngle H θ₀ + 17 * q)
      have hv12 : v₁ ≤ v₂ := by
        dsimp [v₁, v₂]; rw [ha, hb_val]
        exact max_le (le_min (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos, hq_pos]))
          (le_min (by linarith [Real.pi_pos, hq_pos]) (by linarith [hq_pos]))
      have hψ_cont : Continuous (supportEnvelopePolarAngle H) :=
        Differentiable.continuous fun t ↦ (hd_ψ t).differentiableAt
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc (by linarith [Real.two_pi_pos] :
        a ≤ a + 2 * Real.pi) hψ_cont.continuousOn
        ⟨le_max_left _ _, hv12.trans (min_le_left _ _)⟩
      obtain ⟨d, hd_mem, hd_eq⟩ := intermediate_value_Icc (by linarith [Real.two_pi_pos] :
        a ≤ a + 2 * Real.pi) hψ_cont.continuousOn
        ⟨(le_max_left _ _).trans hv12, min_le_left _ _⟩
      have hcd : c ≤ d := hψ_mono.le_iff_le.mp (hc_eq.trans_le (hv12.trans_eq hd_eq.symm))
      have hint1 : ∫ θ in a..c, F θ = 0 := by
        rcases max_choice (supportEnvelopePolarAngle H a)
            (supportEnvelopePolarAngle H θ₀ - 17 * q) with hv1_eq | hv1_eq
        · have hca : c = a := hψ_mono.injective (hc_eq.trans hv1_eq)
          simp [hca]
        · refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ hθ ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [uIcc_of_le hc_mem.1] at hθ
          have hψ_le : supportEnvelopePolarAngle H θ ≤
              supportEnvelopePolarAngle H θ₀ - 17 * q :=
            (hψ_mono.monotone hθ.2).trans_eq (hc_eq.trans hv1_eq)
          have hnot : ¬ ‖supportEnvelopeCurve H θ - z‖ ≤ r := fun hdist ↦ by
            have hw := (abs_le.mp (hwidth θ ⟨hθ.1, hθ.2.trans hc_mem.2⟩ hdist)).1
            linarith [hq_pos]
          simp [F, hnot]
      have hint3 : ∫ θ in d..(a + 2 * Real.pi), F θ = 0 := by
        rcases min_choice (supportEnvelopePolarAngle H (a + 2 * Real.pi))
            (supportEnvelopePolarAngle H θ₀ + 17 * q) with hv2_eq | hv2_eq
        · have hdb : d = a + 2 * Real.pi := hψ_mono.injective (hd_eq.trans hv2_eq)
          simp [hdb]
        · refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ hθ ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [uIcc_of_le hd_mem.2] at hθ
          have hψ_ge : supportEnvelopePolarAngle H θ₀ + 17 * q ≤
              supportEnvelopePolarAngle H θ :=
            (hd_eq.trans hv2_eq).symm.trans_le (hψ_mono.monotone hθ.1)
          have hnot : ¬ ‖supportEnvelopeCurve H θ - z‖ ≤ r := fun hdist ↦ by
            have hw := (abs_le.mp (hwidth θ ⟨hd_mem.1.trans hθ.1, hθ.2⟩ hdist)).2
            linarith [hq_pos]
          simp [F, hnot]
      have hint2 : ∫ θ in c..d, F θ ≤ (512 * R₀ ^ 2 / r₀ ^ 2) * r := by
        have hle_cd : ∫ θ in c..d, F θ ≤
            ∫ θ in c..d, (8 * R₀ ^ 2 / r₀) * deriv (supportEnvelopePolarAngle H) θ :=
          intervalIntegral.integral_mono_on hcd (hF_int c d)
            ((hψ'_cont.const_mul _).intervalIntegrable c d) fun θ _ ↦ by
              dsimp [F]; split_ifs
              · exact speed_le_polarAngle_deriv hH hr₀ hδ θ
              · exact mul_nonneg (by positivity)
                  (nonneg_of_mul_nonneg_right
                    ((norm_nonneg _).trans (speed_le_polarAngle_deriv hH hr₀ hδ θ))
                    (by positivity))
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun θ _ ↦ (hd_ψ θ).congr_deriv (hd_ψ θ).deriv.symm)
            (hψ'_cont.intervalIntegrable c d)] at hle_cd
        have hdiff_v : supportEnvelopePolarAngle H d - supportEnvelopePolarAngle H c ≤
            34 * q := by
          rw [hd_eq, hc_eq]; dsimp only [v₁, v₂]
          linarith [min_le_right (supportEnvelopePolarAngle H (a + 2 * Real.pi))
              (supportEnvelopePolarAngle H θ₀ + 17 * q),
            le_max_right (supportEnvelopePolarAngle H a)
              (supportEnvelopePolarAngle H θ₀ - 17 * q)]
        calc ∫ θ in c..d, F θ ≤ (8 * R₀ ^ 2 / r₀) * (34 * q) :=
              hle_cd.trans (mul_le_mul_of_nonneg_left hdiff_v (by positivity))
          _ = (272 * R₀ ^ 2 / r₀ ^ 2) * r := by dsimp [q]; field_simp [hr₀.ne']; ring
          _ ≤ (512 * R₀ ^ 2 / r₀ ^ 2) * r := by gcongr; norm_num
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hF_int a c) (hF_int c d)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hF_int a d) (hF_int d (a + 2 * Real.pi))
      rw [hshift_F, ← hsp2, ← hsp1, hint1, hint3, zero_add, add_zero]
      exact hint2
    · push Not at hex
      have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ = 0 :=
        (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ _ ↦ by
          simp [F, not_le.mpr (hex θ)]).trans intervalIntegral.integral_zero
      rw [hzero]; positivity

/-! ### 3. Dyadic Shirokov Squared-Needle Remainder Integral Bound -/

/-- Uniform $O(M)$ boundary integral bound for the squared Shirokov needle kernel when
$\|\gamma(\theta) - z\| \ge c_0 / m$, depending only on $(r_0, R_0, l, B, c_0)$. -/
theorem exists_norm_integral_fastKernelPoly_sq_le {r₀ R₀ l B c₀ : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ < R₀) (hl : 0 < l) (hB : 0 ≤ B) (hc₀ : 0 < c₀) :
    ∃ C_rem > (0 : ℝ), ∀ {δ : ℝ} {H : ℝ → ℝ}, 0 < δ → IsSupportEnvelope r₀ R₀ δ H →
      ∀ {m : ℕ}, 1 ≤ m → ∀ {z : ℂ} {g : ℝ → ℂ} {M : ℝ},
        0 ≤ M → ContinuousOn g (Icc 0 (2 * Real.pi)) →
        (∀ θ ∈ Icc 0 (2 * Real.pi), ‖g θ‖ ≤ M) →
        (∀ θ ∈ Icc 0 (2 * Real.pi), c₀ / (m : ℝ) ≤ ‖supportEnvelopeCurve H θ - z‖) →
        (∀ θ ∈ Icc 0 (2 * Real.pi),
          Complex.exp (-((θ : ℂ) * I)) * (z - supportEnvelopeCurve H θ) ∈
            shirokovFattenedSquare l (B / (m : ℝ))) →
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖g θ‖ * ‖deriv (supportEnvelopeCurve H) θ‖ *
            (‖(fastKernelPoly l m).eval
              (Complex.exp (-((θ : ℂ) * I)) * (z - supportEnvelopeCurve H θ))‖ ^ 2 /
                ‖supportEnvelopeCurve H θ - z‖) ≤ C_rem * M := by
  have hR₀ : 0 < R₀ := hr₀.trans hrR
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_eval_fastKernelPoly_fattened_le hl hB
  let C_arc : ℝ := 512 * R₀ ^ 2 / r₀ ^ 2
  let C_len : ℝ := 64 * R₀ ^ 2 / r₀
  let C_rem : ℝ := C₀ ^ 2 * l ^ 2 * (C_len + 4 * C_arc / c₀ ^ 2) + 1
  refine ⟨C_rem, by positivity, fun {δ H} hδ hH {m} hm {z g M} hM hg_cont hg_bdd hdist hfat ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let ρ : ℝ := c₀ / (m : ℝ); have hρ_pos : 0 < ρ := div_pos hc₀ hm_pos
  let K : ℕ := m * (Nat.ceil (1 / c₀) + 1)
  have h2K_ge1 : 1 ≤ (2 : ℝ) ^ K * ρ := by
    have hK_gt : (m : ℝ) / c₀ ≤ K := by
      dsimp [K]; push_cast; rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (by linarith)) hm_pos.le
    have hpow : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    have hprod := mul_le_mul_of_nonneg_right (hK_gt.trans hpow) hρ_pos.le
    dsimp [ρ] at hprod ⊢
    rwa [show (m : ℝ) / c₀ * (c₀ / (m : ℝ)) = 1 by field_simp [hm_pos.ne', hc₀.ne']] at hprod
  have hγ_c2 := contDiff_supportEnvelopeCurve hH
  have hγ'_cont : Continuous fun θ ↦ ‖deriv (supportEnvelopeCurve H) θ‖ :=
    (hγ_c2.continuous_deriv one_le_two).norm
  have htot_len := integral_norm_deriv_supportEnvelopeCurve_le hH hr₀ hrR hδ
  let G_k : ℕ → ℝ → ℝ := fun k θ ↦
    if ‖supportEnvelopeCurve H θ - z‖ ≤ (2 : ℝ) ^ (k + 1) * ρ
      then ‖deriv (supportEnvelopeCurve H) θ‖ else 0
  have hGk_int : ∀ k : ℕ, IntervalIntegrable (G_k k) volume 0 (2 * Real.pi) := fun k ↦ by
    have hm_set : MeasurableSet
        {θ : ℝ | ‖supportEnvelopeCurve H θ - z‖ ≤ (2 : ℝ) ^ (k + 1) * ρ} :=
      (isClosed_le ((hγ_c2.continuous.sub continuous_const).norm) continuous_const).measurableSet
    have hind : G_k k = {θ : ℝ | ‖supportEnvelopeCurve H θ - z‖ ≤ (2 : ℝ) ^ (k + 1) * ρ}.indicator
        (fun θ ↦ ‖deriv (supportEnvelopeCurve H) θ‖) :=
      funext fun θ ↦ by simp [G_k, Set.indicator_apply]
    rw [intervalIntegrable_iff, hind]; exact hγ'_cont.integrableOn_Ioc.indicator hm_set
  let U : ℝ → ℝ := fun θ ↦ M * C₀ ^ 2 * l ^ 2 *
    (‖deriv (supportEnvelopeCurve H) θ‖ +
      ∑ k ∈ Finset.range K, (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) * G_k k θ)
  have hsum_int : IntervalIntegrable
      (fun θ ↦ ∑ k ∈ Finset.range K,
        (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) * G_k k θ) volume 0 (2 * Real.pi) := by
    have hs := IntervalIntegrable.sum (Finset.range K)
      (f := fun k θ ↦ (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) * G_k k θ)
      fun k _ ↦ (hGk_int k).const_mul _
    rwa [show (∑ i ∈ Finset.range K, fun θ ↦
        (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ i * ρ) ^ 3)) * G_k i θ) =
      fun θ ↦ ∑ k ∈ Finset.range K,
        (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) * G_k k θ by ext θ; simp] at hs
  have hU_int : IntervalIntegrable U volume 0 (2 * Real.pi) :=
    ((hγ'_cont.intervalIntegrable 0 (2 * Real.pi)).add hsum_int).const_mul _
  have hLHS_int : IntervalIntegrable (fun θ ↦ ‖g θ‖ * ‖deriv (supportEnvelopeCurve H) θ‖ *
      (‖(fastKernelPoly l m).eval
        (Complex.exp (-((θ : ℂ) * I)) * (z - supportEnvelopeCurve H θ))‖ ^ 2 /
          ‖supportEnvelopeCurve H θ - z‖)) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le Real.two_pi_pos.le]
    have hw_cont : ContinuousOn (fun θ : ℝ ↦
        (fastKernelPoly l m).eval
          (Complex.exp (-((θ : ℂ) * I)) * (z - supportEnvelopeCurve H θ)))
        (Icc 0 (2 * Real.pi)) :=
      (fastKernelPoly l m).continuous.comp_continuousOn
        (((Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const).neg).mul
            (continuous_const.sub hγ_c2.continuous)).continuousOn)
    exact (hg_cont.norm.mul hγ'_cont.continuousOn).mul
      ((hw_cont.norm.pow 2).div ((hγ_c2.continuous.sub continuous_const).norm.continuousOn)
        fun θ hθ ↦ (lt_of_lt_of_le hρ_pos (hdist θ hθ)).ne')
  have hpnt : ∀ θ ∈ Icc 0 (2 * Real.pi),
      ‖g θ‖ * ‖deriv (supportEnvelopeCurve H) θ‖ *
        (‖(fastKernelPoly l m).eval
          (Complex.exp (-((θ : ℂ) * I)) * (z - supportEnvelopeCurve H θ))‖ ^ 2 /
            ‖supportEnvelopeCurve H θ - z‖) ≤ U θ := fun θ hθ ↦ by
    let d : ℝ := ‖supportEnvelopeCurve H θ - z‖
    have hd_ge : ρ ≤ d := hdist θ hθ
    have hd_pos : 0 < d := lt_of_lt_of_le hρ_pos hd_ge
    have hw_norm : ‖Complex.exp (-((θ : ℂ) * I)) * (z - supportEnvelopeCurve H θ)‖ = d := by
      rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_sub_rev]
    have hP_le : ‖(fastKernelPoly l m).eval
        (Complex.exp (-((θ : ℂ) * I)) * (z - supportEnvelopeCurve H θ))‖ ≤
        C₀ * l / ((m : ℝ) * d) := by
      have hf1 := hC₀ m hm _ (hfat θ hθ)
      rw [hw_norm] at hf1
      refine hf1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiv : l * ((m : ℝ) * (d / l)) = (m : ℝ) * d := by field_simp [hl.ne']
      nlinarith [mul_pos hC₀_pos hl, hdiv]
    have hker_le : ‖(fastKernelPoly l m).eval
        (Complex.exp (-((θ : ℂ) * I)) * (z - supportEnvelopeCurve H θ))‖ ^ 2 / d ≤
        C₀ ^ 2 * l ^ 2 * (1 / ((m : ℝ) ^ 2 * d ^ 3)) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hP_le 2
      exact (div_le_div_of_nonneg_right hsq hd_pos.le).trans_eq
        (by field_simp [hm_pos.ne', hd_pos.ne'])
    have hdyad : 1 / ((m : ℝ) ^ 2 * d ^ 3) * ‖deriv (supportEnvelopeCurve H) θ‖ ≤
        ‖deriv (supportEnvelopeCurve H) θ‖ + ∑ k ∈ Finset.range K,
          (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) * G_k k θ := by
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K,
          (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) * G_k k θ :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
          (by dsimp [G_k]; split_ifs <;> [exact norm_nonneg _; exact le_rfl])
      rcases le_or_gt ((2 : ℝ) ^ K * ρ) d with hd_far | hd_near
      · have hd1 : 1 ≤ d := h2K_ge1.trans hd_far
        have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * d ^ 3 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hm)) (one_le_pow₀ hd1)
        have hinv1 : 1 / ((m : ℝ) ^ 2 * d ^ 3) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
        linarith [mul_le_mul_of_nonneg_right hinv1 (norm_nonneg (deriv (supportEnvelopeCurve H) θ))]
      · classical
        let S_fin : Finset ℕ := (Finset.range (K + 1)).filter fun k ↦ d < (2 : ℝ) ^ k * ρ
        have hK_mem : K ∈ S_fin := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_self K), hd_near⟩
        let k₀ : ℕ := S_fin.min' ⟨K, hK_mem⟩
        have hk₀_mem : k₀ ∈ S_fin := Finset.min'_mem S_fin ⟨K, hK_mem⟩
        have hk₀_lt : d < (2 : ℝ) ^ k₀ * ρ := (Finset.mem_filter.mp hk₀_mem).2
        have hk₀_le_K : k₀ ≤ K := Nat.lt_succ_iff.mp
          (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1)
        have hk₀_pos : 1 ≤ k₀ := by
          by_contra hk0; have hk0_eq : k₀ = 0 := by omega
          rw [hk0_eq, pow_zero, one_mul] at hk₀_lt; linarith
        let j : ℕ := k₀ - 1
        have hj_lt_K : j < K := by omega
        have hj_not : j ∉ S_fin := fun hj_in ↦ by
          have hle := Finset.min'_le S_fin j hj_in; omega
        have hd_lo : (2 : ℝ) ^ j * ρ ≤ d := by
          by_contra hlt; push Not at hlt
          exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩)
        have hd_hi : d ≤ (2 : ℝ) ^ (j + 1) * ρ := by
          have hjk : j + 1 = k₀ := by omega
          rw [hjk]; exact hk₀_lt.le
        have hGj : G_k j θ = ‖deriv (supportEnvelopeCurve H) θ‖ := by
          dsimp [G_k, d] at hd_hi ⊢; simp [hd_hi]
        have hterm_le : 1 / ((m : ℝ) ^ 2 * d ^ 3) * ‖deriv (supportEnvelopeCurve H) θ‖ ≤
            (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ j * ρ) ^ 3)) * G_k j θ := by
          rw [hGj]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd_lo 3) (by positivity))
        have hle_sum : (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ j * ρ) ^ 3)) * G_k j θ ≤
            ∑ k ∈ Finset.range K, (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) * G_k k θ :=
          Finset.single_le_sum
            (f := fun k ↦ (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) * G_k k θ)
            (fun k _ ↦ mul_nonneg (by positivity)
              (by dsimp [G_k]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]))
            (Finset.mem_range.mpr hj_lt_K)
        linarith [norm_nonneg (deriv (supportEnvelopeCurve H) θ)]
    calc ‖g θ‖ * ‖deriv (supportEnvelopeCurve H) θ‖ *
          (‖(fastKernelPoly l m).eval
            (Complex.exp (-((θ : ℂ) * I)) * (z - supportEnvelopeCurve H θ))‖ ^ 2 / d)
        ≤ M * ‖deriv (supportEnvelopeCurve H) θ‖ *
            (C₀ ^ 2 * l ^ 2 * (1 / ((m : ℝ) ^ 2 * d ^ 3))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hg_bdd θ hθ) (norm_nonneg _))
            hker_le (by positivity) (mul_nonneg hM (norm_nonneg _))
      _ = M * C₀ ^ 2 * l ^ 2 *
            (1 / ((m : ℝ) ^ 2 * d ^ 3) * ‖deriv (supportEnvelopeCurve H) θ‖) := by ring
      _ ≤ U θ := mul_le_mul_of_nonneg_left hdyad (by positivity)
  have hint_le := intervalIntegral.integral_mono_on Real.two_pi_pos.le hLHS_int hU_int hpnt
  have hU_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi), U θ ≤ C_rem * M := by
    dsimp [U]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hγ'_cont.intervalIntegrable _ _) hsum_int,
      intervalIntegral.integral_finsetSum fun k _ ↦ (hGk_int k).const_mul _]
    have hsum_bound : ∑ k ∈ Finset.range K,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) * G_k k θ ≤
        (2 * C_arc / c₀ ^ 2) * ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      have harc := arcLength_supportEnvelopeCurve_le hH hr₀ hrR hδ z
        (r := (2 : ℝ) ^ (k + 1) * ρ) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left harc
        (by positivity : 0 ≤ 1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3))
      refine h1.trans ?_
      have hmρ : (m : ℝ) * ρ = c₀ := mul_div_cancel₀ c₀ hm_pos.ne'
      have hsimp : (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) *
          (C_arc * ((2 : ℝ) ^ (k + 1) * ρ)) =
            (2 * C_arc / c₀ ^ 2) * ((1 / 4 : ℝ) ^ k) := by
        have h4 : ((2 : ℝ) ^ k) ^ 3 * (1 / 4 : ℝ) ^ k = (2 : ℝ) ^ k := by
          calc ((2 : ℝ) ^ k) ^ 3 * (1 / 4 : ℝ) ^ k
              = (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
            _ = (2 : ℝ) ^ k * ((2 : ℝ) * 2 * (1 / 4)) ^ k := by rw [← mul_pow, ← mul_pow]
            _ = (2 : ℝ) ^ k := by norm_num
        rw [pow_succ, ← hmρ]; field_simp [hm_pos.ne', hρ_pos.ne']
        linear_combination C_arc * 2 * h4.symm
      rw [hsimp]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by positivity)
    have hgeom : ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      linarith [show ((1 / 2 : ℝ) ^ K - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K by ring]
    have hsum_le : ∑ k ∈ Finset.range K,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 / ((m : ℝ) ^ 2 * ((2 : ℝ) ^ k * ρ) ^ 3)) * G_k k θ ≤ 4 * C_arc / c₀ ^ 2 :=
      hsum_bound.trans ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring))
    have hcomb := add_le_add htot_len hsum_le
    have hprod := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ M * C₀ ^ 2 * l ^ 2)
    dsimp [C_rem, C_len] at hprod ⊢; nlinarith [hM]
  exact hint_le.trans hU_eval

/-! ### 4. Linear Squared-Needle Fast Cauchy Kernel Polynomial -/

/-- Linear squared-needle Cauchy kernel polynomial of degree at most $8m - 1$, evaluating to
$(1 - \mathrm{fastKernelPoly}_{l, m}(u(z - \zeta))^2) / (\zeta - z)$ for $z \neq \zeta$. -/
noncomputable def fastCauchyKernelSqPoly (l : ℝ) (m : ℕ) (u ζ : ℂ) : ℂ[X] :=
  Polynomial.C (-u) *
    ((1 - fastKernelSqPoly l m).divX).comp (Polynomial.C u * (Polynomial.X - Polynomial.C ζ))

/-- Definitional formula for `fastCauchyKernelSqPoly`. -/
theorem fastCauchyKernelSqPoly_def (l : ℝ) (m : ℕ) (u ζ : ℂ) :
    fastCauchyKernelSqPoly l m u ζ = Polynomial.C (-u) *
      ((1 - fastKernelSqPoly l m).divX).comp
        (Polynomial.C u * (Polynomial.X - Polynomial.C ζ)) := by rfl

/-- Degree bound `(fastCauchyKernelSqPoly l m u ζ).natDegree ≤ 8 * m - 1`. -/
theorem natDegree_fastCauchyKernelSqPoly_le {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 1 ≤ m)
    (u ζ : ℂ) : (fastCauchyKernelSqPoly l m u ζ).natDegree ≤ 8 * m - 1 := by
  have hQ : ((1 - fastKernelSqPoly l m).divX).natDegree ≤ 8 * m - 1 := by
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    have hsub : (1 - fastKernelSqPoly l m).natDegree ≤ 8 * m :=
      (Polynomial.natDegree_sub_le _ _).trans (by simpa using natDegree_fastKernelSqPoly_le hl m)
    omega
  have hlin : (Polynomial.C u * (Polynomial.X - Polynomial.C ζ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  rw [fastCauchyKernelSqPoly_def]
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans (by omega)))

/-- Remainder identity `(ζ - z)⁻¹ - (fastCauchyKernelSqPoly l m u ζ).eval z =
((fastKernelPoly l m).eval (u * (z - ζ)))^2 / (ζ - z)` for $z \neq \zeta$. -/
theorem inv_sub_eval_fastCauchyKernelSqPoly_of_ne (l : ℝ) (m : ℕ) (u : ℂ) {ζ z : ℂ}
    (hne : z ≠ ζ) : (ζ - z)⁻¹ - (fastCauchyKernelSqPoly l m u ζ).eval z =
      ((fastKernelPoly l m).eval (u * (z - ζ))) ^ 2 / (ζ - z) := by
  have hsub_ne : ζ - z ≠ 0 := sub_ne_zero.2 hne.symm
  have hev : (fastCauchyKernelSqPoly l m u ζ).eval z =
      (1 - (fastKernelSqPoly l m).eval (u * (z - ζ))) / (ζ - z) := by
    rw [eq_div_iff hsub_ne, fastCauchyKernelSqPoly_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X]
    exact (by rw [dividedDiffZero_def]; ring :
      -u * ((1 - fastKernelSqPoly l m).divX).eval (u * (z - ζ)) * (ζ - z) =
        (u * (z - ζ)) * (dividedDiffZero (fastKernelSqPoly l m)).eval (u * (z - ζ))).trans
      (eval_mul_dividedDiffZero (eval_zero_fastKernelSqPoly l m) _)
  rw [hev, eval_fastKernelSqPoly]; field_simp [hsub_ne]; ring

/-- Continuity of `θ ↦ (fastCauchyKernelSqPoly l m (exp(-iθ)) (γ θ)).eval z`. -/
theorem continuous_eval_fastCauchyKernelSqPoly (l : ℝ) (m : ℕ) {γ : ℝ → ℂ} (hγ : Continuous γ)
    (z : ℂ) : Continuous fun θ : ℝ ↦
      (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ θ)).eval z := by
  have hcu : Continuous fun θ : ℝ ↦ Complex.exp (-((θ : ℂ) * I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg
  have heq : (fun θ : ℝ ↦
      (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ θ)).eval z) =
      fun θ : ℝ ↦ -Complex.exp (-((θ : ℂ) * I)) *
        ((1 - fastKernelSqPoly l m).divX).eval
          (Complex.exp (-((θ : ℂ) * I)) * (z - γ θ)) := by
    ext θ; simp [fastCauchyKernelSqPoly_def]
  rw [heq]
  exact hcu.neg.mul (((1 - fastKernelSqPoly l m).divX).continuous.comp
    (hcu.mul (continuous_const.sub hγ)))

/-! ### 5. Near-Best Polynomial Approximation on Compact Convex Sets -/

private lemma bestPolyApproxError_image_sub (n : ℕ) (K : Set ℂ) (z₀ : ℂ) (f : ℂ → ℂ) :
    Complex.polyBestError ((fun z ↦ z - z₀) '' K) n (fun w ↦ f (w + z₀)) =
      Complex.polyBestError K n f := by
  apply le_antisymm
  · rw [Complex.polyBestError_def K n f]
    refine le_csInf ⟨_, 0, Nat.zero_le n, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    refine (Complex.polyBestError_le_of_poly (P.comp (X + C z₀))
      ((natDegree_comp_X_add_C_le z₀).trans hP)).trans_eq ?_
    have heq : (fun w ↦ f (w + z₀) - (P.comp (X + C z₀)).eval w) =
        fun w ↦ (fun z ↦ f z - P.eval z) (w + z₀) := by ext; simp [Polynomial.eval_comp]
    rw [heq]
    exact uniformNormOn_image_sub K z₀ (fun z ↦ f z - P.eval z)
  · rw [Complex.polyBestError_def ((fun z ↦ z - z₀) '' K) n]
    refine le_csInf ⟨_, 0, Nat.zero_le n, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    refine (Complex.polyBestError_le_of_poly (Q.comp (X + C (-z₀)))
      ((natDegree_comp_X_add_C_le (-z₀)).trans hQ)).trans_eq ?_
    have h_img : Complex.supNormOn ((fun z ↦ z - z₀) '' K) (fun w ↦ f (w + z₀) - Q.eval w) =
        Complex.supNormOn ((fun z ↦ z - z₀) '' K)
          (fun w ↦ (fun z ↦ f z - (Q.comp (X + C (-z₀))).eval z) (w + z₀)) :=
      Complex.supNormOn_congr fun w _ ↦ by simp [Polynomial.eval_comp, sub_eq_add_neg]
    rw [h_img]
    exact (uniformNormOn_image_sub K z₀ _).symm

private lemma memDiskAlgebraOn_image_sub {K : Set ℂ} {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K f)
    (z₀ : ℂ) : MemDiskAlgebraOn ((fun z ↦ z - z₀) '' K) (fun w ↦ f (w + z₀)) := by
  rw [memDiskAlgebraOn_iff] at hf ⊢
  have hint_eq : interior ((fun z ↦ z - z₀) '' K) = (fun z ↦ z - z₀) '' interior K := by
    simpa using ((Homeomorph.subRight z₀).image_interior K).symm
  refine ⟨hf.1.comp (continuous_id.add continuous_const).continuousOn ?_,
    hf.2.comp (differentiable_id.add_const z₀).differentiableOn ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; simpa using hz
  · rw [hint_eq]; rintro _ ⟨z, hz, rfl⟩; simpa using hz

private lemma exists_outer_supportEnvelopeDomain {K : Set ℂ} {r₀ R₀ : ℝ}
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hr₀ : 0 < r₀) (hrR : r₀ < R₀)
    (h_in : closedBall (0 : ℂ) r₀ ⊆ K) (h_out : K ⊆ closedBall (0 : ℂ) R₀)
    {m : ℕ} (hm : 8 ≤ m) :
    ∃ Ω_out : Set ℂ, IsOpen Ω_out ∧ StarConvex ℝ (0 : ℂ) Ω_out ∧ Ω_out ⊆ interior K ∧
      closure (supportEnvelopeDomain (smoothSupportFun K r₀ R₀ m)) ⊆ Ω_out := by
  have hK_ne : K.Nonempty := ⟨0, h_in (mem_closedBall_self hr₀.le)⟩
  let k_big : ℕ := Nat.ceil (4 * R₀ / r₀) + 2
  have hk_m : 8 ≤ k_big * m := by dsimp [k_big]; nlinarith
  let H_m := smoothSupportFun K r₀ R₀ m
  let H_out := smoothSupportFun K r₀ R₀ (k_big * m)
  have hH_m := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR h_in h_out hm
  have hH_out := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR h_in h_out hk_m
  refine ⟨supportEnvelopeDomain H_out, isOpen_supportEnvelopeDomain hH_out.1,
    (convex_supportEnvelopeDomain H_out).starConvex (zero_mem_supportEnvelopeDomain hH_out.1 hr₀),
    fun w hw ↦ ?_, ?_⟩
  · have hball : ball w (3 * r₀ / (2 * ((k_big * m : ℕ) : ℝ))) ⊆ K :=
      ball_subset_of_forall_re_le_convexSupportFun_sub hK_compact hK_convex hK_ne fun φ ↦
        ((mem_supportEnvelopeDomain_iff.mp hw φ).le).trans (hH_out.2 φ).2
    exact mem_interior.mpr ⟨_, hball, isOpen_ball, mem_ball_self (by positivity)⟩
  · rw [closure_supportEnvelopeDomain_eq hH_m.1 hr₀]
    intro w hw; rw [mem_supportEnvelopeDomain_iff]; intro φ
    have h1 : (w * Complex.exp (-((φ : ℂ) * I))).re ≤
        convexSupportFun K φ - 3 * r₀ / (2 * (m : ℝ)) := (hw φ).trans (hH_m.2 φ).2
    have h2 : convexSupportFun K φ - 2 * R₀ / ((k_big * m : ℕ) : ℝ) ≤ H_out φ := (hH_out.2 φ).1
    have hk_gt : 4 * R₀ / r₀ < k_big :=
      (Nat.le_ceil _).trans_lt (by dsimp [k_big]; exact_mod_cast Nat.lt_add_of_pos_right two_pos)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hrat : 2 * R₀ / ((k_big * m : ℕ) : ℝ) < 3 * r₀ / (2 * (m : ℝ)) := by
      push_cast; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(div_lt_iff₀ hr₀).mp hk_gt]
    linarith

private lemma exists_nearBestPolySeq_convex_origin {K : Set ℂ} {r₀ R₀ : ℝ}
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hr₀ : 0 < r₀) (hrR : r₀ < R₀)
    (h_in : closedBall (0 : ℂ) r₀ ⊆ interior K) (h_out : K ⊆ closedBall (0 : ℂ) R₀)
    {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K f) :
    ∃ p : ℕ → ℂ[X], IsNearBestPolySeq K f p ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior K →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ f z - (p n).eval z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  have hR₀ : 0 < R₀ := hr₀.trans hrR
  have hK_in : closedBall (0 : ℂ) r₀ ⊆ K := h_in.trans interior_subset
  have hK_ne : K.Nonempty := ⟨0, hK_in (mem_closedBall_self hr₀.le)⟩
  let l : ℝ := 4 * R₀; have hl : 0 < l := by dsimp [l]; positivity
  let B : ℝ := 2 * R₀; have hB : 0 ≤ B := by dsimp [B]; positivity
  let c₀ : ℝ := 3 * r₀ / 2; have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨C_rem, hC_rem_pos, hC_rem⟩ :=
    exists_norm_integral_fastKernelPoly_sq_le hr₀ hrR hl hB hc₀
  choose p_star hp_star_deg hp_star_err using fun n ↦
    exists_bestPolyApprox hK_compact hf.continuousOn n
  let g_res : ℕ → ℂ → ℂ := fun n z ↦ f z - (p_star n).eval z
  let γ_seq : ℕ → ℝ → ℂ := fun m ↦ supportEnvelopeCurve (smoothSupportFun K r₀ R₀ m)
  let Q_op : ℕ → ℂ[X] := fun n ↦
    let m : ℕ := n / 8
    polyIntervalIntegral 0 (2 * Real.pi) (8 * m - 1) fun θ ↦
      Polynomial.C ((2 * (Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * g_res n (γ_seq m θ)) *
        fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)
  let p : ℕ → ℂ[X] := fun n ↦ if 64 ≤ n then p_star n + Q_op n else p_star n
  have hp_deg : ∀ n ≥ 1, (p n).natDegree ≤ n := fun n _ ↦ by
    dsimp [p]; split_ifs with hn64
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (hp_star_deg n) ?_)
      exact (natDegree_polyIntervalIntegral_le _ _ _ _).trans (by omega)
    · exact hp_star_deg n
  have hQ_eval : ∀ {n : ℕ}, 64 ≤ n → ∀ z : ℂ,
      (Q_op n).eval z = ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * (Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq (n / 8)) θ * g_res n (γ_seq (n / 8) θ) *
          (fastCauchyKernelSqPoly l (n / 8) (Complex.exp (-((θ : ℂ) * I)))
            (γ_seq (n / 8) θ)).eval z := by
    intro n hn64 z
    let m : ℕ := n / 8; have hm : 8 ≤ m := by dsimp [m]; omega
    have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm
    have hγ_c2 := contDiff_supportEnvelopeCurve hH_env.1
    obtain ⟨Ω_out, _, _, hΩ_sub_int, hcl_sub⟩ :=
      exists_outer_supportEnvelopeDomain hK_compact hK_convex hr₀ hrR hK_in h_out hm
    have hγ_in_K : ∀ θ, γ_seq m θ ∈ K := fun θ ↦ interior_subset (hΩ_sub_int
      (hcl_sub (frontier_subset_closure
        (supportEnvelopeCurve_mem_frontier hH_env.1 hr₀ (by positivity) θ))))
    have hg_cont : Continuous fun θ : ℝ ↦
        (2 * (Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * g_res n (γ_seq m θ) :=
      (continuous_const.mul (hγ_c2.continuous_deriv one_le_two)).mul
        ((hf.continuousOn.sub (p_star n).continuousOn).comp_continuous hγ_c2.continuous hγ_in_K)
    have hF_deg : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).natDegree ≤
          8 * m - 1 :=
      fun θ _ ↦ natDegree_fastCauchyKernelSqPoly_le hl (by omega) _ _
    have hF_cont : ∀ w : ℂ, ContinuousOn (fun θ : ℝ ↦
        (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).eval w)
        (uIcc (0 : ℝ) (2 * Real.pi)) := fun w ↦
      (continuous_eval_fastCauchyKernelSqPoly l m hγ_c2.continuous w).continuousOn
    have htot_deg : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        (Polynomial.C ((2 * (Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * g_res n (γ_seq m θ)) *
          fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).natDegree ≤
            8 * m - 1 :=
      fun θ hθ ↦ (Polynomial.natDegree_C_mul_le _ _).trans (hF_deg θ hθ)
    have hint_coeff : ∀ k ≤ 8 * m - 1, IntervalIntegrable (fun θ : ℝ ↦
        (Polynomial.C ((2 * (Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * g_res n (γ_seq m θ)) *
          fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).coeff k)
        volume 0 (2 * Real.pi) := fun k _ ↦
      intervalIntegrable_coeff_C_mul_of_continuousOn
        (hg_cont.intervalIntegrable 0 (2 * Real.pi)) hF_deg hF_cont k
    dsimp [Q_op]
    rw [eval_polyIntervalIntegral htot_deg hint_coeff z]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C]; rfl
  have hfat_all : ∀ {m : ℕ} (hm : 8 ≤ m) {z : ℂ}, z ∈ K → ∀ θ : ℝ,
      Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ) ∈ shirokovFattenedSquare l (B / (m : ℝ)) := by
    intro m hm z hz θ
    have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm
    have hnorm_w : ‖Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ)‖ ≤ 3 * R₀ := by
      rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (norm_sub_le z (γ_seq m θ)).trans
        (by linarith [mem_closedBall_zero_iff.mp (h_out hz),
          (norm_supportEnvelopeCurve_bounds hH_env.1 hr₀ θ).2])
    have hre_γ : (γ_seq m θ * Complex.exp (-((θ : ℂ) * I))).re =
        smoothSupportFun K r₀ R₀ m θ := by
      dsimp [γ_seq]; rw [supportEnvelopeCurve_def, mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one]; simp
    have hre_w : (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ)).re ≤ B / (m : ℝ) := by
      rw [mul_sub, Complex.sub_re, mul_comm _ z, mul_comm _ (γ_seq m θ), hre_γ]
      dsimp [B]; linarith [re_mul_exp_neg_le_convexSupportFun hK_compact hz θ, (hH_env.2 θ).1]
    have hδ_nn : 0 ≤ B / (m : ℝ) := by positivity
    rw [mem_shirokovFattenedSquare_iff]
    refine ⟨?_, hre_w, ?_⟩
    · have := (abs_le.mp
        (Complex.abs_re_le_norm (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ)))).1
      dsimp [l]; linarith
    · have := Complex.abs_im_le_norm (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))
      dsimp [l]; linarith
  have hnear : IsNearBestPolySeq K f p := by
    rw [isNearBestPolySeq_iff]
    refine ⟨hp_deg, 2 + C_rem / (2 * Real.pi),
      by linarith [div_pos hC_rem_pos Real.two_pi_pos], fun n hn1 ↦ ?_⟩
    dsimp [p]; split_ifs with hn64
    · let m : ℕ := n / 8; have hm : 8 ≤ m := by dsimp [m]; omega
      have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm
      have hγ_c2 := contDiff_supportEnvelopeCurve hH_env.1
      have h_alg : MemDiskAlgebraOn K (fun z ↦ f z - (p_star n + Q_op n).eval z) :=
        hf.sub (memDiskAlgebraOn_eval_polynomial K (p_star n + Q_op n))
      rw [supNormOn_eq_frontier_of_memDiskAlgebraOn hK_compact h_alg]
      refine Complex.supNormOn_le (fun z hz_fr ↦ ?_)
        (mul_nonneg (by positivity) (Complex.polyBestError_nonneg K n f))
      have hz_K : z ∈ K := hK_compact.isClosed.frontier_subset hz_fr
      have hz_not_int : z ∉ interior K := fun hz_i ↦ hz_fr.2 hz_i
      have hsplit_z : f z - (p_star n + Q_op n).eval z = g_res n z - (Q_op n).eval z := by
        dsimp [g_res]; simp [Polynomial.eval_add]; ring
      rw [hsplit_z]
      have hg_norm_le : ∀ w ∈ K, ‖g_res n w‖ ≤ Complex.polyBestError K n f := fun w hw ↦
        (Complex.norm_le_supNormOn hK_compact
          (hf.continuousOn.sub (p_star n).continuousOn) hw).trans_eq (hp_star_err n)
      obtain ⟨Ω_out, hΩ_open, hΩ_star, hΩ_sub_int, hcl_sub⟩ :=
        exists_outer_supportEnvelopeDomain hK_compact hK_convex hr₀ hrR hK_in h_out hm
      have hz_not_out : z ∉ Ω_out := fun hz_o ↦ hz_not_int (hΩ_sub_int hz_o)
      have hγ_in_out : ∀ θ, γ_seq m θ ∈ Ω_out := fun θ ↦
        hcl_sub (frontier_subset_closure
          (supportEnvelopeCurve_mem_frontier hH_env.1 hr₀ (by positivity) θ))
      have hγ_in_K : ∀ θ, γ_seq m θ ∈ K := fun θ ↦ interior_subset (hΩ_sub_int (hγ_in_out θ))
      have hdist_z : ∀ θ ∈ Icc 0 (2 * Real.pi), c₀ / (m : ℝ) ≤ ‖γ_seq m θ - z‖ := fun θ _ ↦ by
        have hcl : γ_seq m θ ∈ closure (supportEnvelopeDomain (smoothSupportFun K r₀ R₀ m)) :=
          frontier_subset_closure (supportEnvelopeCurve_mem_frontier hH_env.1 hr₀ (by positivity) θ)
        rw [closure_supportEnvelopeDomain_eq hH_env.1 hr₀] at hcl
        have hb_sub : ball (γ_seq m θ) (c₀ / (m : ℝ)) ⊆ K :=
          ball_subset_of_forall_re_le_convexSupportFun_sub hK_compact hK_convex hK_ne fun φ ↦
            (hcl φ).trans ((hH_env.2 φ).2.trans_eq (by dsimp [c₀]; ring))
        by_contra hlt; push Not at hlt
        have hz_ball : z ∈ ball (γ_seq m θ) (c₀ / (m : ℝ)) := by
          rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt
        exact hz_not_int (mem_interior.mpr ⟨_, hb_sub, isOpen_ball, hz_ball⟩)
      have hcauchy0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (γ_seq m) θ * (g_res n (γ_seq m θ) / (γ_seq m θ - z)) = 0 := by
        have hdiff_g : DifferentiableOn ℂ (fun w ↦ g_res n w / (w - z)) Ω_out :=
          ((hf.differentiableOn.mono hΩ_sub_int).sub (p_star n).differentiableOn).div
            (differentiableOn_id.sub (differentiableOn_const z))
            fun w hw ↦ sub_ne_zero.mpr fun hEq ↦ hz_not_out (hEq ▸ hw)
        simpa [smul_eq_mul] using TauCeti.Contour.cauchyTheorem_starConvex
          hΩ_star hΩ_open hdiff_g (isPiecewiseC1On_supportEnvelopeCurve hH_env.1)
          (fun θ _ ↦ hγ_in_out θ)
          (by simpa [γ_seq] using ((periodic_supportEnvelopeCurve hH_env.1) 0).symm)
      have hQ_rem : (Q_op n).eval z = -(2 * (Real.pi : ℂ) * I)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
            (((fastKernelPoly l m).eval
              (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 / (γ_seq m θ - z)) := by
        have h0_mul : (2 * (Real.pi : ℂ) * I)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv (γ_seq m) θ * (g_res n (γ_seq m θ) / (γ_seq m θ - z)) = 0 := by
          rw [hcauchy0, mul_zero]
        have hint1 : IntervalIntegrable (fun θ : ℝ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
            (deriv (γ_seq m) θ * (g_res n (γ_seq m θ) / (γ_seq m θ - z))))
            volume 0 (2 * Real.pi) := by
          refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
          refine continuous_const.mul (hγ_c2.continuous_deriv one_le_two |>.mul ?_)
          refine ((hf.continuousOn.sub (p_star n).continuousOn).comp_continuous
            hγ_c2.continuous hγ_in_K).div (hγ_c2.continuous.sub continuous_const) fun θ h0 ↦ ?_
          exact hz_not_out (sub_eq_zero.mp h0 ▸ hγ_in_out θ)
        have hint2 : IntervalIntegrable (fun θ : ℝ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
            deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
              (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I)))
                (γ_seq m θ)).eval z) volume 0 (2 * Real.pi) :=
          (((continuous_const.mul (hγ_c2.continuous_deriv one_le_two)).mul
            ((hf.continuousOn.sub (p_star n).continuousOn).comp_continuous
              hγ_c2.continuous hγ_in_K)).mul
            (continuous_eval_fastCauchyKernelSqPoly l m hγ_c2.continuous z)).intervalIntegrable
              0 (2 * Real.pi)
        rw [← sub_zero ((Q_op n).eval z), hQ_eval hn64 z, ← h0_mul]
        change (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (2 * (Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
              (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).eval z) -
          (2 * (Real.pi : ℂ) * I)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv (γ_seq m) θ * (g_res n (γ_seq m θ) / (γ_seq m θ - z)) = _
        rw [← intervalIntegral.integral_const_mul, ← neg_sub,
          ← intervalIntegral.integral_sub hint1 hint2, neg_mul,
          ← intervalIntegral.integral_const_mul]
        congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hne : z ≠ γ_seq m θ := fun hEq ↦ hz_not_out (hEq ▸ hγ_in_out θ)
        have hrem := inv_sub_eval_fastCauchyKernelSqPoly_of_ne l m
          (Complex.exp (-((θ : ℂ) * I))) hne
        calc (2 * (Real.pi : ℂ) * I)⁻¹ *
                (deriv (γ_seq m) θ * (g_res n (γ_seq m θ) / (γ_seq m θ - z))) -
              (2 * (Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
                (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).eval z
            = (2 * (Real.pi : ℂ) * I)⁻¹ * (deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
                ((γ_seq m θ - z)⁻¹ -
                  (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I)))
                    (γ_seq m θ)).eval z)) := by ring
          _ = (2 * (Real.pi : ℂ) * I)⁻¹ * (deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
                (((fastKernelPoly l m).eval
                  (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 /
                    (γ_seq m θ - z))) := by rw [hrem]
      have hQ_norm :
          ‖(Q_op n).eval z‖ ≤ (C_rem / (2 * Real.pi)) * Complex.polyBestError K n f := by
        rw [hQ_rem, norm_mul, norm_neg, norm_inv, norm_mul, norm_mul, norm_I, mul_one,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hg_on_cont : ContinuousOn (fun θ ↦ g_res n (γ_seq m θ)) (Icc 0 (2 * Real.pi)) :=
          ((hf.continuousOn.sub (p_star n).continuousOn).comp_continuous
            hγ_c2.continuous hγ_in_K).continuousOn
        have hrem_int := hC_rem (by positivity) hH_env.1 (by omega)
          (Complex.polyBestError_nonneg K n f) hg_on_cont
          (fun θ _ ↦ hg_norm_le (γ_seq m θ) (hγ_in_K θ)) hdist_z
          (fun θ _ ↦ hfat_all hm hz_K θ)
        have hnorm_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
              (((fastKernelPoly l m).eval
                (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 / (γ_seq m θ - z))‖ ≤
            C_rem * Complex.polyBestError K n f := by
          refine (intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
            (Filter.Eventually.of_forall fun θ _ ↦ ?_) ?_).trans hrem_int
          · rw [norm_mul, norm_mul, norm_div, Complex.norm_pow, mul_comm ‖deriv (γ_seq m) θ‖]
          · refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le Real.two_pi_pos.le]
            have hw_c : ContinuousOn (fun θ : ℝ ↦
                (fastKernelPoly l m).eval (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ)))
                (Icc 0 (2 * Real.pi)) :=
              (fastKernelPoly l m).continuous.comp_continuousOn
                (((Complex.continuous_exp.comp
                  (Complex.continuous_ofReal.mul continuous_const).neg).mul
                    (continuous_const.sub hγ_c2.continuous)).continuousOn)
            exact (hg_on_cont.norm.mul (hγ_c2.continuous_deriv one_le_two).norm.continuousOn).mul
              ((hw_c.norm.pow 2).div ((hγ_c2.continuous.sub continuous_const).norm.continuousOn)
                fun θ hθ ↦ (lt_of_lt_of_le (by positivity) (hdist_z θ hθ)).ne')
        exact (mul_le_mul_of_nonneg_left hnorm_int (by positivity)).trans_eq (by ring)
      calc ‖g_res n z - (Q_op n).eval z‖
          ≤ ‖g_res n z‖ + ‖(Q_op n).eval z‖ := norm_sub_le _ _
        _ ≤ Complex.polyBestError K n f +
              (C_rem / (2 * Real.pi)) * Complex.polyBestError K n f :=
            add_le_add (hg_norm_le z hz_K) hQ_norm
        _ ≤ (2 + C_rem / (2 * Real.pi)) * Complex.polyBestError K n f := by
            nlinarith [Complex.polyBestError_nonneg K n f]
    · rw [hp_star_err n]
      nlinarith [Complex.polyBestError_nonneg K n f, div_pos hC_rem_pos Real.two_pi_pos]
  refine ⟨p, hnear, fun E hE_compact hE_sub ↦ ?_⟩
  obtain ⟨d, hd_pos, hd_E⟩ := exists_re_le_convexSupportFun_sub_of_isCompact
    hK_compact hE_compact hE_sub
  let d' : ℝ := min d R₀; have hd'_pos : 0 < d' := lt_min hd_pos hR₀
  let ε_E : ℝ := d' / (2 * l)
  have hε_pos : 0 < ε_E := div_pos hd'_pos (by positivity)
  have hε_lt1 : ε_E < 1 := by
    dsimp [ε_E, l]; rw [div_lt_one (by positivity)]; linarith [min_le_right d R₀]
  obtain ⟨C_exp, hC_exp_pos, hC_exp⟩ :=
    exists_norm_eval_fastKernelPoly_le_exp_of_re_le hl hε_pos hε_lt1
  let c : ℝ := ε_E / 192; have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc_pos, ?_⟩
  let M_exp : ℝ := (Complex.supNormOn K f + 1) * (64 * R₀ ^ 2 / r₀) * C_exp ^ 2 / (Real.pi * d')
  have hM_exp_nn : 0 ≤ M_exp := by
    have := Complex.supNormOn_nonneg K f; dsimp [M_exp]; positivity
  let N₀ : ℕ := max 64 (8 * (Nat.ceil (4 * R₀ / d') + 8))
  refine ereal_limsup_mul_exp_eq_zero_of_eventually_le
    (Eventually.of_forall fun n ↦ Complex.supNormOn_nonneg E _) (C := M_exp) (c₀ := 2 * c)
    (by linarith) (Filter.eventually_atTop.mpr ⟨N₀, fun n hnN₀ ↦ ?_⟩)
  have hn64 : 64 ≤ n := (le_max_left _ _).trans hnN₀
  let m : ℕ := n / 8
  have hm8 : 8 ≤ m := by dsimp [m]; omega
  have hm_ge : 4 * R₀ / d' < m := by
    have h1 : 8 * (Nat.ceil (4 * R₀ / d') + 8) ≤ n := (le_max_right _ _).trans hnN₀
    have h2 : Nat.ceil (4 * R₀ / d') + 8 ≤ m := by dsimp [m]; omega
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (4 * R₀ / d') < m))
  have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm8
  have hγ_c2 := contDiff_supportEnvelopeCurve hH_env.1
  obtain ⟨Ω_out, hΩ_open, hΩ_star, hΩ_sub_int, hcl_sub⟩ :=
    exists_outer_supportEnvelopeDomain hK_compact hK_convex hr₀ hrR hK_in h_out hm8
  have hγ_in_out : ∀ θ, γ_seq m θ ∈ Ω_out := fun θ ↦
    hcl_sub (frontier_subset_closure
      (supportEnvelopeCurve_mem_frontier hH_env.1 hr₀ (by positivity) θ))
  have hγ_in_K : ∀ θ, γ_seq m θ ∈ K := fun θ ↦ interior_subset (hΩ_sub_int (hγ_in_out θ))
  refine Complex.supNormOn_le (fun z hzE ↦ ?_) (mul_nonneg hM_exp_nn (Real.exp_pos _).le)
  have hzK : z ∈ K := interior_subset (hE_sub hzE)
  have h2R_lt : 2 * R₀ / (m : ℝ) < d' / 2 := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hm_pos]; linarith [(div_lt_iff₀ hd'_pos).mp hm_ge]
  have hz_re_margin : ∀ φ : ℝ,
      (z * Complex.exp (-((φ : ℂ) * I))).re ≤
        smoothSupportFun K r₀ R₀ m φ - d' / 2 := fun φ ↦ by
    linarith [hd_E z hzE φ, (hH_env.2 φ).1, min_le_left d R₀]
  have hz_in_Ω : z ∈ supportEnvelopeDomain (smoothSupportFun K r₀ R₀ m) := by
    rw [mem_supportEnvelopeDomain_iff]; intro φ; linarith [hz_re_margin φ]
  have hγ_ne_z : ∀ θ : ℝ, γ_seq m θ ≠ z := fun θ hEq ↦ by
    have hmem := supportEnvelopeCurve_mem_frontier hH_env.1 hr₀ (by positivity) θ
    dsimp [γ_seq] at hEq
    rw [(isOpen_supportEnvelopeDomain hH_env.1).frontier_eq, hEq] at hmem
    exact hmem.2 hz_in_Ω
  have hcif : g_res n z = (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (γ_seq m) θ * (g_res n (γ_seq m θ) / (γ_seq m θ - z)) := by
    have hdiff_g : DifferentiableOn ℂ (g_res n) Ω_out :=
      (hf.differentiableOn.mono hΩ_sub_int).sub (p_star n).differentiableOn
    have hc := TauCeti.Contour.cauchyIntegralFormula_starConvex
      hΩ_star hΩ_open hdiff_g (isPiecewiseC1On_supportEnvelopeCurve hH_env.1)
      (fun θ _ ↦ hγ_in_out θ)
      (by simpa [γ_seq] using ((periodic_supportEnvelopeCurve hH_env.1) 0).symm)
      (fun θ _ ↦ hγ_ne_z θ)
    have hwind := windingNumber_supportEnvelopeCurve_eq_one hH_env.1 hr₀ (by positivity) hz_in_Ω
    rw [hwind, mul_one] at hc
    have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hc' : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (γ_seq m) θ * (g_res n (γ_seq m θ) / (γ_seq m θ - z)) =
        (2 * (Real.pi : ℂ) * I) * g_res n z := by simpa [γ_seq, smul_eq_mul] using hc
    rw [hc', inv_mul_cancel_left₀ h2pi_ne]
  have hp_eq : f z - (p n).eval z = g_res n z - (Q_op n).eval z := by
    dsimp [p, g_res]; simp [hn64, Polynomial.eval_add]; ring
  rw [hp_eq]
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
      (deriv (γ_seq m) θ * (g_res n (γ_seq m θ) / (γ_seq m θ - z))))
      volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
    refine continuous_const.mul (hγ_c2.continuous_deriv one_le_two |>.mul ?_)
    exact ((hf.continuousOn.sub (p_star n).continuousOn).comp_continuous
      hγ_c2.continuous hγ_in_K).div (hγ_c2.continuous.sub continuous_const) fun θ h0 ↦
        hγ_ne_z θ (sub_eq_zero.mp h0)
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
      deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
        (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I)))
          (γ_seq m θ)).eval z) volume 0 (2 * Real.pi) :=
    (((continuous_const.mul (hγ_c2.continuous_deriv one_le_two)).mul
      ((hf.continuousOn.sub (p_star n).continuousOn).comp_continuous
        hγ_c2.continuous hγ_in_K)).mul
      (continuous_eval_fastCauchyKernelSqPoly l m hγ_c2.continuous z)).intervalIntegrable
        0 (2 * Real.pi)
  have hdiff_int : g_res n z - (Q_op n).eval z = (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
        (((fastKernelPoly l m).eval (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 /
          (γ_seq m θ - z)) := by
    rw [hcif, hQ_eval hn64 z]
    change (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (γ_seq m) θ * (g_res n (γ_seq m θ) / (γ_seq m θ - z))) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * (Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
          (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).eval z) = _
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hrem := inv_sub_eval_fastCauchyKernelSqPoly_of_ne l m
      (Complex.exp (-((θ : ℂ) * I))) (hγ_ne_z θ).symm
    calc (2 * (Real.pi : ℂ) * I)⁻¹ *
            (deriv (γ_seq m) θ * (g_res n (γ_seq m θ) / (γ_seq m θ - z))) -
          (2 * (Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
            (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).eval z
        = (2 * (Real.pi : ℂ) * I)⁻¹ * (deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
            ((γ_seq m θ - z)⁻¹ - (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I)))
              (γ_seq m θ)).eval z)) := by ring
      _ = (2 * (Real.pi : ℂ) * I)⁻¹ * (deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
            (((fastKernelPoly l m).eval
              (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 /
                (γ_seq m θ - z))) := by rw [hrem]
  rw [hdiff_int, norm_mul, norm_inv, norm_mul, norm_mul, norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hg_le_f : ∀ θ : ℝ, ‖g_res n (γ_seq m θ)‖ ≤ Complex.supNormOn K f + 1 := fun θ ↦ by
    have h1 : ‖g_res n (γ_seq m θ)‖ ≤ Complex.polyBestError K n f :=
      (Complex.norm_le_supNormOn hK_compact
        (hf.continuousOn.sub (p_star n).continuousOn) (hγ_in_K θ)).trans_eq (hp_star_err n)
    linarith [Complex.polyBestError_le_supNormOn K n f]
  have hw_exp : ∀ θ : ℝ, ‖((fastKernelPoly l m).eval
      (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 / (γ_seq m θ - z)‖ ≤
      (2 * C_exp ^ 2 / d') * Real.exp (-(ε_E / 6) * (m : ℝ)) := fun θ ↦ by
    let w : ℂ := Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ)
    have hre_γ : (γ_seq m θ * Complex.exp (-((θ : ℂ) * I))).re =
        smoothSupportFun K r₀ R₀ m θ := by
      dsimp [γ_seq]; rw [supportEnvelopeCurve_def, mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one]; simp
    have hw_re : w.re ≤ -ε_E * l := by
      dsimp [w, ε_E]; rw [mul_sub, Complex.sub_re, mul_comm _ z, mul_comm _ (γ_seq m θ), hre_γ]
      have := hz_re_margin θ; field_simp [hl.ne']; linarith
    have hw_norm : ‖w‖ ≤ 3 * R₀ := by
      dsimp [w]; rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (norm_sub_le z (γ_seq m θ)).trans
        (by linarith [mem_closedBall_zero_iff.mp (h_out hzK),
          (norm_supportEnvelopeCurve_bounds hH_env.1 hr₀ θ).2])
    have hw_sq : w ∈ shirokovSquare l := by
      rw [mem_shirokovSquare_iff]
      have h1 := (abs_le.mp (Complex.abs_re_le_norm w)).1
      have h2 := Complex.abs_im_le_norm w
      refine ⟨by dsimp [l]; linarith, hw_re.trans (by linarith [mul_pos hε_pos hl]),
        by dsimp [l]; linarith⟩
    have hP_bd := hC_exp m (by omega) w hw_sq hw_re
    have hdist_lo : d' / 2 ≤ ‖γ_seq m θ - z‖ := by
      have hn_eq : ‖γ_seq m θ - z‖ = ‖w‖ := by
        dsimp [w]; rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_sub_rev]
      rw [hn_eq]
      have h1 := (abs_le.mp (Complex.abs_re_le_norm w)).1
      have he : ε_E * l = d' / 2 := by dsimp [ε_E]; field_simp [hl.ne']
      linarith
    rw [norm_div, Complex.norm_pow]
    have hsq_bd : ‖(fastKernelPoly l m).eval w‖ ^ 2 ≤
        C_exp ^ 2 * Real.exp (-(ε_E / 6) * (m : ℝ)) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hP_bd 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      exact congrArg (C_exp ^ 2 * ·) (congrArg Real.exp (by push_cast; ring))
    exact (div_le_div₀ (by positivity) hsq_bd (by positivity) hdist_lo).trans_eq
      (by field_simp [hd'_pos.ne'])
  have htot_len := integral_norm_deriv_supportEnvelopeCurve_le hH_env.1 hr₀ hrR (by positivity)
  have hint_norm : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
      (((fastKernelPoly l m).eval
        (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 / (γ_seq m θ - z))‖ ≤
      (Complex.supNormOn K f + 1) * (64 * R₀ ^ 2 / r₀) * (2 * C_exp ^ 2 / d') *
        Real.exp (-(ε_E / 6) * (m : ℝ)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Filter.Eventually.of_forall fun θ _ ↦ ?_)
      ((((hγ_c2.continuous_deriv one_le_two).norm.mul_const (Complex.supNormOn K f + 1)).mul_const
        ((2 * C_exp ^ 2 / d') * Real.exp (-(ε_E / 6) * (m : ℝ)))).intervalIntegrable _ _)).trans ?_
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hg_le_f θ) (norm_nonneg _))
        (hw_exp θ) (norm_nonneg _) (mul_nonneg (norm_nonneg _)
          (add_nonneg (Complex.supNormOn_nonneg K f) zero_le_one))
    · simp only [intervalIntegral.integral_mul_const]
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htot_len
          (add_nonneg (Complex.supNormOn_nonneg K f) zero_le_one))
        (by positivity : 0 ≤ (2 * C_exp ^ 2 / d') * Real.exp (-(ε_E / 6) * (m : ℝ)))
      linarith [show (64 * R₀ ^ 2 / r₀) * (Complex.supNormOn K f + 1) *
          ((2 * C_exp ^ 2 / d') * Real.exp (-(ε_E / 6) * (m : ℝ))) =
        (Complex.supNormOn K f + 1) * (64 * R₀ ^ 2 / r₀) * (2 * C_exp ^ 2 / d') *
          Real.exp (-(ε_E / 6) * (m : ℝ)) by ring]
  have hexp_cmp : Real.exp (-(ε_E / 6) * (m : ℝ)) ≤ Real.exp (-(2 * c) * (n : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmn : (n : ℝ) ≤ 16 * (m : ℝ) := by
      have : n ≤ 16 * m := by dsimp [m]; omega
      exact_mod_cast this
    dsimp [c]; nlinarith [hε_pos]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (γ_seq m) θ * g_res n (γ_seq m θ) *
            (((fastKernelPoly l m).eval
              (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 / (γ_seq m θ - z))‖
      ≤ (2 * Real.pi)⁻¹ *
          ((Complex.supNormOn K f + 1) * (64 * R₀ ^ 2 / r₀) * (2 * C_exp ^ 2 / d') *
            Real.exp (-(ε_E / 6) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = M_exp * Real.exp (-(ε_E / 6) * (m : ℝ)) := by
        dsimp [M_exp]; field_simp [Real.pi_pos.ne', hd'_pos.ne']
    _ ≤ M_exp * Real.exp (-(2 * c) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_cmp hM_exp_nn

/-- **Near-best polynomial approximation on compact convex sets**: for any compact convex set
$K \subseteq \mathbb{C}$ with nonempty interior and any $f \in A(K)$, there exists a sequence of
near-best polynomial approximants $\{p_n\}_{n \ge 1}$ converging exponentially fast to $f$ on
every compact subset $E \subseteq \mathrm{int}(K)$. -/
theorem exists_nearBestPolySeq_convex {K : Set ℂ}
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_int : (interior K).Nonempty)
    {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K f) :
    ∃ p : ℕ → ℂ[X], IsNearBestPolySeq K f p ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior K →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ f z - (p n).eval z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  obtain ⟨z₀, r₀, R₀, hr₀, hrR, hK₀_comp, hK₀_conv, h_in, h_out⟩ :=
    exists_origin_centered_convex_shift hK_compact hK_convex hK_int
  let K₀ : Set ℂ := (fun z ↦ z - z₀) '' K
  let f₀ : ℂ → ℂ := fun w ↦ f (w + z₀)
  obtain ⟨p₀, hp₀_near, hp₀_exp⟩ := exists_nearBestPolySeq_convex_origin
    hK₀_comp hK₀_conv hr₀ hrR h_in h_out (memDiskAlgebraOn_image_sub hf z₀)
  let p : ℕ → ℂ[X] := fun n ↦ (p₀ n).comp (X + C (-z₀))
  rw [isNearBestPolySeq_iff] at hp₀_near
  obtain ⟨hp₀_deg, C, hC1, hp₀_err⟩ := hp₀_near
  refine ⟨p, isNearBestPolySeq_iff.mpr
    ⟨fun n hn ↦ (natDegree_comp_X_add_C_le (-z₀)).trans (hp₀_deg n hn),
      C, hC1, fun n hn ↦ ?_⟩, fun E hE_comp hE_sub ↦ ?_⟩
  · have hsup : Complex.supNormOn K (fun z ↦ f z - (p n).eval z) =
        Complex.supNormOn K₀ (fun w ↦ f₀ w - (p₀ n).eval w) := by
      have himg : Complex.uniformNormOn (fun w ↦ f₀ w - (p₀ n).eval w) K₀ =
          Complex.uniformNormOn (fun z ↦ f z - (p n).eval z) K := by
        simpa [f₀, p, K₀, Polynomial.eval_comp, sub_eq_add_neg] using
          uniformNormOn_image_sub K z₀ (fun z ↦ f z - (p n).eval z)
      exact himg.symm
    rw [hsup, ← bestPolyApproxError_image_sub n K z₀ f]
    exact hp₀_err n hn
  · let E₀ : Set ℂ := (fun z ↦ z - z₀) '' E
    have hE₀_comp : IsCompact E₀ := hE_comp.image (continuous_id.sub continuous_const)
    have hE₀_sub : E₀ ⊆ interior K₀ := by
      have hint_eq : interior K₀ = (fun z ↦ z - z₀) '' interior K := by
        simpa [K₀] using ((Homeomorph.subRight z₀).image_interior K).symm
      rw [hint_eq]; exact Set.image_mono hE_sub
    obtain ⟨c, hc_pos, hlim⟩ := hp₀_exp E₀ hE₀_comp hE₀_sub
    refine ⟨c, hc_pos, ?_⟩
    have hsup : ∀ n, Complex.supNormOn E (fun z ↦ f z - (p n).eval z) =
        Complex.supNormOn E₀ (fun w ↦ f₀ w - (p₀ n).eval w) := fun n ↦ by
      have himg : Complex.uniformNormOn (fun w ↦ f₀ w - (p₀ n).eval w) E₀ =
          Complex.uniformNormOn (fun z ↦ f z - (p n).eval z) E := by
        simpa [f₀, p, E₀, Polynomial.eval_comp, sub_eq_add_neg] using
          uniformNormOn_image_sub E z₀ (fun z ↦ f z - (p n).eval z)
      exact himg.symm
    simpa only [hsup] using hlim

/-- Non-vacuity witness for `exists_nearBestPolySeq_convex` on the closed unit disk
$\overline{D}(0, 1)$ with $f(z) = (z - 2)^{-1}$. -/
theorem nonvacuous_exists_nearBestPolySeq_convex :
    ∃ p : ℕ → ℂ[X],
      IsNearBestPolySeq (closedBall (0 : ℂ) 1) (fun z ↦ (z - 2)⁻¹) p ∧
      ∃ c > (0 : ℝ),
        limsup (fun n : ℕ ↦
          ((Complex.supNormOn (closedBall (0 : ℂ) (1 / 2)) (fun z ↦ (z - 2)⁻¹ - (p n).eval z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  have hK_comp : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hK_conv : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have hK_int : (interior (closedBall (0 : ℂ) 1)).Nonempty :=
    ⟨0, by rw [interior_closedBall 0 one_ne_zero]; exact mem_ball_self zero_lt_one⟩
  have hne2 : ∀ z ∈ closedBall (0 : ℂ) 1, z - (2 : ℂ) ≠ 0 := fun z hz h0 ↦ by
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have h2 : z = 2 := sub_eq_zero.mp h0
    rw [h2, Complex.norm_ofNat] at hz1; norm_num at hz1
  have hf : MemDiskAlgebraOn (closedBall (0 : ℂ) 1) (fun z ↦ (z - 2)⁻¹) :=
    memDiskAlgebraOn_iff.mpr
      ⟨(continuousOn_id.sub continuousOn_const).inv₀ hne2,
       (differentiableOn_id.sub (differentiableOn_const 2)).inv fun z hz ↦
         hne2 z (interior_subset hz)⟩
  obtain ⟨p, hnear, hexp⟩ := exists_nearBestPolySeq_convex hK_comp hK_conv hK_int hf
  refine ⟨p, hnear, hexp (closedBall 0 (1 / 2)) (isCompact_closedBall 0 (1 / 2)) ?_⟩
  rw [interior_closedBall 0 one_ne_zero]
  exact closedBall_subset_ball (by norm_num)

end Papers.arxiv_2210_09567
