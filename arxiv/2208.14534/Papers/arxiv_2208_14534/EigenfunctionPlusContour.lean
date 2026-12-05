module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lautzenheiser, "A Note on Fourier
   Eigenfunctions in Four Dimensions", arXiv:2208.14534, https://arxiv.org/abs/2208.14534.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2208_14534.ModularPhi
public import Papers.arxiv_2208_14534.QuasiModularContour

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Contour Integral Representation and `+1` Fourier Eigenfunction $a(r)$

This module formalizes the Gaussian-superposition contour integral representation of the radial
`+1` Fourier eigenfunction $a(r)$ in four dimensions from Section 2 of Daniel Lautzenheiser's
*A Note on Fourier Eigenfunctions in Four Dimensions* (`arXiv:2208.14534`).

## Main declarations

- General Gaussian-superposition Schwartz and Fourier-Fubini API:
  `gaussSuperpositionS`, `gaussSuperpositionSC`, `gaussSuperposition`,
  `differentiableOn_gaussSuperpositionSC`, `contDiffOn_gaussSuperpositionS`,
  `schwartz_gaussSuperposition`, `fourier_gaussSuperposition`
- The four contour pieces of $a(r)$ and their Schwartz/Fourier properties:
  `gamma1`, `gamma0`, `gammaPlus`, `gammaMinus`, `weight1`, `weight0`, `weightPlus`, `weightMinus`,
  `aContourSC`, `aContour`, `aContourSchwartz`, `aContourSchwartz_apply`,
  `differentiableOn_aContourSC`, `continuous_aContour`, `I_mul_aContour_im_eq_zero`,
  `fourier_aContourSchwartz`

## Source correspondence

- `modularv4.tex`, Section 2 (contour integral representation
  across the four arcs, Schwartz regularity, real-valuedness of $i a(r)$, and the `+1` Fourier
  eigenfunction identity $\widehat{a} = a$).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff FourierTransform Real RealInnerProductSpace

namespace Papers.arxiv_2208_14534

/-! ### 1. General Gaussian-Superposition Schwartz & Fourier-Fubini API -/

/-- One-dimensional Gaussian superposition evaluated at a real parameter `s`:
`∫ u in Ioi u₀, h u * exp (π * i * s * γ u)`. -/
noncomputable def gaussSuperpositionS (u₀ : ℝ) (h γ : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ u in Set.Ioi u₀, h u * Complex.exp (Real.pi * Complex.I * (s : ℂ) * γ u)

/-- Unfolding lemma for `gaussSuperpositionS`. -/
lemma gaussSuperpositionS_def (u₀ : ℝ) (h γ : ℝ → ℂ) (s : ℝ) :
    gaussSuperpositionS u₀ h γ s =
      ∫ u in Set.Ioi u₀, h u * Complex.exp (Real.pi * Complex.I * (s : ℂ) * γ u) := by
  rfl

/-- Complexified Gaussian superposition evaluated at a complex parameter `s`:
`∫ u in Ioi u₀, h u * exp (π * i * s * γ u)`. -/
noncomputable def gaussSuperpositionSC (u₀ : ℝ) (h γ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi u₀, h u * Complex.exp (Real.pi * Complex.I * s * γ u)

/-- Unfolding lemma for `gaussSuperpositionSC`. -/
lemma gaussSuperpositionSC_def (u₀ : ℝ) (h γ : ℝ → ℂ) (s : ℂ) :
    gaussSuperpositionSC u₀ h γ s =
      ∫ u in Set.Ioi u₀, h u * Complex.exp (Real.pi * Complex.I * s * γ u) := by
  rfl

/-- Restriction of `gaussSuperpositionSC` to real arguments agrees with `gaussSuperpositionS`. -/
@[simp]
lemma gaussSuperpositionSC_ofReal (u₀ : ℝ) (h γ : ℝ → ℂ) (s : ℝ) :
    gaussSuperpositionSC u₀ h γ (s : ℂ) = gaussSuperpositionS u₀ h γ s := by
  rfl

/-- Radial Gaussian superposition on `ℝ⁴`: `x ↦ gaussSuperpositionS u₀ h γ ‖x‖²`. -/
noncomputable def gaussSuperposition (u₀ : ℝ) (h γ : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  gaussSuperpositionS u₀ h γ (‖x‖ ^ 2)

/-- Unfolding lemma for `gaussSuperposition`. -/
lemma gaussSuperposition_def (u₀ : ℝ) (h γ : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    gaussSuperposition u₀ h γ x = gaussSuperpositionS u₀ h γ (‖x‖ ^ 2) := by
  rfl

/-! #### Elementary analytic helpers for Part 1 -/

private lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) {β u₀ : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀) :
    IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-β * u)) (Set.Ioi u₀) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(β / 2) * u)) (Set.Ioi u₀) :=
    integrableOn_exp_mul_Ioi (by linarith) u₀
  have hC : 0 ≤ (n.factorial : ℝ) / (β / 2) ^ n := by positivity
  refine (hexp.const_mul ((n.factorial : ℝ) / (β / 2) ^ n)).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun u : ℝ ↦ u ^ n * Real.exp (-β * u)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
    have hu_pos : 0 < u := lt_trans hu₀ hu
    have hpow := Real.pow_div_factorial_le_exp ((β / 2) * u) (by positivity) n
    rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)] at hpow
    have hu_le : u ^ n ≤ ((n.factorial : ℝ) / (β / 2) ^ n) * Real.exp ((β / 2) * u) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (β / 2) ^ n)]
      linarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc u ^ n * Real.exp (-β * u)
        ≤ (((n.factorial : ℝ) / (β / 2) ^ n) * Real.exp ((β / 2) * u)) * Real.exp (-β * u) := by
          gcongr
      _ = ((n.factorial : ℝ) / (β / 2) ^ n) * Real.exp (-(β / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma re_pi_I_mul (s w : ℂ) :
    (Real.pi * Complex.I * s * w).re = -Real.pi * (s.re * w.im + s.im * w.re) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma re_pi_I_ofReal_mul (s : ℝ) (w : ℂ) :
    (Real.pi * Complex.I * (s : ℂ) * w).re = -Real.pi * s * w.im := by
  rw [re_pi_I_mul]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

private lemma exp_neg_half_mul_sub_div_le {α c s u : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hs : 0 ≤ s) (hu : 0 < u) :
    Real.exp (-(α / 2) * u) * Real.exp (-Real.pi * c * s / u) ≤
      Real.exp (-Real.sqrt (2 * α * Real.pi * c * s)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 2 * α * Real.pi * c * s ≤ ((α / 2) * u + Real.pi * c * s / u) ^ 2 := by
    have hdiff : 0 ≤ ((α / 2) * u - Real.pi * c * s / u) ^ 2 := sq_nonneg _
    have hcross : 4 * ((α / 2) * u) * (Real.pi * c * s / u) = 2 * α * Real.pi * c * s := by
      field_simp [hu.ne']
      ring
    nlinarith
  have hsqrt : Real.sqrt (2 * α * Real.pi * c * s) ≤ (α / 2) * u + Real.pi * c * s / u := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hrew : -(α / 2) * u + -Real.pi * c * s / u = -((α / 2) * u + Real.pi * c * s / u) := by
    ring
  rw [hrew]; linarith

private lemma exists_bound_one_add_pow_mul_exp_neg_sqrt (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) ^ k * Real.exp (-β * Real.sqrt s) ≤ B := by
  refine ⟨2 ^ k * (1 + ((2 * k).factorial : ℝ) / β ^ (2 * k)), by positivity, fun s hs ↦ ?_⟩
  set t : ℝ := Real.sqrt s
  have ht : 0 ≤ t := Real.sqrt_nonneg s
  have hs_eq : s = t ^ 2 := (Real.sq_sqrt hs).symm
  have h1 : (1 + s) ^ k ≤ 2 ^ k * (1 + s ^ k) := by
    rcases le_total s 1 with hs1 | hs1
    · calc (1 + s) ^ k ≤ (1 + 1) ^ k := by gcongr
        _ = 2 ^ k * 1 := by ring
        _ ≤ 2 ^ k * (1 + s ^ k) := by gcongr; linarith [pow_nonneg hs k]
    · calc (1 + s) ^ k ≤ (s + s) ^ k := by gcongr
        _ = 2 ^ k * s ^ k := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ k * (1 + s ^ k) := by gcongr; linarith
  have hpow := Real.pow_div_factorial_le_exp (β * t) (by positivity) (2 * k)
  rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 * k).factorial)] at hpow
  have ht_exp : t ^ (2 * k) * Real.exp (-β * t) ≤ ((2 * k).factorial : ℝ) / β ^ (2 * k) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have hexp1 : Real.exp (-β * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsk : s ^ k = t ^ (2 * k) := by rw [hs_eq, ← pow_mul]
  calc (1 + s) ^ k * Real.exp (-β * t)
      ≤ (2 ^ k * (1 + s ^ k)) * Real.exp (-β * t) := by gcongr
    _ = 2 ^ k * (Real.exp (-β * t) + t ^ (2 * k) * Real.exp (-β * t)) := by rw [hsk]; ring
    _ ≤ 2 ^ k * (1 + ((2 * k).factorial : ℝ) / β ^ (2 * k)) := by gcongr

/-- Holomorphy of `gaussSuperpositionSC u₀ h γ` on the half-plane
`{s : ℂ | -(α / (2 * π * C_γ)) < s.re}` (which contains `{s : ℂ | 0 < s.re}`), assuming a uniform
bound on `|(γ u).re|`. -/
theorem differentiableOn_gaussSuperpositionSC {u₀ C_h α c C_γ M_re : ℝ}
    (hu₀ : 0 < u₀) (hCh : 0 < C_h) (hα : 0 < α) (hc : 0 < c) (hCγ : 0 < C_γ)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi u₀)))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi u₀)))
    (hh_bd : ∀ u : ℝ, u₀ < u → ‖h u‖ ≤ C_h * Real.exp (-α * u))
    (hγ_im : ∀ u : ℝ, u₀ < u → c / u ≤ (γ u).im)
    (hγ_bd : ∀ u : ℝ, u₀ < u → ‖γ u‖ ≤ C_γ * u)
    (hγ_re : ∀ u : ℝ, u₀ < u → |(γ u).re| ≤ M_re) :
    DifferentiableOn ℂ (gaussSuperpositionSC u₀ h γ)
      {s : ℂ | -(α / (2 * Real.pi * C_γ)) < s.re} := by
  intro s₀ hs₀
  set δ : ℝ := α / (2 * Real.pi * C_γ)
  have hδ : 0 < δ := by positivity
  have hs₀_gt : -δ < s₀.re := hs₀
  set r : ℝ := (s₀.re + δ) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hM_nn : 0 ≤ M_re := by
    have h1 := hγ_re (u₀ + 1) (lt_add_one u₀)
    exact le_trans (abs_nonneg _) h1
  set R_im : ℝ := |s₀.im| + r
  set K : ℝ := C_h * Real.exp (Real.pi * R_im * M_re)
  let F : ℂ → ℝ → ℂ := fun s u ↦ h u * Complex.exp (Real.pi * Complex.I * s * γ u)
  let F' : ℂ → ℝ → ℂ := fun s u ↦
    h u * (Real.pi * Complex.I * γ u) * Complex.exp (Real.pi * Complex.I * s * γ u)
  let bound : ℝ → ℝ := fun u ↦ K * (Real.pi * C_γ) * (u ^ 1 * Real.exp (-(α / 2) * u))
  have hmeas_F : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi u₀)) := fun s ↦ by
    refine hh_meas.mul (Complex.continuous_exp.comp_aestronglyMeasurable ?_)
    exact aestronglyMeasurable_const.mul hγ_meas
  have hmeas_F' : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi u₀)) := by
    refine (hh_meas.mul (aestronglyMeasurable_const.mul hγ_meas)).mul
      (Complex.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hγ_meas))
  have hexp_bd : ∀ s ∈ Metric.ball s₀ r, ∀ u : ℝ, u₀ < u →
      ‖Complex.exp (Real.pi * Complex.I * s * γ u)‖ ≤
        Real.exp ((α / 2) * u) * Real.exp (Real.pi * R_im * M_re) := by
    intro s hs u hu
    have hu_pos : 0 < u := lt_trans hu₀ hu
    have hdist : ‖s - s₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hre_diff : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa using Complex.abs_re_le_norm (s - s₀)
    have him_diff : |s.im - s₀.im| ≤ ‖s - s₀‖ := by
      simpa using Complex.abs_im_le_norm (s - s₀)
    have hs_re : -δ ≤ s.re := by
      have : -(s.re - s₀.re) ≤ ‖s - s₀‖ := (neg_le_abs _).trans hre_diff
      dsimp only [r] at hdist
      linarith
    have hs_im : |s.im| ≤ R_im := by
      have h1 : |s.im| - |s₀.im| ≤ |s.im - s₀.im| := abs_sub_abs_le_abs_sub s.im s₀.im
      dsimp only [R_im]
      linarith
    have hγ_im_pos : 0 < (γ u).im := lt_of_lt_of_le (div_pos hc hu_pos) (hγ_im u hu)
    have hγ_im_le : (γ u).im ≤ C_γ * u :=
      (le_abs_self _).trans ((Complex.abs_im_le_norm (γ u)).trans (hγ_bd u hu))
    rw [Complex.norm_exp, re_pi_I_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hterm1 : -Real.pi * (s.re * (γ u).im) ≤ (α / 2) * u := by
      have h1 : -δ * (γ u).im ≤ s.re * (γ u).im := by nlinarith
      have h2 : -Real.pi * (s.re * (γ u).im) ≤ Real.pi * δ * (γ u).im := by
        nlinarith [Real.pi_pos]
      have h3 : Real.pi * δ * (γ u).im ≤ Real.pi * δ * (C_γ * u) := by
        gcongr
      have h4 : Real.pi * δ * (C_γ * u) = (α / 2) * u := by
        dsimp only [δ]
        field_simp [Real.pi_pos.ne', hCγ.ne']
      linarith
    have hterm2 : -Real.pi * (s.im * (γ u).re) ≤ Real.pi * R_im * M_re := by
      have h1 : -(s.im * (γ u).re) ≤ |s.im| * |(γ u).re| := by
        rw [← abs_mul]; exact neg_le_abs _
      have h2 : |s.im| * |(γ u).re| ≤ R_im * M_re :=
        mul_le_mul hs_im (hγ_re u hu) (abs_nonneg _) (by positivity)
      nlinarith [Real.pi_pos]
    linarith
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioi u₀)) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ K * Real.exp (-(α / 2) * u)) (Set.Ioi u₀) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(α / 2) < 0) u₀).const_mul K
    refine hdom.mono' (hmeas_F s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
    rw [norm_mul]
    calc ‖h u‖ * ‖Complex.exp (Real.pi * Complex.I * s₀ * γ u)‖
        ≤ (C_h * Real.exp (-α * u)) *
            (Real.exp ((α / 2) * u) * Real.exp (Real.pi * R_im * M_re)) :=
          mul_le_mul (hh_bd u hu) (hexp_bd s₀ (Metric.mem_ball_self hr) u hu)
            (norm_nonneg _) (by positivity)
      _ = K * (Real.exp (-α * u) * Real.exp ((α / 2) * u)) := by dsimp only [K]; ring
      _ = K * Real.exp (-(α / 2) * u) := by rw [← Real.exp_add]; congr 2; ring
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi u₀)) :=
    (integrableOn_pow_mul_exp_neg_Ioi 1 (by linarith : 0 < α / 2) hu₀).const_mul
      (K * (Real.pi * C_γ))
  have hbound : ∀ᵐ u ∂volume.restrict (Set.Ioi u₀), ∀ s ∈ Metric.ball s₀ r, ‖F' s u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u) s hs
    have hu_pos : 0 < u := lt_trans hu₀ hu
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h1 : ‖h u‖ * (Real.pi * ‖γ u‖) ≤ (C_h * Real.exp (-α * u)) * (Real.pi * (C_γ * u)) :=
      mul_le_mul (hh_bd u hu) (mul_le_mul_of_nonneg_left (hγ_bd u hu) Real.pi_pos.le)
        (by positivity) (by positivity)
    calc ‖h u‖ * (Real.pi * ‖γ u‖) * ‖Complex.exp (Real.pi * Complex.I * s * γ u)‖
        ≤ ((C_h * Real.exp (-α * u)) * (Real.pi * (C_γ * u))) *
            (Real.exp ((α / 2) * u) * Real.exp (Real.pi * R_im * M_re)) :=
          mul_le_mul h1 (hexp_bd s hs u hu) (norm_nonneg _) (by positivity)
      _ = K * (Real.pi * C_γ) * (u ^ 1 * (Real.exp (-α * u) * Real.exp ((α / 2) * u))) := by
          dsimp only [K]; ring
      _ = K * (Real.pi * C_γ) * (u ^ 1 * Real.exp (-(α / 2) * u)) := by
          rw [← Real.exp_add]; congr 3; ring
  have hdiff : ∀ᵐ u ∂volume.restrict (Set.Ioi u₀), ∀ s ∈ Metric.ball s₀ r,
      HasDerivAt (fun z : ℂ ↦ F z u) (F' s u) s := by
    filter_upwards with u s _
    have hlin : HasDerivAt (fun z : ℂ ↦ Real.pi * Complex.I * z * γ u)
        (Real.pi * Complex.I * γ u) s := by
      have h1 : HasDerivAt (fun z : ℂ ↦ Real.pi * Complex.I * z) (Real.pi * Complex.I * 1) s :=
        (hasDerivAt_id s).const_mul (Real.pi * Complex.I)
      simpa [mul_assoc, mul_one] using h1.mul_const (γ u)
    simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using (hlin.cexp).const_mul (h u)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hr)
    (Filter.Eventually.of_forall hmeas_F) hF_int hmeas_F' hbound hbound_int hdiff).2
  have hfun : (fun s : ℂ ↦ ∫ u in Set.Ioi u₀, F s u) = gaussSuperpositionSC u₀ h γ := by
    ext s; rfl
  rw [hfun] at hd
  exact hd.differentiableAt.differentiableWithinAt

private noncomputable def gaussSuperpositionSDeriv (u₀ : ℝ) (h γ : ℝ → ℂ) (n : ℕ) (s : ℝ) : ℂ :=
  ∫ u in Set.Ioi u₀,
    h u * (Real.pi * Complex.I * γ u) ^ n * Complex.exp (Real.pi * Complex.I * (s : ℂ) * γ u)

private lemma hasDerivAt_gaussSuperpositionSDeriv {u₀ C_h α c C_γ : ℝ}
    (hu₀ : 0 < u₀) (hCh : 0 < C_h) (hα : 0 < α) (hc : 0 < c) (hCγ : 0 < C_γ)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi u₀)))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi u₀)))
    (hh_bd : ∀ u : ℝ, u₀ < u → ‖h u‖ ≤ C_h * Real.exp (-α * u))
    (hγ_im : ∀ u : ℝ, u₀ < u → c / u ≤ (γ u).im)
    (hγ_bd : ∀ u : ℝ, u₀ < u → ‖γ u‖ ≤ C_γ * u)
    (n : ℕ) {s₀ : ℝ} (hs₀ : -(α / (2 * Real.pi * C_γ)) < s₀) :
    HasDerivAt (gaussSuperpositionSDeriv u₀ h γ n)
      (gaussSuperpositionSDeriv u₀ h γ (n + 1) s₀) s₀ := by
  set δ : ℝ := α / (2 * Real.pi * C_γ)
  have hδ : 0 < δ := by positivity
  set r : ℝ := (s₀ + δ) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  let F : ℝ → ℝ → ℂ := fun s u ↦
    h u * (Real.pi * Complex.I * γ u) ^ n * Complex.exp (Real.pi * Complex.I * (s : ℂ) * γ u)
  let F' : ℝ → ℝ → ℂ := fun s u ↦
    h u * (Real.pi * Complex.I * γ u) ^ (n + 1) *
      Complex.exp (Real.pi * Complex.I * (s : ℂ) * γ u)
  let bound : ℝ → ℝ := fun u ↦
    C_h * (Real.pi * C_γ) ^ (n + 1) * (u ^ (n + 1) * Real.exp (-(α / 2) * u))
  have hmeas_F : ∀ s : ℝ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi u₀)) := fun s ↦ by
    refine (hh_meas.mul ((aestronglyMeasurable_const.mul hγ_meas).pow n)).mul
      (Complex.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hγ_meas))
  have hmeas_F' : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi u₀)) := by
    refine (hh_meas.mul ((aestronglyMeasurable_const.mul hγ_meas).pow (n + 1))).mul
      (Complex.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hγ_meas))
  have hexp_bd : ∀ s ∈ Metric.ball s₀ r, ∀ u : ℝ, u₀ < u →
      ‖Complex.exp (Real.pi * Complex.I * (s : ℂ) * γ u)‖ ≤ Real.exp ((α / 2) * u) := by
    intro s hs u hu
    have hu_pos : 0 < u := lt_trans hu₀ hu
    have hs_ge : -δ ≤ s := by
      have h1 : |s - s₀| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have h2 := neg_le_abs (s - s₀)
      dsimp only [r] at h1
      linarith
    have hγ_im_pos : 0 < (γ u).im := lt_of_lt_of_le (div_pos hc hu_pos) (hγ_im u hu)
    have hγ_im_le : (γ u).im ≤ C_γ * u :=
      (le_abs_self _).trans ((Complex.abs_im_le_norm (γ u)).trans (hγ_bd u hu))
    rw [Complex.norm_exp, re_pi_I_ofReal_mul]
    apply Real.exp_le_exp.mpr
    have h1 : -Real.pi * s * (γ u).im ≤ Real.pi * δ * (γ u).im := by
      have hpi : 0 < Real.pi * (γ u).im := mul_pos Real.pi_pos hγ_im_pos
      nlinarith
    have h2 : Real.pi * δ * (γ u).im ≤ Real.pi * δ * (C_γ * u) := by gcongr
    have h3 : Real.pi * δ * (C_γ * u) = (α / 2) * u := by
      dsimp only [δ]; field_simp [Real.pi_pos.ne', hCγ.ne']
    linarith
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioi u₀)) := by
    have hdom : IntegrableOn (fun u : ℝ ↦
        C_h * (Real.pi * C_γ) ^ n * (u ^ n * Real.exp (-(α / 2) * u))) (Set.Ioi u₀) :=
      (integrableOn_pow_mul_exp_neg_Ioi n (by linarith : 0 < α / 2) hu₀).const_mul
        (C_h * (Real.pi * C_γ) ^ n)
    refine hdom.mono' (hmeas_F s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
    have hu_pos : 0 < u := lt_trans hu₀ hu
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hpow_le : (Real.pi * ‖γ u‖) ^ n ≤ (Real.pi * (C_γ * u)) ^ n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hγ_bd u hu) Real.pi_pos.le) n
    calc ‖h u‖ * (Real.pi * ‖γ u‖) ^ n * ‖Complex.exp (Real.pi * Complex.I * (s₀ : ℂ) * γ u)‖
        ≤ (C_h * Real.exp (-α * u)) * (Real.pi * (C_γ * u)) ^ n * Real.exp ((α / 2) * u) := by
          gcongr
          · exact hh_bd u hu
          · exact hexp_bd s₀ (Metric.mem_ball_self hr) u hu
      _ = C_h * (Real.pi * C_γ) ^ n * (u ^ n * (Real.exp (-α * u) * Real.exp ((α / 2) * u))) := by
          rw [← mul_assoc, mul_pow]; ring
      _ = C_h * (Real.pi * C_γ) ^ n * (u ^ n * Real.exp (-(α / 2) * u)) := by
          rw [← Real.exp_add]; congr 3; ring
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi u₀)) :=
    (integrableOn_pow_mul_exp_neg_Ioi (n + 1) (by linarith : 0 < α / 2) hu₀).const_mul
      (C_h * (Real.pi * C_γ) ^ (n + 1))
  have hbound : ∀ᵐ u ∂volume.restrict (Set.Ioi u₀), ∀ s ∈ Metric.ball s₀ r, ‖F' s u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u) s hs
    have hu_pos : 0 < u := lt_trans hu₀ hu
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hpow_le : (Real.pi * ‖γ u‖) ^ (n + 1) ≤ (Real.pi * (C_γ * u)) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (hγ_bd u hu) Real.pi_pos.le) (n + 1)
    calc ‖h u‖ * (Real.pi * ‖γ u‖) ^ (n + 1) * ‖Complex.exp (Real.pi * Complex.I * (s : ℂ) * γ u)‖
        ≤ (C_h * Real.exp (-α * u)) * (Real.pi * (C_γ * u)) ^ (n + 1) * Real.exp ((α / 2) * u) := by
          gcongr
          · exact hh_bd u hu
          · exact hexp_bd s hs u hu
      _ = C_h * (Real.pi * C_γ) ^ (n + 1) *
            (u ^ (n + 1) * (Real.exp (-α * u) * Real.exp ((α / 2) * u))) := by
          rw [← mul_assoc, mul_pow]; ring
      _ = C_h * (Real.pi * C_γ) ^ (n + 1) * (u ^ (n + 1) * Real.exp (-(α / 2) * u)) := by
          rw [← Real.exp_add]; congr 3; ring
  have hdiff : ∀ᵐ u ∂volume.restrict (Set.Ioi u₀), ∀ s ∈ Metric.ball s₀ r,
      HasDerivAt (fun x : ℝ ↦ F x u) (F' s u) s := by
    filter_upwards with u s _
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * Complex.I * (x : ℂ) * γ u)
        (Real.pi * Complex.I * γ u) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.pi * Complex.I * (x : ℂ))
          (Real.pi * Complex.I * 1) s :=
        (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Real.pi * Complex.I)
      simpa [mul_assoc, mul_one] using h1.mul_const (γ u)
    have hcexp := (hlin.cexp).const_mul (h u * (Real.pi * Complex.I * γ u) ^ n)
    convert hcexp using 1
    dsimp only [F']
    rw [pow_succ]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hr)
    (Filter.Eventually.of_forall hmeas_F) hF_int hmeas_F' hbound hbound_int hdiff).2

private lemma iteratedDeriv_gaussSuperpositionS_eq {u₀ C_h α c C_γ : ℝ}
    (hu₀ : 0 < u₀) (hCh : 0 < C_h) (hα : 0 < α) (hc : 0 < c) (hCγ : 0 < C_γ)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi u₀)))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi u₀)))
    (hh_bd : ∀ u : ℝ, u₀ < u → ‖h u‖ ≤ C_h * Real.exp (-α * u))
    (hγ_im : ∀ u : ℝ, u₀ < u → c / u ≤ (γ u).im)
    (hγ_bd : ∀ u : ℝ, u₀ < u → ‖γ u‖ ≤ C_γ * u) :
    ∀ n : ℕ, ∀ s : ℝ, -(α / (2 * Real.pi * C_γ)) < s →
      iteratedDeriv n (gaussSuperpositionS u₀ h γ) s = gaussSuperpositionSDeriv u₀ h γ n s := by
  intro n
  induction n with
  | zero =>
    intro s _
    simp [gaussSuperpositionS_def, gaussSuperpositionSDeriv]
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv n (gaussSuperpositionS u₀ h γ) =ᶠ[𝓝 s]
        gaussSuperpositionSDeriv u₀ h γ n := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      exact ih t ht
    rw [hEq.deriv_eq]
    exact (hasDerivAt_gaussSuperpositionSDeriv hu₀ hCh hα hc hCγ hh_meas hγ_meas hh_bd hγ_im hγ_bd
      n hs).deriv

/-- Smoothness and rapid-decay derivative bounds on `[0, ∞)` for `gaussSuperpositionS u₀ h γ`. -/
theorem contDiffOn_gaussSuperpositionS {u₀ C_h α c C_γ : ℝ}
    (hu₀ : 0 < u₀) (hCh : 0 < C_h) (hα : 0 < α) (hc : 0 < c) (hCγ : 0 < C_γ)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi u₀)))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi u₀)))
    (hh_bd : ∀ u : ℝ, u₀ < u → ‖h u‖ ≤ C_h * Real.exp (-α * u))
    (hγ_im : ∀ u : ℝ, u₀ < u → c / u ≤ (γ u).im)
    (hγ_bd : ∀ u : ℝ, u₀ < u → ‖γ u‖ ≤ C_γ * u) :
    ContDiffOn ℝ ∞ (gaussSuperpositionS u₀ h γ)
      (Set.Ioi (-(α / (2 * Real.pi * C_γ)))) ∧
    (∀ k n : ℕ, ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
      (1 + s) ^ k * ‖iteratedDeriv n (gaussSuperpositionS u₀ h γ) s‖ ≤ C) := by
  set U : Set ℝ := Set.Ioi (-(α / (2 * Real.pi * C_γ)))
  have hU_open : IsOpen U := isOpen_Ioi
  have hsmooth_aux : ∀ m : ℕ, ∀ n : ℕ, ContDiffOn ℝ m (gaussSuperpositionSDeriv u₀ h γ n) U := by
    intro m
    induction m with
    | zero =>
      intro n
      simp only [Nat.cast_zero, contDiffOn_zero]
      exact fun s hs ↦ (hasDerivAt_gaussSuperpositionSDeriv hu₀ hCh hα hc hCγ hh_meas hγ_meas
        hh_bd hγ_im hγ_bd n hs).continuousAt.continuousWithinAt
    | succ m ih =>
      intro n
      simp only [Nat.cast_add, Nat.cast_one]
      rw [contDiffOn_succ_iff_derivWithin hU_open.uniqueDiffOn]
      refine ⟨fun s hs ↦ (hasDerivAt_gaussSuperpositionSDeriv hu₀ hCh hα hc hCγ hh_meas hγ_meas
        hh_bd hγ_im hγ_bd n hs).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      refine (ih (n + 1)).congr fun s hs ↦ ?_
      rw [derivWithin_of_isOpen hU_open hs]
      exact (hasDerivAt_gaussSuperpositionSDeriv hu₀ hCh hα hc hCγ hh_meas hγ_meas
        hh_bd hγ_im hγ_bd n hs).deriv
  have hsmooth : ContDiffOn ℝ ∞ (gaussSuperpositionS u₀ h γ) U := by
    have h0 : gaussSuperpositionS u₀ h γ = gaussSuperpositionSDeriv u₀ h γ 0 := by
      ext s; simp [gaussSuperpositionS_def, gaussSuperpositionSDeriv]
    rw [h0, contDiffOn_infty]
    exact fun m ↦ hsmooth_aux m 0
  refine ⟨hsmooth, fun k n ↦ ?_⟩
  set β : ℝ := Real.sqrt (2 * α * Real.pi * c)
  have hβ : 0 < β := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_one_add_pow_mul_exp_neg_sqrt k hβ
  have hint_dom : IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-(α / 2) * u)) (Set.Ioi u₀) :=
    integrableOn_pow_mul_exp_neg_Ioi n (by linarith : 0 < α / 2) hu₀
  set I_n : ℝ := ∫ u in Set.Ioi u₀, u ^ n * Real.exp (-(α / 2) * u)
  have hI_nn : 0 ≤ I_n := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
    have hu_pos : 0 < u := lt_trans hu₀ hu
    positivity
  refine ⟨B * (C_h * (Real.pi * C_γ) ^ n * I_n), fun s hs ↦ ?_⟩
  have hs_mem : -(α / (2 * Real.pi * C_γ)) < s := by
    have hneg : -(α / (2 * Real.pi * C_γ)) < 0 := neg_lt_zero.mpr (by positivity)
    linarith
  rw [iteratedDeriv_gaussSuperpositionS_eq hu₀ hCh hα hc hCγ hh_meas hγ_meas hh_bd hγ_im hγ_bd
    n s hs_mem]
  have hnorm_deriv : ‖gaussSuperpositionSDeriv u₀ h γ n s‖ ≤
      C_h * (Real.pi * C_γ) ^ n * I_n * Real.exp (-β * Real.sqrt s) := by
    have hsqrt_eq : Real.sqrt (2 * α * Real.pi * c * s) = β * Real.sqrt s := by
      dsimp only [β]
      exact Real.sqrt_mul (by positivity) s
    have hpt : ∀ u : ℝ, u₀ < u →
        ‖h u * (Real.pi * Complex.I * γ u) ^ n *
          Complex.exp (Real.pi * Complex.I * (s : ℂ) * γ u)‖ ≤
          (C_h * (Real.pi * C_γ) ^ n * Real.exp (-β * Real.sqrt s)) *
            (u ^ n * Real.exp (-(α / 2) * u)) := by
      intro u hu
      have hu_pos : 0 < u := lt_trans hu₀ hu
      rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp,
        re_pi_I_ofReal_mul]
      have hpow_le : (Real.pi * ‖γ u‖) ^ n ≤ (Real.pi * (C_γ * u)) ^ n :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hγ_bd u hu) Real.pi_pos.le) n
      have hexp_le : Real.exp (-Real.pi * s * (γ u).im) ≤ Real.exp (-Real.pi * c * s / u) := by
        apply Real.exp_le_exp.mpr
        have h1 : Real.pi * s * (c / u) ≤ Real.pi * s * (γ u).im :=
          mul_le_mul_of_nonneg_left (hγ_im u hu) (by positivity)
        have h2 : -Real.pi * c * s / u = -(Real.pi * s * (c / u)) := by ring
        rw [h2]; linarith
      have hamgm : Real.exp (-(α / 2) * u) * Real.exp (-Real.pi * c * s / u) ≤
          Real.exp (-β * Real.sqrt s) := by
        simpa [hsqrt_eq, neg_mul] using exp_neg_half_mul_sub_div_le hα hc hs hu_pos
      have hsplit : Real.exp (-α * u) = Real.exp (-(α / 2) * u) * Real.exp (-(α / 2) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖h u‖ * (Real.pi * ‖γ u‖) ^ n * Real.exp (-Real.pi * s * (γ u).im)
          ≤ (C_h * Real.exp (-α * u)) * (Real.pi * (C_γ * u)) ^ n *
              Real.exp (-Real.pi * c * s / u) := by
            gcongr
            exact hh_bd u hu
        _ = C_h * (Real.pi * C_γ) ^ n * u ^ n *
              (Real.exp (-(α / 2) * u) * (Real.exp (-(α / 2) * u) *
                Real.exp (-Real.pi * c * s / u))) := by
            rw [hsplit, ← mul_assoc, mul_pow]; ring
        _ ≤ C_h * (Real.pi * C_γ) ^ n * u ^ n *
              (Real.exp (-(α / 2) * u) * Real.exp (-β * Real.sqrt s)) := by
            gcongr
        _ = (C_h * (Real.pi * C_γ) ^ n * Real.exp (-β * Real.sqrt s)) *
              (u ^ n * Real.exp (-(α / 2) * u)) := by ring
    have hint_lhs : IntegrableOn (fun u : ℝ ↦
        ‖h u * (Real.pi * Complex.I * γ u) ^ n *
          Complex.exp (Real.pi * Complex.I * (s : ℂ) * γ u)‖) (Set.Ioi u₀) := by
      refine (hint_dom.const_mul
        (C_h * (Real.pi * C_γ) ^ n * Real.exp (-β * Real.sqrt s))).mono' ?_ ?_
      · exact (((hh_meas.mul ((aestronglyMeasurable_const.mul hγ_meas).pow n)).mul
          (Complex.continuous_exp.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.mul hγ_meas))).norm)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt u hu
    calc ‖gaussSuperpositionSDeriv u₀ h γ n s‖
        ≤ ∫ u in Set.Ioi u₀,
            ‖h u * (Real.pi * Complex.I * γ u) ^ n *
              Complex.exp (Real.pi * Complex.I * (s : ℂ) * γ u)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi u₀,
            (C_h * (Real.pi * C_γ) ^ n * Real.exp (-β * Real.sqrt s)) *
              (u ^ n * Real.exp (-(α / 2) * u)) :=
          setIntegral_mono_on hint_lhs (hint_dom.const_mul _) measurableSet_Ioi
            (fun u hu ↦ hpt u hu)
      _ = C_h * (Real.pi * C_γ) ^ n * I_n * Real.exp (-β * Real.sqrt s) := by
          rw [integral_const_mul]; dsimp only [I_n]; ring
  calc (1 + s) ^ k * ‖gaussSuperpositionSDeriv u₀ h γ n s‖
      ≤ (1 + s) ^ k * (C_h * (Real.pi * C_γ) ^ n * I_n * Real.exp (-β * Real.sqrt s)) := by
        gcongr
    _ = ((1 + s) ^ k * Real.exp (-β * Real.sqrt s)) * (C_h * (Real.pi * C_γ) ^ n * I_n) := by
        ring
    _ ≤ B * (C_h * (Real.pi * C_γ) ^ n * I_n) := by
        gcongr
        exact hB s hs

/-- Packaging `gaussSuperposition u₀ h γ` as a Schwartz function on `ℝ⁴`. -/
noncomputable def schwartz_gaussSuperposition {u₀ C_h α c C_γ : ℝ}
    (hu₀ : 0 < u₀) (hCh : 0 < C_h) (hα : 0 < α) (hc : 0 < c) (hCγ : 0 < C_γ)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi u₀)))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi u₀)))
    (hh_bd : ∀ u : ℝ, u₀ < u → ‖h u‖ ≤ C_h * Real.exp (-α * u))
    (hγ_im : ∀ u : ℝ, u₀ < u → c / u ≤ (γ u).im)
    (hγ_bd : ∀ u : ℝ, u₀ < u → ‖γ u‖ ≤ C_γ * u) :
    SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ := by
  have hmain := contDiffOn_gaussSuperpositionS hu₀ hCh hα hc hCγ hh_meas hγ_meas hh_bd hγ_im hγ_bd
  set g : ℝ → ℂ := gaussSuperpositionS u₀ h γ
  set f : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ ‖x‖ ^ 2
  set t : Set ℝ := Set.Ioi (-(α / (2 * Real.pi * C_γ)))
  have ht_sub : ∀ x : EuclideanSpace ℝ (Fin 4), f x ∈ t := fun x ↦ by
    have hneg : -(α / (2 * Real.pi * C_γ)) < 0 := neg_lt_zero.mpr (by positivity)
    exact lt_of_lt_of_le hneg (sq_nonneg ‖x‖)
  have hf_temp : f.HasTemperateGrowth :=
    Function.hasTemperateGrowth_norm_sq (H := EuclideanSpace ℝ (Fin 4))
  have hf_smooth : ContDiff ℝ ∞ f := hf_temp.1
  refine ⟨gaussSuperposition u₀ h γ, ?_, ?_⟩
  · exact hmain.1.comp_contDiff hf_smooth ht_sub
  · intro k n
    obtain ⟨M, B₀, hB₀_nn, hB₀⟩ := hf_temp.norm_iteratedFDeriv_le_uniform n
    set B : ℝ := max 1 B₀
    have hB_ge1 : 1 ≤ B := le_max_left _ _
    set m : ℕ := k + M * n
    have hC_ex : ∀ i : ℕ, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ s : ℝ, 0 ≤ s →
        (1 + s) ^ m * ‖iteratedDeriv i g s‖ ≤ C_i := fun i ↦ by
      obtain ⟨C_i, hCi⟩ := hmain.2 m i
      exact ⟨max 0 C_i, le_max_left _ _, fun s hs ↦ (hCi s hs).trans (le_max_right _ _)⟩
    choose C_fam hC_nn hC_bd using hC_ex
    set C_sum : ℝ := ∑ i ∈ Finset.range (n + 1), C_fam i
    have hC_sum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun i _ ↦ hC_nn i
    refine ⟨(n.factorial : ℝ) * C_sum * B ^ n * 2 ^ m, fun x ↦ ?_⟩
    have hpos_den : 0 < (1 + ‖x‖ ^ 2) ^ m := by positivity
    have hD_ge1 : 1 ≤ B * (1 + ‖x‖) ^ M := by
      have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg x])
      nlinarith
    have hcomp := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := g) (f := f) (n := n)
      (N := ∞) (t := t) (Set.range_subset_iff.mpr ht_sub) isOpen_Ioi.uniqueDiffOn
      hmain.1 hf_smooth (by simp) x
      (C := C_sum / (1 + ‖x‖ ^ 2) ^ m)
      (D := B * (1 + ‖x‖) ^ M)
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (ht_sub x),
          norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        rw [le_div_iff₀ hpos_den, mul_comm]
        calc (1 + ‖x‖ ^ 2) ^ m * ‖iteratedDeriv i g (f x)‖
            ≤ C_fam i := hC_bd i (f x) (sq_nonneg _)
          _ ≤ C_sum := Finset.single_le_sum (fun j _ ↦ hC_nn j)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
      (fun i hi1 hin ↦ by
        calc ‖iteratedFDeriv ℝ i f x‖
            ≤ B₀ * (1 + ‖x‖) ^ M := hB₀ i hin x
          _ ≤ B * (1 + ‖x‖) ^ M := by gcongr; exact le_max_right _ _
          _ ≤ (B * (1 + ‖x‖) ^ M) ^ i := le_self_pow₀ hD_ge1 (Nat.pos_iff_ne_zero.mp hi1))
    have hpoly : ‖x‖ ^ k * (1 + ‖x‖) ^ (M * n) ≤ 2 ^ m * (1 + ‖x‖ ^ 2) ^ m := by
      have h1 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
        pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
      have h2 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by
        nlinarith [sq_nonneg (1 - ‖x‖)]
      have h3 : (1 + ‖x‖) ^ m ≤ (1 + ‖x‖) ^ (2 * m) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by omega)
      calc ‖x‖ ^ k * (1 + ‖x‖) ^ (M * n)
          ≤ (1 + ‖x‖) ^ k * (1 + ‖x‖) ^ (M * n) := by gcongr
        _ = (1 + ‖x‖) ^ m := by rw [← pow_add]
        _ ≤ (1 + ‖x‖) ^ (2 * m) := h3
        _ = ((1 + ‖x‖) ^ 2) ^ m := by rw [pow_mul]
        _ ≤ (2 * (1 + ‖x‖ ^ 2)) ^ m := pow_le_pow_left₀ (by positivity) h2 m
        _ = 2 ^ m * (1 + ‖x‖ ^ 2) ^ m := mul_pow _ _ _
    have hgx : gaussSuperposition u₀ h γ = g ∘ f := rfl
    rw [hgx]
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (g ∘ f) x‖
        ≤ ‖x‖ ^ k * ((n.factorial : ℝ) * (C_sum / (1 + ‖x‖ ^ 2) ^ m) *
            (B * (1 + ‖x‖) ^ M) ^ n) := by gcongr
      _ = (n.factorial : ℝ) * C_sum * B ^ n *
            (‖x‖ ^ k * (1 + ‖x‖) ^ (M * n) / (1 + ‖x‖ ^ 2) ^ m) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (n.factorial : ℝ) * C_sum * B ^ n *
            (2 ^ m * (1 + ‖x‖ ^ 2) ^ m / (1 + ‖x‖ ^ 2) ^ m) := by
          gcongr
      _ = (n.factorial : ℝ) * C_sum * B ^ n * 2 ^ m := by
          rw [mul_div_cancel_right₀ _ hpos_den.ne']

/-- Pointwise evaluation of `schwartz_gaussSuperposition`. -/
@[simp]
lemma schwartz_gaussSuperposition_apply {u₀ C_h α c C_γ : ℝ}
    (hu₀ : 0 < u₀) (hCh : 0 < C_h) (hα : 0 < α) (hc : 0 < c) (hCγ : 0 < C_γ)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi u₀)))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi u₀)))
    (hh_bd : ∀ u : ℝ, u₀ < u → ‖h u‖ ≤ C_h * Real.exp (-α * u))
    (hγ_im : ∀ u : ℝ, u₀ < u → c / u ≤ (γ u).im)
    (hγ_bd : ∀ u : ℝ, u₀ < u → ‖γ u‖ ≤ C_γ * u)
    (x : EuclideanSpace ℝ (Fin 4)) :
    schwartz_gaussSuperposition hu₀ hCh hα hc hCγ hh_meas hγ_meas hh_bd hγ_im hγ_bd x =
      gaussSuperposition u₀ h γ x := by
  rfl

private lemma integral_exp_neg_pi_mul_norm_sq_fin4 {a : ℝ} (ha : 0 < a) :
    ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-Real.pi * a * ‖x‖ ^ 2) = 1 / a ^ 2 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 4))
    (b := Real.pi * a) (mul_pos Real.pi_pos ha)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  rw [hfin] at h
  have hfun : (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-Real.pi * a * ‖x‖ ^ 2)) =
      fun x ↦ Real.exp (-(Real.pi * a) * ‖x‖ ^ 2) := by
    ext x; congr 1; ring
  rw [hfun, h, show ((4 : ℕ) / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [Real.pi_pos.ne', ha.ne']

private lemma integrable_exp_neg_pi_mul_norm_sq_fin4 {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-Real.pi * a * ‖x‖ ^ 2)) := by
  by_contra hnot
  have h0 : ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-Real.pi * a * ‖x‖ ^ 2) = 0 :=
    integral_undef hnot
  have hpos : (0 : ℝ) < 1 / a ^ 2 := by positivity
  linarith [integral_exp_neg_pi_mul_norm_sq_fin4 ha]

/-- Fourier transform of a 4D radial Gaussian superposition via Fubini and the 4D Gaussian
Fourier transform. -/
theorem fourier_gaussSuperposition {u₀ C_h α c : ℝ}
    (hu₀ : 0 < u₀) (hCh : 0 < C_h) (hα : 0 < α) (hc : 0 < c)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi u₀)))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi u₀)))
    (hh_bd : ∀ u : ℝ, u₀ < u → ‖h u‖ ≤ C_h * Real.exp (-α * u))
    (hγ_im : ∀ u : ℝ, u₀ < u → c / u ≤ (γ u).im)
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    FourierTransform.fourier (gaussSuperposition u₀ h γ) ξ =
      ∫ u in Set.Ioi u₀,
        h u * (-(1 / γ u ^ 2)) *
          Complex.exp (Real.pi * Complex.I * (‖ξ‖ ^ 2 : ℝ) * (-1 / γ u)) := by
  rw [Real.fourier_eq]
  let G : EuclideanSpace ℝ (Fin 4) → ℝ → ℂ := fun x u ↦
    Real.fourierChar (-⟪x, ξ⟫) •
      (h u * Complex.exp (Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * γ u))
  have hsmul : (fun x : EuclideanSpace ℝ (Fin 4) ↦
      Real.fourierChar (-⟪x, ξ⟫) • gaussSuperposition u₀ h γ x) =
      fun x ↦ ∫ u in Set.Ioi u₀, G x u := by
    ext x
    rw [gaussSuperposition_def, gaussSuperpositionS_def, Circle.smul_def, smul_eq_mul,
      ← integral_const_mul]
    simp only [G, Circle.smul_def, smul_eq_mul]
  rw [hsmul]
  have hprod_int : Integrable (Function.uncurry G)
      (volume.prod (volume.restrict (Set.Ioi u₀))) := by
    rw [integrable_prod_iff']
    · refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
        have hu_pos : 0 < u := lt_trans hu₀ hu
        have hγ_pos : 0 < (γ u).im := lt_of_lt_of_le (div_pos hc hu_pos) (hγ_im u hu)
        refine ((integrable_exp_neg_pi_mul_norm_sq_fin4 hγ_pos).const_mul ‖h u‖).mono' ?_ ?_
        · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦
            Real.fourierChar (-⟪x, ξ⟫) •
              (h u * Complex.exp (Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * γ u))).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun x ↦ ?_
          dsimp only [Function.uncurry, G]
          rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_exp,
            re_pi_I_ofReal_mul]
          exact le_of_eq (by congr 2; ring)
      · have hdom : IntegrableOn (fun u : ℝ ↦
            (C_h / c ^ 2) * (u ^ 2 * Real.exp (-α * u))) (Set.Ioi u₀) :=
          (integrableOn_pow_mul_exp_neg_Ioi 2 hα hu₀).const_mul (C_h / c ^ 2)
        have hnorm_eq : (fun u : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 4), ‖G x u‖) =ᵐ[
            volume.restrict (Set.Ioi u₀)]
            fun u : ℝ ↦ ‖h u‖ * (1 / (γ u).im ^ 2) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
          have hu_pos : 0 < u := lt_trans hu₀ hu
          have hγ_pos : 0 < (γ u).im := lt_of_lt_of_le (div_pos hc hu_pos) (hγ_im u hu)
          have hpt : (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖G x u‖) =
              fun x ↦ ‖h u‖ * Real.exp (-Real.pi * (γ u).im * ‖x‖ ^ 2) := by
            ext x
            dsimp only [G]
            rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_exp,
              re_pi_I_ofReal_mul]
            congr 2; ring
          rw [hpt, integral_const_mul, integral_exp_neg_pi_mul_norm_sq_fin4 hγ_pos]
        refine (hdom.mono' ?_ ?_).congr hnorm_eq.symm
        · exact (hh_meas.norm.aemeasurable.mul
            (aemeasurable_const.div
              ((Complex.continuous_im.comp_aestronglyMeasurable hγ_meas).aemeasurable.pow_const
                2))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
          have hu_pos : 0 < u := lt_trans hu₀ hu
          have hγ_pos : 0 < (γ u).im := lt_of_lt_of_le (div_pos hc hu_pos) (hγ_im u hu)
          rw [Real.norm_of_nonneg (by positivity)]
          have him_sq : (c / u) ^ 2 ≤ (γ u).im ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hγ_im u hu) 2
          calc ‖h u‖ * (1 / (γ u).im ^ 2)
              ≤ (C_h * Real.exp (-α * u)) * (1 / (c / u) ^ 2) :=
                mul_le_mul (hh_bd u hu)
                  (one_div_le_one_div_of_le (by positivity) him_sq) (by positivity) (by positivity)
            _ = (C_h / c ^ 2) * (u ^ 2 * Real.exp (-α * u)) := by
                field_simp [hc.ne', hu_pos.ne']
    · have h1 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ Real.fourierChar (-⟪p.1, ξ⟫))
          (volume.prod (volume.restrict (Set.Ioi u₀))) :=
        (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
          Real.fourierChar (-⟪p.1, ξ⟫)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ h p.2)
          (volume.prod (volume.restrict (Set.Ioi u₀))) := hh_meas.comp_snd
      have h3 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ γ p.2)
          (volume.prod (volume.restrict (Set.Ioi u₀))) := hγ_meas.comp_snd
      have h4 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
            Complex.exp (Real.pi * Complex.I * (‖p.1‖ ^ 2 : ℝ) * γ p.2))
          (volume.prod (volume.restrict (Set.Ioi u₀))) :=
        Complex.continuous_exp.comp_aestronglyMeasurable
          (((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
            Real.pi * Complex.I * ((‖p.1‖ ^ 2 : ℝ) : ℂ)).aestronglyMeasurable).mul h3)
      exact h1.smul (h2.mul h4)
  rw [MeasureTheory.integral_integral_swap hprod_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : u₀ < u) ↦ ?_
  have hu_pos : 0 < u := lt_trans hu₀ hu
  have hγ_pos : 0 < (γ u).im := lt_of_lt_of_le (div_pos hc hu_pos) (hγ_im u hu)
  have hpull : (∫ x : EuclideanSpace ℝ (Fin 4), G x u) =
      h u * 𝓕 (fun x : EuclideanSpace ℝ (Fin 4) ↦
        Complex.exp (Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * γ u)) ξ := by
    rw [Real.fourier_eq, ← integral_const_mul]
    congr 1; ext x
    dsimp only [G]
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [hpull]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by simp
  rw [TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul_of_finrank_eq hfin hγ_pos ξ]
  have hfac : ((-Complex.I) ^ 2 * γ u ^ 2)⁻¹ = -(1 / γ u ^ 2) := by
    rw [neg_sq, Complex.I_sq, neg_one_mul, inv_neg, one_div]
  rw [hfac]
  ring

/-! ### 2. The Four Contour Pieces of $a(r)$, Schwartz Regularity & `+1` Eigenfunction Identity -/

/-- First contour path $\gamma_1(u) = i u$ for $u \in (1, \infty)$. -/
def gamma1 (u : ℝ) : ℂ := Complex.I * u

/-- Unfolding lemma for `gamma1`. -/
lemma gamma1_def (u : ℝ) : gamma1 u = Complex.I * u := by rfl

/-- Second contour path $\gamma_0(u) = i / u$ for $u \in (1, \infty)$. -/
noncomputable def gamma0 (u : ℝ) : ℂ := Complex.I / u

/-- Unfolding lemma for `gamma0`. -/
lemma gamma0_def (u : ℝ) : gamma0 u = Complex.I / u := by rfl

/-- Third contour path $\gamma_+(u) = 1 - (1/2 + i u)^{-1}$ for $u \in (1/2, \infty)$. -/
noncomputable def gammaPlus (u : ℝ) : ℂ := 1 - 1 / (1 / 2 + Complex.I * u)

/-- Unfolding lemma for `gammaPlus`. -/
lemma gammaPlus_def (u : ℝ) : gammaPlus u = 1 - 1 / (1 / 2 + Complex.I * u) := by rfl

/-- Fourth contour path $\gamma_-(u) = -1 - (-1/2 + i u)^{-1}$ for $u \in (1/2, \infty)$. -/
noncomputable def gammaMinus (u : ℝ) : ℂ := -1 - 1 / (-(1 / 2) + Complex.I * u)

/-- Unfolding lemma for `gammaMinus`. -/
lemma gammaMinus_def (u : ℝ) : gammaMinus u = -1 - 1 / (-(1 / 2) + Complex.I * u) := by rfl

/-- Weight on the upper imaginary ray $(i, i\infty)$:
$2 i (\varphi(i u + 1) - \varphi(i u))$. -/
noncomputable def weight1 (u : ℝ) : ℂ :=
  2 * Complex.I * (phi (Complex.I * u + 1) - phi (Complex.I * u))

/-- Unfolding lemma for `weight1`. -/
lemma weight1_def (u : ℝ) :
    weight1 u = 2 * Complex.I * (phi (Complex.I * u + 1) - phi (Complex.I * u)) := by rfl

/-- Weight on the lower imaginary segment $(0, i)$ parametrized by $u \in (1, \infty)$:
$-2 i \varphi(i / u) / u^2$. -/
noncomputable def weight0 (u : ℝ) : ℂ :=
  -2 * Complex.I * phi (Complex.I / u) / (u : ℂ) ^ 2

/-- Unfolding lemma for `weight0`. -/
lemma weight0_def (u : ℝ) :
    weight0 u = -2 * Complex.I * phi (Complex.I / u) / (u : ℂ) ^ 2 := by rfl

/-- Weight on the right unit-circle arc from $1$ to $i$:
$-\varphi(-1 / (1/2 + i u)) \cdot (i / (1/2 + i u)^2)$. -/
noncomputable def weightPlus (u : ℝ) : ℂ :=
  -phi (-1 / (1 / 2 + Complex.I * u)) * (Complex.I / (1 / 2 + Complex.I * u) ^ 2)

/-- Unfolding lemma for `weightPlus`. -/
lemma weightPlus_def (u : ℝ) :
    weightPlus u =
      -phi (-1 / (1 / 2 + Complex.I * u)) * (Complex.I / (1 / 2 + Complex.I * u) ^ 2) := by rfl

/-- Weight on the left unit-circle arc from $-1$ to $i$:
$-\varphi(-1 / (-1/2 + i u)) \cdot (i / (-1/2 + i u)^2)$. -/
noncomputable def weightMinus (u : ℝ) : ℂ :=
  -phi (-1 / (-(1 / 2) + Complex.I * u)) * (Complex.I / (-(1 / 2) + Complex.I * u) ^ 2)

/-- Unfolding lemma for `weightMinus`. -/
lemma weightMinus_def (u : ℝ) :
    weightMinus u =
      -phi (-1 / (-(1 / 2) + Complex.I * u)) * (Complex.I / (-(1 / 2) + Complex.I * u) ^ 2) := by
  rfl

/-- Complexified contour representation of $a(r)$ as a function of $s = r^2$. -/
noncomputable def aContourSC (s : ℂ) : ℂ :=
  gaussSuperpositionSC 1 weight1 gamma1 s +
  gaussSuperpositionSC 1 weight0 gamma0 s +
  gaussSuperpositionSC (1 / 2) weightPlus gammaPlus s +
  gaussSuperpositionSC (1 / 2) weightMinus gammaMinus s

/-- Unfolding lemma for `aContourSC`. -/
lemma aContourSC_def (s : ℂ) :
    aContourSC s =
      gaussSuperpositionSC 1 weight1 gamma1 s +
      gaussSuperpositionSC 1 weight0 gamma0 s +
      gaussSuperpositionSC (1 / 2) weightPlus gammaPlus s +
      gaussSuperpositionSC (1 / 2) weightMinus gammaMinus s := by rfl

/-- Contour integral representation of the radial `+1` eigenfunction $a(r)$. -/
noncomputable def aContour (r : ℝ) : ℂ := aContourSC ((r ^ 2 : ℝ) : ℂ)

/-- Unfolding lemma for `aContour`. -/
lemma aContour_def (r : ℝ) : aContour r = aContourSC ((r ^ 2 : ℝ) : ℂ) := by rfl

/-! #### Algebraic, geometric, and decay properties of the four contour pieces -/

private lemma half_add_I_mul_ne_zero (u : ℝ) : (1 / 2 : ℂ) + Complex.I * u ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma neg_half_add_I_mul_ne_zero (u : ℝ) : (-(1 / 2) : ℂ) + Complex.I * u ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma normSq_half_add_I_mul (u : ℝ) :
    Complex.normSq ((1 / 2 : ℂ) + Complex.I * u) = 1 / 4 + u ^ 2 := by
  rw [Complex.normSq_apply]
  simp; ring

private lemma normSq_neg_half_add_I_mul (u : ℝ) :
    Complex.normSq ((-(1 / 2) : ℂ) + Complex.I * u) = 1 / 4 + u ^ 2 := by
  rw [Complex.normSq_apply]
  simp; ring

private lemma im_neg_one_div_half_add_I_mul (u : ℝ) :
    (-1 / ((1 / 2 : ℂ) + Complex.I * u)).im = u / (1 / 4 + u ^ 2) := by
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, normSq_half_add_I_mul]
  simp; ring

private lemma im_neg_one_div_neg_half_add_I_mul (u : ℝ) :
    (-1 / ((-(1 / 2) : ℂ) + Complex.I * u)).im = u / (1 / 4 + u ^ 2) := by
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, normSq_neg_half_add_I_mul]
  simp; ring

private lemma gammaPlus_eq_div (u : ℝ) :
    gammaPlus u = (-(1 / 2) + Complex.I * u) / (1 / 2 + Complex.I * u) := by
  have hw := half_add_I_mul_ne_zero u
  rw [gammaPlus_def, eq_div_iff hw, sub_mul, one_mul, one_div_mul_cancel hw]
  ring

private lemma gammaMinus_eq_div (u : ℝ) :
    gammaMinus u = -(1 / 2 + Complex.I * u) / (-(1 / 2) + Complex.I * u) := by
  have hw := neg_half_add_I_mul_ne_zero u
  rw [gammaMinus_def, eq_div_iff hw, sub_mul, one_div_mul_cancel hw]
  ring

private lemma gammaPlus_im (u : ℝ) : (gammaPlus u).im = u / (1 / 4 + u ^ 2) := by
  rw [gammaPlus_def, sub_eq_add_neg, Complex.add_im, Complex.one_im, zero_add, ← neg_div]
  exact im_neg_one_div_half_add_I_mul u

private lemma gammaPlus_norm (u : ℝ) : ‖gammaPlus u‖ = 1 := by
  rw [gammaPlus_eq_div, norm_div, Complex.norm_def, Complex.norm_def,
    normSq_neg_half_add_I_mul, normSq_half_add_I_mul,
    div_self (Real.sqrt_ne_zero'.mpr (by positivity))]

private lemma neg_conj_half_add_I_mul (u : ℝ) :
    -starRingEnd ℂ ((1 / 2 : ℂ) + Complex.I * u) = -(1 / 2) + Complex.I * u := by
  simp [map_ofNat]; ring

private lemma gammaMinus_eq_neg_conj (u : ℝ) :
    gammaMinus u = -starRingEnd ℂ (gammaPlus u) := by
  rw [gammaMinus_def, gammaPlus_def, map_sub, map_one, map_div₀, map_one]
  have h1 : starRingEnd ℂ ((1 / 2 : ℂ) + Complex.I * u) = -((-(1 / 2) : ℂ) + Complex.I * u) := by
    rw [← neg_conj_half_add_I_mul, neg_neg]
  rw [h1, div_neg]; ring

private lemma gammaMinus_im (u : ℝ) : (gammaMinus u).im = u / (1 / 4 + u ^ 2) := by
  rw [gammaMinus_eq_neg_conj, Complex.neg_im, Complex.conj_im, neg_neg, gammaPlus_im]

private lemma gammaMinus_norm (u : ℝ) : ‖gammaMinus u‖ = 1 := by
  rw [gammaMinus_eq_neg_conj, norm_neg, Complex.norm_conj, gammaPlus_norm]

private lemma neg_one_div_gammaPlus (u : ℝ) : -1 / gammaPlus u = gammaMinus u := by
  rw [gammaPlus_eq_div, gammaMinus_eq_div]
  have hw1 := half_add_I_mul_ne_zero u
  have hw2 := neg_half_add_I_mul_ne_zero u
  field_simp [hw1, hw2]

private lemma neg_one_div_gammaMinus (u : ℝ) : -1 / gammaMinus u = gammaPlus u := by
  rw [gammaPlus_eq_div, gammaMinus_eq_div]
  have hw1 := half_add_I_mul_ne_zero u
  have hw2 := neg_half_add_I_mul_ne_zero u
  field_simp [hw1, hw2]

private lemma weightMinus_eq_neg_conj {u : ℝ} (hu : 0 < u) :
    weightMinus u = -starRingEnd ℂ (weightPlus u) := by
  rw [weightMinus_def, weightPlus_def, map_mul, map_neg, map_div₀, map_pow, Complex.conj_I]
  have him : 0 < (-1 / ((1 / 2 : ℂ) + Complex.I * u)).im := by
    rw [im_neg_one_div_half_add_I_mul]; positivity
  rw [← phi_neg_conj him]
  have h1 : starRingEnd ℂ ((1 / 2 : ℂ) + Complex.I * u) = -((-(1 / 2) : ℂ) + Complex.I * u) := by
    rw [← neg_conj_half_add_I_mul, neg_neg]
  have harg : -starRingEnd ℂ (-1 / ((1 / 2 : ℂ) + Complex.I * u)) =
      -1 / (-(1 / 2) + Complex.I * u) := by
    rw [map_div₀, map_neg, map_one, h1, neg_div_neg_eq, ← neg_div]
  rw [harg, h1, neg_sq]; ring

private lemma weight1_fourier_id {u : ℝ} (hu : 0 < u) :
    weight1 u * (-(1 / gamma1 u ^ 2)) = weight0 u := by
  rw [weight1_def, weight0_def, gamma1_def]
  have him : 0 < (Complex.I * (u : ℂ)).im := by simpa using hu
  rw [phi_add_one_sub_phi him]
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have harg : -1 / (Complex.I * (u : ℂ)) = Complex.I / (u : ℂ) := by
    field_simp [hu0, Complex.I_ne_zero]; rw [Complex.I_sq]
  rw [harg, mul_pow, Complex.I_sq]
  field_simp [hu0]

private lemma weight0_fourier_id {u : ℝ} (hu : 0 < u) :
    weight0 u * (-(1 / gamma0 u ^ 2)) = weight1 u := by
  rw [weight0_def, weight1_def, gamma0_def]
  have him : 0 < (Complex.I * (u : ℂ)).im := by simpa using hu
  rw [phi_add_one_sub_phi him]
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have harg : -1 / (Complex.I * (u : ℂ)) = Complex.I / (u : ℂ) := by
    field_simp [hu0, Complex.I_ne_zero]; rw [Complex.I_sq]
  rw [harg, div_pow, Complex.I_sq]
  field_simp [hu0]

private lemma phi_neg_one_div_half_add_eq {u : ℝ} (hu : 0 < u) :
    phi (-1 / ((1 / 2 : ℂ) + Complex.I * u)) = -phi (-1 / (-(1 / 2) + Complex.I * u)) := by
  have him_gp : 0 < (gammaPlus u).im := by rw [gammaPlus_im]; positivity
  have him_arg : 0 < (-1 / ((1 / 2 : ℂ) + Complex.I * u)).im := by
    rw [im_neg_one_div_half_add_I_mul]; positivity
  have h1 : gammaPlus u + 1 = -1 / ((1 / 2 : ℂ) + Complex.I * u) + 2 := by
    rw [gammaPlus_def]; ring
  have h2 : -1 / gammaPlus u + 1 = -1 / (-(1 / 2) + Complex.I * u) := by
    rw [neg_one_div_gammaPlus, gammaMinus_def]; ring
  have hmod := phi_functional_eq_modified him_gp
  rw [h1, phi_add_two him_arg, h2] at hmod
  exact hmod

private lemma weightPlus_fourier_id {u : ℝ} (hu : 0 < u) :
    weightPlus u * (-(1 / gammaPlus u ^ 2)) = weightMinus u := by
  rw [weightPlus_def, weightMinus_def, gammaPlus_eq_div, phi_neg_one_div_half_add_eq hu]
  have hw1 := half_add_I_mul_ne_zero u
  have hw2 := neg_half_add_I_mul_ne_zero u
  set a : ℂ := (1 / 2 : ℂ) + Complex.I * u
  set b : ℂ := -(1 / 2 : ℂ) + Complex.I * u
  field_simp [hw1, hw2]

private lemma weightMinus_fourier_id {u : ℝ} (hu : 0 < u) :
    weightMinus u * (-(1 / gammaMinus u ^ 2)) = weightPlus u := by
  rw [weightMinus_def, weightPlus_def, gammaMinus_eq_div, phi_neg_one_div_half_add_eq hu]
  have hw1 := half_add_I_mul_ne_zero u
  have hw2 := neg_half_add_I_mul_ne_zero u
  set a : ℂ := (1 / 2 : ℂ) + Complex.I * u
  set b : ℂ := -(1 / 2 : ℂ) + Complex.I * u
  field_simp [hw1, hw2]

private lemma weight1_hyp :
    ∃ C_h : ℝ, 0 < C_h ∧
      AEStronglyMeasurable weight1 (volume.restrict (Set.Ioi (1 : ℝ))) ∧
      AEStronglyMeasurable gamma1 (volume.restrict (Set.Ioi (1 : ℝ))) ∧
      (∀ u : ℝ, 1 < u → ‖weight1 u‖ ≤ C_h * Real.exp (-Real.pi * u)) ∧
      (∀ u : ℝ, 1 < u → 1 / u ≤ (gamma1 u).im) ∧
      (∀ u : ℝ, 1 < u → ‖gamma1 u‖ ≤ 1 * u) ∧
      (∀ u : ℝ, 1 < u → |(gamma1 u).re| ≤ 1) := by
  obtain ⟨C, hC, hbd⟩ := norm_phi_add_one_sub_phi_le
  refine ⟨2 * C, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul continuousOn_const ?_)
      measurableSet_Ioi
    refine ContinuousOn.sub ?_ ?_
    · exact differentiableOn_phi.continuousOn.comp (by fun_prop) fun u (hu : 1 < u) ↦ by
        simp; linarith
    · exact differentiableOn_phi.continuousOn.comp (by fun_prop) fun u (hu : 1 < u) ↦ by
        simp; linarith
  · have hfun : gamma1 = fun u : ℝ ↦ Complex.I * u := funext gamma1_def
    rw [hfun]
    exact (by fun_prop : Continuous fun u : ℝ ↦ Complex.I * (u : ℂ)).aestronglyMeasurable
  · intro u hu
    rw [weight1_def, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have h1 := hbd (Complex.I * u) (by simpa using hu.le)
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul,
      zero_add, Complex.ofReal_im, mul_zero] at h1
    nlinarith
  · intro u hu
    rw [gamma1_def]; simp only [Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_add, Complex.ofReal_im, mul_zero]
    rw [div_le_iff₀ (by linarith)]; nlinarith
  · intro u hu
    rw [gamma1_def, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), one_mul]
  · intro u _
    rw [gamma1_def]; simp

private lemma weight0_hyp :
    ∃ C_h : ℝ, 0 < C_h ∧
      AEStronglyMeasurable weight0 (volume.restrict (Set.Ioi (1 : ℝ))) ∧
      AEStronglyMeasurable gamma0 (volume.restrict (Set.Ioi (1 : ℝ))) ∧
      (∀ u : ℝ, 1 < u → ‖weight0 u‖ ≤ C_h * Real.exp (-Real.pi * u)) ∧
      (∀ u : ℝ, 1 < u → 1 / u ≤ (gamma0 u).im) ∧
      (∀ u : ℝ, 1 < u → ‖gamma0 u‖ ≤ 1 * u) ∧
      (∀ u : ℝ, 1 < u → |(gamma0 u).re| ≤ 1) := by
  obtain ⟨C, hC, hbd⟩ := norm_phi_neg_one_div_le
  refine ⟨2 * C, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.div ?_ (by fun_prop) ?_)
      measurableSet_Ioi
    · refine ContinuousOn.mul continuousOn_const
        (differentiableOn_phi.continuousOn.comp ?_ fun u (hu : 1 < u) ↦ ?_)
      · exact ContinuousOn.div continuousOn_const (by fun_prop) fun u (hu : 1 < u) ↦
          Complex.ofReal_ne_zero.mpr (by linarith)
      · change 0 < (Complex.I / (u : ℂ)).im
        rw [Complex.div_ofReal_im, Complex.I_im]; positivity
    · intro u (hu : 1 < u); exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (by linarith))
  · exact (ContinuousOn.div continuousOn_const (by fun_prop) fun u (hu : 1 < u) ↦
      Complex.ofReal_ne_zero.mpr (by linarith)).aestronglyMeasurable measurableSet_Ioi
  · intro u hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [weight0_def, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
      mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have harg : Complex.I / (u : ℂ) = -1 / (Complex.I * (u : ℂ)) := by
      field_simp [hu0, Complex.I_ne_zero]; rw [Complex.I_sq]
    have h1 := hbd (Complex.I * u) (by simpa using hu.le)
    rw [← harg] at h1
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul,
      zero_add, Complex.ofReal_im, mul_zero] at h1
    have hu2 : (1 : ℝ) ≤ u ^ 2 := by nlinarith
    calc 2 * ‖phi (Complex.I / u)‖ / u ^ 2 ≤ 2 * ‖phi (Complex.I / u)‖ / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hu2
      _ = 2 * ‖phi (Complex.I / u)‖ := div_one _
      _ ≤ 2 * C * Real.exp (-Real.pi * u) := by linarith
  · intro u hu
    rw [gamma0_def, Complex.div_ofReal_im, Complex.I_im]
  · intro u hu
    rw [gamma0_def, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), one_mul]
    rw [div_le_iff₀ (by linarith)]; nlinarith
  · intro u _
    rw [gamma0_def, Complex.div_ofReal_re, Complex.I_re, zero_div, abs_zero]; norm_num

private lemma weightPlus_hyp :
    ∃ C_h : ℝ, 0 < C_h ∧
      AEStronglyMeasurable weightPlus (volume.restrict (Set.Ioi (1 / 2 : ℝ))) ∧
      AEStronglyMeasurable gammaPlus (volume.restrict (Set.Ioi (1 / 2 : ℝ))) ∧
      (∀ u : ℝ, 1 / 2 < u → ‖weightPlus u‖ ≤ C_h * Real.exp (-Real.pi * u)) ∧
      (∀ u : ℝ, 1 / 2 < u → (1 / 2 : ℝ) / u ≤ (gammaPlus u).im) ∧
      (∀ u : ℝ, 1 / 2 < u → ‖gammaPlus u‖ ≤ 2 * u) ∧
      (∀ u : ℝ, 1 / 2 < u → |(gammaPlus u).re| ≤ 1) := by
  obtain ⟨C, hC, hbd⟩ := norm_phi_neg_one_div_le
  have hcont_phi : ContinuousOn (fun u : ℝ ↦ phi (-1 / ((1 / 2 : ℂ) + Complex.I * u)))
      (Set.Ici (1 / 2 : ℝ)) := by
    refine differentiableOn_phi.continuousOn.comp
      (ContinuousOn.div continuousOn_const (by fun_prop) fun u _ ↦ half_add_I_mul_ne_zero u)
      fun u (hu : 1 / 2 ≤ u) ↦ ?_
    change 0 < (-1 / ((1 / 2 : ℂ) + Complex.I * u)).im
    rw [im_neg_one_div_half_add_I_mul]; positivity
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_phi.mono Set.Icc_subset_Ici_self)
  set C_h : ℝ := 4 * max C (max 0 M * Real.exp Real.pi)
  have hCh : 0 < C_h := by positivity
  refine ⟨C_h, hCh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (hcont_phi.mono Set.Ioi_subset_Ici_self).neg.mul
      (ContinuousOn.div continuousOn_const (by fun_prop) fun u _ ↦
        pow_ne_zero 2 (half_add_I_mul_ne_zero u))
  · exact (ContinuousOn.sub continuousOn_const
      (ContinuousOn.div continuousOn_const (by fun_prop) fun u _ ↦
        half_add_I_mul_ne_zero u)).aestronglyMeasurable measurableSet_Ioi
  · intro u hu
    rw [weightPlus_def, norm_mul, norm_neg, norm_div, Complex.norm_I, norm_pow,
      Complex.sq_norm, normSq_half_add_I_mul]
    have hden : 1 / (1 / 4 + u ^ 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hphi_le : ‖phi (-1 / ((1 / 2 : ℂ) + Complex.I * u))‖ ≤
        max C (max 0 M * Real.exp Real.pi) * Real.exp (-Real.pi * u) := by
      rcases le_total 1 u with hu1 | hu1
      · have h1 := hbd ((1 / 2 : ℂ) + Complex.I * u) (by simpa using hu1)
        simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul, zero_add,
          Complex.ofReal_im, mul_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · have h1 : ‖phi (-1 / ((1 / 2 : ℂ) + Complex.I * u))‖ ≤ max 0 M :=
          (hM u ⟨hu.le, hu1⟩).trans (le_max_right _ _)
        have hexp_ge : 1 ≤ Real.exp Real.pi * Real.exp (-Real.pi * u) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
        calc ‖phi (-1 / ((1 / 2 : ℂ) + Complex.I * u))‖ ≤ max 0 M := h1
          _ ≤ max 0 M * (Real.exp Real.pi * Real.exp (-Real.pi * u)) :=
              le_mul_of_one_le_right (le_max_left _ _) hexp_ge
          _ = (max 0 M * Real.exp Real.pi) * Real.exp (-Real.pi * u) := by ring
          _ ≤ max C (max 0 M * Real.exp Real.pi) * Real.exp (-Real.pi * u) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    calc ‖phi (-1 / ((1 / 2 : ℂ) + Complex.I * u))‖ * (1 / (1 / 4 + u ^ 2))
        ≤ (max C (max 0 M * Real.exp Real.pi) * Real.exp (-Real.pi * u)) * 4 :=
          mul_le_mul hphi_le hden (by positivity) (by positivity)
      _ = C_h * Real.exp (-Real.pi * u) := by dsimp only [C_h]; ring
  · intro u hu
    rw [gammaPlus_im, div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
  · intro u hu
    rw [gammaPlus_norm]; linarith
  · intro u _
    exact (Complex.abs_re_le_norm (gammaPlus u)).trans_eq (gammaPlus_norm u)

private lemma weightMinus_hyp :
    ∃ C_h : ℝ, 0 < C_h ∧
      AEStronglyMeasurable weightMinus (volume.restrict (Set.Ioi (1 / 2 : ℝ))) ∧
      AEStronglyMeasurable gammaMinus (volume.restrict (Set.Ioi (1 / 2 : ℝ))) ∧
      (∀ u : ℝ, 1 / 2 < u → ‖weightMinus u‖ ≤ C_h * Real.exp (-Real.pi * u)) ∧
      (∀ u : ℝ, 1 / 2 < u → (1 / 2 : ℝ) / u ≤ (gammaMinus u).im) ∧
      (∀ u : ℝ, 1 / 2 < u → ‖gammaMinus u‖ ≤ 2 * u) ∧
      (∀ u : ℝ, 1 / 2 < u → |(gammaMinus u).re| ≤ 1) := by
  obtain ⟨C_h, hCh, hwm, hgm, hwbd, hgim, _, _⟩ := weightPlus_hyp
  refine ⟨C_h, hCh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Complex.continuous_conj.comp_aestronglyMeasurable hwm).neg.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 / 2 < u)
    exact (weightMinus_eq_neg_conj (by linarith)).symm
  · refine (Complex.continuous_conj.comp_aestronglyMeasurable hgm).neg.congr ?_
    filter_upwards with u; exact (gammaMinus_eq_neg_conj u).symm
  · intro u hu
    rw [weightMinus_eq_neg_conj (by linarith), norm_neg, Complex.norm_conj]
    exact hwbd u hu
  · intro u hu
    rw [gammaMinus_im, ← gammaPlus_im]; exact hgim u hu
  · intro u hu
    rw [gammaMinus_norm]; linarith
  · intro u _
    exact (Complex.abs_re_le_norm (gammaMinus u)).trans_eq (gammaMinus_norm u)

/-- The radial `+1` eigenfunction $x \mapsto a(\|x\|)$ packaged as a Schwartz function on `ℝ⁴`. -/
noncomputable def aContourSchwartz : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ :=
  let h1 := weight1_hyp.choose_spec
  let h0 := weight0_hyp.choose_spec
  let hp := weightPlus_hyp.choose_spec
  let hm := weightMinus_hyp.choose_spec
  schwartz_gaussSuperposition zero_lt_one h1.1 Real.pi_pos zero_lt_one zero_lt_one
    h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 +
  schwartz_gaussSuperposition zero_lt_one h0.1 Real.pi_pos zero_lt_one zero_lt_one
    h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2.1 +
  schwartz_gaussSuperposition (by norm_num : (0 : ℝ) < 1 / 2) hp.1 Real.pi_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 +
  schwartz_gaussSuperposition (by norm_num : (0 : ℝ) < 1 / 2) hm.1 Real.pi_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1

/-- Pointwise evaluation of `aContourSchwartz`: `aContourSchwartz x = aContour ‖x‖`. -/
@[simp]
theorem aContourSchwartz_apply (x : EuclideanSpace ℝ (Fin 4)) :
    aContourSchwartz x = aContour ‖x‖ := by
  simp only [aContourSchwartz, add_apply, schwartz_gaussSuperposition_apply,
    gaussSuperposition_def, aContour_def, aContourSC_def, gaussSuperpositionSC_ofReal]

/-- Holomorphy of `aContourSC` on the right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_aContourSC :
    DifferentiableOn ℂ aContourSC {s : ℂ | 0 < s.re} := by
  obtain ⟨C1, hC1, hm1, hgm1, hb1, hi1, hg1, hr1⟩ := weight1_hyp
  obtain ⟨C0, hC0, hm0, hgm0, hb0, hi0, hg0, hr0⟩ := weight0_hyp
  obtain ⟨Cp, hCp, hmp, hgmp, hbp, hip, hgp, hrp⟩ := weightPlus_hyp
  obtain ⟨Cm, hCm, hmm, hgmm, hbm, him, hgm, hrm⟩ := weightMinus_hyp
  have hsub1 : {s : ℂ | 0 < s.re} ⊆ {s : ℂ | -(Real.pi / (2 * Real.pi * 1)) < s.re} := by
    intro s hs
    have hpos : 0 < Real.pi / (2 * Real.pi * 1) := by positivity
    change 0 < s.re at hs
    change -(Real.pi / (2 * Real.pi * 1)) < s.re
    linarith
  have hsub2 : {s : ℂ | 0 < s.re} ⊆ {s : ℂ | -(Real.pi / (2 * Real.pi * 2)) < s.re} := by
    intro s hs
    have hpos : 0 < Real.pi / (2 * Real.pi * 2) := by positivity
    change 0 < s.re at hs
    change -(Real.pi / (2 * Real.pi * 2)) < s.re
    linarith
  have hd1 := (differentiableOn_gaussSuperpositionSC zero_lt_one hC1 Real.pi_pos zero_lt_one
    zero_lt_one hm1 hgm1 hb1 hi1 hg1 hr1).mono hsub1
  have hd0 := (differentiableOn_gaussSuperpositionSC zero_lt_one hC0 Real.pi_pos zero_lt_one
    zero_lt_one hm0 hgm0 hb0 hi0 hg0 hr0).mono hsub1
  have hdp := (differentiableOn_gaussSuperpositionSC (by norm_num : (0 : ℝ) < 1 / 2) hCp
    Real.pi_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    hmp hgmp hbp hip hgp hrp).mono hsub2
  have hdm := (differentiableOn_gaussSuperpositionSC (by norm_num : (0 : ℝ) < 1 / 2) hCm
    Real.pi_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    hmm hgmm hbm him hgm hrm).mono hsub2
  have hfun : aContourSC = fun s ↦
      gaussSuperpositionSC 1 weight1 gamma1 s +
      gaussSuperpositionSC 1 weight0 gamma0 s +
      gaussSuperpositionSC (1 / 2) weightPlus gammaPlus s +
      gaussSuperpositionSC (1 / 2) weightMinus gammaMinus s := funext aContourSC_def
  rw [hfun]
  exact ((hd1.add hd0).add hdp).add hdm

/-- Continuity of `aContour` on `ℝ`. -/
theorem continuous_aContour : Continuous aContour := by
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hfun : aContour = fun r : ℝ ↦ aContourSchwartz (r • e₀) := by
    ext r
    rw [aContourSchwartz_apply, norm_smul, he₀, mul_one, Real.norm_eq_abs, aContour_def,
      aContour_def, sq_abs]
  rw [hfun]
  exact aContourSchwartz.continuous.comp (continuous_id.smul continuous_const)

/-- For every $r \in \mathbb{R}$, $i a(r)$ is real-valued, i.e., $\mathrm{Im}(i a(r)) = 0$. -/
theorem I_mul_aContour_im_eq_zero (r : ℝ) : (Complex.I * aContour r).im = 0 := by
  have hconj_eq : starRingEnd ℂ (aContour r) = -aContour r := by
    rw [aContour_def, aContourSC_def, map_add, map_add, map_add]
    have h1 : starRingEnd ℂ (gaussSuperpositionSC 1 weight1 gamma1 ((r ^ 2 : ℝ) : ℂ)) =
        -gaussSuperpositionSC 1 weight1 gamma1 ((r ^ 2 : ℝ) : ℂ) := by
      rw [gaussSuperpositionSC_def, ← integral_conj, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
      have hu_pos : 0 < u := lt_trans zero_lt_one hu
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have him : 0 < (Complex.I * (u : ℂ)).im := by simpa using hu_pos
      have harg : -1 / (Complex.I * (u : ℂ)) = Complex.I * ((u⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv]; field_simp [hu0, Complex.I_ne_zero]; rw [Complex.I_sq]
      have hphi_conj : starRingEnd ℂ (phi (Complex.I * u + 1) - phi (Complex.I * u)) =
          phi (Complex.I * u + 1) - phi (Complex.I * u) := by
        rw [phi_add_one_sub_phi him, harg, map_neg,
          Complex.conj_eq_iff_im.mpr (phi_I_mul_im (inv_pos.mpr hu_pos))]
      rw [map_mul, weight1_def, map_mul, map_mul, map_ofNat, Complex.conj_I, hphi_conj,
        ← Complex.exp_conj, gamma1_def]
      have hexp : starRingEnd ℂ (Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * (Complex.I * u)) =
          Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * (Complex.I * u) := by
        simp [mul_assoc]
      rw [hexp]; ring
    have h0 : starRingEnd ℂ (gaussSuperpositionSC 1 weight0 gamma0 ((r ^ 2 : ℝ) : ℂ)) =
        -gaussSuperpositionSC 1 weight0 gamma0 ((r ^ 2 : ℝ) : ℂ) := by
      rw [gaussSuperpositionSC_def, ← integral_conj, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
      have hu_pos : 0 < u := lt_trans zero_lt_one hu
      have harg : Complex.I / (u : ℂ) = Complex.I * ((u⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv, div_eq_mul_inv]
      have hphi_conj : starRingEnd ℂ (phi (Complex.I / u)) = phi (Complex.I / u) := by
        rw [harg, Complex.conj_eq_iff_im.mpr (phi_I_mul_im (inv_pos.mpr hu_pos))]
      rw [map_mul, weight0_def, map_div₀, map_mul, map_mul, map_neg, map_ofNat, Complex.conj_I,
        hphi_conj, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, gamma0_def]
      have hexp : starRingEnd ℂ (Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * (Complex.I / u)) =
          Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * (Complex.I / u) := by
        simp [mul_assoc, div_eq_mul_inv]
      rw [hexp]; ring
    have hpm : starRingEnd ℂ (gaussSuperpositionSC (1 / 2) weightPlus gammaPlus ((r ^ 2 : ℝ) : ℂ)) =
        -gaussSuperpositionSC (1 / 2) weightMinus gammaMinus ((r ^ 2 : ℝ) : ℂ) := by
      rw [gaussSuperpositionSC_def, gaussSuperpositionSC_def, ← integral_conj, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 / 2 < u) ↦ ?_
      rw [map_mul, ← Complex.exp_conj]
      have hw : starRingEnd ℂ (weightPlus u) = -weightMinus u := by
        rw [weightMinus_eq_neg_conj (by linarith), neg_neg]
      have hexp : starRingEnd ℂ (Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * gammaPlus u) =
          Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * gammaMinus u := by
        rw [gammaMinus_eq_neg_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hw, hexp]; ring
    have hmp : starRingEnd ℂ
        (gaussSuperpositionSC (1 / 2) weightMinus gammaMinus ((r ^ 2 : ℝ) : ℂ)) =
        -gaussSuperpositionSC (1 / 2) weightPlus gammaPlus ((r ^ 2 : ℝ) : ℂ) := by
      have h := congrArg (starRingEnd ℂ) hpm
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_neg] at h
      linear_combination h
    rw [h1, h0, hpm, hmp]; ring
  have hre : (aContour r).re = -(aContour r).re := by
    have := congrArg Complex.re hconj_eq
    simpa using this
  simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add]
  linarith

/-- The radial Schwartz function `aContourSchwartz` is a `+1` eigenfunction of the 4D Fourier
transform: $\widehat{a} = a$. -/
theorem fourier_aContourSchwartz :
    FourierTransform.fourier aContourSchwartz = aContourSchwartz := by
  ext ξ
  obtain ⟨C1, hC1, hm1, hgm1, hb1, hi1, hg1, _⟩ := weight1_hyp
  obtain ⟨C0, hC0, hm0, hgm0, hb0, hi0, hg0, _⟩ := weight0_hyp
  obtain ⟨Cp, hCp, hmp, hgmp, hbp, hip, hgp, _⟩ := weightPlus_hyp
  obtain ⟨Cm, hCm, hmm, hgmm, hbm, him, hgm, _⟩ := weightMinus_hyp
  let S1 := schwartz_gaussSuperposition zero_lt_one hC1 Real.pi_pos zero_lt_one zero_lt_one
    hm1 hgm1 hb1 hi1 hg1
  let S0 := schwartz_gaussSuperposition zero_lt_one hC0 Real.pi_pos zero_lt_one zero_lt_one
    hm0 hgm0 hb0 hi0 hg0
  let SP := schwartz_gaussSuperposition (by norm_num : (0 : ℝ) < 1 / 2) hCp Real.pi_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) hmp hgmp hbp hip hgp
  let SM := schwartz_gaussSuperposition (by norm_num : (0 : ℝ) < 1 / 2) hCm Real.pi_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) hmm hgmm hbm him hgm
  have hS : aContourSchwartz = S1 + S0 + SP + SM := by
    ext x
    simp only [S1, S0, SP, SM, add_apply, aContourSchwartz_apply, aContour_def, aContourSC_def,
      schwartz_gaussSuperposition_apply, gaussSuperposition_def, gaussSuperpositionSC_ofReal]
  rw [hS]
  have hadd : (𝓕 (S1 + S0 + SP + SM)) ξ =
      𝓕 (S1 : EuclideanSpace ℝ (Fin 4) → ℂ) ξ +
      𝓕 (S0 : EuclideanSpace ℝ (Fin 4) → ℂ) ξ +
      𝓕 (SP : EuclideanSpace ℝ (Fin 4) → ℂ) ξ +
      𝓕 (SM : EuclideanSpace ℝ (Fin 4) → ℂ) ξ := by
    rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_add, map_add, map_add,
      SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourierTransformCLM_apply,
      SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourierTransformCLM_apply]
    simp only [add_apply, SchwartzMap.fourier_coe]
  rw [hadd]
  have hF1 : 𝓕 (S1 : EuclideanSpace ℝ (Fin 4) → ℂ) ξ = S0 ξ := by
    change 𝓕 (gaussSuperposition 1 weight1 gamma1) ξ = gaussSuperposition 1 weight0 gamma0 ξ
    rw [fourier_gaussSuperposition zero_lt_one hC1 Real.pi_pos zero_lt_one
      hm1 hgm1 hb1 hi1 ξ, gaussSuperposition_def, gaussSuperpositionS_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    rw [weight1_fourier_id hu_pos, gamma1_def, gamma0_def]
    have harg : -1 / (Complex.I * (u : ℂ)) = Complex.I / (u : ℂ) := by
      field_simp [hu0, Complex.I_ne_zero]; rw [Complex.I_sq]
    rw [harg]
  have hF0 : 𝓕 (S0 : EuclideanSpace ℝ (Fin 4) → ℂ) ξ = S1 ξ := by
    change 𝓕 (gaussSuperposition 1 weight0 gamma0) ξ = gaussSuperposition 1 weight1 gamma1 ξ
    rw [fourier_gaussSuperposition zero_lt_one hC0 Real.pi_pos zero_lt_one
      hm0 hgm0 hb0 hi0 ξ, gaussSuperposition_def, gaussSuperpositionS_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    rw [weight0_fourier_id hu_pos, gamma0_def, gamma1_def]
    have harg : -1 / (Complex.I / (u : ℂ)) = Complex.I * (u : ℂ) := by
      field_simp [hu0, Complex.I_ne_zero]; rw [Complex.I_sq]
    rw [harg]
  have hFP : 𝓕 (SP : EuclideanSpace ℝ (Fin 4) → ℂ) ξ = SM ξ := by
    change 𝓕 (gaussSuperposition (1 / 2) weightPlus gammaPlus) ξ =
      gaussSuperposition (1 / 2) weightMinus gammaMinus ξ
    rw [fourier_gaussSuperposition (by norm_num : (0 : ℝ) < 1 / 2) hCp Real.pi_pos
      (by norm_num : (0 : ℝ) < 1 / 2) hmp hgmp hbp hip ξ,
      gaussSuperposition_def, gaussSuperpositionS_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 / 2 < u) ↦ ?_
    rw [weightPlus_fourier_id (by linarith), neg_one_div_gammaPlus]
  have hFM : 𝓕 (SM : EuclideanSpace ℝ (Fin 4) → ℂ) ξ = SP ξ := by
    change 𝓕 (gaussSuperposition (1 / 2) weightMinus gammaMinus) ξ =
      gaussSuperposition (1 / 2) weightPlus gammaPlus ξ
    rw [fourier_gaussSuperposition (by norm_num : (0 : ℝ) < 1 / 2) hCm Real.pi_pos
      (by norm_num : (0 : ℝ) < 1 / 2) hmm hgmm hbm him ξ,
      gaussSuperposition_def, gaussSuperpositionS_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 / 2 < u) ↦ ?_
    rw [weightMinus_fourier_id (by linarith), neg_one_div_gammaMinus]
  rw [hF1, hF0, hFP, hFM]
  simp only [add_apply]
  ring

end Papers.arxiv_2208_14534
