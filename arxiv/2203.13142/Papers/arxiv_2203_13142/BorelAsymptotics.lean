module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.BorelResummation
public import PaperLib.Analysis.Asymptotics.PoincareScale

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Closed-Form Borel Evaluation, Sectorial Asymptotics, and Lateral Stokes Jump

This module completes Section 7.4 (`Stokes2DToda-20220324f.tex`, lines 1421–1500) of
Carlet–Hernández Iglesias (`arXiv:2203.13142v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2203_13142.borelSumPhiDir_eq_borelSumPhiUniv`: equality of the directional
  Borel–Laplace sum `borelSumPhiDir` and its universal-cover modified Bessel formula
  `borelSumPhiUniv` on `Π_θ` across `θ ∈ (θ₀ - π, θ₀ + π)` (Eqs. (7.45)–(7.46)).
* `Papers.arxiv_2203_13142.hasAllOrdersPoincareExpansion_borelSumPhiDir`: all-orders Poincaré
  asymptotic expansion `s_θ(φ_p^m)(ζ) ~ φ_p^m(ζ)` on `Π_θ` (Eq. (7.31)).
* `Papers.arxiv_2203_13142.hasAllOrdersPoincareExpansion_borelSumPhiUniv`: all-orders Poincaré
  asymptotic expansion of `s(φ_p^m)(e^η)` on the `3π`-sector
  `|arg ζ + θ₀| < 3π / 2` (Eq. (7.40)).
* `Papers.arxiv_2203_13142.borelSumPhiUniv_monodromy_sub`,
  `Papers.arxiv_2203_13142.borelSumPhiUniv_monodromy_sub_eq_borelSumPhiDir`,
  `Papers.arxiv_2203_13142.borelSumPhiUniv_monodromy_add`,
  `Papers.arxiv_2203_13142.borelSumPhiUniv_monodromy_add_ne_borelSumPhiDir`: `±2πi`
  monodromy, lateral Borel Stokes jump across `θ_St` (sharp orientation repair
  `e^{2πi} ζ → e^{-2πi} ζ` for Eq. (7.44)), and counterexample to the literal `+2πi`
  orientation.

## Formalization notes

See `Papers/arxiv_2203_13142/README.md` (`## Formalization Notes`, orientation repair
`e^{2πi} ζ → e^{-2πi} ζ` for Eq. (7.44)).
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

/-! ### 1. Closed-Form Bessel Evaluation of the Directional Borel Sum (Eqs. (7.45)–(7.46)) -/

private lemma ray_arg_eq (u : ℂ) (θ_p t θ : ℝ) :
    Complex.exp ((θ_p : ℂ) * Complex.I) * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        (4 * Complex.exp u) =
      ((t / (4 * Real.exp u.re) : ℝ) : ℂ) *
        Complex.exp (((θ - thetaSt u θ_p : ℝ) : ℂ) * Complex.I) := by
  have hu : Complex.exp u = (Real.exp u.re : ℂ) * Complex.exp ((u.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im u]
    rw [Complex.exp_add, Complex.ofReal_exp]
  rw [thetaSt_apply, hu]
  have h1 : Complex.exp ((θ_p : ℂ) * Complex.I) * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
      (4 * ((Real.exp u.re : ℂ) * Complex.exp ((u.im : ℂ) * Complex.I))) =
      ((t / (4 * Real.exp u.re) : ℝ) : ℂ) * (Complex.exp ((θ_p : ℂ) * Complex.I) *
        Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp ((u.im : ℂ) * Complex.I))⁻¹) := by
    push_cast; ring
  rw [h1, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma min_cos_le_cos_of_mem_Icc {a b x : ℝ} (ha : -Real.pi / 2 < a) (hb : b < Real.pi / 2)
    (hax : a ≤ x) (hxb : x ≤ b) : min (Real.cos a) (Real.cos b) ≤ Real.cos x := by
  rcases le_or_gt x 0 with hx | hx
  · have h := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith : -x ≤ -a)
    rw [Real.cos_neg, Real.cos_neg] at h; exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (Real.strictAntiOn_cos.antitoneOn
      ⟨hx.le, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ hxb)

private lemma slit_dist_of_sector (u : ℂ) (θ_p : ℝ) {θ₁ θ₂ : ℝ}
    (hθ₁ : thetaSt u θ_p < θ₁) (_hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ < thetaSt u θ_p + 2 * Real.pi) :
    ∃ δ > 0, ∀ θ ∈ Icc θ₁ θ₂, ∀ t : ℝ, 0 ≤ t → ∀ s ∈ Icc (0 : ℝ) 1,
      δ ≤ ‖1 - (s : ℂ) * (Complex.exp ((θ_p : ℂ) * Complex.I) *
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / (4 * Complex.exp u))‖ := by
  let η₀ : ℝ := min (Real.pi / 4) (min (θ₁ - thetaSt u θ_p) (thetaSt u θ_p + 2 * Real.pi - θ₂))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hη₀_le : η₀ ≤ Real.pi / 4 := min_le_left _ _
  let δ : ℝ := Real.sin η₀
  have hδ_pos : 0 < δ := Real.sin_pos_of_pos_of_lt_pi hη₀_pos (by linarith [Real.pi_pos])
  refine ⟨δ, hδ_pos, fun θ hθ t ht s hs ↦ ?_⟩
  rw [ray_arg_eq u θ_p t θ]
  set α : ℝ := θ - thetaSt u θ_p; set r : ℝ := s * t / (4 * Real.exp u.re)
  rw [show 1 - (s : ℂ) * (((t / (4 * Real.exp u.re) : ℝ) : ℂ) *
      Complex.exp ((α : ℂ) * Complex.I)) = 1 - (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) by
      dsimp only [r]; push_cast; ring]
  set z : ℂ := 1 - (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
  have hsq : ‖z‖ ^ 2 = (1 - r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.mul_im, add_zero, Complex.exp_ofReal_mul_I_im, zero_sub]; ring
  have hsq_ge : δ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hr_nn : 0 ≤ r := div_nonneg (mul_nonneg hs.1 ht) (by positivity)
    rcases le_or_gt (Real.cos α) 0 with hcos | hcos
    · have h1 : 1 ≤ 1 - r * Real.cos α := by nlinarith
      nlinarith [Real.sin_le_one η₀, sq_nonneg (r * Real.sin α)]
    · have hsq' : ‖z‖ ^ 2 = (r - Real.cos α) ^ 2 + Real.sin α ^ 2 := by
        rw [hsq]; linear_combination (r ^ 2 - 1) * Real.cos_sq_add_sin_sq α
      have hα_split : α < Real.pi / 2 ∨ 3 * Real.pi / 2 < α := by
        by_contra hnot; push Not at hnot
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (x := α - Real.pi / 2)
          (by linarith [hnot.1]) (by linarith [hnot.2])
        rw [show Real.cos α = -Real.sin (α - Real.pi / 2) by
          rw [← Real.sin_pi_div_two_sub α, ← Real.sin_neg]; congr 1; ring] at hcos; linarith
      have hη₀_le1 : η₀ ≤ α :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [hθ.1]))
      have hη₀_le2 : η₀ ≤ 2 * Real.pi - α :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith [hθ.2]))
      have hsin_abs : δ ≤ |Real.sin α| := by
        rcases hα_split with hlt | hgt
        · exact (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [Real.pi_pos], hlt.le⟩ hη₀_le1).trans (le_abs_self _)
        · have hle := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [Real.pi_pos], by linarith⟩ hη₀_le2
          rw [Real.sin_two_pi_sub] at hle; exact hle.trans (neg_le_abs _)
      have hsin_sq : δ ^ 2 ≤ Real.sin α ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_pos hδ_pos]; exact hsin_abs)
      nlinarith [sq_nonneg (r - Real.cos α)]
  exact abs_of_pos hδ_pos ▸ (abs_of_nonneg (norm_nonneg z) ▸ sq_le_sq.mp hsq_ge)

private lemma borelPhi_sector_bound (u : ℂ) (θ_p : ℝ) (m : ℤ) {θ₁ θ₂ σ : ℝ}
    (hθ₁ : thetaSt u θ_p < θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ < thetaSt u θ_p + 2 * Real.pi)
    (hσ : 0 < σ) :
    let p := Complex.exp ((θ_p : ℂ) * Complex.I)
    let U := {w : ℂ | 1 - p * w / (4 * Complex.exp u) ∈ Complex.slitPlane}
    IsOpen U ∧ DifferentiableOn ℂ (borelPhi u p m) U ∧
      (∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Icc θ₁ θ₂, (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U) ∧
      ∃ M > 0, ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Icc θ₁ θ₂,
        ‖borelPhi u p m ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
          M * Real.exp (σ * t) := by
  intro p U
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage
    (continuous_const.sub ((continuous_const.mul continuous_id).div_const _))
  have hdiff : DifferentiableOn ℂ (borelPhi u p m) U := by
    rw [show borelPhi u p m = fun w ↦ (Real.sqrt Real.pi : ℂ)⁻¹ *
      Hypergeometric.symmGaussSlit m (p * w / (4 * Complex.exp u)) from
      funext (borelPhi_apply u p m)]
    exact ((Hypergeometric.differentiableOn_symmGaussSlit m).comp
      ((differentiableOn_id.const_mul p).div_const (4 * Complex.exp u)) fun _ hw ↦ hw).const_mul _
  obtain ⟨δ, hδ, hδ_bd⟩ := slit_dist_of_sector u θ_p hθ₁ hθ₁₂ hθ₂
  obtain ⟨C, hC, hC_bd⟩ := exists_norm_symmGaussSlit_le_of_slit_dist m hδ
  obtain ⟨M₀, hM₀, hM₀_bd⟩ := exists_pow_le_mul_exp (m.natAbs + 1) hσ
  let c : ℝ := (Real.sqrt Real.pi)⁻¹ * C * (1 + (4 * Real.exp u.re)⁻¹) ^ (m.natAbs + 1)
  refine ⟨hU, hdiff, fun t ht θ hθ ↦ (mem_slitPlane_of_ball_slit hδ (hδ_bd θ hθ t ht) _
      (mem_closedBall_self (half_pos hδ).le)).1, c * M₀, by positivity, fun t ht θ hθ ↦ ?_⟩
  have hnorm_arg : ‖p * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / (4 * Complex.exp u)‖ =
      t / (4 * Real.exp u.re) := by
    dsimp only [p]; rw [ray_arg_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht (by positivity))]
  have h1add : 1 + t / (4 * Real.exp u.re) ≤ (1 + (4 * Real.exp u.re)⁻¹) * (1 + t) := by
    rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (by positivity : 0 < 4 * Real.exp u.re)]
  have hbd' := hC_bd _ (hδ_bd θ hθ t ht)
  change ‖Hypergeometric.symmGaussSlit m (p * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
      (4 * Complex.exp u))‖ ≤ C * (1 + ‖p * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
      (4 * Complex.exp u)‖) ^ (m.natAbs + 1) at hbd'
  rw [hnorm_arg] at hbd'
  rw [borelPhi_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
  calc (Real.sqrt Real.pi)⁻¹ * ‖Hypergeometric.symmGaussSlit m
        (p * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / (4 * Complex.exp u))‖
      ≤ (Real.sqrt Real.pi)⁻¹ * (C * (1 + t / (4 * Real.exp u.re)) ^ (m.natAbs + 1)) := by gcongr
    _ ≤ (Real.sqrt Real.pi)⁻¹ * (C * ((1 + (4 * Real.exp u.re)⁻¹) * (1 + t)) ^ (m.natAbs + 1)) :=
        by gcongr
    _ = c * (1 + t) ^ (m.natAbs + 1) := by rw [mul_pow]; dsimp only [c]; ring
    _ ≤ (c * M₀) * Real.exp (σ * t) :=
        (mul_le_mul_of_nonneg_left (hM₀_bd t ht) (by positivity)).trans_eq (by ring)

private lemma borelSumPhiDir_eq_borelSumPhiUniv_at_theta0 (u : ℂ) (θ_p : ℝ) (m : ℤ) (r : ℝ) :
    borelSumPhiDir u (Complex.exp ((θ_p : ℂ) * Complex.I)) m (theta0 u θ_p)
        (Complex.exp ((r : ℂ) - (theta0 u θ_p : ℂ) * Complex.I)) =
      borelSumPhiUniv u θ_p m ((r : ℂ) - (theta0 u θ_p : ℂ) * Complex.I) := by
  set θ₀ : ℝ := theta0 u θ_p; set η : ℂ := (r : ℂ) - (θ₀ : ℂ) * Complex.I
  set ζ : ℂ := Complex.exp η; set p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  have hζ_mul : ζ * Complex.exp ((θ₀ : ℂ) * Complex.I) = (Real.exp r : ℂ) := by
    dsimp only [ζ, η]; rw [← Complex.exp_add, sub_add_cancel, Complex.ofReal_exp]
  rw [borelSumPhiDir_eq_integral u p m θ₀ (Complex.exp_ne_zero η)]
  have hint_congr : (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) * ζ) *
        borelPhi u p m ((t : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) = fun t : ℝ ↦
      (Real.sqrt Real.pi : ℂ)⁻¹ * (Hypergeometric.symmGaussSlit m
        (-((t / (2 * Real.exp u.re) : ℝ) : ℂ) / 2) * Complex.exp (-((Real.exp r * t : ℝ) : ℂ))) :=
    by
    ext t
    have h1 : -(t : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) * ζ =
        -((Real.exp r * t : ℝ) : ℂ) := by
      rw [mul_assoc, mul_comm (Complex.exp ((θ₀ : ℂ) * Complex.I)) ζ, hζ_mul]; push_cast; ring
    have h2 : p * ((t : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) / (4 * Complex.exp u) =
        -((t / (2 * Real.exp u.re) : ℝ) : ℂ) / 2 := by
      dsimp only [p]; rw [ray_arg_eq, show θ₀ - thetaSt u θ_p = Real.pi by
        simp only [θ₀, theta0_apply, thetaSt_apply]; ring, Complex.exp_pi_mul_I]; push_cast; ring
    rw [h1, borelPhi_apply, h2]; ring
  rw [hint_congr, integral_const_mul]
  let a : ℝ := 2 * Real.exp u.re; let z : ℝ := 2 * Real.exp (r + u.re)
  have ha : 0 < a := by positivity
  have hz : 0 < z := by positivity
  have hcongr3 : (fun t : ℝ ↦ Hypergeometric.symmGaussSlit m
      (-((t / (2 * Real.exp u.re) : ℝ) : ℂ) / 2) * Complex.exp (-((Real.exp r * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ Hypergeometric.symmGaussSlit m (-((t * a⁻¹ : ℝ) : ℂ) / 2) *
        Complex.exp (-((z * (t * a⁻¹) : ℝ) : ℂ)) := by
    ext t; dsimp only [a, z]; rw [Real.exp_add]; push_cast; field_simp [Real.exp_ne_zero u.re]
  have hsub2 := MeasureTheory.integral_comp_mul_right_Ioi (fun s : ℝ ↦
    Hypergeometric.symmGaussSlit m (-(s : ℂ) / 2) * Complex.exp (-((z * s : ℝ) : ℂ))) 0
    (inv_pos.mpr ha)
  rw [zero_mul, inv_inv] at hsub2
  have h_eval : (∫ t in Ioi (0 : ℝ),
    Hypergeometric.symmGaussSlit m (-((t / (2 * Real.exp u.re) : ℝ) : ℂ) / 2) *
        Complex.exp (-((Real.exp r * t : ℝ) : ℂ))) =
      (a : ℂ) *
        ((Real.sqrt (2 / (Real.pi * z)) * Real.exp z * Real.besselK (m : ℝ) z : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrFun hcongr3 t, hsub2,
      Complex.real_smul, integral_symmGaussSlit_mul_exp_neg_real m hz]
  rw [hζ_mul, h_eval, borelSumPhiUniv_apply]
  have harg_bessel : besselArgUniv u θ_p η = (Real.log z : ℂ) := by
    have hlog : Real.log z = r + u.re + Real.log 2 := by
      dsimp only [z]; rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
    rw [besselArgUniv_apply, hlog]
    apply Complex.ext
    · simp [η]
    · simp [η, θ₀, theta0_apply]; ring
  have hexp_bessel : -Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I)) =
      (z : ℂ) := by
    have hpow : η + (Real.pi : ℂ) * Complex.I + (u - (θ_p : ℂ) * Complex.I) =
        ((r + u.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [η]
      · simp [η, θ₀, theta0_apply]; ring
    rw [show -Complex.exp η = Complex.exp (η + (Real.pi : ℂ) * Complex.I) by
        rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring,
      show 2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) =
        2 * Complex.exp (u - (θ_p : ℂ) * Complex.I) by rw [Complex.exp_sub]; ring,
      mul_left_comm, ← Complex.exp_add, hpow, ← Complex.ofReal_exp]
    dsimp only [z]; push_cast; ring
  have hsqrt_prod : (2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p * Complex.exp (η / 2) =
      ((2 / Real.pi * Real.exp ((r + u.re) / 2) : ℝ) : ℂ) := by
    have hpow : (u - (θ_p : ℂ) * Complex.I) / 2 + η / 2 =
        (((r + u.re) / 2 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [η, θ₀, theta0_apply] <;> ring
    rw [sqrtExpDivP_apply, mul_neg, neg_mul, mul_assoc, ← Complex.exp_add, hpow, Complex.exp_sub,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two, ← Complex.ofReal_exp]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi, Complex.I_ne_zero]
    rw [zero_add, show Complex.I * Complex.I = -1 by rw [← sq, Complex.I_sq]]
  have hreal_sq : Real.exp r * a * (Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 / (Real.pi * z)) =
      2 / Real.pi * Real.exp ((r + u.re) / 2) := by
    have he2 : Real.exp (r + u.re) = Real.exp ((r + u.re) / 2) * Real.exp ((r + u.re) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrt : Real.sqrt (2 / (Real.pi * z)) =
      (Real.sqrt Real.pi * Real.exp ((r + u.re) / 2))⁻¹ := by
      rw [show 2 / (Real.pi * z) = (Real.pi * Real.exp ((r + u.re) / 2) ^ 2)⁻¹ by
        dsimp only [z]; rw [sq, ← he2]; field_simp [Real.pi_ne_zero, (Real.exp_pos _).ne'],
        Real.sqrt_inv, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hrt, mul_inv]; dsimp only [a]; rw [mul_left_comm (Real.exp r) 2, ← Real.exp_add, he2]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.exp_pos _).ne']; rw [Real.sq_sqrt Real.pi_pos.le]
  rw [harg_bessel, Complex.besselKUniv_ofReal_log m hz, hexp_bessel]
  calc (Real.exp r : ℂ) * ((Real.sqrt Real.pi : ℂ)⁻¹ * ((a : ℂ) *
        ((Real.sqrt (2 / (Real.pi * z)) * Real.exp z * Real.besselK (m : ℝ) z : ℝ) : ℂ)))
      = ((Real.exp r * a * (Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 / (Real.pi * z)) : ℝ) : ℂ) *
          (Real.exp z : ℂ) * (Real.besselK (m : ℝ) z : ℂ) := by push_cast; ring
    _ = ((2 / Real.pi * Real.exp ((r + u.re) / 2) : ℝ) : ℂ) *
          (Real.exp z : ℂ) * (Real.besselK (m : ℝ) z : ℂ) := by rw [hreal_sq]
    _ = (2 / (Complex.I * (Real.pi : ℂ)) * sqrtExpDivP u θ_p * Complex.exp (η / 2)) *
          (Real.exp z : ℂ) * (Real.besselK (m : ℝ) z : ℂ) := by rw [hsqrt_prod]
    _ = _ := by rw [Complex.ofReal_exp]; ring

private lemma isPreconnected_strip (a b : ℝ) : IsPreconnected {η : ℂ | η.im ∈ Ioo a b} := by
  refine (convex_iff_forall_pos.mpr fun x hx y hy s t hs ht hst ↦ ?_).isPreconnected
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  have h1 : s * a + t * a = a := by linear_combination a * hst
  have h2 : s * b + t * b = b := by linear_combination b * hst
  exact ⟨by linarith [mul_lt_mul_of_pos_left hx.1 hs, mul_lt_mul_of_pos_left hy.1 ht],
    by linarith [mul_lt_mul_of_pos_left hx.2 hs, mul_lt_mul_of_pos_left hy.2 ht]⟩

private lemma analyticOnNhd_borelSumPhiDir_exp (u : ℂ) (θ_p : ℝ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Ioo (theta0 u θ_p - Real.pi) (theta0 u θ_p + Real.pi)) :
    AnalyticOnNhd ℂ
      (fun η : ℂ ↦ borelSumPhiDir u (Complex.exp ((θ_p : ℂ) * Complex.I)) m θ (Complex.exp η))
      {η : ℂ | η.im ∈ Ioo (-θ - Real.pi / 2) (-θ + Real.pi / 2)} := by
  intro η₀ hη₀; set p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  have hcos : 0 < Real.cos (θ + η₀.im) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hη₀.1], by linarith [hη₀.2]⟩
  set σ : ℝ := (1 / 2) * (Real.exp η₀.re * Real.cos (θ + η₀.im))
  have hσ : 0 < σ := by positivity
  have hθ' : thetaSt u θ_p < θ ∧ θ < thetaSt u θ_p + 2 * Real.pi := by
    rw [theta0_eq_pi_add_thetaSt] at hθ; constructor <;> linarith [hθ.1, hθ.2]
  obtain ⟨_, hB_diff, hmem, _, _, hB_exp⟩ := borelPhi_sector_bound u θ_p m hθ'.1 le_rfl hθ'.2 hσ
  have hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ borelPhi u p m
      ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (volume.restrict (Ioi 0)) :=
    (hB_diff.continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦
      (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).continuousOn
      fun t ht ↦ hmem t (Set.mem_Ioi.mp ht).le θ (left_mem_Icc.mpr le_rfl)).aestronglyMeasurable
      measurableSet_Ioi
  have hdiff_bs := Asymptotics.differentiableOn_directionalBorelSum hB_meas
    (fun t ht ↦ hB_exp t ht θ (left_mem_Icc.mpr le_rfl))
  let S : Set ℂ := {z : ℂ | z ≠ 0 ∧ σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re}
  have hS_open : IsOpen S := (Complex.continuous_re.comp_continuousOn
    (continuousOn_const.div continuousOn_id fun _ hz ↦ hz)).isOpen_inter_preimage
    isOpen_ne isOpen_Ioi
  have hmem_S : (Complex.exp η₀)⁻¹ ∈ S := by
    refine ⟨inv_ne_zero (Complex.exp_ne_zero η₀), ?_⟩
    rw [div_inv_eq_mul, ← Complex.exp_add, Complex.exp_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_add, Complex.add_im,
      Complex.mul_im, add_zero]
    dsimp only [σ]; nlinarith [Real.exp_pos η₀.re]
  have han_bs : AnalyticAt ℂ (Asymptotics.directionalBorelSum (borelPhi u p m) θ)
    (Complex.exp (-η₀)) := by
    rw [Complex.exp_neg]; exact (hdiff_bs.analyticOnNhd hS_open) _ hmem_S
  rw [show (fun η : ℂ ↦ borelSumPhiDir u p m θ (Complex.exp η)) =
      fun η : ℂ ↦ Asymptotics.directionalBorelSum (borelPhi u p m) θ (Complex.exp (-η)) from
    funext fun η ↦ by simp only [borelSumPhiDir_apply, Complex.exp_neg]]
  exact AnalyticAt.comp (f := fun η ↦ Complex.exp (-η)) han_bs (by fun_prop)

private lemma analyticOnNhd_borelSumPhiUniv (u : ℂ) (θ_p : ℝ) (m : ℤ) :
    AnalyticOnNhd ℂ (borelSumPhiUniv u θ_p m) univ := by
  rw [show borelSumPhiUniv u θ_p m = fun η ↦ (2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
      Complex.exp (-Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
      Complex.exp (η / 2) * Complex.besselKUniv m (besselArgUniv u θ_p η) from
    funext (borelSumPhiUniv_apply u θ_p m)]
  intro η _
  have harg : AnalyticAt ℂ (besselArgUniv u θ_p) η := by
    rw [show besselArgUniv u θ_p = fun w ↦ w + (Real.pi : ℂ) * Complex.I + u -
      (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ) from funext (besselArgUniv_apply u θ_p)]; fun_prop
  exact ((analyticAt_const.mul ((analyticAt_id.cexp.neg.mul analyticAt_const).cexp)).mul
    (analyticAt_id.div_const.cexp)).mul
    ((Complex.analyticOnNhd_besselKUniv m _ (mem_univ _)).comp harg)

/-- **Closed-form Bessel evaluation (Eqs. (7.45)–(7.46))**: on `Π_θ` for every
`θ ∈ (θ₀ - π, θ₀ + π)`, the directional Borel sum `borelSumPhiDir u (exp (i θ_p)) m θ (exp η)`
equals the universal-cover formula `borelSumPhiUniv u θ_p m η`. -/
theorem borelSumPhiDir_eq_borelSumPhiUniv (u : ℂ) (θ_p : ℝ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (theta0 u θ_p - Real.pi) (theta0 u θ_p + Real.pi))
    {η : ℂ} (hη : η.im ∈ Set.Ioo (-θ - Real.pi / 2) (-θ + Real.pi / 2)) :
    borelSumPhiDir u (Complex.exp ((θ_p : ℂ) * Complex.I)) m θ (Complex.exp η) =
      borelSumPhiUniv u θ_p m η := by
  set θ₀ : ℝ := theta0 u θ_p; set p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  have hθ₀_mem : θ₀ ∈ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hstrip₀ : EqOn (fun w : ℂ ↦ borelSumPhiDir u p m θ₀ (Complex.exp w))
      (borelSumPhiUniv u θ_p m) {w : ℂ | w.im ∈ Ioo (-θ₀ - Real.pi / 2) (-θ₀ + Real.pi / 2)} := by
    refine (analyticOnNhd_borelSumPhiDir_exp u θ_p m hθ₀_mem).eqOn_of_preconnected_of_frequently_eq
      ((analyticOnNhd_borelSumPhiUniv u θ_p m).mono (subset_univ _))
      (isPreconnected_strip (-θ₀ - Real.pi / 2) (-θ₀ + Real.pi / 2)) (z₀ := -(θ₀ : ℂ) * Complex.I)
      (by simp [Real.pi_pos]) ?_
    have htend : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - (θ₀ : ℂ) * Complex.I)
        atTop (𝓝[≠] (-(θ₀ : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n h0 ↦ ?_)
      · have hc := (Complex.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [Complex.ofReal_zero, Function.comp_def, zero_sub, neg_mul] using
          hc.sub_const ((θ₀ : ℂ) * Complex.I)
      · have hre := congrArg Complex.re (Set.mem_singleton_iff.mp h0)
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re,
          Complex.neg_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_zero, neg_zero] at hre
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact htend.frequently (Eventually.of_forall fun n : ℕ ↦ by
      simpa only [θ₀, p] using
        borelSumPhiDir_eq_borelSumPhiUniv_at_theta0 u θ_p m (1 / ((n : ℝ) + 1))).frequently
  let α₁ : ℝ := min θ θ₀; let α₂ : ℝ := max θ θ₀
  have hθ' : thetaSt u θ_p < θ ∧ θ < thetaSt u θ_p + 2 * Real.pi := by
    have hθ'' := hθ; dsimp only [θ₀] at hθ''; rw [theta0_eq_pi_add_thetaSt] at hθ''
    constructor <;> linarith [hθ''.1, hθ''.2]
  have hθ₀_st : thetaSt u θ_p < θ₀ ∧ θ₀ < thetaSt u θ_p + 2 * Real.pi := by
    dsimp only [θ₀]; rw [theta0_eq_pi_add_thetaSt]; constructor <;> linarith [Real.pi_pos]
  have hα₁ : thetaSt u θ_p < α₁ := lt_min hθ'.1 hθ₀_st.1
  have hα₁₂ : α₁ ≤ α₂ := min_le_max
  have hα₂ : α₂ < thetaSt u θ_p + 2 * Real.pi := max_lt hθ'.2 hθ₀_st.2
  let y₁ : ℝ := -(θ₀ + θ) / 2; let η₁ : ℂ := (y₁ : ℂ) * Complex.I
  have hy₁_mem1 : y₁ ∈ Ioo (-θ - Real.pi / 2) (-θ + Real.pi / 2) :=
    ⟨by dsimp only [y₁]; linarith [hθ.1, hθ.2], by dsimp only [y₁]; linarith [hθ.1, hθ.2]⟩
  have hy₁_mem0 : y₁ ∈ Ioo (-θ₀ - Real.pi / 2) (-θ₀ + Real.pi / 2) :=
    ⟨by dsimp only [y₁]; linarith [hθ.1, hθ.2], by dsimp only [y₁]; linarith [hθ.1, hθ.2]⟩
  have hη₁_im : η₁.im = y₁ := by simp [η₁]
  let ε : ℝ := min (min (y₁ - (-θ - Real.pi / 2)) (-θ + Real.pi / 2 - y₁))
    (min (y₁ - (-θ₀ - Real.pi / 2)) (-θ₀ + Real.pi / 2 - y₁))
  have hε : 0 < ε := lt_min (lt_min (by linarith [hy₁_mem1.1]) (by linarith [hy₁_mem1.2]))
    (lt_min (by linarith [hy₁_mem0.1]) (by linarith [hy₁_mem0.2]))
  have hε1a : ε ≤ y₁ - (-θ - Real.pi / 2) := (min_le_left _ _).trans (min_le_left _ _)
  have hε1b : ε ≤ -θ + Real.pi / 2 - y₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hε0a : ε ≤ y₁ - (-θ₀ - Real.pi / 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hε0b : ε ≤ -θ₀ + Real.pi / 2 - y₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hball : ∀ w ∈ ball η₁ ε, w.im ∈ Ioo (-θ₀ - Real.pi / 2) (-θ₀ + Real.pi / 2) ∧
      borelSumPhiDir u p m θ (Complex.exp w) = borelSumPhiDir u p m θ₀ (Complex.exp w) := by
    intro w hw
    have hw_im : |w.im - y₁| < ε := by
      have := Complex.abs_im_le_norm (w - η₁)
      rw [Complex.sub_im, hη₁_im] at this; exact this.trans_lt (mem_ball_iff_norm.mp hw)
    have h1 : w.im ∈ Ioo (-θ - Real.pi / 2) (-θ + Real.pi / 2) :=
      ⟨by linarith [(abs_lt.mp hw_im).1], by linarith [(abs_lt.mp hw_im).2]⟩
    have h0 : w.im ∈ Ioo (-θ₀ - Real.pi / 2) (-θ₀ + Real.pi / 2) :=
      ⟨by linarith [(abs_lt.mp hw_im).1], by linarith [(abs_lt.mp hw_im).2]⟩
    have hc_min : 0 < min (Real.cos (θ + w.im)) (Real.cos (θ₀ + w.im)) := lt_min
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [h0.1], by linarith [h0.2]⟩)
    set σ : ℝ := (1 / 2) * (Real.exp w.re * min (Real.cos (θ + w.im)) (Real.cos (θ₀ + w.im)))
    have hσ : 0 < σ := by positivity
    obtain ⟨hU, hB_diff, hmem, _, _, hB_exp⟩ := borelPhi_sector_bound u θ_p m hα₁ hα₁₂ hα₂ hσ
    have hre_gt : ∀ α ∈ Icc α₁ α₂,
        σ < (Complex.exp ((α : ℂ) * Complex.I) / (Complex.exp w)⁻¹).re := fun α hα ↦ by
      have hcos_ge : min (Real.cos (θ + w.im)) (Real.cos (θ₀ + w.im)) ≤ Real.cos (α + w.im) := by
        rcases le_total θ θ₀ with hle | hle
        · rw [show α₁ = θ from min_eq_left hle, show α₂ = θ₀ from max_eq_right hle] at hα
          exact min_cos_le_cos_of_mem_Icc (by linarith [h1.1]) (by linarith [h0.2])
            (by linarith [hα.1]) (by linarith [hα.2])
        · rw [show α₁ = θ₀ from min_eq_right hle, show α₂ = θ from max_eq_left hle] at hα
          rw [min_comm]
          exact min_cos_le_cos_of_mem_Icc (by linarith [h0.1]) (by linarith [h1.2])
            (by linarith [hα.1]) (by linarith [hα.2])
      rw [div_inv_eq_mul, ← Complex.exp_add, Complex.exp_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_add, Complex.add_im,
        Complex.mul_im, add_zero]
      dsimp only [σ]; nlinarith [Real.exp_pos w.re]
    have hsec := Asymptotics.directionalBorelSum_eq_of_analytic_sector hα₁₂ hU hmem hB_diff hB_exp
      (inv_ne_zero (Complex.exp_ne_zero w)) hre_gt
    rw [borelSumPhiDir_apply, borelSumPhiDir_apply]; dsimp only [p, α₁, α₂] at hsec ⊢
    rcases le_total θ θ₀ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hsec; exact ⟨h0, hsec⟩
    · rw [min_eq_right hle, max_eq_left hle] at hsec; exact ⟨h0, hsec.symm⟩
  refine (analyticOnNhd_borelSumPhiDir_exp u θ_p m hθ).eqOn_of_preconnected_of_frequently_eq
    ((analyticOnNhd_borelSumPhiUniv u θ_p m).mono (subset_univ _))
    (isPreconnected_strip (-θ - Real.pi / 2) (-θ + Real.pi / 2)) (hη₁_im ▸ hy₁_mem1) ?_ hη
  exact (Eventually.mono (nhdsWithin_le_nhds (ball_mem_nhds η₁ hε)) fun w hw ↦
    let ⟨h0, heq⟩ := hball w hw; heq.trans (hstrip₀ h0)).frequently

/-! ### 2. All-Orders Poincaré Asymptotics (Eqs. (7.31) and (7.40)) -/

private lemma integrableOn_cexp_neg_mul_pow_div_factorial {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * a)) * ((t : ℂ) ^ k / (k.factorial : ℂ)))
      (Ioi 0) volume := by
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (k.factorial : ℝ)⁻¹ * (t ^ ((k : ℝ) + 1 - 1) * Real.exp (-(a.re * t))))
      (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := a.re)
      (by positivity) ha).const_mul _
  refine hdom.mono' (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-((t : ℂ) * a)) * ((t : ℂ) ^ k / (k.factorial : ℂ))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_exp, show (-((t : ℂ) * a)).re = -(a.re * t) by simp; ring,
    norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
    show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast]
  exact (by ring : Real.exp (-(a.re * t)) * (t ^ k / (k.factorial : ℝ)) =
    (k.factorial : ℝ)⁻¹ * (t ^ k * Real.exp (-(a.re * t)))).le

private lemma integral_cexp_neg_mul_pow_div_factorial {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    a * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-((t : ℂ) * a)) * ((t : ℂ) ^ k / (k.factorial : ℂ)) =
      a⁻¹ ^ k := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  induction k with
  | zero =>
    let F : ℝ → ℂ := fun t ↦ -a⁻¹ * Complex.exp (-((t : ℂ) * a))
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt F (Complex.exp (-((t : ℂ) * a)) * ((t : ℂ) ^ 0 / ((0 : ℕ).factorial : ℂ)))
          t := fun t _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * a)) (-a) t := by
        simpa [mul_neg, neg_mul] using ((hasDerivAt_id (t : ℂ)).mul_const (-a)).comp_ofReal
      refine (hlin.cexp.const_mul (-a⁻¹)).congr_deriv ?_
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      calc -a⁻¹ * (Complex.exp (-((t : ℂ) * a)) * -a)
          = (a⁻¹ * a) * Complex.exp (-((t : ℂ) * a)) := by ring
        _ = Complex.exp (-((t : ℂ) * a)) := by rw [inv_mul_cancel₀ ha_ne, one_mul]
    have hlim : Tendsto F atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun t ↦ ?_)
        (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop ha)).const_mul ‖a‖⁻¹)
      dsimp only [F]
      rw [norm_mul, norm_neg, norm_inv, Complex.norm_exp,
        show (-((t : ℂ) * a)).re = -(a.re * t) by simp; ring]
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_cexp_neg_mul_pow_div_factorial ha 0) hlim
    rw [hint]
    simp only [F, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_sub,
      neg_neg, pow_zero]
    exact mul_inv_cancel₀ ha_ne
  | succ k ih =>
    let F : ℝ → ℂ := fun t ↦
      -Complex.exp (-((t : ℂ) * a)) * ((t : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ))
    let f' : ℝ → ℂ := fun t ↦
      a * (Complex.exp (-((t : ℂ) * a)) * ((t : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ))) -
        Complex.exp (-((t : ℂ) * a)) * ((t : ℂ) ^ k / (k.factorial : ℂ))
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f' t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * a)) (-a) t := by
        simpa [mul_neg, neg_mul] using ((hasDerivAt_id (t : ℂ)).mul_const (-a)).comp_ofReal
      have h1 : HasDerivAt (fun x : ℝ ↦ -Complex.exp (-((x : ℂ) * a)))
          (a * Complex.exp (-((t : ℂ) * a))) t :=
        hlin.cexp.neg.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ))
          ((t : ℂ) ^ k / (k.factorial : ℂ)) t := by
        have hp : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t := by
          simpa [Complex.ofRealCLM_apply] using
            ((hasDerivAt_pow (k + 1) (t : ℂ)).comp_ofReal)
        refine (hp.div_const ((k + 1).factorial : ℂ)).congr_deriv ?_
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ hk1]
      exact (h1.mul h2).congr_deriv (by dsimp only [f']; ring)
    have hf'_int : IntegrableOn f' (Ioi 0) volume :=
      ((integrableOn_cexp_neg_mul_pow_div_factorial ha (k + 1)).const_mul a).sub
        (integrableOn_cexp_neg_mul_pow_div_factorial ha k)
    obtain ⟨M, _, hM⟩ := exists_pow_le_mul_exp (k + 1) (half_pos ha)
    have hlim : Tendsto F atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (half_pos ha))).const_mul (M / ((k + 1).factorial : ℝ)))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [F]
      rw [norm_mul, norm_neg, Complex.norm_exp,
        show (-((t : ℂ) * a)).re = -(a.re * t) by simp; ring,
        norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht]
      have hpow : t ^ (k + 1) ≤ M * Real.exp ((a.re / 2) * t) :=
        (pow_le_pow_left₀ ht (by linarith) (k + 1)).trans (hM t ht)
      calc Real.exp (-(a.re * t)) * (t ^ (k + 1) / ((k + 1).factorial : ℝ))
          ≤ Real.exp (-(a.re * t)) *
              (M * Real.exp ((a.re / 2) * t) / ((k + 1).factorial : ℝ)) := by gcongr
        _ = (M / ((k + 1).factorial : ℝ)) *
              (Real.exp (-(a.re * t)) * Real.exp ((a.re / 2) * t)) := by ring
        _ = (M / ((k + 1).factorial : ℝ)) * Real.exp (-(a.re / 2 * t)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int hlim
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hint
    have hsplit : ∫ t in Ioi (0 : ℝ), f' t =
        a * (∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * a)) *
            ((t : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ))) -
          ∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * a)) * ((t : ℂ) ^ k / (k.factorial : ℂ)) :=
      by
      dsimp only [f']
      rw [integral_sub ((integrableOn_cexp_neg_mul_pow_div_factorial ha (k + 1)).const_mul a)
          (integrableOn_cexp_neg_mul_pow_div_factorial ha k),
        integral_const_mul]
    rw [hsplit, sub_eq_zero] at hint
    rw [hint, pow_succ', ← ih, ← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul]

private lemma borelPhi_sub_partialSum_bound (u : ℂ) (θ_p : ℝ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (theta0 u θ_p - Real.pi) (theta0 u θ_p + Real.pi)) (N : ℕ) :
    ∃ K > 0, ∀ t : ℝ, 0 < t →
      ‖borelPhi u (Complex.exp ((θ_p : ℂ) * Complex.I)) m
            ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          ∑ k ∈ Finset.range N,
            (formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) m k / (k.factorial : ℂ)) *
              ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ≤
        K * Real.exp (1 * t) * t ^ N := by
  set p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set c := formalPhiCoeff u p m
  have hp : p ≠ 0 := Complex.exp_ne_zero _
  have hp_norm : ‖p‖ = 1 := Complex.norm_exp_ofReal_mul_I θ_p
  have heθ_norm : ‖eθ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hθ' : thetaSt u θ_p < θ ∧ θ < thetaSt u θ_p + 2 * Real.pi := by
    rw [theta0_eq_pi_add_thetaSt] at hθ; constructor <;> linarith [hθ.1, hθ.2]
  obtain ⟨_, _, _, M_sec, hM_sec, hsec_bd⟩ :=
    borelPhi_sector_bound u θ_p m hθ'.1 le_rfl hθ'.2 one_pos
  obtain ⟨C, hC, A, hA, hc_bd⟩ := isGevreySeries_formalPhiCoeff u p m
  obtain ⟨M₁, hM₁, hM₁_bd⟩ := exists_pow_le_mul_exp N one_pos
  let R : ℝ := min (2 * ‖Complex.exp u‖) (1 / (2 * A))
  have hexp_pos : 0 < ‖Complex.exp u‖ := norm_pos_iff.mpr (Complex.exp_ne_zero u)
  have hR_pos : 0 < R := lt_min (by positivity) (by positivity)
  let M_tail : ℝ := 2 * C * A ^ N
  have hM_tail_pos : 0 < M_tail := by positivity
  let M_sum : ℝ := ∑ k ∈ Finset.range N, C * A ^ k * M₁
  have hM_sum_nn : 0 ≤ M_sum := Finset.sum_nonneg fun k _ ↦ by positivity
  let K : ℝ := max M_tail ((M_sec + M_sum) / R ^ N)
  refine ⟨K, lt_of_lt_of_le hM_tail_pos (le_max_left _ _), fun t ht ↦ ?_⟩
  let g : ℕ → ℂ := fun k ↦ (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k
  have hnt : ‖(t : ℂ) * eθ‖ = t := by
    rw [norm_mul, heθ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hg_norm : ∀ k : ℕ, ‖g k‖ ≤ C * (A * t) ^ k := fun k ↦ by
    dsimp only [g]
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, hnt]
    have hk_bd : ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ) := by
      dsimp only [c]; simpa [Real.rpow_one] using hc_bd k
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    calc (‖c k‖ / (k.factorial : ℝ)) * t ^ k
        ≤ ((C * A ^ k * (k.factorial : ℝ)) / (k.factorial : ℝ)) * t ^ k := by gcongr
      _ = C * (A * t) ^ k := by rw [mul_div_cancel_right₀ _ hk_pos.ne', mul_pow]; ring
  rcases lt_or_ge t R with htR | htR
  · have hχ_lt : ‖(t : ℂ) * eθ‖ < ‖4 * Complex.exp u / p‖ := by
      rw [hnt, norm_div, norm_mul, hp_norm, div_one, show ‖(4 : ℂ)‖ = 4 by norm_num]
      linarith [htR.trans_le (min_le_left (2 * ‖Complex.exp u‖) (1 / (2 * A)))]
    have hsum_raw := (hasSum_borelTransform_formalPhiSeries u p ((t : ℂ) * eθ) m hp hχ_lt).1
    have hsum : HasSum g (borelPhi u p m ((t : ℂ) * eθ)) :=
      hsum_raw.congr_fun fun k ↦ by
        dsimp only [g]
        rw [PowerSeries.coeff_borelTransform_eq_div, coeff_formalPhiSeries]
    have hAt_le : A * t ≤ 1 / 2 := by
      have h1 : t < 1 / (2 * A) := htR.trans_le (min_le_right _ _)
      calc A * t ≤ A * (1 / (2 * A)) := mul_le_mul_of_nonneg_left h1.le hA.le
        _ = 1 / 2 := by field_simp [hA.ne']
    have hrem : borelPhi u p m ((t : ℂ) * eθ) - ∑ k ∈ Finset.range N, g k = ∑' k : ℕ, g (k + N) :=
      by rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add N]; abel
    have hgeom : Summable (fun k : ℕ ↦ (C * A ^ N * t ^ N) * (A * t) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    have hns : Summable (fun k : ℕ ↦ ‖g (k + N)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hg_norm (k + N)).trans_eq (by rw [pow_add, mul_pow]; ring)) hgeom
    have htail_le : ‖borelPhi u p m ((t : ℂ) * eθ) - ∑ k ∈ Finset.range N, g k‖ ≤
        M_tail * t ^ N := by
      rw [hrem]
      calc ‖∑' k : ℕ, g (k + N)‖
          ≤ ∑' k : ℕ, ‖g (k + N)‖ := norm_tsum_le_tsum_norm hns
        _ ≤ ∑' k : ℕ, (C * A ^ N * t ^ N) * (A * t) ^ k :=
            hns.tsum_le_tsum (fun k ↦ (hg_norm (k + N)).trans_eq (by rw [pow_add, mul_pow]; ring))
              hgeom
        _ = (C * A ^ N * t ^ N) * (1 - A * t)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
        _ ≤ (C * A ^ N * t ^ N) * 2 := by
            have hsub : (1 / 2 : ℝ) ≤ 1 - A * t := by linarith
            gcongr; exact (inv_anti₀ (by norm_num) hsub).trans_eq (by norm_num)
        _ = M_tail * t ^ N := by dsimp only [M_tail]; ring
    have hexp1 : 1 ≤ Real.exp (1 * t) := by simpa using Real.one_le_exp ht.le
    have hK_ge : M_tail ≤ K := le_max_left _ _
    have hMK : M_tail ≤ K * Real.exp (1 * t) :=
      hK_ge.trans (le_mul_of_one_le_right (le_trans hM_tail_pos.le hK_ge) hexp1)
    calc ‖borelPhi u p m ((t : ℂ) * eθ) - ∑ k ∈ Finset.range N, g k‖
        ≤ M_tail * t ^ N := htail_le
      _ ≤ (K * Real.exp (1 * t)) * t ^ N :=
          mul_le_mul_of_nonneg_right hMK (pow_nonneg ht.le N)
      _ = K * Real.exp (1 * t) * t ^ N := by ring
  · have hsum_le : ‖∑ k ∈ Finset.range N, g k‖ ≤ M_sum * Real.exp (1 * t) := by
      calc ‖∑ k ∈ Finset.range N, g k‖
          ≤ ∑ k ∈ Finset.range N, ‖g k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, (C * A ^ k * M₁) * Real.exp (1 * t) := by
            refine Finset.sum_le_sum fun k hk ↦ (hg_norm k).trans ?_
            have hkN : k ≤ N := (Finset.mem_range.mp hk).le
            have htk : t ^ k ≤ (1 + t) ^ N :=
              (pow_le_pow_left₀ ht.le (by linarith) k).trans
                (pow_le_pow_right₀ (by linarith) hkN)
            calc C * (A * t) ^ k = C * A ^ k * t ^ k := by rw [mul_pow]; ring
              _ ≤ C * A ^ k * (1 + t) ^ N := by gcongr
              _ ≤ C * A ^ k * (M₁ * Real.exp (1 * t)) := by gcongr; exact hM₁_bd t ht.le
              _ = (C * A ^ k * M₁) * Real.exp (1 * t) := by ring
        _ = M_sum * Real.exp (1 * t) := by rw [← Finset.sum_mul]
    have hsec_le : ‖borelPhi u p m ((t : ℂ) * eθ)‖ ≤ M_sec * Real.exp (1 * t) :=
      hsec_bd t ht.le θ (left_mem_Icc.mpr le_rfl)
    have hR_pow : R ^ N ≤ t ^ N := pow_le_pow_left₀ hR_pos.le htR N
    have hK_ge : (M_sec + M_sum) / R ^ N ≤ K := le_max_right _ _
    calc ‖borelPhi u p m ((t : ℂ) * eθ) - ∑ k ∈ Finset.range N, g k‖
        ≤ ‖borelPhi u p m ((t : ℂ) * eθ)‖ + ‖∑ k ∈ Finset.range N, g k‖ := norm_sub_le _ _
      _ ≤ (M_sec + M_sum) * Real.exp (1 * t) := by linarith
      _ = ((M_sec + M_sum) / R ^ N) * Real.exp (1 * t) * R ^ N := by
          have hRN : R ^ N ≠ 0 := pow_ne_zero N hR_pos.ne'
          field_simp [hRN]
      _ ≤ K * Real.exp (1 * t) * t ^ N := by
          gcongr

/-- **Directional Borel–Laplace Poincaré asymptotics (Eq. (7.31))**: for any ray angle
`θ ∈ (θ₀ - π, θ₀ + π)` and any direction `α ∈ (-θ - π/2, -θ + π/2)` inside `Π_θ`,
`borelSumPhiDir u (exp (i θ_p)) m θ (r * exp (i α))` admits the all-orders Poincaré
asymptotic expansion with formal coefficients `formalPhiCoeff u (exp (i θ_p)) m` as `r → ∞`. -/
theorem hasAllOrdersPoincareExpansion_borelSumPhiDir (u : ℂ) (θ_p : ℝ) (m : ℤ)
    {θ α : ℝ}
    (hθ : θ ∈ Set.Ioo (theta0 u θ_p - Real.pi) (theta0 u θ_p + Real.pi))
    (hα : α ∈ Set.Ioo (-θ - Real.pi / 2) (-θ + Real.pi / 2)) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦ borelSumPhiDir u (Complex.exp ((θ_p : ℂ) * Complex.I)) m θ
        ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)))
      (formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) m) := by
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  set p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set eα : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  set w : ℂ := Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I)
  set c := formalPhiCoeff u p m
  have hw_eq : eθ * eα = w := by
    dsimp only [eθ, eα, w]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ + α)
  have heα_norm : ‖eα‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hw_re : 0 < w.re := by
    have hre : w.re = Real.cos (θ + α) := by
      dsimp only [w]; rw [Complex.exp_ofReal_mul_I_re]
    rw [hre]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hθ' : thetaSt u θ_p < θ ∧ θ < thetaSt u θ_p + 2 * Real.pi := by
    rw [theta0_eq_pi_add_thetaSt] at hθ; constructor <;> linarith [hθ.1, hθ.2]
  obtain ⟨_, hB_diff, hmem, M_sec, _, hB_exp⟩ :=
    borelPhi_sector_bound u θ_p m hθ'.1 le_rfl hθ'.2 one_pos
  have hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ borelPhi u p m ((t : ℂ) * eθ))
      (volume.restrict (Ioi 0)) :=
    (hB_diff.continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * eθ).continuousOn
      fun t ht ↦ hmem t (Set.mem_Ioi.mp ht).le θ (left_mem_Icc.mpr le_rfl)).aestronglyMeasurable
      measurableSet_Ioi
  obtain ⟨K, _, hrem_bd⟩ := borelPhi_sub_partialSum_bound u θ_p m hθ N
  let C_fin : ℝ := K * (N.factorial : ℝ) * (2 / w.re) ^ (N + 1)
  refine Asymptotics.isBigO_iff.mpr ⟨C_fin, ?_⟩
  filter_upwards [eventually_ge_atTop (2 / w.re)] with r hr
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hrw_ge : 2 ≤ r * w.re := by rwa [div_le_iff₀ hw_re] at hr
  have hrw2_pos : 0 < r * w.re / 2 := by positivity
  let ζ : ℂ := (r : ℂ) * eα
  have hζ_ne : ζ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
  have hζeθ : ζ * eθ = (r : ℂ) * w := by dsimp only [ζ]; rw [mul_assoc, mul_comm eα eθ, hw_eq]
  have ha_re : ((r : ℂ) * w).re = r * w.re := by simp
  have ha_pos : 0 < ((r : ℂ) * w).re := by rw [ha_re]; positivity
  have hre_div : 1 < (eθ / ζ⁻¹).re := by
    rw [div_inv_eq_mul, mul_comm, hζeθ, ha_re]; linarith
  have hint_phi : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) * borelPhi u p m ((t : ℂ) * eθ))
      (Ioi 0) volume := by
    have h0 := Asymptotics.integrableOn_directionalBorelSum_integrand (z := ζ⁻¹) hB_meas
      (fun t ht ↦ hB_exp t ht θ (left_mem_Icc.mpr le_rfl)) hre_div
    refine h0.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, div_inv_eq_mul, mul_assoc]
    rw [mul_comm eθ ζ, hζeθ]
  have hint_term : ∀ k : ℕ, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
        ((c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k)) (Ioi 0) volume := fun k ↦ by
    have h0 : IntegrableOn
        (fun t : ℝ ↦ (c k * eθ ^ k) *
          (Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) * ((t : ℂ) ^ k / (k.factorial : ℂ))))
        (Ioi 0) volume :=
      (integrableOn_cexp_neg_mul_pow_div_factorial ha_pos k).const_mul (c k * eθ ^ k)
    exact h0.congr_fun (fun t _ ↦ by dsimp only; rw [mul_pow]; ring) measurableSet_Ioi
  have hint_sum : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
        ∑ k ∈ Finset.range N, (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k) (Ioi 0) volume := by
    have h0 : IntegrableOn
        (fun t : ℝ ↦ ∑ k ∈ Finset.range N,
          Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
            ((c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k)) (Ioi 0) volume :=
      integrable_finsetSum (Finset.range N) (fun k _ ↦ hint_term k)
    exact h0.congr_fun (fun t _ ↦ by simp only [Finset.mul_sum]) measurableSet_Ioi
  have hsum_eval : ∑ k ∈ Finset.range N, (ζ⁻¹ ^ k) • c k =
      ((r : ℂ) * w) * ∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
        ∑ k ∈ Finset.range N, (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k := by
    have hcongr_sum : (∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
          ∑ k ∈ Finset.range N, (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k) =
        ∑ k ∈ Finset.range N, (c k * eθ ^ k) * ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) * ((t : ℂ) ^ k / (k.factorial : ℂ)) := by
      have h1 : (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
            ∑ k ∈ Finset.range N, (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k) =
          fun t : ℝ ↦ ∑ k ∈ Finset.range N,
            (c k * eθ ^ k) *
              (Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) * ((t : ℂ) ^ k / (k.factorial : ℂ))) := by
        ext t; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_pow]; ring
      rw [h1, integral_finsetSum _ fun k _ ↦ (hint_term k).congr_fun
        (fun t _ ↦ by dsimp only; rw [mul_pow]; ring) measurableSet_Ioi]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    rw [hcongr_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heθ_ne : eθ ≠ 0 := Complex.exp_ne_zero _
    have hlap := integral_cexp_neg_mul_pow_div_factorial ha_pos k
    have hinv_eq : ζ⁻¹ = eθ * ((r : ℂ) * w)⁻¹ := by
      rw [← hζeθ]
      field_simp [hζ_ne, heθ_ne]
    calc (ζ⁻¹ ^ k) • c k = c k * (eθ * ((r : ℂ) * w)⁻¹) ^ k := by
          rw [smul_eq_mul, mul_comm (ζ⁻¹ ^ k), hinv_eq]
      _ = c k * eθ ^ k * ((r : ℂ) * w)⁻¹ ^ k := by rw [mul_pow]; ring
      _ = ((r : ℂ) * w) * ((c k * eθ ^ k) * ∫ t in Ioi (0 : ℝ),
            Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) * ((t : ℂ) ^ k / (k.factorial : ℂ))) := by
          rw [← hlap]; ring
  have hdiff_eq : borelSumPhiDir u p m θ ζ - ∑ k ∈ Finset.range N, (ζ⁻¹ ^ k) • c k =
      ((r : ℂ) * w) * ∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
        (borelPhi u p m ((t : ℂ) * eθ) -
          ∑ k ∈ Finset.range N, (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k) := by
    rw [borelSumPhiDir_eq_integral u p m θ hζ_ne, hsum_eval]
    have hint_phi_eq : (∫ t in Ioi (0 : ℝ),
          Complex.exp (-(t : ℂ) * eθ * ζ) * borelPhi u p m ((t : ℂ) * eθ)) =
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) * borelPhi u p m ((t : ℂ) * eθ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [show -(t : ℂ) * eθ * ζ = -((t : ℂ) * (ζ * eθ)) by ring, hζeθ]
    change ζ * eθ * _ - _ = _
    rw [hζeθ, hint_phi_eq, ← mul_sub, ← integral_sub hint_phi hint_sum]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (mul_sub _ _ _).symm
  have hreal_int_eq : ∫ t in Ioi (0 : ℝ), t ^ N * Real.exp (-((r * w.re / 2) * t)) =
      (N.factorial : ℝ) / (r * w.re / 2) ^ (N + 1) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (N : ℝ) + 1) (r := r * w.re / 2) (by positivity) hrw2_pos
    have hcongr : (fun t : ℝ ↦ t ^ ((N : ℝ) + 1 - 1) * Real.exp (-((r * w.re / 2) * t))) =
        fun t : ℝ ↦ t ^ N * Real.exp (-((r * w.re / 2) * t)) :=
      funext fun t ↦ by rw [add_sub_cancel_right, Real.rpow_natCast]
    have hpow_nat : (1 / (r * w.re / 2)) ^ ((N : ℝ) + 1) = (r * w.re / 2)⁻¹ ^ (N + 1) := by
      rw [one_div, show ((N : ℝ) + 1 : ℝ) = ((N + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hcongr, hpow_nat, Real.Gamma_nat_eq_factorial, inv_pow, inv_mul_eq_div] at h1
    exact h1
  have hdom_real : IntegrableOn
      (fun t : ℝ ↦ K * (t ^ N * Real.exp (-((r * w.re / 2) * t)))) (Ioi 0) volume :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (N : ℝ) + 1) (r := r * w.re / 2)
      (by positivity) hrw2_pos).congr_fun
      (fun t _ ↦ by rw [add_sub_cancel_right, Real.rpow_natCast])
      measurableSet_Ioi).const_mul K
  have hnorm_rw : ‖(r : ℂ) * w‖ = r := by
    rw [norm_mul, hw_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hnorm_ζN : ‖ζ⁻¹ ^ N‖ = r⁻¹ ^ N := by
    rw [norm_pow, norm_inv, show ‖ζ‖ = r by
      dsimp only [ζ]; rw [norm_mul, heα_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]]
  rw [hdiff_eq, norm_mul, hnorm_rw, hnorm_ζN]
  have hint_diff_norm : IntegrableOn
      (fun t : ℝ ↦ ‖Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
        (borelPhi u p m ((t : ℂ) * eθ) -
          ∑ k ∈ Finset.range N, (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k)‖)
      (Ioi 0) volume := by
    have h0 : IntegrableOn
        (fun t : ℝ ↦ ‖Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) * borelPhi u p m ((t : ℂ) * eθ) -
          Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
            ∑ k ∈ Finset.range N, (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k‖)
        (Ioi 0) volume :=
      (hint_phi.sub hint_sum).norm
    exact h0.congr_fun (fun t _ ↦ by dsimp only; rw [← mul_sub]) measurableSet_Ioi
  have hint_le : ‖∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
        (borelPhi u p m ((t : ℂ) * eθ) -
          ∑ k ∈ Finset.range N, (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k)‖ ≤
      K * ((N.factorial : ℝ) / (r * w.re / 2) ^ (N + 1)) := by
    calc ‖∫ t in Ioi (0 : ℝ), _‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-((t : ℂ) * ((r : ℂ) * w))) *
            (borelPhi u p m ((t : ℂ) * eθ) -
              ∑ k ∈ Finset.range N, (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), K * (t ^ N * Real.exp (-((r * w.re / 2) * t))) := by
          refine setIntegral_mono_on hint_diff_norm hdom_real measurableSet_Ioi
            fun t (ht : 0 < t) ↦ ?_
          rw [norm_mul, Complex.norm_exp,
            show (-((t : ℂ) * ((r : ℂ) * w))).re = -(r * w.re * t) by simp; ring]
          calc Real.exp (-(r * w.re * t)) *
                ‖borelPhi u p m ((t : ℂ) * eθ) -
                  ∑ k ∈ Finset.range N, (c k / (k.factorial : ℂ)) * ((t : ℂ) * eθ) ^ k‖
              ≤ Real.exp (-(r * w.re * t)) * (K * Real.exp (1 * t) * t ^ N) :=
                mul_le_mul_of_nonneg_left (hrem_bd t ht) (Real.exp_pos _).le
            _ = K * (t ^ N * (Real.exp (-(r * w.re * t)) * Real.exp (1 * t))) := by ring
            _ = K * (t ^ N * Real.exp (-((r * w.re - 1) * t))) := by
                rw [← Real.exp_add]; congr 3; ring
            _ ≤ K * (t ^ N * Real.exp (-((r * w.re / 2) * t))) := by
                gcongr; linarith
      _ = K * ((N.factorial : ℝ) / (r * w.re / 2) ^ (N + 1)) := by
          rw [integral_const_mul, hreal_int_eq]
  calc r * ‖∫ t in Ioi (0 : ℝ), _‖
      ≤ r * (K * ((N.factorial : ℝ) / (r * w.re / 2) ^ (N + 1))) :=
        mul_le_mul_of_nonneg_left hint_le hr_pos.le
    _ = C_fin * r⁻¹ ^ N := by
        dsimp only [C_fin]
        rw [pow_succ', pow_succ', div_pow, div_pow, inv_pow]
        field_simp [hr_pos.ne', hw_re.ne']
        ring

/-- **Universal-cover `3π`-sector Poincaré asymptotics (Eq. (7.40))**: for any direction
`α ∈ (-θ₀ - 3π/2, -θ₀ + 3π/2)`, `borelSumPhiUniv u θ_p m (log r + i α)` admits the
all-orders Poincaré asymptotic expansion with formal coefficients
`formalPhiCoeff u (exp (i θ_p)) m` as `r → ∞`. -/
theorem hasAllOrdersPoincareExpansion_borelSumPhiUniv (u : ℂ) (θ_p : ℝ) (m : ℤ) {α : ℝ}
    (hα : α ∈ Set.Ioo (-theta0 u θ_p - 3 * Real.pi / 2) (-theta0 u θ_p + 3 * Real.pi / 2)) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ ^ k)
      (fun r : ℝ ↦ borelSumPhiUniv u θ_p m ((Real.log r : ℂ) + (α : ℂ) * Complex.I))
      (formalPhiCoeff u (Complex.exp ((θ_p : ℂ) * Complex.I)) m) := by
  let a : ℝ := theta0 u θ_p - Real.pi
  let b : ℝ := theta0 u θ_p + Real.pi
  let c : ℝ := -α - Real.pi / 2
  let d : ℝ := -α + Real.pi / 2
  have hmax_lt_min : max a c < min b d := by
    refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_) <;>
      dsimp only [a, b, c, d] <;> linarith [Real.pi_pos, hα.1, hα.2]
  let θ : ℝ := (max a c + min b d) / 2
  have hθ_lo : max a c < θ := by dsimp only [θ]; linarith
  have hθ_hi : θ < min b d := by dsimp only [θ]; linarith
  have hθ_mem : θ ∈ Set.Ioo (theta0 u θ_p - Real.pi) (theta0 u θ_p + Real.pi) :=
    ⟨(le_max_left a c).trans_lt hθ_lo, hθ_hi.trans_le (min_le_left b d)⟩
  have hα_mem : α ∈ Set.Ioo (-θ - Real.pi / 2) (-θ + Real.pi / 2) :=
    ⟨by have := (le_max_right a c).trans_lt hθ_lo; dsimp only [c] at this; linarith,
     by have := hθ_hi.trans_le (min_le_right b d); dsimp only [d] at this; linarith⟩
  refine (hasAllOrdersPoincareExpansion_borelSumPhiDir u θ_p m hθ_mem hα_mem).congr_left ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r (hr : 0 < r)
  let η : ℂ := (Real.log r : ℂ) + (α : ℂ) * Complex.I
  have hexp_η : Complex.exp η = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    dsimp only [η]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have hη_im : η.im ∈ Set.Ioo (-θ - Real.pi / 2) (-θ + Real.pi / 2) := by
    simpa [η] using hα_mem
  rw [← hexp_η, borelSumPhiDir_eq_borelSumPhiUniv u θ_p m hθ_mem hη_im]

/-! ### 3. Lateral Borel Resummation Monodromy and Stokes Jump (Eq. (7.44)) -/

private lemma exp_theta_add_pi (θ_p : ℝ) :
    Complex.exp (((θ_p + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((θ_p : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma exp_theta_sub_pi (θ_p : ℝ) :
    Complex.exp (((θ_p - Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((θ_p : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

private lemma sqrtExpDivP_add_pi (u : ℂ) (θ_p : ℝ) :
    sqrtExpDivP u (θ_p + Real.pi) = -Complex.I * sqrtExpDivP u θ_p := by
  have harg : (u - ((θ_p + Real.pi : ℝ) : ℂ) * Complex.I) / 2 =
      (u - (θ_p : ℂ) * Complex.I) / 2 - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [sqrtExpDivP_apply, sqrtExpDivP_apply, harg, Complex.exp_sub, Complex.exp_ofReal_mul_I,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add]
  rw [div_eq_mul_inv, Complex.inv_I]; ring

private lemma sqrtExpDivP_sub_pi (u : ℂ) (θ_p : ℝ) :
    sqrtExpDivP u (θ_p - Real.pi) = Complex.I * sqrtExpDivP u θ_p := by
  have harg : (u - ((θ_p - Real.pi : ℝ) : ℂ) * Complex.I) / 2 =
      (u - (θ_p : ℂ) * Complex.I) / 2 + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [sqrtExpDivP_apply, sqrtExpDivP_apply, harg, Complex.exp_add, Complex.exp_ofReal_mul_I,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add]; ring

/-- **Universal-cover `-2πi` monodromy / lateral Stokes jump (repaired Eq. (7.44))**:
`s(φ_p^m)(e^(η - 2πi)) - s(φ_p^m)(e^η) = 2i (-1)^(m+1) exp(-e^η · 4 e^u / p) s(φ_{-p}^m)(e^η)`
with the `-p` branch chosen at `θ_p + π`. Under the paper's `3π`-sector convention, this
`e^{-2πi} ζ` orientation repairs the literal `e^{2πi} ζ` jump in Eq. (7.44) (see
`Papers/arxiv_2203_13142/README.md`, `## Formalization Notes`). -/
theorem borelSumPhiUniv_monodromy_sub (u : ℂ) (θ_p : ℝ) (m : ℤ) (η : ℂ) :
    borelSumPhiUniv u θ_p m (η - 2 * (Real.pi : ℂ) * Complex.I) -
      borelSumPhiUniv u θ_p m η =
      2 * Complex.I * (-1 : ℂ) ^ (m + 1) *
        Complex.exp (-Complex.exp η * (4 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
        borelSumPhiUniv u (θ_p + Real.pi) m η := by
  set w : ℂ := besselArgUniv u θ_p η
  set p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  have hexp_sub : Complex.exp (η - 2 * (Real.pi : ℂ) * Complex.I) = Complex.exp η := by
    rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hexp_half : Complex.exp ((η - 2 * (Real.pi : ℂ) * Complex.I) / 2) =
      -Complex.exp (η / 2) := by
    rw [show (η - 2 * (Real.pi : ℂ) * Complex.I) / 2 = η / 2 - (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have harg_sub : besselArgUniv u θ_p (η - 2 * (Real.pi : ℂ) * Complex.I) =
      w - 2 * (Real.pi : ℂ) * Complex.I := by
    dsimp only [w]; simp only [besselArgUniv_apply]; ring
  have harg_pi : besselArgUniv u (θ_p + Real.pi) η = w - (Real.pi : ℂ) * Complex.I := by
    dsimp only [w]; simp only [besselArgUniv_apply, Complex.ofReal_add]; ring
  have hbK_rel : Complex.besselKUniv m (w - 2 * (Real.pi : ℂ) * Complex.I) =
      2 * (-1 : ℂ) ^ m * Complex.besselKUniv m (w - (Real.pi : ℂ) * Complex.I) -
        Complex.besselKUniv m w := by
    have h2 := Complex.besselKUniv_add_int_mul_pi_I_two_term m 2 (w - 2 * (Real.pi : ℂ) * Complex.I)
    have hpow1 : (-1 : ℂ) ^ (m * ((2 : ℤ) - 1)) = (-1 : ℂ) ^ m := by
      rw [show m * ((2 : ℤ) - 1) = m by ring]
    have hpow2 : (-1 : ℂ) ^ (m * (2 : ℤ)) = 1 := by
      rw [mul_comm, zpow_mul]; norm_num
    rw [show w - 2 * (Real.pi : ℂ) * Complex.I + ((2 : ℤ) : ℂ) * Real.pi * Complex.I = w by
        push_cast; ring,
      show w - 2 * (Real.pi : ℂ) * Complex.I + Real.pi * Complex.I =
        w - (Real.pi : ℂ) * Complex.I by ring,
      hpow1, hpow2] at h2
    push_cast at h2
    linear_combination h2
  have hexp_split :
      Complex.exp (-Complex.exp η * (4 * Complex.exp u / p)) *
        Complex.exp (-Complex.exp η * (2 * Complex.exp u / (-p))) =
      Complex.exp (-Complex.exp η * (2 * Complex.exp u / p)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hpow_m1 : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
  rw [borelSumPhiUniv_apply, borelSumPhiUniv_apply, borelSumPhiUniv_apply, hexp_sub, hexp_half,
    harg_sub, hbK_rel, sqrtExpDivP_add_pi, exp_theta_add_pi, harg_pi]
  dsimp only [p]
  calc (2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
        Complex.exp (-Complex.exp η * (2 * Complex.exp u / p)) * (-Complex.exp (η / 2)) *
        (2 * (-1 : ℂ) ^ m * Complex.besselKUniv m (w - (Real.pi : ℂ) * Complex.I) -
          Complex.besselKUniv m w) -
        (2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
          Complex.exp (-Complex.exp η * (2 * Complex.exp u / p)) * Complex.exp (η / 2) *
          Complex.besselKUniv m w
      = (-2 * (-1 : ℂ) ^ m) * ((2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
          Complex.exp (-Complex.exp η * (2 * Complex.exp u / p)) * Complex.exp (η / 2) *
          Complex.besselKUniv m (w - (Real.pi : ℂ) * Complex.I)) := by ring
    _ = (2 * Complex.I * (-1 : ℂ) ^ (m + 1)) * (-Complex.I) *
          ((2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
          (Complex.exp (-Complex.exp η * (4 * Complex.exp u / p)) *
            Complex.exp (-Complex.exp η * (2 * Complex.exp u / (-p)))) *
          Complex.exp (η / 2) * Complex.besselKUniv m (w - (Real.pi : ℂ) * Complex.I)) := by
        rw [hexp_split, hpow_m1]
        have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
        linear_combination -2 * (-1 : ℂ) ^ m *
          ((2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
            Complex.exp (-Complex.exp η * (2 * Complex.exp u / p)) * Complex.exp (η / 2) *
            Complex.besselKUniv m (w - (Real.pi : ℂ) * Complex.I)) * hI2
    _ = _ := by ring

/-- **Directional form of the lateral Borel Stokes jump (repaired Eq. (7.44))**:
on the half-plane `Π_{θ_St}`, `borelSumPhiUniv u (θ_p + π) m η` equals the directional Borel sum
`borelSumPhiDir u (-exp (i θ_p)) m (thetaSt u θ_p) (exp η)`, giving the sharp `e^{-2πi} ζ`
orientation repair for the literal `e^{2πi} ζ` jump in Eq. (7.44) (see
`Papers/arxiv_2203_13142/README.md`, `## Formalization Notes`). -/
theorem borelSumPhiUniv_monodromy_sub_eq_borelSumPhiDir (u : ℂ) (θ_p : ℝ) (m : ℤ) {η : ℂ}
    (hη : η.im ∈ Set.Ioo (-thetaSt u θ_p - Real.pi / 2) (-thetaSt u θ_p + Real.pi / 2)) :
    borelSumPhiUniv u θ_p m (η - 2 * (Real.pi : ℂ) * Complex.I) -
      borelSumPhiUniv u θ_p m η =
      2 * Complex.I * (-1 : ℂ) ^ (m + 1) *
        Complex.exp (-Complex.exp η * (4 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
        borelSumPhiDir u (-Complex.exp ((θ_p : ℂ) * Complex.I)) m (thetaSt u θ_p)
          (Complex.exp η) := by
  have hθ₀_eq : theta0 u (θ_p + Real.pi) = thetaSt u θ_p := by
    simp only [theta0_apply, thetaSt_apply]; ring
  have hθ_mem : thetaSt u θ_p ∈
      Set.Ioo (theta0 u (θ_p + Real.pi) - Real.pi) (theta0 u (θ_p + Real.pi) + Real.pi) := by
    rw [hθ₀_eq]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdir := borelSumPhiDir_eq_borelSumPhiUniv u (θ_p + Real.pi) m hθ_mem hη
  rw [exp_theta_add_pi] at hdir
  rw [borelSumPhiUniv_monodromy_sub, hdir]

/-- **Universal-cover `+2πi` monodromy (Eq. (7.44) counterpart)**:
`s(φ_p^m)(e^(η + 2πi)) - s(φ_p^m)(e^η) = 2i (-1)^m exp(-e^η · 4 e^u / p) s(φ_{-p}^m)(e^η)`
with the `-p` branch chosen at `θ_p - π`. Because the prefactor has `(-1)^m` (rather than
`(-1)^{m+1}`) and the `-p` branch sits at `θ_p - π` rather than `θ_p + π`, the literal
`e^{2πi} ζ` formula in Eq. (7.44) fails (see `borelSumPhiUniv_monodromy_add_ne_borelSumPhiDir`
and `Papers/arxiv_2203_13142/README.md`, `## Formalization Notes`). -/
theorem borelSumPhiUniv_monodromy_add (u : ℂ) (θ_p : ℝ) (m : ℤ) (η : ℂ) :
    borelSumPhiUniv u θ_p m (η + 2 * (Real.pi : ℂ) * Complex.I) -
      borelSumPhiUniv u θ_p m η =
      2 * Complex.I * (-1 : ℂ) ^ m *
        Complex.exp (-Complex.exp η * (4 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
        borelSumPhiUniv u (θ_p - Real.pi) m η := by
  set w : ℂ := besselArgUniv u θ_p η
  set p : ℂ := Complex.exp ((θ_p : ℂ) * Complex.I)
  have hexp_add : Complex.exp (η + 2 * (Real.pi : ℂ) * Complex.I) = Complex.exp η := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp_half : Complex.exp ((η + 2 * (Real.pi : ℂ) * Complex.I) / 2) =
      -Complex.exp (η / 2) := by
    rw [show (η + 2 * (Real.pi : ℂ) * Complex.I) / 2 = η / 2 + (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have harg_add : besselArgUniv u θ_p (η + 2 * (Real.pi : ℂ) * Complex.I) =
      w + 2 * (Real.pi : ℂ) * Complex.I := by
    dsimp only [w]; simp only [besselArgUniv_apply]; ring
  have harg_pi : besselArgUniv u (θ_p - Real.pi) η = w + (Real.pi : ℂ) * Complex.I := by
    dsimp only [w]; simp only [besselArgUniv_apply, Complex.ofReal_sub]; ring
  have hbK_rel : Complex.besselKUniv m (w + 2 * (Real.pi : ℂ) * Complex.I) =
      2 * (-1 : ℂ) ^ m * Complex.besselKUniv m (w + (Real.pi : ℂ) * Complex.I) -
        Complex.besselKUniv m w := by
    have h2 := Complex.besselKUniv_add_int_mul_pi_I_two_term m 2 w
    have hpow1 : (-1 : ℂ) ^ (m * ((2 : ℤ) - 1)) = (-1 : ℂ) ^ m := by
      rw [show m * ((2 : ℤ) - 1) = m by ring]
    have hpow2 : (-1 : ℂ) ^ (m * (2 : ℤ)) = 1 := by
      rw [mul_comm, zpow_mul]; norm_num
    rw [hpow1, hpow2] at h2
    push_cast at h2
    rw [show w + 2 * (Real.pi : ℂ) * Complex.I = w + (2 : ℂ) * Real.pi * Complex.I by ring,
      show w + (Real.pi : ℂ) * Complex.I = w + Real.pi * Complex.I by ring]
    linear_combination h2
  have hexp_split :
      Complex.exp (-Complex.exp η * (4 * Complex.exp u / p)) *
        Complex.exp (-Complex.exp η * (2 * Complex.exp u / (-p))) =
      Complex.exp (-Complex.exp η * (2 * Complex.exp u / p)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [borelSumPhiUniv_apply, borelSumPhiUniv_apply, borelSumPhiUniv_apply, hexp_add, hexp_half,
    harg_add, hbK_rel, sqrtExpDivP_sub_pi, exp_theta_sub_pi, harg_pi]
  dsimp only [p]
  calc (2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
        Complex.exp (-Complex.exp η * (2 * Complex.exp u / p)) * (-Complex.exp (η / 2)) *
        (2 * (-1 : ℂ) ^ m * Complex.besselKUniv m (w + (Real.pi : ℂ) * Complex.I) -
          Complex.besselKUniv m w) -
        (2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
          Complex.exp (-Complex.exp η * (2 * Complex.exp u / p)) * Complex.exp (η / 2) *
          Complex.besselKUniv m w
      = (-2 * (-1 : ℂ) ^ m) * ((2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
          Complex.exp (-Complex.exp η * (2 * Complex.exp u / p)) * Complex.exp (η / 2) *
          Complex.besselKUniv m (w + (Real.pi : ℂ) * Complex.I)) := by ring
    _ = (2 * Complex.I * (-1 : ℂ) ^ m) * Complex.I *
          ((2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
          (Complex.exp (-Complex.exp η * (4 * Complex.exp u / p)) *
            Complex.exp (-Complex.exp η * (2 * Complex.exp u / (-p)))) *
          Complex.exp (η / 2) * Complex.besselKUniv m (w + (Real.pi : ℂ) * Complex.I)) := by
        rw [hexp_split]
        have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
        have hI_eq : -2 * (-1 : ℂ) ^ m = (2 * Complex.I * (-1 : ℂ) ^ m) * Complex.I := by
          linear_combination -2 * (-1 : ℂ) ^ m * hI2
        rw [hI_eq]
    _ = _ := by ring

/-- **Counterexample to literal `+2πi` orientation in Eq. (7.44)**
(`Stokes2DToda-20220324f.tex:1478–1479`, `arXiv:2203.13142v1`): at the Section 7-admissible
parameters `u = -1` (`‖e^{-1}‖ < 1`), `θ_p = 0` (`p = 1`, `θ_St = 0`), `m = 0`, and `η = 0`
(`ζ = 1 ∈ Π_{θ_St}`), the `+2πi` monodromy jump
`borelSumPhiUniv (-1) 0 0 (2πi) - borelSumPhiUniv (-1) 0 0 0` differs from the literal Eq. (7.44)
RHS `2i (-1)^1 e^{-4 e^{-1}} s_0(φ_{-1}^0)(1)` (which matches the `-2πi` jump) by a nonzero
multiple of `I_0(-2 e^{-1}) > 0`. The sharp repaired identity uses `e^{-2πi} ζ`
(`borelSumPhiUniv_monodromy_sub_eq_borelSumPhiDir`). -/
theorem borelSumPhiUniv_monodromy_add_ne_borelSumPhiDir :
    ‖Complex.exp (-1 : ℂ)‖ < 1 ∧
      (0 : ℂ).im ∈ Set.Ioo (-thetaSt (-1) 0 - Real.pi / 2) (-thetaSt (-1) 0 + Real.pi / 2) ∧
      borelSumPhiUniv (-1) 0 0 (0 + 2 * (Real.pi : ℂ) * Complex.I) -
        borelSumPhiUniv (-1) 0 0 0 ≠
        2 * Complex.I * (-1 : ℂ) ^ ((0 : ℤ) + 1) *
          Complex.exp
            (-Complex.exp 0 * (4 * Complex.exp (-1) / Complex.exp ((0 : ℝ) * Complex.I))) *
          borelSumPhiDir (-1) (-Complex.exp ((0 : ℝ) * Complex.I)) 0 (thetaSt (-1) 0)
            (Complex.exp 0) := by
  have hu : ‖Complex.exp (-1 : ℂ)‖ < 1 := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.norm_exp_ofReal, Real.exp_lt_one_iff]
    norm_num
  have hη : (0 : ℂ).im ∈
      Set.Ioo (-thetaSt (-1) 0 - Real.pi / 2) (-thetaSt (-1) 0 + Real.pi / 2) := by
    simp [thetaSt_apply, Real.pi_pos]
  refine ⟨hu, hη, fun heq ↦ ?_⟩
  have hsub_dir := borelSumPhiUniv_monodromy_sub_eq_borelSumPhiDir (-1) 0 0 hη
  have hsub := borelSumPhiUniv_monodromy_sub (-1) 0 0 0
  have hadd := borelSumPhiUniv_monodromy_add (-1) 0 0 0
  have heq_sub :
      2 * Complex.I * (-1 : ℂ) ^ (0 : ℤ) *
          Complex.exp
            (-Complex.exp 0 * (4 * Complex.exp (-1) / Complex.exp ((0 : ℝ) * Complex.I))) *
          borelSumPhiUniv (-1) (0 - Real.pi) 0 0 =
        2 * Complex.I * (-1 : ℂ) ^ ((0 : ℤ) + 1) *
          Complex.exp
            (-Complex.exp 0 * (4 * Complex.exp (-1) / Complex.exp ((0 : ℝ) * Complex.I))) *
          borelSumPhiUniv (-1) (0 + Real.pi) 0 0 := by
    rw [← hadd, ← hsub, heq, ← hsub_dir]
  have hsum :
      borelSumPhiUniv (-1) (0 - Real.pi) 0 0 +
        borelSumPhiUniv (-1) (0 + Real.pi) 0 0 = 0 := by
    have hpow0 : (-1 : ℂ) ^ (0 : ℤ) = 1 := by norm_num
    have hpow1 : (-1 : ℂ) ^ ((0 : ℤ) + 1) = -1 := by norm_num
    rw [hpow0, hpow1] at heq_sub
    set c : ℂ :=
      2 * Complex.I *
        Complex.exp (-Complex.exp 0 * (4 * Complex.exp (-1) / Complex.exp ((0 : ℝ) * Complex.I)))
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.exp_ne_zero _)
    have hmul : c * (borelSumPhiUniv (-1) (0 - Real.pi) 0 0 +
        borelSumPhiUniv (-1) (0 + Real.pi) 0 0) = 0 := by
      dsimp only [c] at heq_sub ⊢
      linear_combination heq_sub
    exact (mul_eq_zero.mp hmul).resolve_left hc
  set w : ℂ := besselArgUniv (-1) 0 0
  have harg_sub : besselArgUniv (-1) (0 - Real.pi) 0 = w + (Real.pi : ℂ) * Complex.I := by
    dsimp only [w]; simp only [besselArgUniv_apply, Complex.ofReal_sub]; ring
  have harg_add : besselArgUniv (-1) (0 + Real.pi) 0 = w - (Real.pi : ℂ) * Complex.I := by
    dsimp only [w]; simp only [besselArgUniv_apply, Complex.ofReal_add]; ring
  rw [borelSumPhiUniv_apply, borelSumPhiUniv_apply, sqrtExpDivP_sub_pi, sqrtExpDivP_add_pi,
    exp_theta_sub_pi, exp_theta_add_pi, harg_sub, harg_add] at hsum
  set k : ℂ :=
    (2 / (Complex.I * (Real.pi : ℂ))) * (Complex.I * sqrtExpDivP (-1) 0) *
      Complex.exp (-Complex.exp 0 * (2 * Complex.exp (-1) / -Complex.exp ((0 : ℝ) * Complex.I))) *
      Complex.exp (0 / 2)
  have hk_ne : k ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsqrt : sqrtExpDivP (-1) 0 ≠ 0 := by
      rw [sqrtExpDivP_apply]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)
    dsimp only [k]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero
      (mul_ne_zero Complex.I_ne_zero hpi)) (mul_ne_zero Complex.I_ne_zero hsqrt))
      (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hbK_diff :
      Complex.besselKUniv 0 (w - (Real.pi : ℂ) * Complex.I) -
        Complex.besselKUniv 0 (w + (Real.pi : ℂ) * Complex.I) = 0 := by
    have hmul :
        k * (Complex.besselKUniv 0 (w - (Real.pi : ℂ) * Complex.I) -
          Complex.besselKUniv 0 (w + (Real.pi : ℂ) * Complex.I)) = 0 := by
      dsimp only [k]
      linear_combination -hsum
    exact (mul_eq_zero.mp hmul).resolve_left hk_ne
  rw [Complex.besselKUniv_sub_pi_I_sub_add_pi_I] at hbK_diff
  have hI0 : Complex.besselI ((0 : ℤ) : ℂ) (Complex.exp w) = 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpref : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    exact (mul_eq_zero.mp hbK_diff).resolve_left hpref
  have hexpw : Complex.exp w = ((-2 * Real.exp (-1) : ℝ) : ℂ) := by
    dsimp only [w]
    rw [exp_besselArgUniv, Complex.ofReal_zero, zero_mul, Complex.exp_zero, div_one,
      show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
    push_cast; ring
  rw [hexpw, Int.cast_zero] at hI0
  have hre : (Complex.besselI (0 : ℂ) ((-2 * Real.exp (-1) : ℝ) : ℂ)).re = 0 := by
    rw [hI0, Complex.zero_re]
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, Complex.besselI_ofReal_re] at hre
  exact (Real.besselI_zero_left_pos (-2 * Real.exp (-1))).ne' hre

end Papers.arxiv_2203_13142

end
