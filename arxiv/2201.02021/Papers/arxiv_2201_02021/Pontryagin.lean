module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Wang, Zheng Chen, Han Wang, Jun Li,
   "Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target",
   arXiv:2201.02021v1, https://arxiv.org/abs/2201.02021, DOI: https://doi.org/10.2514/1.G006666.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02021.Kinematics

import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Pontryagin Maximum Principle Necessary Conditions

This module formalizes Section 3.1 (, Eqs. ,
, , , and )
of Kun Wang, Zheng Chen, Han Wang, and Jun Li,
*Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target* (`arXiv:2201.02021v1`).

## Main declarations

* `Papers.arxiv_2201_02021.IsExtremal`: Pontryagin extremal controls satisfying Eqs.
  (--) with `p⁰ = -1` and constant `(p_x, p_y)`.
* `Papers.arxiv_2201_02021.IsExtremal.terminal_zero`,
  `Papers.arxiv_2201_02021.IsExtremal.hasDerivAt_control`,
  `Papers.arxiv_2201_02021.IsExtremal.ne_zero_of_dist_lt`: transversality
  `u(t_f) = p_θ(t_f) = 0`, costate ODE `u' = p_x sin θ - p_y cos θ`, and nondegeneracy
  `(p_x, p_y) ≠ (0, 0)` when `r₀ < t_f`.
* `Papers.arxiv_2201_02021.isOptimalControl_implies_ae_extremal`,
  `Papers.arxiv_2201_02021.isOptimalControl_exists_extremal`,
  `Papers.arxiv_2201_02021.isOptimalControl_continuous_implies_isExtremal`: unconditional
  Pontryagin Maximum Principle necessary conditions proved under standard Lean axioms via the
  implicit function theorem on `ℝ × ℝ² → ℝ²`.

## Source correspondence

* `main.tex` (, lines 188--225):
  * Eqs.,,,,: `IsExtremal`,
    `IsExtremal.terminal_zero`, `IsExtremal.hasDerivAt_control`, `IsExtremal.ne_zero_of_dist_lt`,
    `isOptimalControl_implies_ae_extremal`, `isOptimalControl_exists_extremal`,
    `isOptimalControl_continuous_implies_isExtremal`.

## Formalization Notes

None in Section 3.1.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2201_02021

/-! ### Extremal Trajectories (Eqs. --) -/

/-- A control `u` is a Pontryagin extremal on `[0, t_f]` from `(x₀, y₀, θ₀)` with constant
costates `(p_x, p_y)` if `t_f > 0`, `u` is continuous on `[0, t_f]`, hits `(0, 0)` at `t_f`,
and satisfies `u(t) = p_x y(t) - p_y x(t)` on `[0, t_f]`. -/
def IsExtremal (t_f x₀ y₀ θ₀ p_x p_y : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < t_f ∧ ContinuousOn u (Icc 0 t_f) ∧
    posXOf x₀ θ₀ u t_f = 0 ∧ posYOf y₀ θ₀ u t_f = 0 ∧
    ∀ t ∈ Icc 0 t_f, u t = p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t

lemma isExtremal_def (t_f x₀ y₀ θ₀ p_x p_y : ℝ) (u : ℝ → ℝ) :
    IsExtremal t_f x₀ y₀ θ₀ p_x p_y u =
      (0 < t_f ∧ ContinuousOn u (Icc 0 t_f) ∧
        posXOf x₀ θ₀ u t_f = 0 ∧ posYOf y₀ θ₀ u t_f = 0 ∧
        ∀ t ∈ Icc 0 t_f, u t = p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t) := by rfl

@[simp, grind =]
lemma isExtremal_iff (t_f x₀ y₀ θ₀ p_x p_y : ℝ) (u : ℝ → ℝ) :
    IsExtremal t_f x₀ y₀ θ₀ p_x p_y u ↔
      0 < t_f ∧ ContinuousOn u (Icc 0 t_f) ∧
        posXOf x₀ θ₀ u t_f = 0 ∧ posYOf y₀ θ₀ u t_f = 0 ∧
        ∀ t ∈ Icc 0 t_f, u t = p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t := by
  exact Iff.rfl

theorem IsExtremal.pos {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) : 0 < t_f := hu.1

theorem IsExtremal.cont {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) : ContinuousOn u (Icc 0 t_f) := hu.2.1

theorem IsExtremal.posX {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) : posXOf x₀ θ₀ u t_f = 0 := hu.2.2.1

theorem IsExtremal.posY {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) : posYOf y₀ θ₀ u t_f = 0 := hu.2.2.2.1

theorem IsExtremal.eq_control {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) {t : ℝ} (ht : t ∈ Icc 0 t_f) :
    u t = p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t := hu.2.2.2.2 t ht

theorem isExtremal_mk {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (htf : 0 < t_f) (hcont : ContinuousOn u (Icc 0 t_f))
    (hx : posXOf x₀ θ₀ u t_f = 0) (hy : posYOf y₀ θ₀ u t_f = 0)
    (heq : ∀ t ∈ Icc 0 t_f, u t = p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t) :
    IsExtremal t_f x₀ y₀ θ₀ p_x p_y u := ⟨htf, hcont, hx, hy, heq⟩

/-- Every extremal control is feasible for Problem 1. -/
theorem IsExtremal.isFeasibleControl {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) : IsFeasibleControl t_f x₀ y₀ θ₀ u :=
  isFeasibleControl_mk hu.pos (isL2Control_of_continuousOn hu.cont) hu.posX hu.posY

/-- Transversality condition Eq.: `u(t_f) = p_θ(t_f) = 0`. -/
theorem IsExtremal.terminal_zero {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) : u t_f = 0 := by
  rw [hu.eq_control (right_mem_Icc.mpr hu.pos.le), hu.posX, hu.posY]; ring

/-- Costate differential equation Eq.: on `(0, t_f)`, an extremal
control satisfies `u'(t) = p_x sin θ(t) - p_y cos θ(t)`. -/
theorem IsExtremal.hasDerivAt_control {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) {t : ℝ} (ht : t ∈ Ioo 0 t_f) :
    HasDerivAt u (p_x * Real.sin (headingOf θ₀ u t) - p_y * Real.cos (headingOf θ₀ u t)) t := by
  have hl2 : IsL2Control t_f u := isL2Control_of_continuousOn hu.cont
  have hd : HasDerivAt (fun s ↦ p_x * posYOf y₀ θ₀ u s - p_y * posXOf x₀ θ₀ u s)
      (p_x * Real.sin (headingOf θ₀ u t) - p_y * Real.cos (headingOf θ₀ u t)) t :=
    ((posYOf_hasDerivAt hu.pos y₀ θ₀ hl2 ht).const_mul p_x).sub
      ((posXOf_hasDerivAt hu.pos x₀ θ₀ hl2 ht).const_mul p_y)
  exact hd.congr_of_eventuallyEq
    (Eventually.mono (Icc_mem_nhds ht.1 ht.2) (fun s hs ↦ hu.eq_control hs))

/-- When `r₀ = √(x₀² + y₀²) < t_f`, any extremal costate vector `(p_x, p_y)` is nonzero. -/
theorem IsExtremal.ne_zero_of_dist_lt {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hr : polarRadius x₀ y₀ < t_f) (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) :
    p_x ≠ 0 ∨ p_y ≠ 0 := by
  by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩
  have hu0 : ∀ t ∈ Icc 0 t_f, u t = 0 := fun t ht ↦ by simpa using hu.eq_control ht
  have hθ0 : ∀ s ∈ Icc 0 t_f, headingOf θ₀ u s = θ₀ := fun s hs ↦ by
    rw [headingOf_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr' ↦ by
      rw [uIcc_of_le hs.1] at hr'; exact hu0 r ⟨hr'.1, hr'.2.trans hs.2⟩,
      intervalIntegral.integral_zero, add_zero]
  have hx_eq : x₀ = -t_f * Real.cos θ₀ := by
    have hx := hu.posX
    rw [posXOf_def, intervalIntegral.integral_congr (g := fun _ ↦ Real.cos θ₀) fun s hs ↦ by
        rw [uIcc_of_le hu.pos.le] at hs; rw [hθ0 s hs],
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hx; linarith
  have hy_eq : y₀ = -t_f * Real.sin θ₀ := by
    have hy := hu.posY
    rw [posYOf_def, intervalIntegral.integral_congr (g := fun _ ↦ Real.sin θ₀) fun s hs ↦ by
        rw [uIcc_of_le hu.pos.le] at hs; rw [hθ0 s hs],
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hy; linarith
  have hr_eq : polarRadius x₀ y₀ = t_f := by
    rw [polarRadius_def, hx_eq, hy_eq,
      show (-t_f * Real.cos θ₀) ^ 2 + (-t_f * Real.sin θ₀) ^ 2 =
        t_f ^ 2 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hu.pos.le]
  linarith

/-! ### Elementary Trig Estimates, Integration by Parts, and Gram Invertibility -/

private lemma abs_cos_add_sub_cos_add_le (θ a b : ℝ) :
    |Real.cos (θ + a) - Real.cos (θ + b) + (a - b) * Real.sin θ| ≤ (|a| + |b|) * |a - b| := by
  let f : ℝ → ℝ := fun t ↦ Real.cos (θ + t) + t * Real.sin θ; let R : ℝ := max |a| |b|
  have ha : a ∈ Metric.closedBall (0 : ℝ) R := by simp [Metric.mem_closedBall, R]
  have hb : b ∈ Metric.closedBall (0 : ℝ) R := by simp [Metric.mem_closedBall, R]
  have hderiv : ∀ t ∈ Metric.closedBall (0 : ℝ) R,
      HasDerivWithinAt f (-Real.sin (θ + t) + Real.sin θ) (Metric.closedBall (0 : ℝ) R) t :=
    fun t _ ↦ ((by simpa using ((hasDerivAt_id t).const_add θ).cos :
      HasDerivAt (fun s ↦ Real.cos (θ + s)) (-Real.sin (θ + t)) t).fun_add
      (by simpa using (hasDerivAt_id t).mul_const (Real.sin θ) :
        HasDerivAt (fun s ↦ s * Real.sin θ) (Real.sin θ) t)).hasDerivWithinAt
  have hbound : ∀ t ∈ Metric.closedBall (0 : ℝ) R, ‖-Real.sin (θ + t) + Real.sin θ‖ ≤ R := by
    intro t ht
    rw [Real.norm_eq_abs,
      show -Real.sin (θ + t) + Real.sin θ = Real.sin θ - Real.sin (θ + t) by ring]
    calc |Real.sin θ - Real.sin (θ + t)| ≤ |θ - (θ + t)| := Real.abs_sin_sub_sin_le θ (θ + t)
      _ = |t| := by rw [sub_add_cancel_left, abs_neg]
      _ ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
  have hmvt := (convex_closedBall (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hb ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show f a - f b =
    Real.cos (θ + a) - Real.cos (θ + b) + (a - b) * Real.sin θ by simp only [f]; ring] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_right
    (max_le (le_add_of_nonneg_right (abs_nonneg b)) (le_add_of_nonneg_left (abs_nonneg a)))
    (abs_nonneg (a - b)))

private lemma abs_sin_add_sub_sin_add_le (θ a b : ℝ) :
    |Real.sin (θ + a) - Real.sin (θ + b) - (a - b) * Real.cos θ| ≤ (|a| + |b|) * |a - b| := by
  have h1 : Real.cos (θ - Real.pi / 2 + a) = Real.sin (θ + a) := by
    rw [show θ - Real.pi / 2 + a = θ + a - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have h2 : Real.cos (θ - Real.pi / 2 + b) = Real.sin (θ + b) := by
    rw [show θ - Real.pi / 2 + b = θ + b - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  simpa only [h1, h2, Real.sin_sub_pi_div_two, mul_neg, ← sub_eq_add_neg] using
    abs_cos_add_sub_cos_add_le (θ - Real.pi / 2) a b

private lemma integral_lincomb3_mul {t_f : ℝ} (htf : 0 ≤ t_f)
    {f₁ f₂ f₃ g : ℝ → ℝ} (h₁ : IsL2Control t_f f₁) (h₂ : IsL2Control t_f f₂)
    (h₃ : IsL2Control t_f f₃) (hg : IsL2Control t_f g) (a b c : ℝ) :
    ∫ t in (0 : ℝ)..t_f, (a * f₁ t + b * f₂ t + c * f₃ t) * g t =
      a * (∫ t in (0 : ℝ)..t_f, f₁ t * g t) + b * (∫ t in (0 : ℝ)..t_f, f₂ t * g t) +
        c * (∫ t in (0 : ℝ)..t_f, f₃ t * g t) := by
  have hi (f : ℝ → ℝ) (hf : IsL2Control t_f f) :
      IntervalIntegrable (fun t ↦ f t * g t) volume 0 t_f :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htf).mpr (hf.mul_integrableOn hg)
  have hcongr : ∫ t in (0 : ℝ)..t_f, (a * f₁ t + b * f₂ t + c * f₃ t) * g t =
      ∫ t in (0 : ℝ)..t_f, a * (f₁ t * g t) + b * (f₂ t * g t) + c * (f₃ t * g t) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_add (((hi f₁ h₁).const_mul a).add ((hi f₂ h₂).const_mul b))
      ((hi f₃ h₃).const_mul c),
    intervalIntegral.integral_add ((hi f₁ h₁).const_mul a) ((hi f₂ h₂).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private lemma integral_mul_eq_neg_integral_deriv_mul_prim {t_f : ℝ} (htf : 0 < t_f)
    {f f' δ : ℝ → ℝ} (hf_tf : f t_f = 0) (hf'_cont : ContinuousOn f' (Icc 0 t_f))
    (hdf_within : ∀ t ∈ Icc 0 t_f, HasDerivWithinAt f (f' t) (Icc 0 t_f) t)
    (hdf_open : ∀ t ∈ Ioo 0 t_f, HasDerivAt f (f' t) t) (hδ : IsL2Control t_f δ) :
    ∫ t in (0 : ℝ)..t_f, δ t * f t =
      ∫ t in (0 : ℝ)..t_f, (-f' t) * (∫ r in (0 : ℝ)..t, δ r) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont
  let Cnn : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hf_lip : LipschitzOnWith Cnn f (Icc 0 t_f) :=
    (convex_Icc 0 t_f).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hdf_within fun t ht ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hC t ht).trans (le_max_left C 0)
  have hf_ac : AbsolutelyContinuousOnInterval f 0 t_f := by
    rw [← uIcc_of_le htf.le] at hf_lip; exact hf_lip.absolutelyContinuousOnInterval
  have hδ_int := hδ.intervalIntegrable (left_mem_Icc.mpr htf.le) (right_mem_Icc.mpr htf.le)
  let Δ : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, δ r
  have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul
    (hδ_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  rw [hf_tf, intervalIntegral.integral_same, zero_mul, mul_zero, sub_self, zero_sub] at hibp
  have h_lhs : ∫ t in (0 : ℝ)..t_f, f t * deriv Δ t = ∫ t in (0 : ℝ)..t_f, δ t * f t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hδ_int.ae_hasDerivAt_integral] with t ht htI
    rw [(ht (uIoc_subset_uIcc htI) 0 left_mem_uIcc).deriv, mul_comm]
  have h_rhs : -∫ t in (0 : ℝ)..t_f, deriv f t * Δ t = ∫ t in (0 : ℝ)..t_f, (-f' t) * Δ t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ t_f by simp [ae_iff, measure_singleton]] with t hne htI
    rw [uIoc_of_le htf.le] at htI
    rw [(hdf_open t ⟨htI.1, lt_of_le_of_ne htI.2 hne⟩).deriv, neg_mul]
  rw [← h_lhs, hibp, h_rhs]

private lemma gram_pos_def_of_not_ae_zero (t_f x₀ y₀ θ₀ : ℝ) (htf : 0 < t_f)
    {u : ℝ → ℝ} (hu : IsL2Control t_f u)
    (hne : ¬ u =ᵐ[volume.restrict (Icc 0 t_f)] 0) {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) :
    0 < ∫ t in (0 : ℝ)..t_f, (c₁ * posYOf y₀ θ₀ u t + c₂ * (-posXOf x₀ θ₀ u t)) ^ 2 := by
  let e₁ := posYOf y₀ θ₀ u; let e₂ := fun t ↦ -posXOf x₀ θ₀ u t
  have hg_cont : ContinuousOn (fun t ↦ (c₁ * e₁ t + c₂ * e₂ t) ^ 2) (Icc 0 t_f) :=
    ((continuousOn_const.mul (continuousOn_posYOf htf.le y₀ θ₀ hu)).add
      (continuousOn_const.mul (continuousOn_posXOf htf.le x₀ θ₀ hu).neg)).pow 2
  refine lt_of_le_of_ne (intervalIntegral.integral_nonneg htf.le fun _ _ ↦ sq_nonneg _) ?_
  intro heq0
  have hcomb_zero : ∀ t ∈ Icc 0 t_f, c₁ * e₁ t + c₂ * e₂ t = 0 := fun t ht ↦
    sq_eq_zero_iff.mp (continuousOn_eq_zero_of_integral_eq_zero htf hg_cont
      (fun _ _ ↦ sq_nonneg _) heq0.symm t ht)
  have hθ_eq_oo : ∀ t ∈ Ioo 0 t_f,
      c₁ * Real.sin (headingOf θ₀ u t) - c₂ * Real.cos (headingOf θ₀ u t) = 0 := fun t ht ↦
    ((((posYOf_hasDerivAt htf y₀ θ₀ hu ht).const_mul c₁).add
      ((posXOf_hasDerivAt htf x₀ θ₀ hu ht).neg.const_mul c₂)).congr_deriv (by ring)).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Icc_mem_nhds ht.1 ht.2) hcomb_zero))
  have hθ_cont := continuousOn_headingOf htf.le θ₀ hu
  have hψ_cont : ContinuousOn (fun t ↦ c₁ * Real.sin (headingOf θ₀ u t) -
      c₂ * Real.cos (headingOf θ₀ u t)) (Icc 0 t_f) :=
    (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hθ_cont)).sub
      (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hθ_cont))
  have hθ_const := continuousOn_const_of_sin_cos_linear_eq_zero htf.le hc hθ_cont (fun t ht ↦
    (Set.EqOn.of_subset_closure hθ_eq_oo hψ_cont continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo htf.ne])) ht)
  exact hne (ae_zero_of_headingOf_eq_const htf.le hu
    (fun t ht ↦ by simpa [headingOf_zero] using hθ_const t ht))

private noncomputable def mat2 (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
private lemma mat2_apply (a b c d x y : ℝ) :
    mat2 a b c d (x, y) = (a * x + b * y, c * x + d * y) := by simp [mat2, smul_eq_mul]

private noncomputable def gramMat (t_f : ℝ) (e₁ e₂ : ℝ → ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  mat2 (∫ t in (0 : ℝ)..t_f, e₁ t * e₁ t) (∫ t in (0 : ℝ)..t_f, e₁ t * e₂ t)
    (∫ t in (0 : ℝ)..t_f, e₂ t * e₁ t) (∫ t in (0 : ℝ)..t_f, e₂ t * e₂ t)

private lemma gramMat_invertible (t_f x₀ y₀ θ₀ : ℝ) (htf : 0 < t_f)
    {u : ℝ → ℝ} (hu : IsL2Control t_f u)
    (hne : ¬ u =ᵐ[volume.restrict (Icc 0 t_f)] 0) :
    let e₁ := posYOf y₀ θ₀ u; let e₂ := fun t ↦ -posXOf x₀ θ₀ u t
    let G := gramMat t_f e₁ e₂
    ∃ G_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      G.IsInvertible ∧ G ∘L G_inv = .id ℝ (ℝ × ℝ) ∧ G_inv ∘L G = .id ℝ (ℝ × ℝ) := by
  intro e₁ e₂ G
  have he₁_l2 : IsL2Control t_f e₁ :=
    isL2Control_of_continuousOn (continuousOn_posYOf htf.le y₀ θ₀ hu)
  have he₂_l2 : IsL2Control t_f e₂ :=
    isL2Control_of_continuousOn (continuousOn_posXOf htf.le x₀ θ₀ hu).neg
  let g₁₁ := ∫ t in (0 : ℝ)..t_f, e₁ t * e₁ t; let g₁₂ := ∫ t in (0 : ℝ)..t_f, e₁ t * e₂ t
  let g₂₁ := ∫ t in (0 : ℝ)..t_f, e₂ t * e₁ t; let g₂₂ := ∫ t in (0 : ℝ)..t_f, e₂ t * e₂ t
  have hsym : g₂₁ = g₁₂ := intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  have hquad (c₁ c₂ : ℝ) : c₁ * (g₁₁ * c₁ + g₁₂ * c₂) + c₂ * (g₂₁ * c₁ + g₂₂ * c₂) =
      ∫ t in (0 : ℝ)..t_f, (c₁ * e₁ t + c₂ * e₂ t) ^ 2 := by
    have hcongr : ∫ t in (0 : ℝ)..t_f, (c₁ * e₁ t + c₂ * e₂ t) ^ 2 =
        ∫ t in (0 : ℝ)..t_f, c₁ ^ 2 * (e₁ t * e₁ t) + 2 * c₁ * c₂ * (e₁ t * e₂ t) +
          c₂ ^ 2 * (e₂ t * e₂ t) := intervalIntegral.integral_congr fun t _ ↦ by ring
    have hi (f g : ℝ → ℝ) (hf : IsL2Control t_f f) (hg : IsL2Control t_f g) :
        IntervalIntegrable (fun t ↦ f t * g t) volume 0 t_f :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr (hf.mul_integrableOn hg)
    rw [hcongr, intervalIntegral.integral_add (((hi e₁ e₁ he₁_l2 he₁_l2).const_mul _).add
        ((hi e₁ e₂ he₁_l2 he₂_l2).const_mul _)) ((hi e₂ e₂ he₂_l2 he₂_l2).const_mul _),
      intervalIntegral.integral_add ((hi e₁ e₁ he₁_l2 he₁_l2).const_mul _)
        ((hi e₁ e₂ he₁_l2 he₂_l2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    change _ = c₁ ^ 2 * g₁₁ + 2 * c₁ * c₂ * g₁₂ + c₂ ^ 2 * g₂₂
    rw [hsym]; ring
  have hg22_pos : 0 < g₂₂ := by
    simpa [g₂₂, e₂, sq] using
      gram_pos_def_of_not_ae_zero t_f x₀ y₀ θ₀ htf hu hne (c₁ := 0) (c₂ := 1) (by norm_num)
  let det := g₁₁ * g₂₂ - g₁₂ * g₂₁
  have hdet_pos : 0 < det := by
    have hpos := gram_pos_def_of_not_ae_zero t_f x₀ y₀ θ₀ htf hu hne
      (c₁ := g₂₂) (c₂ := -g₁₂) (by positivity)
    rw [← hquad g₂₂ (-g₁₂), hsym] at hpos
    have hid : g₂₂ * (g₁₁ * g₂₂ + g₁₂ * -g₁₂) + -g₁₂ * (g₁₂ * g₂₂ + g₂₂ * -g₁₂) =
        g₂₂ * det := by simp only [det, hsym]; ring
    rw [hid] at hpos; exact pos_of_mul_pos_right hpos hg22_pos.le
  let G_inv := mat2 (g₂₂ / det) (-g₁₂ / det) (-g₂₁ / det) (g₁₁ / det)
  have h1 : G ∘L G_inv = .id ℝ (ℝ × ℝ) := by
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
    ext <;> simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, G, gramMat,
      G_inv, mat2_apply] <;> field_simp [hdet_pos.ne'] <;> simp only [det, g₁₁, g₁₂, g₂₁, g₂₂] <;>
      ring
  have h2 : G_inv ∘L G = .id ℝ (ℝ × ℝ) := by
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
    ext <;> simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, G, gramMat,
      G_inv, mat2_apply] <;> field_simp [hdet_pos.ne'] <;> simp only [det, g₁₁, g₁₂, g₂₁, g₂₂] <;>
      ring
  exact ⟨G_inv, ContinuousLinearMap.IsInvertible.of_inverse h1 h2, h1, h2⟩

/-! ### Implicit Function Theorem Perturbation and Local Optimality -/

private noncomputable def pertCtrl (u w e₁ e₂ : ℝ → ℝ) (z : ℝ × (ℝ × ℝ)) (t : ℝ) : ℝ :=
  u t + z.1 * w t + z.2.1 * e₁ t + z.2.2 * e₂ t

private lemma hasStrictFDerivAt_terminalPos {t_f x₀ y₀ θ₀ : ℝ} (htf : 0 < t_f)
    {u w : ℝ → ℝ} (hu : IsL2Control t_f u) (hw : IsL2Control t_f w)
    (hx_tf : posXOf x₀ θ₀ u t_f = 0) (hy_tf : posYOf y₀ θ₀ u t_f = 0) :
    let e₁ := posYOf y₀ θ₀ u; let e₂ := fun t ↦ -posXOf x₀ θ₀ u t
    let Φ (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
      (posXOf x₀ θ₀ (pertCtrl u w e₁ e₂ z) t_f, posYOf y₀ θ₀ (pertCtrl u w e₁ e₂ z) t_f)
    let L_w : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.smulRight (.id ℝ ℝ)
      (∫ t in (0 : ℝ)..t_f, w t * e₁ t, ∫ t in (0 : ℝ)..t_f, w t * e₂ t)
    HasStrictFDerivAt Φ (L_w.coprod (gramMat t_f e₁ e₂)) (0, (0, 0)) := by
  intro e₁ e₂ Φ L_w
  let G := gramMat t_f e₁ e₂
  have he₁_l2 : IsL2Control t_f e₁ :=
    isL2Control_of_continuousOn (continuousOn_posYOf htf.le y₀ θ₀ hu)
  have he₂_l2 : IsL2Control t_f e₂ :=
    isL2Control_of_continuousOn (continuousOn_posXOf htf.le x₀ θ₀ hu).neg
  let Δ (z : ℝ × (ℝ × ℝ)) (s : ℝ) : ℝ :=
    ∫ r in (0 : ℝ)..s, z.1 * w r + z.2.1 * e₁ r + z.2.2 * e₂ r
  have hδ_int (z : ℝ × (ℝ × ℝ)) {s : ℝ} (hs : s ∈ Icc 0 t_f) :=
    (((hw.intervalIntegrable (left_mem_Icc.mpr htf.le) hs).const_mul z.1).add
      ((he₁_l2.intervalIntegrable (left_mem_Icc.mpr htf.le) hs).const_mul z.2.1)).add
      ((he₂_l2.intervalIntegrable (left_mem_Icc.mpr htf.le) hs).const_mul z.2.2)
  have hΔ_eq (z : ℝ × (ℝ × ℝ)) {s : ℝ} (hs : s ∈ Icc 0 t_f) :
      headingOf θ₀ (pertCtrl u w e₁ e₂ z) s = headingOf θ₀ u s + Δ z s := by
    have hcongr : ∫ r in (0 : ℝ)..s, pertCtrl u w e₁ e₂ z r =
        ∫ r in (0 : ℝ)..s, u r + (z.1 * w r + z.2.1 * e₁ r + z.2.2 * e₂ r) :=
      intervalIntegral.integral_congr fun r _ ↦ by simp only [pertCtrl]; ring
    simp only [headingOf_def, Δ]
    rw [hcongr, intervalIntegral.integral_add
      (hu.intervalIntegrable (left_mem_Icc.mpr htf.le) hs) (hδ_int z hs)]; ring
  have hΔ_sub (z₁ z₂ : ℝ × (ℝ × ℝ)) {s : ℝ} (hs : s ∈ Icc 0 t_f) :
      Δ z₁ s - Δ z₂ s = Δ (z₁ - z₂) s := by
    simp only [Δ, ← intervalIntegral.integral_sub (hδ_int z₁ hs) (hδ_int z₂ hs)]
    exact intervalIntegral.integral_congr fun r _ ↦ by simp only [Prod.fst_sub, Prod.snd_sub]; ring
  let M : ℝ := (∫ r in (0 : ℝ)..t_f, |w r|) + (∫ r in (0 : ℝ)..t_f, |e₁ r|) +
    (∫ r in (0 : ℝ)..t_f, |e₂ r|)
  have hΔ_bound (z : ℝ × (ℝ × ℝ)) {s : ℝ} (hs : s ∈ Icc 0 t_f) : |Δ z s| ≤ M * ‖z‖ := by
    have hwi := hw.intervalIntegrable (left_mem_Icc.mpr htf.le) hs
    have he1i := he₁_l2.intervalIntegrable (left_mem_Icc.mpr htf.le) hs
    have he2i := he₂_l2.intervalIntegrable (left_mem_Icc.mpr htf.le) hs
    have hlin : Δ z s = z.1 * (∫ r in (0 : ℝ)..s, w r) + z.2.1 * (∫ r in (0 : ℝ)..s, e₁ r) +
        z.2.2 * (∫ r in (0 : ℝ)..s, e₂ r) := by
      simp only [Δ, intervalIntegral.integral_add ((hwi.const_mul _).add (he1i.const_mul _))
        (he2i.const_mul _), intervalIntegral.integral_add (hwi.const_mul _) (he1i.const_mul _),
        intervalIntegral.integral_const_mul]
    have h_term {g : ℝ → ℝ} (hg : IsL2Control t_f g) {c : ℝ} (hc : |c| ≤ ‖z‖) :
        |c * ∫ r in (0 : ℝ)..s, g r| ≤ ‖z‖ * ∫ r in (0 : ℝ)..t_f, |g r| := by
      have h_abs := (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
        (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (ae_of_all _ fun _ ↦
          abs_nonneg _) ((intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr
            hg.integrableOn.abs))
      rw [abs_mul]; exact mul_le_mul hc h_abs (abs_nonneg _) (norm_nonneg z)
    rw [hlin]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ((add_le_add
      (add_le_add (h_term hw (by simpa only [Real.norm_eq_abs] using norm_fst_le z))
        (h_term he₁_l2 (by simpa only [Real.norm_eq_abs] using
          (norm_fst_le z.2).trans (norm_snd_le z))))
      (h_term he₂_l2 (by simpa only [Real.norm_eq_abs] using
        (norm_snd_le z.2).trans (norm_snd_le z)))).trans_eq (by simp only [M]; ring))
  have hD_ibp (z : ℝ × (ℝ × ℝ)) : (L_w.coprod G) z =
      (∫ s in (0 : ℝ)..t_f, -Real.sin (headingOf θ₀ u s) * Δ z s,
        ∫ s in (0 : ℝ)..t_f, Real.cos (headingOf θ₀ u s) * Δ z s) := by
    let δ : ℝ → ℝ := fun t ↦ z.1 * w t + z.2.1 * e₁ t + z.2.2 * e₂ t
    have hδ_l2 : IsL2Control t_f δ :=
      ((hw.smul z.1).add (he₁_l2.smul z.2.1)).add (he₂_l2.smul z.2.2)
    have h_l1 : ∫ t in (0 : ℝ)..t_f, δ t * e₁ t =
        ∫ s in (0 : ℝ)..t_f, -Real.sin (headingOf θ₀ u s) * Δ z s :=
      integral_mul_eq_neg_integral_deriv_mul_prim htf hy_tf
        (Real.continuous_sin.comp_continuousOn (continuousOn_headingOf htf.le θ₀ hu))
        (fun t ht ↦ posYOf_hasDerivWithinAt htf y₀ θ₀ hu ht)
        (fun t ht ↦ posYOf_hasDerivAt htf y₀ θ₀ hu ht) hδ_l2
    have h_l2 : ∫ t in (0 : ℝ)..t_f, δ t * e₂ t =
        ∫ s in (0 : ℝ)..t_f, Real.cos (headingOf θ₀ u s) * Δ z s := by
      simpa only [neg_neg] using integral_mul_eq_neg_integral_deriv_mul_prim htf (f := e₂)
        (f' := fun t ↦ -Real.cos (headingOf θ₀ u t)) (by simp [e₂, hx_tf])
        (Real.continuous_cos.comp_continuousOn (continuousOn_headingOf htf.le θ₀ hu)).neg
        (fun t ht ↦ (posXOf_hasDerivWithinAt htf x₀ θ₀ hu ht).neg)
        (fun t ht ↦ (posXOf_hasDerivAt htf x₀ θ₀ hu ht).neg) hδ_l2
    have hsym : ∫ t in (0 : ℝ)..t_f, e₂ t * e₁ t = ∫ t in (0 : ℝ)..t_f, e₁ t * e₂ t :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    have hδ1 := integral_lincomb3_mul htf.le hw he₁_l2 he₂_l2 he₁_l2 z.1 z.2.1 z.2.2
    have hδ2 := integral_lincomb3_mul htf.le hw he₁_l2 he₂_l2 he₂_l2 z.1 z.2.1 z.2.2
    have heq : (L_w.coprod G z) =
        (∫ t in (0 : ℝ)..t_f, δ t * e₁ t, ∫ t in (0 : ℝ)..t_f, δ t * e₂ t) := by
      rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply]
      dsimp only [G, gramMat, δ]; rw [mat2_apply]
      ext
      · rw [hδ1]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hsym]; ring
      · rw [hδ2]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hsym]; ring
    rw [heq, h_l1, h_l2]
  have h_quad (z₁ z₂ : ℝ × (ℝ × ℝ)) :
      ‖Φ z₁ - Φ z₂ - (L_w.coprod G) (z₁ - z₂)‖ ≤
        (t_f * M ^ 2) * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ := by
    have huz (z : ℝ × (ℝ × ℝ)) : IsL2Control t_f (pertCtrl u w e₁ e₂ z) :=
      ((hu.add (hw.smul z.1)).add (he₁_l2.smul z.2.1)).add (he₂_l2.smul z.2.2)
    have hΔ_cont (z : ℝ × (ℝ × ℝ)) : ContinuousOn (Δ z) (Icc 0 t_f) := by
      have h_int := (((hw.smul z.1).add (he₁_l2.smul z.2.1)).add
        (he₂_l2.smul z.2.2)).intervalIntegrable (left_mem_Icc.mpr htf.le)
        (right_mem_Icc.mpr htf.le)
      have hprim := intervalIntegral.continuousOn_primitive_interval' h_int left_mem_uIcc
      rwa [uIcc_of_le htf.le] at hprim
    have hθ_cont := continuousOn_headingOf htf.le θ₀ hu
    have h_int_bound {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 t_f))
        (hg_le : ∀ s ∈ Icc 0 t_f, |g s| ≤ (|Δ z₁ s| + |Δ z₂ s|) * |Δ z₁ s - Δ z₂ s|) :
        |∫ s in (0 : ℝ)..t_f, g s| ≤ (t_f * M ^ 2) * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ := by
      refine (intervalIntegral.abs_integral_le_integral_abs htf.le).trans ?_
      have hle (s : ℝ) (hs : s ∈ Icc 0 t_f) :
          |g s| ≤ M ^ 2 * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ := (hg_le s hs).trans <| by
        rw [hΔ_sub z₁ z₂ hs]
        have hb1 := hΔ_bound z₁ hs; have hb2 := hΔ_bound z₂ hs; have hb3 := hΔ_bound (z₁ - z₂) hs
        exact (mul_le_mul (add_le_add hb1 hb2) hb3 (abs_nonneg _)
          (add_nonneg ((abs_nonneg _).trans hb1) ((abs_nonneg _).trans hb2))).trans_eq (by ring)
      have hmono := intervalIntegral.integral_mono_on htf.le
        (hg_cont.abs.intervalIntegrable_of_Icc htf.le)
        (intervalIntegrable_const (c := M ^ 2 * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖) (μ := volume)) hle
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      exact hmono.trans_eq (by ring)
    have h1 : |(Φ z₁ - Φ z₂ - (L_w.coprod G) (z₁ - z₂)).1| ≤
        (t_f * M ^ 2) * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ := by
      have hcos_int (z : ℝ × (ℝ × ℝ)) : IntervalIntegrable
          (fun s ↦ Real.cos (headingOf θ₀ (pertCtrl u w e₁ e₂ z) s)) volume 0 t_f :=
        (Real.continuous_cos.comp_continuousOn
          (continuousOn_headingOf htf.le θ₀ (huz z))).intervalIntegrable_of_Icc htf.le
      have hs_sin_int : IntervalIntegrable
          (fun s ↦ -Real.sin (headingOf θ₀ u s) * Δ (z₁ - z₂) s) volume 0 t_f :=
        (((Real.continuous_sin.comp_continuousOn hθ_cont).neg).mul
          (hΔ_cont (z₁ - z₂))).intervalIntegrable_of_Icc htf.le
      have hsub : (Φ z₁ - Φ z₂ - (L_w.coprod G) (z₁ - z₂)).1 =
          ∫ s in (0 : ℝ)..t_f, (Real.cos (headingOf θ₀ u s + Δ z₁ s) -
            Real.cos (headingOf θ₀ u s + Δ z₂ s) +
            (Δ z₁ s - Δ z₂ s) * Real.sin (headingOf θ₀ u s)) := by
        simp only [Φ, posXOf_def, Prod.fst_sub, hD_ibp, add_sub_add_left_eq_sub]
        rw [← intervalIntegral.integral_sub (hcos_int z₁) (hcos_int z₂),
          ← intervalIntegral.integral_sub ((hcos_int z₁).sub (hcos_int z₂)) hs_sin_int]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le htf.le] at hs; rw [hΔ_eq z₁ hs, hΔ_eq z₂ hs, ← hΔ_sub z₁ z₂ hs]; ring
      rw [hsub]
      exact h_int_bound (((Real.continuous_cos.comp_continuousOn (hθ_cont.add (hΔ_cont z₁))).sub
          (Real.continuous_cos.comp_continuousOn (hθ_cont.add (hΔ_cont z₂)))).add
          (((hΔ_cont z₁).sub (hΔ_cont z₂)).mul (Real.continuous_sin.comp_continuousOn hθ_cont)))
        fun s _ ↦ abs_cos_add_sub_cos_add_le _ _ _
    have h2 : |(Φ z₁ - Φ z₂ - (L_w.coprod G) (z₁ - z₂)).2| ≤
        (t_f * M ^ 2) * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ := by
      have hsin_int (z : ℝ × (ℝ × ℝ)) : IntervalIntegrable
          (fun s ↦ Real.sin (headingOf θ₀ (pertCtrl u w e₁ e₂ z) s)) volume 0 t_f :=
        (Real.continuous_sin.comp_continuousOn
          (continuousOn_headingOf htf.le θ₀ (huz z))).intervalIntegrable_of_Icc htf.le
      have hs_cos_int : IntervalIntegrable
          (fun s ↦ Real.cos (headingOf θ₀ u s) * Δ (z₁ - z₂) s) volume 0 t_f :=
        ((Real.continuous_cos.comp_continuousOn hθ_cont).mul
          (hΔ_cont (z₁ - z₂))).intervalIntegrable_of_Icc htf.le
      have hsub : (Φ z₁ - Φ z₂ - (L_w.coprod G) (z₁ - z₂)).2 =
          ∫ s in (0 : ℝ)..t_f, (Real.sin (headingOf θ₀ u s + Δ z₁ s) -
            Real.sin (headingOf θ₀ u s + Δ z₂ s) -
            (Δ z₁ s - Δ z₂ s) * Real.cos (headingOf θ₀ u s)) := by
        simp only [Φ, posYOf_def, Prod.snd_sub, hD_ibp, add_sub_add_left_eq_sub]
        rw [← intervalIntegral.integral_sub (hsin_int z₁) (hsin_int z₂),
          ← intervalIntegral.integral_sub ((hsin_int z₁).sub (hsin_int z₂)) hs_cos_int]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le htf.le] at hs; rw [hΔ_eq z₁ hs, hΔ_eq z₂ hs, ← hΔ_sub z₁ z₂ hs]; ring
      rw [hsub]
      exact h_int_bound (((Real.continuous_sin.comp_continuousOn (hθ_cont.add (hΔ_cont z₁))).sub
          (Real.continuous_sin.comp_continuousOn (hθ_cont.add (hΔ_cont z₂)))).sub
          (((hΔ_cont z₁).sub (hΔ_cont z₂)).mul (Real.continuous_cos.comp_continuousOn hθ_cont)))
        fun s _ ↦ abs_sin_add_sub_sin_add_le _ _ _
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le h1 h2
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := t_f * M ^ 2 + 1; have hC : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C); have hδ : 0 < δ := by positivity
  refine Eventually.mono (prod_mem_nhds (Metric.ball_mem_nhds 0 hδ)
      (Metric.ball_mem_nhds 0 hδ)) fun p hp ↦ ?_
  have hle : t_f * M ^ 2 * (‖p.1‖ + ‖p.2‖) ≤ ε := by
    have hp1 : ‖p.1‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
    have hp2 : ‖p.2‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hp.2
    calc t_f * M ^ 2 * (‖p.1‖ + ‖p.2‖) ≤ C * (‖p.1‖ + ‖p.2‖) := by gcongr; linarith
      _ ≤ C * (δ + δ) := by gcongr
      _ = ε := by simp only [δ]; field_simp [hC.ne']; ring
  exact (h_quad p.1 p.2).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private lemma integral_u_mul_eq_zero_of_orthog {t_f x₀ y₀ θ₀ : ℝ}
    {u w : ℝ → ℝ} (hu : IsOptimalControl t_f x₀ y₀ θ₀ u)
    (hne : ¬ u =ᵐ[volume.restrict (Icc 0 t_f)] 0) (hw : IsL2Control t_f w)
    (hw₁ : ∫ t in (0 : ℝ)..t_f, w t * posYOf y₀ θ₀ u t = 0)
    (hw₂ : ∫ t in (0 : ℝ)..t_f, w t * (-posXOf x₀ θ₀ u t) = 0) :
    ∫ t in (0 : ℝ)..t_f, u t * w t = 0 := by
  have htf := hu.feasible.pos; have huL2 := hu.feasible.l2
  have hx_tf := hu.feasible.posX; have hy_tf := hu.feasible.posY
  let e₁ := posYOf y₀ θ₀ u; let e₂ := fun t ↦ -posXOf x₀ θ₀ u t
  let Φ (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
    (posXOf x₀ θ₀ (pertCtrl u w e₁ e₂ z) t_f, posYOf y₀ θ₀ (pertCtrl u w e₁ e₂ z) t_f)
  let L_w : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.smulRight (.id ℝ ℝ)
    (∫ t in (0 : ℝ)..t_f, w t * e₁ t, ∫ t in (0 : ℝ)..t_f, w t * e₂ t)
  let G := gramMat t_f e₁ e₂
  have hΦ : HasStrictFDerivAt Φ (L_w.coprod G) (0, (0, 0)) :=
    hasStrictFDerivAt_terminalPos htf huL2 hw hx_tf hy_tf
  obtain ⟨_, hG_inv, _, _⟩ := gramMat_invertible t_f x₀ y₀ θ₀ htf huL2 hne
  have hD_inv : ((L_w.coprod G) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    simpa using hG_inv
  let c : ℝ → ℝ × ℝ := hΦ.implicitFunctionOfProdDomain hD_inv
  have hc0 : c 0 = (0, 0) :=
    (hΦ.eventually_apply_eq_iff_implicitFunctionOfProdDomain hD_inv).self_of_nhds.mp rfl
  have hc_deriv_strict := hΦ.hasStrictFDerivAt_implicitFunctionOfProdDomain hD_inv
  have hLw0 : L_w = 0 := by
    apply ContinuousLinearMap.ext; intro x
    have h1 : ∫ t in (0 : ℝ)..t_f, w t * e₁ t = 0 := hw₁
    have h2 : ∫ t in (0 : ℝ)..t_f, w t * e₂ t = 0 := hw₂
    simp [L_w, h1, h2]
  rw [show (L_w.coprod G) ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ) = 0 by simp [hLw0],
    ContinuousLinearMap.comp_zero] at hc_deriv_strict
  have hc_deriv := hc_deriv_strict.hasStrictDerivAt.hasDerivAt
  have he₁_l2 : IsL2Control t_f e₁ :=
    isL2Control_of_continuousOn (continuousOn_posYOf htf.le y₀ θ₀ huL2)
  have he₂_l2 : IsL2Control t_f e₂ :=
    isL2Control_of_continuousOn (continuousOn_posXOf htf.le x₀ θ₀ huL2).neg
  have hΦ0 : Φ (0, (0, 0)) = (0, 0) := by
    have hu0 : pertCtrl u w e₁ e₂ (0, (0, 0)) = u := by ext t; simp [pertCtrl]
    simp [Φ, hu0, hx_tf, hy_tf]
  have h_feas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      IsFeasibleControl t_f x₀ y₀ θ₀ (pertCtrl u w e₁ e₂ (ε, c ε)) := by
    filter_upwards [hΦ.eventually_apply_implicitFunctionOfProdDomain hD_inv] with ε hε
    rw [hΦ0] at hε
    refine isFeasibleControl_mk htf ?_ (congrArg Prod.fst hε) (congrArg Prod.snd hε)
    exact ((huL2.add (hw.smul ε)).add (he₁_l2.smul (c ε).1)).add (he₂_l2.smul (c ε).2)
  let φ : ℝ → ℝ := fun ε ↦ controlEffort t_f (pertCtrl u w e₁ e₂ (ε, c ε))
  have hmin : IsLocalMin φ 0 := Filter.Eventually.mono h_feas fun ε hε ↦ by
    have h0 : pertCtrl u w e₁ e₂ (0, c 0) = u := by ext t; simp [pertCtrl, hc0]
    simpa [φ, h0] using hu.effort_le hε
  let c₁ : ℝ → ℝ := fun ε ↦ (c ε).1; let c₂ : ℝ → ℝ := fun ε ↦ (c ε).2
  have hc₁_0 : c₁ 0 = 0 := by simp [c₁, hc0]
  have hc₂_0 : c₂ 0 = 0 := by simp [c₂, hc0]
  have hc₁_deriv : HasDerivAt c₁ 0 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0
      hc_deriv.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
  have hc₂_deriv : HasDerivAt c₂ 0 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp 0
      hc_deriv.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
  let intMul (f g : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..t_f, f t * g t
  let q (f : ℝ → ℝ) (ε : ℝ) : ℝ :=
    ε * intMul w f + c₁ ε * intMul e₁ f + c₂ ε * intMul e₂ f
  have hφ_eq (ε : ℝ) : φ ε = controlEffort t_f u + q u ε +
      (1 / 2 : ℝ) * (ε * q w ε + c₁ ε * q e₁ ε + c₂ ε * q e₂ ε) := by
    let δ : ℝ → ℝ := fun t ↦ ε * w t + c₁ ε * e₁ t + c₂ ε * e₂ t
    have hδ_l2 : IsL2Control t_f δ :=
      ((hw.smul ε).add (he₁_l2.smul (c₁ ε))).add (he₂_l2.smul (c₂ ε))
    have hi_mul {f : ℝ → ℝ} (hf : IsL2Control t_f f) :
        IntervalIntegrable (fun t ↦ δ t * f t) volume 0 t_f :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr (hδ_l2.mul_integrableOn hf)
    have h_u2 := (huL2.intervalIntegrable_sq (left_mem_Icc.mpr htf.le)
      (right_mem_Icc.mpr htf.le)).const_mul (1 / 2 : ℝ)
    have h_quad_i := ((((hi_mul hw).const_mul ε).add ((hi_mul he₁_l2).const_mul (c₁ ε))).add
      ((hi_mul he₂_l2).const_mul (c₂ ε))).const_mul (1 / 2 : ℝ)
    have hcongr : ∫ t in (0 : ℝ)..t_f, (1 / 2 : ℝ) * (pertCtrl u w e₁ e₂ (ε, c ε) t) ^ 2 =
        ∫ t in (0 : ℝ)..t_f, ((1 / 2 : ℝ) * (u t) ^ 2 + δ t * u t) +
          (1 / 2 : ℝ) * (ε * (δ t * w t) + c₁ ε * (δ t * e₁ t) + c₂ ε * (δ t * e₂ t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by simp only [pertCtrl, δ, c₁, c₂]; ring
    dsimp only [φ]
    rw [controlEffort_def (u := pertCtrl u w e₁ e₂ (ε, c ε)), hcongr,
      intervalIntegral.integral_add (h_u2.add (hi_mul huL2)) h_quad_i,
      intervalIntegral.integral_add h_u2 (hi_mul huL2), ← controlEffort_def (t_f := t_f) (u := u),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (((hi_mul hw).const_mul ε).add
        ((hi_mul he₁_l2).const_mul (c₁ ε))) ((hi_mul he₂_l2).const_mul (c₂ ε)),
      intervalIntegral.integral_add ((hi_mul hw).const_mul ε) ((hi_mul he₁_l2).const_mul (c₁ ε)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hq_eq {f : ℝ → ℝ} (hf : IsL2Control t_f f) :
        ∫ t in (0 : ℝ)..t_f, δ t * f t = q f ε :=
      integral_lincomb3_mul htf.le hw he₁_l2 he₂_l2 hf ε (c₁ ε) (c₂ ε)
    rw [hq_eq huL2, hq_eq hw, hq_eq he₁_l2, hq_eq he₂_l2]
  have hid0 : HasDerivAt (fun ε : ℝ ↦ ε) 1 0 := hasDerivAt_id 0
  have hq0 (f : ℝ → ℝ) : q f 0 = 0 := by simp [q, hc₁_0, hc₂_0]
  have hq_deriv (f : ℝ → ℝ) : HasDerivAt (q f) (intMul w f) 0 :=
    (((hid0.mul_const (intMul w f)).fun_add (hc₁_deriv.mul_const (intMul e₁ f))).fun_add
      (hc₂_deriv.mul_const (intMul e₂ f))).congr_deriv (by ring)
  have hprod0 {a b : ℝ → ℝ} {da db : ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
      (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0) :
      HasDerivAt (fun ε ↦ a ε * b ε) 0 0 := by
    simpa only [ha0, hb0, mul_zero, zero_mul, add_zero] using ha.fun_mul hb
  have hrem_deriv : HasDerivAt
      (fun ε ↦ (1 / 2 : ℝ) * (ε * q w ε + c₁ ε * q e₁ ε + c₂ ε * q e₂ ε)) 0 0 :=
    ((((hprod0 rfl (hq0 w) hid0 (hq_deriv w)).fun_add
      (hprod0 hc₁_0 (hq0 e₁) hc₁_deriv (hq_deriv e₁))).fun_add
      (hprod0 hc₂_0 (hq0 e₂) hc₂_deriv (hq_deriv e₂))).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  have hφ_deriv : HasDerivAt φ (intMul w u) 0 :=
    ((((hasDerivAt_const 0 (controlEffort t_f u)).fun_add (hq_deriv u)).fun_add
      hrem_deriv).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall hφ_eq)
  have hwu0 := hmin.hasDerivAt_eq_zero hφ_deriv
  rwa [show intMul w u = ∫ t in (0 : ℝ)..t_f, u t * w t from
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _] at hwu0

/-! ### Unconditional Pontryagin Maximum Principle (Main Theorems) -/

/-- Unconditional Pontryagin Maximum Principle (a.e. form): every optimal control `u` for
Problem 1 admits constant costates `(p_x, p_y)` such that
`u(t) = p_x y(t) - p_y x(t)` for a.e. `t ∈ [0, t_f]`. -/
theorem isOptimalControl_implies_ae_extremal {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsOptimalControl t_f x₀ y₀ θ₀ u) :
    ∃ p_x p_y : ℝ,
      u =ᵐ[volume.restrict (Icc 0 t_f)]
        fun t ↦ p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t := by
  by_cases h0 : u =ᵐ[volume.restrict (Icc 0 t_f)] 0
  · refine ⟨0, 0, ?_⟩; filter_upwards [h0] with t ht; simp [ht]
  · have htf := hu.feasible.pos; have huL2 := hu.feasible.l2
    let e₁ := posYOf y₀ θ₀ u; let e₂ := fun t ↦ -posXOf x₀ θ₀ u t
    have he₁_l2 : IsL2Control t_f e₁ :=
      isL2Control_of_continuousOn (continuousOn_posYOf htf.le y₀ θ₀ huL2)
    have he₂_l2 : IsL2Control t_f e₂ :=
      isL2Control_of_continuousOn (continuousOn_posXOf htf.le x₀ θ₀ huL2).neg
    obtain ⟨G_inv, _, hG_right, _⟩ := gramMat_invertible t_f x₀ y₀ θ₀ htf huL2 h0
    let b : ℝ × ℝ := (∫ t in (0 : ℝ)..t_f, u t * e₁ t, ∫ t in (0 : ℝ)..t_f, u t * e₂ t)
    let p : ℝ × ℝ := G_inv b; let p_x : ℝ := p.1; let p_y : ℝ := p.2
    let w : ℝ → ℝ := fun t ↦ u t - p_x * e₁ t - p_y * e₂ t
    have hw_l2 : IsL2Control t_f w := ((huL2.sub (he₁_l2.smul p_x)).sub (he₂_l2.smul p_y))
    have hsym : ∫ t in (0 : ℝ)..t_f, e₂ t * e₁ t = ∫ t in (0 : ℝ)..t_f, e₁ t * e₂ t :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    have hGp : (∫ t in (0 : ℝ)..t_f, e₁ t * e₁ t) * p_x +
          (∫ t in (0 : ℝ)..t_f, e₁ t * e₂ t) * p_y = ∫ t in (0 : ℝ)..t_f, u t * e₁ t ∧
        (∫ t in (0 : ℝ)..t_f, e₁ t * e₂ t) * p_x +
          (∫ t in (0 : ℝ)..t_f, e₂ t * e₂ t) * p_y = ∫ t in (0 : ℝ)..t_f, u t * e₂ t := by
      have hcomp := congrFun (congrArg DFunLike.coe hG_right) b
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, gramMat] at hcomp
      change mat2 _ _ _ _ (p_x, p_y) = b at hcomp
      rw [mat2_apply, hsym] at hcomp; exact Prod.ext_iff.mp hcomp
    have hw_comb : w = fun t ↦ 1 * u t + (-p_x) * e₁ t + (-p_y) * e₂ t := by
      ext t; simp only [w]; ring
    have hw₁ : ∫ t in (0 : ℝ)..t_f, w t * e₁ t = 0 := by
      rw [hw_comb, integral_lincomb3_mul htf.le huL2 he₁_l2 he₂_l2 he₁_l2 1 (-p_x) (-p_y), hsym]
      linear_combination -hGp.1
    have hw₂ : ∫ t in (0 : ℝ)..t_f, w t * e₂ t = 0 := by
      rw [hw_comb, integral_lincomb3_mul htf.le huL2 he₁_l2 he₂_l2 he₂_l2 1 (-p_x) (-p_y)]
      linear_combination -hGp.2
    have huw : ∫ t in (0 : ℝ)..t_f, u t * w t = 0 :=
      integral_u_mul_eq_zero_of_orthog hu h0 hw_l2 hw₁ hw₂
    have hw_sq : ∫ t in (0 : ℝ)..t_f, (w t) ^ 2 = 0 := by
      have hcongr : ∫ t in (0 : ℝ)..t_f, (w t) ^ 2 =
          ∫ t in (0 : ℝ)..t_f, (1 * u t + (-p_x) * e₁ t + (-p_y) * e₂ t) * w t :=
        intervalIntegral.integral_congr fun t _ ↦ by simp only [w]; ring
      rw [hcongr, integral_lincomb3_mul htf.le huL2 he₁_l2 he₂_l2 hw_l2 1 (-p_x) (-p_y),
        huw, show ∫ t in (0 : ℝ)..t_f, e₁ t * w t = 0 by simpa only [mul_comm] using hw₁,
        show ∫ t in (0 : ℝ)..t_f, e₂ t * w t = 0 by simpa only [mul_comm] using hw₂]
      ring
    have hw_sq_ae : (fun t ↦ (w t) ^ 2) =ᵐ[volume.restrict (Ioc 0 t_f)] 0 := by
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 t_f)] fun t ↦ (w t) ^ 2 := by
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        exact ae_of_all _ fun t _ ↦ sq_nonneg _
      exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae htf.le hnn
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le htf.le).mpr
          (hw_l2.integrableOn_sq.mono_set Ioc_subset_Icc_self))).mp hw_sq
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hw_sq_ae
    refine ⟨p_x, p_y, ?_⟩
    filter_upwards [hw_sq_ae] with t ht
    have hwt : w t = 0 := sq_eq_zero_iff.mp ht
    simp only [w, e₁, e₂] at hwt; linarith

/-- Unconditional Pontryagin Maximum Principle (continuous extremal representative): every
optimal control `u` for Problem 1 admits constant costates `(p_x, p_y)` whose induced
continuous feedback `u_ext(t) = p_x y(t) - p_y x(t)` is an extremal, is optimal, and equals `u`
almost everywhere on `[0, t_f]`. -/
theorem isOptimalControl_exists_extremal {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsOptimalControl t_f x₀ y₀ θ₀ u) :
    ∃ p_x p_y : ℝ,
      let u_ext : ℝ → ℝ := fun t ↦ p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t
      IsExtremal t_f x₀ y₀ θ₀ p_x p_y u_ext ∧
        IsOptimalControl t_f x₀ y₀ θ₀ u_ext ∧
        u =ᵐ[volume.restrict (Icc 0 t_f)] u_ext := by
  obtain ⟨p_x, p_y, hae⟩ := isOptimalControl_implies_ae_extremal hu
  let u_ext : ℝ → ℝ := fun t ↦ p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t
  have htf := hu.feasible.pos; have huL2 := hu.feasible.l2
  have hu_ext_cont : ContinuousOn u_ext (Icc 0 t_f) :=
    (continuousOn_const.mul (continuousOn_posYOf htf.le y₀ θ₀ huL2)).sub
      (continuousOn_const.mul (continuousOn_posXOf htf.le x₀ θ₀ huL2))
  have hx_eq (t : ℝ) (ht : t ∈ Icc 0 t_f) : posXOf x₀ θ₀ u_ext t = posXOf x₀ θ₀ u t :=
    posXOf_congr_ae hae.symm ht
  have hy_eq (t : ℝ) (ht : t ∈ Icc 0 t_f) : posYOf y₀ θ₀ u_ext t = posYOf y₀ θ₀ u t :=
    posYOf_congr_ae hae.symm ht
  have h_ext : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u_ext := isExtremal_mk htf hu_ext_cont
    (by rw [hx_eq t_f (right_mem_Icc.mpr htf.le)]; exact hu.feasible.posX)
    (by rw [hy_eq t_f (right_mem_Icc.mpr htf.le)]; exact hu.feasible.posY)
    (fun t ht ↦ by rw [hx_eq t ht, hy_eq t ht])
  exact ⟨p_x, p_y, h_ext, hu.congr_ae (isL2Control_of_continuousOn hu_ext_cont) hae, hae⟩

/-- Unconditional Pontryagin Maximum Principle for continuous optimal controls: any continuous
optimal control on `[0, t_f]` is itself an extremal for some constant costates `(p_x, p_y)`. -/
theorem isOptimalControl_continuous_implies_isExtremal {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 t_f)) (hu : IsOptimalControl t_f x₀ y₀ θ₀ u) :
    ∃ p_x p_y : ℝ, IsExtremal t_f x₀ y₀ θ₀ p_x p_y u := by
  obtain ⟨p_x, p_y, hext, _, hae⟩ := isOptimalControl_exists_extremal hu
  have htf := hu.feasible.pos
  have heq : Set.EqOn u (fun t ↦ p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t) (Icc 0 t_f) :=
    Measure.eqOn_Icc_of_ae_eq volume htf.ne hae hu_cont hext.cont
  exact ⟨p_x, p_y, isExtremal_mk htf hu_cont hu.feasible.posX hu.feasible.posY (fun t ht ↦ heq ht)⟩

end Papers.arxiv_2201_02021
