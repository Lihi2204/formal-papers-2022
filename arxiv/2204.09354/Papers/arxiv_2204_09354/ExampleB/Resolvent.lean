module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.ExitLaws
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2204_09354.Appendix
public import Papers.arxiv_2204_09354.ExampleB.Generator

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example B Resolvents: Inhomogeneous Kernel `h_λ`, Cramer System, and Generation

Formalizes the resolvent construction and Feller semigroup generation for Section 6.2
(, , `\eqref{exa2:4b}`, `\eqref{exa2:5}`, `konkusarchiv.tex`,
ll. 910–955) of Adam Bobrowski, *Concatenation of dishonest Feller processes, exit laws, and limit
theorems on graphs*, `arXiv:2204.09354`:

* Inhomogeneous Green's operator `exaBH` (`h_λ`) and its `C²` ODE/boundary properties
  `exaBH_calculus`.
* Bounded linear functionals `exaB1CLM` (`b_1`) and `exaB2CLM` (`b_2`), Cramer basis profiles
  `exaDet1C` and `exaDet2C`, and explicit Cramer-system solver `cramer_exp_profile`.
* Explicit resolvents `exaBResolvent` and `exaBConcatResolvent`, `LinearPMap.IsResolventAt`,
  `IsFellerGeneratorC`, `IsFellerResolvent`, unique Feller contraction semigroups, and the
  Cramer-determinant formula `exaBConcatResolvent_eq_cramer`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Semigroups
open scoped Topology

namespace Papers.arxiv_2204_09354

section ResolventsAndSemigroups

private def exaBHExt (r : ℝ) (hr : 0 < r) (lam : ℝ) (g : C(IntervalI r, ℝ)) (x : ℝ) : ℝ :=
  let s := √(2 * lam)
  (1 / s) *
    (Real.exp (-s * x) * (∫ y in (0 : ℝ)..x, Real.exp (s * y) * intervalExtend r hr g y) +
      Real.exp (s * x) * (∫ y in x..r, Real.exp (-s * y) * intervalExtend r hr g y))

private lemma exaBHExt_eq_integral {r : ℝ} (hr : 0 < r) (lam : ℝ)
    (g : C(IntervalI r, ℝ)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) r) :
    exaBHExt r hr lam g x =
      (1 / √(2 * lam)) * ∫ y in (0 : ℝ)..r,
        Real.exp (-√(2 * lam) * |x - y|) * intervalExtend r hr g y := by
  set s := √(2 * lam)
  have hint_fn : Continuous (fun y : ℝ ↦ Real.exp (-s * |x - y|) * intervalExtend r hr g y) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id).abs)).mul
      (continuous_intervalExtend r hr g)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hint_fn.intervalIntegrable (μ := volume) 0 x)
    (hint_fn.intervalIntegrable (μ := volume) x r)).symm
  have h1 : ∫ y in (0 : ℝ)..x, Real.exp (-s * |x - y|) * intervalExtend r hr g y =
      Real.exp (-s * x) * ∫ y in (0 : ℝ)..x, Real.exp (s * y) * intervalExtend r hr g y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2), ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : ∫ y in x..r, Real.exp (-s * |x - y|) * intervalExtend r hr g y =
      Real.exp (s * x) * ∫ y in x..r, Real.exp (-s * y) * intervalExtend r hr g y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hx.2] at hy
    rw [abs_of_nonpos (sub_nonpos.mpr hy.1), ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [exaBHExt, hsplit, h1, h2]

private lemma exaBHExt_derivs {r : ℝ} (hr : 0 < r) {lam : ℝ} (hlam : 0 < lam)
    (g : C(IntervalI r, ℝ)) :
    let s := √(2 * lam)
    let H' : ℝ → ℝ := fun x ↦
      -(Real.exp (-s * x) * (∫ y in (0 : ℝ)..x, Real.exp (s * y) * intervalExtend r hr g y)) +
        Real.exp (s * x) * (∫ y in x..r, Real.exp (-s * y) * intervalExtend r hr g y)
    let H'' : ℝ → ℝ := fun x ↦ 2 * lam * exaBHExt r hr lam g x - 2 * intervalExtend r hr g x
    (∀ x : ℝ, HasDerivAt (exaBHExt r hr lam g) (H' x) x) ∧
      (∀ x : ℝ, HasDerivAt H' (H'' x) x) ∧ Continuous H'' := by
  intro s H' H''
  have hpos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  have hc_pos : Continuous (fun y : ℝ ↦ Real.exp (s * y) * intervalExtend r hr g y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_intervalExtend r hr g)
  have hc_neg : Continuous (fun y : ℝ ↦ Real.exp (-s * y) * intervalExtend r hr g y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_intervalExtend r hr g)
  have hd_I1 : ∀ x : ℝ, HasDerivAt
      (fun u ↦ Real.exp (-s * u) *
        ∫ y in (0 : ℝ)..u, Real.exp (s * y) * intervalExtend r hr g y)
      (-s * (Real.exp (-s * x) *
        ∫ y in (0 : ℝ)..x, Real.exp (s * y) * intervalExtend r hr g y) +
        intervalExtend r hr g x) x := fun x ↦ by
    have he := (((hasDerivAt_id' x).const_mul (-s)).exp).congr_deriv
      (show Real.exp (-s * x) * (-s * 1) = -s * Real.exp (-s * x) by ring)
    have hi := intervalIntegral.integral_hasDerivAt_right (hc_pos.intervalIntegrable 0 x)
      (hc_pos.stronglyMeasurableAtFilter volume (𝓝 x)) hc_pos.continuousAt
    refine (he.mul hi).congr_deriv ?_
    have hexp : Real.exp (-s * x) * Real.exp (s * x) = 1 := by
      rw [← Real.exp_add, show -s * x + s * x = 0 by ring, Real.exp_zero]
    have hcancel : Real.exp (-s * x) * (Real.exp (s * x) * intervalExtend r hr g x) =
        intervalExtend r hr g x := by rw [← mul_assoc, hexp, one_mul]
    linarith
  have hd_I2 : ∀ x : ℝ, HasDerivAt
      (fun u ↦ Real.exp (s * u) * ∫ y in u..r, Real.exp (-s * y) * intervalExtend r hr g y)
      (s * (Real.exp (s * x) * ∫ y in x..r, Real.exp (-s * y) * intervalExtend r hr g y) -
        intervalExtend r hr g x) x := fun x ↦ by
    have he := (((hasDerivAt_id' x).const_mul s).exp).congr_deriv
      (show Real.exp (s * x) * (s * 1) = s * Real.exp (s * x) by ring)
    have hi := intervalIntegral.integral_hasDerivAt_left (hc_neg.intervalIntegrable x r)
      (hc_neg.stronglyMeasurableAtFilter volume (𝓝 x)) hc_neg.continuousAt
    refine (he.mul hi).congr_deriv ?_
    have hexp : Real.exp (s * x) * Real.exp (-s * x) = 1 := by
      rw [← Real.exp_add, show s * x + -s * x = 0 by ring, Real.exp_zero]
    have hcancel : Real.exp (s * x) * (-(Real.exp (-s * x) * intervalExtend r hr g x)) =
        -intervalExtend r hr g x := by rw [mul_neg, ← mul_assoc, hexp, one_mul]
    linarith
  have hd1 : ∀ x : ℝ, HasDerivAt (exaBHExt r hr lam g) (H' x) x := fun x ↦ by
    refine (((hd_I1 x).add (hd_I2 x)).const_mul (1 / s)).congr_deriv ?_
    dsimp [H']; field_simp [hpos.ne']; ring
  have hd2 : ∀ x : ℝ, HasDerivAt H' (H'' x) x := fun x ↦ by
    refine (((hd_I1 x).neg).add (hd_I2 x)).congr_deriv ?_
    dsimp only [H'', exaBHExt]
    have hmul : s = 2 * lam * (1 / √(2 * lam)) := by
      change s = (2 * lam) * (1 / s)
      rw [← hsq]; field_simp [hpos.ne']
    set I1 := Real.exp (-s * x) * ∫ y in (0 : ℝ)..x, Real.exp (s * y) * intervalExtend r hr g y
    set I2 := Real.exp (s * x) * ∫ y in x..r, Real.exp (-s * y) * intervalExtend r hr g y
    calc -(-s * I1 + intervalExtend r hr g x) + (s * I2 - intervalExtend r hr g x)
        = s * (I1 + I2) - 2 * intervalExtend r hr g x := by ring
      _ = (2 * lam * (1 / √(2 * lam))) * (I1 + I2) - 2 * intervalExtend r hr g x := by
          rw [hmul]
      _ = 2 * lam * ((1 / √(2 * lam)) * (I1 + I2)) - 2 * intervalExtend r hr g x := by ring
  exact ⟨hd1, hd2, (continuous_const.mul (Differentiable.continuous fun x ↦
    (hd1 x).differentiableAt)).sub (continuous_const.mul (continuous_intervalExtend r hr g))⟩

/-- Inhomogeneous resolvent kernel
`h_λ(g)(x) = (1 / √(2λ)) ∫_0^r exp(-√(2λ)|x - y|) g(y) dy`. -/
def exaBH (r : ℝ) (hr : 0 < r) (lam : ℝ) : C(IntervalI r, ℝ) →L[ℝ] C(IntervalI r, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun x ↦ (1 / √(2 * lam)) *
            ∫ y in (0 : ℝ)..r,
              Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g y,
          by
            by_cases hlam : 0 < lam
            · have heq : (fun x : IntervalI r ↦ (1 / √(2 * lam)) *
                  ∫ y in (0 : ℝ)..r, Real.exp (-√(2 * lam) * |(x : ℝ) - y|) *
                    intervalExtend r hr g y) =
                  fun x : IntervalI r ↦ exaBHExt r hr lam g (x : ℝ) :=
                funext fun x ↦ (exaBHExt_eq_integral hr lam g x.2).symm
              rw [heq]
              exact (Differentiable.continuous fun x ↦
                ((exaBHExt_derivs hr hlam g).1 x).differentiableAt).comp continuous_subtype_val
            · push Not at hlam
              simp [Real.sqrt_eq_zero'.mpr (by linarith), continuous_const]⟩
      map_add' := fun g₁ g₂ ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have hint (g : C(IntervalI r, ℝ)) : IntervalIntegrable
            (fun y : ℝ ↦ Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g y)
            volume 0 r :=
          ((Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id).abs)).mul
            (continuous_intervalExtend r hr g)).intervalIntegrable 0 r
        rw [show (fun y : ℝ ↦ Real.exp (-√(2 * lam) * |(x : ℝ) - y|) *
              intervalExtend r hr (g₁ + g₂) y) = fun y ↦
            Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g₁ y +
              Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g₂ y by
            ext y; simp [mul_add], intervalIntegral.integral_add (hint g₁) (hint g₂)]; ring
      map_smul' := fun c g ↦ by
        ext x; simp only [RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul]
        rw [show (fun y : ℝ ↦ Real.exp (-√(2 * lam) * |(x : ℝ) - y|) *
              intervalExtend r hr (c • g) y) = fun y ↦
            c * (Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g y) by
            ext y; simp; ring, intervalIntegral.integral_const_mul]; ring }
    (r / √(2 * lam))
    (fun g ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (div_nonneg hr.le (Real.sqrt_nonneg _))
        (norm_nonneg g))]
      intro x; rw [Real.norm_eq_abs]
      change |(1 / √(2 * lam)) * ∫ y in (0 : ℝ)..r,
          Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g y| ≤
        (r / √(2 * lam)) * ‖g‖
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
        (C := ‖g‖)
        (f := fun y : ℝ ↦ Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g y)
        fun y _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (-√(2 * lam) * |(x : ℝ) - y|) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
              (abs_nonneg _))
          exact (mul_le_mul hexp (abs_intervalExtend_le r hr g y)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hr] at hint
      rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
      calc (1 / √(2 * lam)) * |∫ y in (0 : ℝ)..r,
            Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g y|
          ≤ (1 / √(2 * lam)) * (‖g‖ * r) :=
            mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr (Real.sqrt_nonneg _))
        _ = (r / √(2 * lam)) * ‖g‖ := by ring)

@[simp] theorem exaBH_apply (r : ℝ) (hr : 0 < r) (lam : ℝ) (g : C(IntervalI r, ℝ))
    (x : IntervalI r) :
    exaBH r hr lam g x = (1 / √(2 * lam)) *
      ∫ y in (0 : ℝ)..r,
        Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g y := rfl

/-- `C^2` regularity, boundary derivatives, and ODE `h_λ'' = 2 λ h_λ - 2 g` for `exaBH`. -/
theorem exaBH_calculus {r : ℝ} (hr : 0 < r) {lam : ℝ} (hlam : 0 < lam)
    (g : C(IntervalI r, ℝ)) :
    HasContinuousSecondDeriv r hr (exaBH r hr lam g) ∧
      intervalDeriv r hr (exaBH r hr lam g) (intervalZero r hr) =
        √(2 * lam) * exaBH r hr lam g (intervalZero r hr) ∧
      intervalDeriv r hr (exaBH r hr lam g) (intervalRight r hr) =
        -√(2 * lam) * exaBH r hr lam g (intervalRight r hr) ∧
      ∀ x : IntervalI r, intervalDeriv2 r hr (exaBH r hr lam g) x =
        2 * lam * exaBH r hr lam g x - 2 * g x := by
  have hbuild := hasContinuousSecondDeriv_of_hasDerivAt (hr := hr)
    (exaBHExt_derivs hr hlam g).1 (exaBHExt_derivs hr hlam g).2.1
    (exaBHExt_derivs hr hlam g).2.2
  have heq : ⟨fun x : IntervalI r ↦ exaBHExt r hr lam g (x : ℝ),
      (Differentiable.continuous fun x ↦
        ((exaBHExt_derivs hr hlam g).1 x).differentiableAt).comp continuous_subtype_val⟩ =
      exaBH r hr lam g := by ext x; exact exaBHExt_eq_integral hr lam g x.2
  rw [heq] at hbuild
  refine ⟨hbuild.1, ?_, ?_, fun x ↦ ?_⟩
  · have h0 := hbuild.2.1 (intervalZero r hr)
    have hev : exaBH r hr lam g (intervalZero r hr) = exaBHExt r hr lam g 0 :=
      (exaBHExt_eq_integral hr lam g (left_mem_Icc.mpr hr.le)).symm
    rw [h0, hev]; simp [exaBHExt]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * lam)).ne']
  · have h1 := hbuild.2.1 (intervalRight r hr)
    have hev : exaBH r hr lam g (intervalRight r hr) = exaBHExt r hr lam g r :=
      (exaBHExt_eq_integral hr lam g (right_mem_Icc.mpr hr.le)).symm
    rw [h1, hev]; simp [exaBHExt]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * lam)).ne']
  · rw [hbuild.2.2 x, intervalExtend_coe, exaBH_apply, ← exaBHExt_eq_integral hr lam g x.2]

/-- First inhomogeneous right-hand side `b_1` as a bounded linear functional. -/
def exaB1CLM (r : ℝ) (hr : 0 < r) (p c lam : ℝ) : C(IntervalI r, ℝ) →L[ℝ] ℝ :=
  (2 * p) • ContinuousMap.evalCLM ℝ (intervalZero r hr) -
    (2 * lam * p - √(2 * lam) * (1 - p) + c) •
      (ContinuousMap.evalCLM ℝ (intervalZero r hr)).comp (exaBH r hr lam)

/-- Second inhomogeneous right-hand side `b_2` as a bounded linear functional. -/
def exaB2CLM (r : ℝ) (hr : 0 < r) (q d lam : ℝ) : C(IntervalI r, ℝ) →L[ℝ] ℝ :=
  (2 * q) • ContinuousMap.evalCLM ℝ (intervalRight r hr) -
    (2 * lam * q - √(2 * lam) * (1 - q) + d) •
      (ContinuousMap.evalCLM ℝ (intervalRight r hr)).comp (exaBH r hr lam)

@[simp] theorem exaB1CLM_apply (r : ℝ) (hr : 0 < r) (p c lam : ℝ) (g : C(IntervalI r, ℝ)) :
    exaB1CLM r hr p c lam g = 2 * p * g (intervalZero r hr) -
      (2 * lam * p - √(2 * lam) * (1 - p) + c) * exaBH r hr lam g (intervalZero r hr) := by
  simp [exaB1CLM, mul_assoc]

@[simp] theorem exaB2CLM_apply (r : ℝ) (hr : 0 < r) (q d lam : ℝ) (g : C(IntervalI r, ℝ)) :
    exaB2CLM r hr q d lam g = 2 * q * g (intervalRight r hr) -
      (2 * lam * q - √(2 * lam) * (1 - q) + d) * exaBH r hr lam g (intervalRight r hr) := by
  simp [exaB2CLM, mul_assoc]

/-- Identity `b_1 = -F_1(h_λ)` and `b_2 = -F_2(h_λ)`. -/
theorem exaB_eq_neg_exaBF {r : ℝ} (hr : 0 < r) (p c q d : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : C(IntervalI r, ℝ)) :
    exaB1CLM r hr p c lam g = -exaBF1 r hr p c (exaBH r hr lam g) ∧
      exaB2CLM r hr q d lam g = -exaBF2 r hr q d (exaBH r hr lam g) := by
  obtain ⟨_, hd0, hdr, hd2⟩ := exaBH_calculus hr hlam g
  exact ⟨by rw [exaB1CLM_apply, exaBF1_def, hd2 (intervalZero r hr), hd0]; ring,
    by rw [exaB2CLM_apply, exaBF2_def, hd2 (intervalRight r hr), hdr]; ring⟩

/-- First Cramer basis profile `x ↦ exaDet1 q d r lam x` as a continuous map on `[0, r]`. -/
def exaDet1C (r lam q d : ℝ) : C(IntervalI r, ℝ) :=
  ⟨fun x ↦ exaDet1 q d r lam (x : ℝ), by simp only [exaDet1_def]; fun_prop⟩

/-- Second Cramer basis profile `x ↦ exaDet2 p c lam x` as a continuous map on `[0, r]`. -/
def exaDet2C (r lam p c : ℝ) : C(IntervalI r, ℝ) :=
  ⟨fun x ↦ exaDet2 p c lam (x : ℝ), by simp only [exaDet2_def]; fun_prop⟩

@[simp] theorem exaDet1C_apply (r lam q d : ℝ) (x : IntervalI r) :
    exaDet1C r lam q d x = exaDet1 q d r lam (x : ℝ) := rfl

@[simp] theorem exaDet2C_apply (r lam p c : ℝ) (x : IntervalI r) :
    exaDet2C r lam p c x = exaDet2 p c lam (x : ℝ) := rfl

lemma cramer_exp_profile {r : ℝ} (hr : 0 < r) (p c q d : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) (u₁ u₂ : ℝ) :
    let Δ := exaDet p c q d r lam
    let f : C(IntervalI r, ℝ) :=
      (u₁ / Δ) • exaDet1C r lam q d + (u₂ / Δ) • exaDet2C r lam p c
    HasContinuousSecondDeriv r hr f ∧
      (∀ x : IntervalI r, intervalDeriv2 r hr f x = 2 * lam * f x) ∧
      exaBF1 r hr p c f = u₁ ∧ exaBF2 r hr q d f = u₂ := by
  intro Δ f
  have hΔ_ne : Δ ≠ 0 := (exaDet_lt_zero hp hq hc hd hr hlam).ne
  set s := √(2 * lam)
  have hsq : s ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  let a₁₁ := exaCoefA11 p c lam; let a₁₂ := exaCoefA12 p c lam
  let a₂₁ := exaCoefA21 q d r lam; let a₂₂ := exaCoefA22 q d r lam
  let C := (u₁ * a₂₂ - u₂ * a₁₂) / Δ; let D := (a₁₁ * u₂ - a₂₁ * u₁) / Δ
  let E : ℝ → ℝ := fun x ↦ C * Real.exp (s * x) + D * Real.exp (-s * x)
  let E' : ℝ → ℝ := fun x ↦ s * (C * Real.exp (s * x) - D * Real.exp (-s * x))
  let E'' : ℝ → ℝ := fun x ↦ 2 * lam * E x
  have hd1 : ∀ x : ℝ, HasDerivAt E (E' x) x := fun x ↦ by
    have h1 := (((hasDerivAt_id x).const_mul s).exp.const_mul C).congr_deriv
      (show C * (Real.exp (s * x) * (s * 1)) = s * (C * Real.exp (s * x)) by ring)
    have h2 := (((hasDerivAt_id x).const_mul (-s)).exp.const_mul D).congr_deriv
      (show D * (Real.exp (-s * x) * (-s * 1)) = -(s * (D * Real.exp (-s * x))) by ring)
    exact (h1.add h2).congr_deriv (by dsimp [E']; ring)
  have hd2 : ∀ x : ℝ, HasDerivAt E' (E'' x) x := fun x ↦ by
    have h1 := (((hasDerivAt_id x).const_mul s).exp.const_mul C).congr_deriv
      (show C * (Real.exp (s * x) * (s * 1)) = s * (C * Real.exp (s * x)) by ring)
    have h2 := (((hasDerivAt_id x).const_mul (-s)).exp.const_mul D).congr_deriv
      (show D * (Real.exp (-s * x) * (-s * 1)) = -(s * (D * Real.exp (-s * x))) by ring)
    refine ((h1.sub h2).const_mul s).congr_deriv ?_; dsimp [E'', E]; rw [← hsq]; ring
  have hbuild := hasContinuousSecondDeriv_of_hasDerivAt (hr := hr) hd1 hd2 (by fun_prop)
  have hf_eq : ⟨fun x : IntervalI r ↦ E x, (Differentiable.continuous fun x ↦
      (hd1 x).differentiableAt).comp continuous_subtype_val⟩ = f := by
    ext x; dsimp [f, E, C, D, a₁₁, a₁₂, a₂₁, a₂₂]
    simp only [exaDet1_def, exaDet2_def]; ring
  rw [hf_eq] at hbuild
  refine ⟨hbuild.1, fun x ↦ ?_, ?_, ?_⟩
  · have hfx : E (x : ℝ) = f x := congrArg (fun g : C(IntervalI r, ℝ) ↦ g x) hf_eq
    simpa [E'', hfx] using hbuild.2.2 x
  · rw [exaBF1_def, hbuild.2.2 (intervalZero r hr), hbuild.2.1 (intervalZero r hr),
      show f (intervalZero r hr) = C + D from by rw [← hf_eq]; simp [E]]
    dsimp [E'', E', E]; simp only [mul_zero, Real.exp_zero, mul_one]
    have hbc1 : p * (2 * lam * (C + D)) - (1 - p) * (s * (C - D)) + c * (C + D) =
        a₁₁ * C + a₁₂ * D := by dsimp [a₁₁, a₁₂]; rw [exaCoefA11_def, exaCoefA12_def]; ring
    rw [hbc1]; dsimp [C, D]
    have hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ = Δ := by
      dsimp [a₁₁, a₁₂, a₂₁, a₂₂, Δ]; rw [exaDet_def]
    field_simp [hΔ_ne]; linear_combination u₁ * hdet
  · rw [exaBF2_def, hbuild.2.2 (intervalRight r hr), hbuild.2.1 (intervalRight r hr),
      show f (intervalRight r hr) = C * Real.exp (s * r) + D * Real.exp (-s * r) from by
        rw [← hf_eq]; rfl]
    dsimp [E'', E', E]
    have hbc2 : q * (2 * lam * (C * Real.exp (s * r) + D * Real.exp (-s * r))) +
        (1 - q) * (s * (C * Real.exp (s * r) - D * Real.exp (-s * r))) +
        d * (C * Real.exp (s * r) + D * Real.exp (-s * r)) = a₂₁ * C + a₂₂ * D := by
      dsimp [a₂₁, a₂₂]; rw [exaCoefA21_def, exaCoefA22_def]; ring
    rw [hbc2]; dsimp [C, D]
    have hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ = Δ := by
      dsimp [a₁₁, a₁₂, a₂₁, a₂₂, Δ]; rw [exaDet_def]
    field_simp [hΔ_ne]; linear_combination u₂ * hdet

/-- Explicit resolvent operator `exaBResolventOp r hr p c q d lam` on `C(IntervalI r, ℝ)`. -/
def exaBResolventOp (r : ℝ) (hr : 0 < r) (p c q d lam : ℝ) :
    C(IntervalI r, ℝ) →L[ℝ] C(IntervalI r, ℝ) :=
  exaBH r hr lam +
    ((1 / exaDet p c q d r lam) • exaB1CLM r hr p c lam).smulRight (exaDet1C r lam q d) +
    ((1 / exaDet p c q d r lam) • exaB2CLM r hr q d lam).smulRight (exaDet2C r lam p c)

theorem exaBResolventOp_apply (r : ℝ) (hr : 0 < r) (p c q d lam : ℝ)
    (g : C(IntervalI r, ℝ)) (x : IntervalI r) :
    exaBResolventOp r hr p c q d lam g x =
      (exaB1CLM r hr p c lam g / exaDet p c q d r lam) * exaDet1 q d r lam (x : ℝ) +
        (exaB2CLM r hr q d lam g / exaDet p c q d r lam) * exaDet2 p c lam (x : ℝ) +
        exaBH r hr lam g x := by
  dsimp only [exaBResolventOp]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, exaDet1C_apply, exaDet2C_apply,
    smul_eq_mul]
  ring

/-- Global resolvent family `exaBResolvent r hr p c q d` (extended by `0` for `lam ≤ 0`). -/
def exaBResolvent (r : ℝ) (hr : 0 < r) (p c q d lam : ℝ) :
    C(IntervalI r, ℝ) →L[ℝ] C(IntervalI r, ℝ) :=
  if 0 < lam then exaBResolventOp r hr p c q d lam else 0

@[simp] theorem exaBResolvent_of_pos (r : ℝ) (hr : 0 < r) (p c q d : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    exaBResolvent r hr p c q d lam = exaBResolventOp r hr p c q d lam :=
  ite_eq_left_iff.mpr fun h ↦ absurd hlam h

@[simp] theorem exaBResolvent_of_nonpos (r : ℝ) (hr : 0 < r) (p c q d : ℝ)
    {lam : ℝ} (hlam : lam ≤ 0) : exaBResolvent r hr p c q d lam = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam)

/-- Explicit resolvent operator `exaBConcatResolventOp` on `C(IntervalI r ⊕ Fin 2, ℝ)`. -/
def exaBConcatResolventOp (r : ℝ) (hr : 0 < r) (p c c' q d d' lam : ℝ) :
    C(IntervalI r ⊕ Fin 2, ℝ) →L[ℝ] C(IntervalI r ⊕ Fin 2, ℝ) :=
  let Δ := exaDet p c q d r lam
  let res1 : C(IntervalI r ⊕ Fin 2, ℝ) →L[ℝ] C(IntervalI r, ℝ) :=
    (exaBResolventOp r hr p c q d lam).comp (exaBInlRestrict r) +
      ((c' / (Δ * lam)) •
        ContinuousMap.evalCLM ℝ (Sum.inr (0 : Fin 2))).smulRight (exaDet1C r lam q d) +
      ((d' / (Δ * lam)) •
        ContinuousMap.evalCLM ℝ (Sum.inr (1 : Fin 2))).smulRight (exaDet2C r lam p c)
  let e0 : C(IntervalI r ⊕ Fin 2, ℝ) := ⟨Sum.elim 0 (fun k ↦ if k = 0 then 1 else 0),
    continuous_const.sumElim continuous_of_discreteTopology⟩
  let e1 : C(IntervalI r ⊕ Fin 2, ℝ) := ⟨Sum.elim 0 (fun k ↦ if k = 1 then 1 else 0),
    continuous_const.sumElim continuous_of_discreteTopology⟩
  (exaBInlExtend r).comp res1 +
    (lam⁻¹ • ContinuousMap.evalCLM ℝ (Sum.inr (0 : Fin 2))).smulRight e0 +
    (lam⁻¹ • ContinuousMap.evalCLM ℝ (Sum.inr (1 : Fin 2))).smulRight e1

theorem exaBConcatResolventOp_apply_inl (r : ℝ) (hr : 0 < r) (p c c' q d d' lam : ℝ)
    (g : C(IntervalI r ⊕ Fin 2, ℝ)) (x : IntervalI r) :
    exaBConcatResolventOp r hr p c c' q d d' lam g (Sum.inl x) =
      exaBResolventOp r hr p c q d lam (exaBInlRestrict r g) x +
        (c' / exaDet p c q d r lam) * (g (Sum.inr 0) / lam) * exaDet1 q d r lam (x : ℝ) +
        (d' / exaDet p c q d r lam) * (g (Sum.inr 1) / lam) * exaDet2 p c lam (x : ℝ) := by
  dsimp only [exaBConcatResolventOp]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, exaBInlExtend_apply_inl, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.evalCLM_apply, exaDet1C_apply, exaDet2C_apply, smul_eq_mul, div_eq_mul_inv,
    mul_inv_rev]
  change _ + lam⁻¹ * g (Sum.inr 0) * 0 + lam⁻¹ * g (Sum.inr 1) * 0 = _
  ring

@[simp] theorem exaBConcatResolventOp_apply_inr (r : ℝ) (hr : 0 < r) (p c c' q d d' lam : ℝ)
    (g : C(IntervalI r ⊕ Fin 2, ℝ)) (k : Fin 2) :
    exaBConcatResolventOp r hr p c c' q d d' lam g (Sum.inr k) = g (Sum.inr k) / lam := by
  dsimp only [exaBConcatResolventOp]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousMap.add_apply, exaBInlExtend_apply_inr, ContinuousMap.smul_apply,
    ContinuousMap.evalCLM_apply, smul_eq_mul, zero_add]
  fin_cases k
  · change lam⁻¹ * g (Sum.inr 0) * 1 + lam⁻¹ * g (Sum.inr 1) * 0 = g (Sum.inr 0) / lam
    ring
  · change lam⁻¹ * g (Sum.inr 0) * 0 + lam⁻¹ * g (Sum.inr 1) * 1 = g (Sum.inr 1) / lam
    ring

/-- Global resolvent family `exaBConcatResolvent` on `C(IntervalI r ⊕ Fin 2, ℝ)`. -/
def exaBConcatResolvent (r : ℝ) (hr : 0 < r) (p c c' q d d' lam : ℝ) :
    C(IntervalI r ⊕ Fin 2, ℝ) →L[ℝ] C(IntervalI r ⊕ Fin 2, ℝ) :=
  if 0 < lam then exaBConcatResolventOp r hr p c c' q d d' lam else 0

@[simp] theorem exaBConcatResolvent_of_pos (r : ℝ) (hr : 0 < r) (p c c' q d d' : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    exaBConcatResolvent r hr p c c' q d d' lam =
      exaBConcatResolventOp r hr p c c' q d d' lam :=
  ite_eq_left_iff.mpr fun h ↦ absurd hlam h

@[simp] theorem exaBConcatResolvent_of_nonpos (r : ℝ) (hr : 0 < r) (p c c' q d d' : ℝ)
    {lam : ℝ} (hlam : lam ≤ 0) : exaBConcatResolvent r hr p c c' q d d' lam = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam)

private lemma exaBResolvent_solve_aux {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) (g : C(IntervalI r, ℝ)) (t₁ t₂ : ℝ) :
    let u : C(IntervalI r, ℝ) := exaBResolventOp r hr p c q d lam g +
      (t₁ / exaDet p c q d r lam) • exaDet1C r lam q d +
      (t₂ / exaDet p c q d r lam) • exaDet2C r lam p c
    HasContinuousSecondDeriv r hr u ∧ exaBF1 r hr p c u = t₁ ∧ exaBF2 r hr q d u = t₂ ∧
      ∀ x : IntervalI r, lam * u x - (1 / 2 : ℝ) * intervalDeriv2 r hr u x = g x := by
  intro u; set Δ := exaDet p c q d r lam
  let u₁ := exaB1CLM r hr p c lam g + t₁; let u₂ := exaB2CLM r hr q d lam g + t₂
  have hcram := cramer_exp_profile hr p c q d hp hq hc hd hlam u₁ u₂
  let E := (u₁ / Δ) • exaDet1C r lam q d + (u₂ / Δ) • exaDet2C r lam p c
  have hu_eq : u = E + exaBH r hr lam g := by
    ext x; dsimp only [u, E, u₁, u₂, Δ]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, exaBResolventOp_apply,
      exaDet1C_apply, exaDet2C_apply, smul_eq_mul]; ring
  have hbh := exaBH_calculus hr hlam g; have hneg := exaB_eq_neg_exaBF hr p c q d hlam g
  rw [hu_eq]; refine ⟨hasContinuousSecondDeriv_add hcram.1 hbh.1, ?_, ?_, fun x ↦ ?_⟩
  · rw [exaBF1_add p c hcram.1 hbh.1, hcram.2.2.1, ← neg_eq_iff_eq_neg.mpr hneg.1]
    dsimp [u₁]; ring
  · rw [exaBF2_add q d hcram.1 hbh.1, hcram.2.2.2, ← neg_eq_iff_eq_neg.mpr hneg.2]
    dsimp [u₂]; ring
  · rw [ContinuousMap.add_apply, intervalDeriv2_add hcram.1 hbh.1 x, hcram.2.1 x, hbh.2.2.2 x]
    ring

lemma isResolventAt_of_right_inv {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hpmp : PositiveMaximumPrinciple A)
    {lam : ℝ} (hlam : 0 < lam) {R : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hmem : ∀ g, R g ∈ A.domain)
    (hright : ∀ g, lam • R g - A ⟨R g, hmem g⟩ = g) : LinearPMap.IsResolventAt A lam R :=
  ⟨hmem, hright, fun f ↦ by
    let rg : A.domain := ⟨R (lam • (f : C(S, ℝ)) - A f), hmem _⟩
    let diff : A.domain := rg - f
    have h1 : (diff : C(S, ℝ)) = (rg : C(S, ℝ)) - (f : C(S, ℝ)) := rfl
    have h2 : A diff = A rg - A f := A.map_sub rg f
    have hdiff : lam • (diff : C(S, ℝ)) - A diff = 0 := by
      rw [h1, h2, smul_sub, sub_sub_sub_comm]
      have hr : lam • (rg : C(S, ℝ)) - A rg = lam • (f : C(S, ℝ)) - A f := hright _
      rw [hr, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_smul_sub_eq_zero hpmp hlam hdiff)⟩

/-- `exaBResolventOp` satisfies `LinearPMap.IsResolventAt` for `exaBGenerator`. -/
theorem isResolventAt_exaBGenerator {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.IsResolventAt (exaBGenerator r hr p c q d) lam
      (exaBResolventOp r hr p c q d lam) := by
  have hmem : ∀ g, exaBResolventOp r hr p c q d lam g ∈ (exaBGenerator r hr p c q d).domain :=
    fun g ↦ by
      have h := exaBResolvent_solve_aux hr hp hq hc hd hlam g 0 0
      dsimp only at h
      simp only [zero_div, zero_smul, add_zero] at h
      exact ⟨h.1, h.2.1, h.2.2.1⟩
  refine isResolventAt_of_right_inv (positiveMaximumPrinciple_exaBGenerator hr hp hq hc hd)
    hlam hmem fun g ↦ ?_
  have h := exaBResolvent_solve_aux hr hp hq hc hd hlam g 0 0
  dsimp only at h
  simp only [zero_div, zero_smul, add_zero] at h
  ext x; exact h.2.2.2 x

private lemma exaBInlRestrict_exaBConcatResolventOp (r : ℝ) (hr : 0 < r)
    (p c c' q d d' lam : ℝ) (g : C(IntervalI r ⊕ Fin 2, ℝ)) :
    exaBInlRestrict r (exaBConcatResolventOp r hr p c c' q d d' lam g) =
      exaBResolventOp r hr p c q d lam (exaBInlRestrict r g) +
        (c' * (g (Sum.inr 0) / lam) / exaDet p c q d r lam) • exaDet1C r lam q d +
        (d' * (g (Sum.inr 1) / lam) / exaDet p c q d r lam) • exaDet2C r lam p c := by
  ext x; rw [exaBInlRestrict_apply, exaBConcatResolventOp_apply_inl]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, exaDet1C_apply, exaDet2C_apply,
    smul_eq_mul]
  ring

/-- `exaBConcatResolventOp` satisfies `LinearPMap.IsResolventAt` for `exaBConcatGenerator`. -/
theorem isResolventAt_exaBConcatGenerator {r : ℝ} (hr : 0 < r) {p c c' q d d' : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hc'0 : 0 ≤ c') (hc'c : c' ≤ c) (hd'0 : 0 ≤ d') (hd'd : d' ≤ d)
    {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.IsResolventAt (exaBConcatGenerator r hr p c c' q d d') lam
      (exaBConcatResolventOp r hr p c c' q d d' lam) := by
  have hmem : ∀ g, exaBConcatResolventOp r hr p c c' q d d' lam g ∈
      (exaBConcatGenerator r hr p c c' q d d').domain := fun g ↦ by
    have h := exaBResolvent_solve_aux hr hp hq (hc'0.trans hc'c) (hd'0.trans hd'd) hlam
      (exaBInlRestrict r g) (c' * (g (Sum.inr 0) / lam)) (d' * (g (Sum.inr 1) / lam))
    rw [exaBConcatGenerator_domain, mem_exaBConcatDomain_iff,
      exaBInlRestrict_exaBConcatResolventOp, exaBConcatResolventOp_apply_inr,
      exaBConcatResolventOp_apply_inr]
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  refine isResolventAt_of_right_inv
    (positiveMaximumPrinciple_exaBConcatGenerator hr hp hq hc'0 hc'c hd'0 hd'd)
    hlam hmem fun g ↦ ?_
  have h := exaBResolvent_solve_aux hr hp hq (hc'0.trans hc'c) (hd'0.trans hd'd) hlam
    (exaBInlRestrict r g) (c' * (g (Sum.inr 0) / lam)) (d' * (g (Sum.inr 1) / lam))
  ext (x | k)
  · rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      exaBConcatGenerator_apply_inl, ← exaBInlRestrict_apply r _ x,
      exaBInlRestrict_exaBConcatResolventOp]
    exact h.2.2.2 x
  · simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      exaBConcatResolventOp_apply_inr, exaBConcatGenerator_apply_inr, sub_zero]
    exact mul_div_cancel₀ _ hlam.ne'

/-- `exaBGenerator` is a Feller generator on `C(IntervalI r, ℝ)`. -/
theorem isFellerGeneratorC_exaBGenerator {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IsFellerGeneratorC (exaBGenerator r hr p c q d) :=
  isFellerGeneratorC_of_one_range (dense_exaBDomain hr hp hq hc hd)
    (positiveMaximumPrinciple_exaBGenerator hr hp hq hc hd) one_pos
    (isResolventAt_exaBGenerator hr hp hq hc hd one_pos).smul_sub_surjective

/-- `exaBConcatGenerator` is a Feller generator on `C(IntervalI r ⊕ Fin 2, ℝ)`. -/
theorem isFellerGeneratorC_exaBConcatGenerator {r : ℝ} (hr : 0 < r) {p c c' q d d' : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hc'0 : 0 ≤ c') (hc'c : c' ≤ c) (hd'0 : 0 ≤ d') (hd'd : d' ≤ d) :
    IsFellerGeneratorC (exaBConcatGenerator r hr p c c' q d d') :=
  isFellerGeneratorC_of_one_range
    (dense_exaBConcatDomain hr hp hq (hc'0.trans hc'c) (hd'0.trans hd'd))
    (positiveMaximumPrinciple_exaBConcatGenerator hr hp hq hc'0 hc'c hd'0 hd'd) one_pos
    (isResolventAt_exaBConcatGenerator hr hp hq hc'0 hc'c hd'0 hd'd one_pos).smul_sub_surjective

lemma existsUnique_fellerSemigroupC_of_generator {S : Type*} [TopologicalSpace S]
    [CompactSpace S] {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hgen : IsFellerGeneratorC A)
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hnonpos : ∀ lam ≤ 0, R lam = 0)
    (hresAt : ∀ lam : ℝ, 0 < lam → LinearPMap.IsResolventAt A lam (R lam)) :
    IsFellerResolvent R ∧ ∃! T : ContractionSemigroup C(S, ℝ),
      IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator = A ∧
      T.resolventFun = R := by
  obtain ⟨T, hT, hTgen⟩ := hgen.exists_isFellerSemigroupC
  have hTres : T.resolventFun = R := by
    ext lam f x; rcases le_or_gt lam 0 with hlam | hlam
    · rw [T.resolventFun_of_nonpos hlam, hnonpos lam hlam]
    · rw [T.resolventFun_of_pos hlam, ← T.generator_resolvent_eq hlam, hTgen,
        LinearPMap.resolvent_eq_of_isResolventAt (hresAt lam hlam)]
  have hR : IsFellerResolvent R := hTres ▸ IsFellerResolvent.of_semigroup hT
  refine ⟨hR, T, ⟨hT, hTgen, hTres⟩, fun T' ⟨hT', hT'gen, _⟩ ↦ ?_⟩
  obtain ⟨T₀, _, huniq⟩ := IsFellerResolvent.existsUnique_isFellerSemigroupC hR
  have hT_eq : T = T₀ := huniq T ⟨hT, fun lam _ ↦ by rw [hTres]⟩
  have hT'_eq : T' = T₀ := huniq T' ⟨hT', fun lam hlam ↦ by
    rw [T'.resolventFun_of_pos hlam, ← T'.generator_resolvent_eq hlam, hT'gen, ← hTgen,
      T.generator_resolvent_eq hlam, ← T.resolventFun_of_pos hlam, hTres]⟩
  exact hT'_eq.trans hT_eq.symm

/-- Existence and uniqueness of the Feller contraction semigroup generated by `exaBGenerator`. -/
theorem existsUnique_fellerSemigroupC_exaBGenerator {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IsFellerResolvent (exaBResolvent r hr p c q d) ∧
      ∃! T : ContractionSemigroup C(IntervalI r, ℝ),
        IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator =
          exaBGenerator r hr p c q d ∧ T.resolventFun = exaBResolvent r hr p c q d :=
  existsUnique_fellerSemigroupC_of_generator (isFellerGeneratorC_exaBGenerator hr hp hq hc hd)
    (fun _ h ↦ exaBResolvent_of_nonpos r hr p c q d h)
    (fun _ h ↦ (exaBResolvent_of_pos r hr p c q d h).symm ▸
      isResolventAt_exaBGenerator hr hp hq hc hd h)

/-- Existence and uniqueness of the Feller contraction semigroup generated by
`exaBConcatGenerator`. -/
theorem existsUnique_fellerSemigroupC_exaBConcatGenerator {r : ℝ} (hr : 0 < r)
    {p c c' q d d' : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hc'0 : 0 ≤ c') (hc'c : c' ≤ c) (hd'0 : 0 ≤ d') (hd'd : d' ≤ d) :
    IsFellerResolvent (exaBConcatResolvent r hr p c c' q d d') ∧
      ∃! T : ContractionSemigroup C(IntervalI r ⊕ Fin 2, ℝ),
        IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator =
          exaBConcatGenerator r hr p c c' q d d' ∧
          T.resolventFun = exaBConcatResolvent r hr p c c' q d d' :=
  existsUnique_fellerSemigroupC_of_generator
    (isFellerGeneratorC_exaBConcatGenerator hr hp hq hc'0 hc'c hd'0 hd'd)
    (fun _ h ↦ exaBConcatResolvent_of_nonpos r hr p c c' q d d' h)
    (fun _ h ↦ (exaBConcatResolvent_of_pos r hr p c c' q d d' h).symm ▸
      isResolventAt_exaBConcatGenerator hr hp hq hc'0 hc'c hd'0 hd'd h)

/-- Explicit Cramer-determinant formula for `exaBConcatResolvent` on `IntervalI r`. -/
theorem exaBConcatResolvent_eq_cramer (r : ℝ) (hr : 0 < r) (p c c' q d d' : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (g : C(IntervalI r ⊕ Fin 2, ℝ)) (x : IntervalI r) :
    let Δ := exaDet p c q d r lam
    let a₁₁ := exaCoefA11 p c lam; let a₁₂ := exaCoefA12 p c lam
    let a₂₁ := exaCoefA21 q d r lam; let a₂₂ := exaCoefA22 q d r lam
    let b₁ := exaB1CLM r hr p c lam (exaBInlRestrict r g)
    let b₂ := exaB2CLM r hr q d lam (exaBInlRestrict r g)
    let fo₁ := g (Sum.inr 0) / lam; let fo₂ := g (Sum.inr 1) / lam
    exaBConcatResolvent r hr p c c' q d d' lam g (Sum.inl x) =
      ((b₁ * a₂₂ - b₂ * a₁₂) / Δ) * Real.exp (√(2 * lam) * (x : ℝ)) +
        ((a₁₁ * b₂ - a₂₁ * b₁) / Δ) * Real.exp (-√(2 * lam) * (x : ℝ)) +
        exaBH r hr lam (exaBInlRestrict r g) x +
        ((c' * fo₁ * a₂₂ - d' * fo₂ * a₁₂) / Δ) * Real.exp (√(2 * lam) * (x : ℝ)) +
        ((a₁₁ * (d' * fo₂) - a₂₁ * (c' * fo₁)) / Δ) * Real.exp (-√(2 * lam) * (x : ℝ)) := by
  rw [exaBConcatResolvent_of_pos r hr p c c' q d d' hlam, exaBConcatResolventOp_apply_inl,
    exaBResolventOp_apply, exaDet1_def, exaDet2_def]; ring

end ResolventsAndSemigroups

end Papers.arxiv_2204_09354

end
