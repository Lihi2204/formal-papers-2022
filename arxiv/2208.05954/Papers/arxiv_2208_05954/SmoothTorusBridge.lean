module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05954.TrigonometricSubspaces
public import Papers.arxiv_2208_05954.VariationalDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Bridge Between `AnalyticTorusFn` and Smooth `Torus2` Operators

This module establishes the canonical equivalence between the strip-analytic Hilbert-space
linearized residual operator `linResidualCLM` on `AnalyticTorusFn` and the smooth `Torus2`
variational derivative `linResidualOp` from Sections 2.1–2.2 and Section 3.1 of Wilkening and
Zhao (`arXiv:2208.05954v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.evalTorus_eq_tsum_torusFourier`,
  `Papers.arxiv_2208_05954.isSmoothTorus2C_evalTorus`,
  `Papers.arxiv_2208_05954.torusFourierCoeff_evalTorus`,
  `Papers.arxiv_2208_05954.isSmoothTorus2_evalTorus_re`: pointwise Fourier series agreement,
  smoothness on `Torus2`, and Fourier coefficient identification for `f : AnalyticTorusFn σ`
  with `σ > 0`.
* `Papers.arxiv_2208_05954.torusFourierCoeff_dirDeriv`,
  `Papers.arxiv_2208_05954.ofReal_hilbertTransform_evalTorus_re`,
  `Papers.arxiv_2208_05954.hilbertTransform_evalTorus_re`,
  `Papers.arxiv_2208_05954.ofReal_dirDeriv_evalTorus_re`,
  `Papers.arxiv_2208_05954.dirDeriv_evalTorus_re`: exact agreement of the directional
  derivative `∂_α` and quasi-periodic Hilbert transform `H` between `Torus2` and
  `AnalyticTorusFn`.
* `Papers.arxiv_2208_05954.evalTorus_re_linResidualCLM_eq_linResidualOp`: pointwise agreement of
  the linearized residual `linResidualCLM` on `AnalyticTorusFn` with the smooth variational
  residual `linResidualOp` on `Torus2`.

## Source correspondence

* `bifurcation.tex` Sections 2.1–2.2 and 3.1 (`eq:hilbert`, `eq:da:H:fmult`, `eq:lin:R`,
  `eq:Rdot:again`): `torusFourierCoeff_evalTorus`, `isSmoothTorus2C_evalTorus`,
  `torusFourierCoeff_dirDeriv`, `hilbertTransform_evalTorus_re`, `dirDeriv_evalTorus_re`,
  `evalTorus_re_linResidualCLM_eq_linResidualOp`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory
open scoped Real

namespace Papers.arxiv_2208_05954

/-- Positivity of the period `2 * π` for `Circle2Pi`. -/
local instance instFactPosTwoPiSmoothBridge : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private theorem exists_pow_mul_exp_neg_bound :
    ∀ (N : ℕ) {δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ^ N * Real.exp (-δ * x) ≤ C
  | 0, δ, _ =>
    ⟨1, zero_le_one, fun x hx ↦ by
      rw [pow_zero, one_mul]
      exact Real.exp_le_one_iff.mpr (by nlinarith)⟩
  | N + 1, δ, hδ => by
    obtain ⟨C, hC_nn, hC⟩ := exists_pow_mul_exp_neg_bound N (half_pos hδ)
    let B : ℝ := 1 / (Real.exp 1 * (δ / 2))
    have hB_nn : 0 ≤ B := by positivity
    refine ⟨C * B, mul_nonneg hC_nn hB_nn, fun x hx ↦ ?_⟩
    have h1 := hC x hx
    have h2 : x * Real.exp (-(δ / 2) * x) ≤ B :=
      AnalyticTorusFn.mul_exp_neg_le (half_pos hδ)
    have hexp : Real.exp (-δ * x) = Real.exp (-(δ / 2) * x) * Real.exp (-(δ / 2) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc x ^ (N + 1) * Real.exp (-δ * x)
        = (x ^ N * Real.exp (-(δ / 2) * x)) * (x * Real.exp (-(δ / 2) * x)) := by
          rw [pow_succ, hexp]; ring
      _ ≤ C * B :=
          mul_le_mul h1 h2 (mul_nonneg hx (Real.exp_pos _).le) hC_nn

private theorem summable_coeff_mul_norm_pow {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ)
    (N : ℕ) :
    Summable fun j : ℤ × ℤ ↦ ‖f.coeff j‖ * ‖j‖ ^ N := by
  obtain ⟨C, hC_nn, hC⟩ := exists_pow_mul_exp_neg_bound N (half_pos hσ)
  refine ((AnalyticTorusFn.summable_strip_weight (half_pos hσ)).mul_left (‖f‖ * C)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun j ↦ ?_
  set x : ℝ := |(j.1 : ℝ)| + |(j.2 : ℝ)|
  have hx_nn : 0 ≤ x := by positivity
  have hj_le : ‖j‖ ≤ x := by
    rw [Prod.norm_mk, Int.norm_eq_abs, Int.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hpow : ‖j‖ ^ N ≤ x ^ N := pow_le_pow_left₀ (norm_nonneg j) hj_le N
  have hfc := AnalyticTorusFn.norm_coeff_le f j
  calc ‖f.coeff j‖ * ‖j‖ ^ N
      ≤ (Real.exp (-σ * x) * ‖f‖) * x ^ N :=
        mul_le_mul hfc hpow (by positivity) (by positivity)
    _ = ‖f‖ * (x ^ N * Real.exp (-(σ / 2) * x)) * Real.exp (-(σ / 2) * x) := by
        have hexp : Real.exp (-σ * x) = Real.exp (-(σ / 2) * x) * Real.exp (-(σ / 2) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
    _ ≤ ‖f‖ * C * Real.exp (-(σ / 2) * x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC x hx_nn) (norm_nonneg f))
          (Real.exp_pos _).le

/-- Pointwise Fourier series expansion of `f.evalTorus` on `Torus2`. -/
theorem evalTorus_eq_tsum_torusFourier {σ : ℝ} (f : AnalyticTorusFn σ) (x : Torus2) :
    f.evalTorus x = ∑' j : ℤ × ℤ, f.coeff j * torusFourier j x := by
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  rw [AnalyticTorusFn.evalTorus_coe, AnalyticTorusFn.evalR_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  rw [torusFourier_coe_apply]

/-- For `σ > 0`, `f.evalTorus` is smooth (`C^\infty`) on `Torus2`. -/
theorem isSmoothTorus2C_evalTorus {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) :
    IsSmoothTorus2C f.evalTorus := by
  rw [funext (evalTorus_eq_tsum_torusFourier f)]
  exact isSmoothTorus2C_tsum (summable_coeff_mul_norm_pow hσ f)

/-- For `σ > 0`, the torus Fourier coefficients of `f.evalTorus` coincide with `f.coeff`. -/
@[simp] theorem torusFourierCoeff_evalTorus {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ)
    (j : ℤ × ℤ) :
    torusFourierCoeff f.evalTorus j = f.coeff j := by
  have hs : Summable f.coeff := by
    refine Summable.of_norm ?_
    simpa using summable_coeff_mul_norm_pow hσ f 0
  rw [funext (evalTorus_eq_tsum_torusFourier f)]
  exact torusFourierCoeff_tsum hs j

/-- For `σ > 0`, the real part `x ↦ (f.evalTorus x).re` is smooth on `Torus2`. -/
theorem isSmoothTorus2_evalTorus_re {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) :
    IsSmoothTorus2 (fun x : Torus2 ↦ (f.evalTorus x).re) :=
  (isSmoothTorus2C_evalTorus hσ f).re

/-- When `f` is real-valued on `ℝ × ℝ`, `f.evalTorus` equals the complex coercion of its real
part on `Torus2`. -/
theorem ofReal_evalTorus_re {σ : ℝ} {f : AnalyticTorusFn σ}
    (hf_real : ∀ α : ℝ × ℝ, (f.evalR α).im = 0) (x : Torus2) :
    ((f.evalTorus x).re : ℂ) = f.evalTorus x := by
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  exact Complex.ext rfl (by simpa using (hf_real (α₁, α₂)).symm)

private theorem eq_of_torusFourierCoeff_eq {F G : Torus2 → ℂ}
    (hF : IsSmoothTorus2C F) (hG : IsSmoothTorus2C G)
    (hcoeff : ∀ j : ℤ × ℤ, torusFourierCoeff F j = torusFourierCoeff G j) (x : Torus2) :
    F x = G x :=
  (hF.hasSum_fourier x).unique ((hG.hasSum_fourier x).congr_fun fun j ↦ by rw [hcoeff j])

private theorem torusFourierCoeff_partialAlpha1 {g : Torus2 → ℝ} (hg : IsSmoothTorus2 g)
    (j : ℤ × ℤ) :
    torusFourierCoeff (fun x : Torus2 ↦ ((partialAlpha1 g x : ℝ) : ℂ)) j =
      Complex.I * (j.1 : ℂ) * torusFourierCoeff (fun x : Torus2 ↦ (g x : ℂ)) j := by
  have hs1 : IsSmoothTorus2C (fun x : Torus2 ↦ ((partialAlpha1 g x : ℝ) : ℂ)) :=
    hg.partialAlpha1.ofReal
  have hsg : IsSmoothTorus2C (fun x : Torus2 ↦ (g x : ℂ)) := hg.ofReal
  have hint1 : Integrable
      (fun x : Torus2 ↦ torusFourier (-j) x * ((partialAlpha1 g x : ℝ) : ℂ)) haarTorus2 :=
    ((continuous_torusFourier (-j)).mul hs1.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hintg : Integrable (fun x : Torus2 ↦ torusFourier (-j) x * (g x : ℂ)) haarTorus2 :=
    ((continuous_torusFourier (-j)).mul hsg.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [haarTorus2_def] at hint1 hintg
  rw [torusFourierCoeff_def, torusFourierCoeff_def, haarTorus2_def,
    integral_prod_symm _ hint1, integral_prod_symm _ hintg, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  dsimp only
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  have hchar (α₁ : ℝ) : fourier (-j.1) (α₁ : Circle2Pi) =
      Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1; push_cast
    have hpi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp
  let H : ℝ → ℂ := fun α₁ ↦
    Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ)) * ((torusLift g (α₁, α₂) : ℝ) : ℂ)
  let H' : ℝ → ℂ := fun α₁ ↦
    (-Complex.I * (j.1 : ℂ) * Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ))) *
      ((torusLift g (α₁, α₂) : ℝ) : ℂ) +
    Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ)) *
      ((partialAlpha1 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ)
  have hH_deriv (α₁ : ℝ) : HasDerivAt H (H' α₁) α₁ := by
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (j.1 : ℂ) * (t : ℂ)))
        (-Complex.I * (j.1 : ℂ) * Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ))) α₁ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (j.1 : ℂ) * (t : ℂ))
          (-Complex.I * (j.1 : ℂ)) α₁ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α₁)).const_mul (-Complex.I * (j.1 : ℂ))
      simpa [Function.comp_def, mul_comm] using
        ((Complex.hasDerivAt_exp _).comp α₁ hlin :
          HasDerivAt (Complex.exp ∘ fun t : ℝ ↦ -Complex.I * (j.1 : ℂ) * (t : ℂ))
            (Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ)) * (-Complex.I * (j.1 : ℂ))) α₁)
    have hg_d : HasDerivAt (fun t : ℝ ↦ ((torusLift g (t, α₂) : ℝ) : ℂ))
        ((partialAlpha1 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ) α₁ := by
      have hpa := partialAlpha1_coe g α₁ α₂ (hg.contDiff.differentiable (by simp) (α₁, α₂))
      have hline : HasDerivAt (fun t : ℝ ↦ (t, α₂)) (1, 0) α₁ :=
        (hasDerivAt_id α₁).prodMk (hasDerivAt_const α₁ α₂)
      have hreal_d := (hg.contDiff.differentiable (by simp) (α₁, α₂)).hasFDerivAt.comp_hasDerivAt
        α₁ hline
      rw [hpa]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt α₁ hreal_d
    exact hexp_d.mul hg_d
  have hInt1 : IntervalIntegrable
      (fun α₁ : ℝ ↦ (-Complex.I * (j.1 : ℂ) * Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ))) *
        ((torusLift g (α₁, α₂) : ℝ) : ℂ)) volume 0 (2 * π) :=
    ((by fun_prop : Continuous fun α₁ : ℝ ↦
      -Complex.I * (j.1 : ℂ) * Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ))).mul
      (Complex.continuous_ofReal.comp
        (hg.contDiff.continuous.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable
      0 (2 * π)
  have hInt2 : IntervalIntegrable
      (fun α₁ : ℝ ↦ Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ)) *
        ((partialAlpha1 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ)) volume 0 (2 * π) :=
    ((by fun_prop : Continuous fun α₁ : ℝ ↦
      Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ))).mul
      (hs1.continuous.comp
        (QuotientAddGroup.continuous_mk.prodMk continuous_const))).intervalIntegrable 0 (2 * π)
  have hftc : ∫ α₁ in (0 : ℝ)..2 * π, H' α₁ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α₁ _ ↦ hH_deriv α₁) (hInt1.add hInt2)]
    dsimp only [H]
    have hexp_per : Complex.exp (-Complex.I * (j.1 : ℂ) * ((2 * π : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (j.1 : ℂ) * ((0 : ℝ) : ℂ)) := by
      rw [show -Complex.I * (j.1 : ℂ) * ((2 * π : ℝ) : ℂ) =
          ((-j.1 : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
      simp
    have hg_per : torusLift g (2 * π, α₂) = torusLift g (0, α₂) := by
      simp [torusLift_apply, AddCircle.coe_period]
    rw [hexp_per, hg_per, sub_self]
  rw [intervalIntegral.integral_add hInt1 hInt2] at hftc
  have hibp : ∫ α₁ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ)) *
          ((partialAlpha1 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ) =
      Complex.I * (j.1 : ℂ) * ∫ α₁ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ)) * ((torusLift g (α₁, α₂) : ℝ) : ℂ) := by
    have hpull : ∫ α₁ in (0 : ℝ)..2 * π,
          (-Complex.I * (j.1 : ℂ) * Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ))) *
            ((torusLift g (α₁, α₂) : ℝ) : ℂ) =
        (-Complex.I * (j.1 : ℂ)) * ∫ α₁ in (0 : ℝ)..2 * π,
          Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ)) * ((torusLift g (α₁, α₂) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hpull] at hftc
    linear_combination hftc
  have hlhs : ∫ α₁ in (0 : ℝ)..2 * π,
        torusFourier (-j) ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) *
          ((partialAlpha1 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ) =
      fourier (-j.2) (α₂ : Circle2Pi) * ∫ α₁ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ)) *
          ((partialAlpha1 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α₁ _ ↦ ?_
    simp only [torusFourier_apply, Prod.fst_neg, Prod.snd_neg, hchar α₁]
    ring
  have hrhs : ∫ α₁ in (0 : ℝ)..2 * π,
        torusFourier (-j) ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) *
          (g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℂ) =
      fourier (-j.2) (α₂ : Circle2Pi) * ∫ α₁ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * (j.1 : ℂ) * (α₁ : ℂ)) * ((torusLift g (α₁, α₂) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α₁ _ ↦ ?_
    simp only [torusFourier_apply, Prod.fst_neg, Prod.snd_neg, hchar α₁, torusLift_apply]
    ring
  rw [hlhs, hrhs, hibp, Complex.real_smul, Complex.real_smul]
  ring

private theorem torusFourierCoeff_partialAlpha2 {g : Torus2 → ℝ} (hg : IsSmoothTorus2 g)
    (j : ℤ × ℤ) :
    torusFourierCoeff (fun x : Torus2 ↦ ((partialAlpha2 g x : ℝ) : ℂ)) j =
      Complex.I * (j.2 : ℂ) * torusFourierCoeff (fun x : Torus2 ↦ (g x : ℂ)) j := by
  have hs2 : IsSmoothTorus2C (fun x : Torus2 ↦ ((partialAlpha2 g x : ℝ) : ℂ)) :=
    hg.partialAlpha2.ofReal
  have hsg : IsSmoothTorus2C (fun x : Torus2 ↦ (g x : ℂ)) := hg.ofReal
  have hint2 : Integrable
      (fun x : Torus2 ↦ torusFourier (-j) x * ((partialAlpha2 g x : ℝ) : ℂ)) haarTorus2 :=
    ((continuous_torusFourier (-j)).mul hs2.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hintg : Integrable (fun x : Torus2 ↦ torusFourier (-j) x * (g x : ℂ)) haarTorus2 :=
    ((continuous_torusFourier (-j)).mul hsg.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [haarTorus2_def] at hint2 hintg
  rw [torusFourierCoeff_def, torusFourierCoeff_def, haarTorus2_def,
    integral_prod _ hint2, integral_prod _ hintg, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  dsimp only
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  have hchar (α₂ : ℝ) : fourier (-j.2) (α₂ : Circle2Pi) =
      Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1; push_cast
    have hpi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp
  let H : ℝ → ℂ := fun α₂ ↦
    Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ)) * ((torusLift g (α₁, α₂) : ℝ) : ℂ)
  let H' : ℝ → ℂ := fun α₂ ↦
    (-Complex.I * (j.2 : ℂ) * Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ))) *
      ((torusLift g (α₁, α₂) : ℝ) : ℂ) +
    Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ)) *
      ((partialAlpha2 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ)
  have hH_deriv (α₂ : ℝ) : HasDerivAt H (H' α₂) α₂ := by
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (j.2 : ℂ) * (t : ℂ)))
        (-Complex.I * (j.2 : ℂ) * Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ))) α₂ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (j.2 : ℂ) * (t : ℂ))
          (-Complex.I * (j.2 : ℂ)) α₂ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α₂)).const_mul (-Complex.I * (j.2 : ℂ))
      simpa [Function.comp_def, mul_comm] using
        ((Complex.hasDerivAt_exp _).comp α₂ hlin :
          HasDerivAt (Complex.exp ∘ fun t : ℝ ↦ -Complex.I * (j.2 : ℂ) * (t : ℂ))
            (Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ)) * (-Complex.I * (j.2 : ℂ))) α₂)
    have hg_d : HasDerivAt (fun t : ℝ ↦ ((torusLift g (α₁, t) : ℝ) : ℂ))
        ((partialAlpha2 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ) α₂ := by
      have hpa := partialAlpha2_coe g α₁ α₂ (hg.contDiff.differentiable (by simp) (α₁, α₂))
      have hline : HasDerivAt (fun t : ℝ ↦ (α₁, t)) (0, 1) α₂ :=
        (hasDerivAt_const α₂ α₁).prodMk (hasDerivAt_id α₂)
      have hreal_d := (hg.contDiff.differentiable (by simp) (α₁, α₂)).hasFDerivAt.comp_hasDerivAt
        α₂ hline
      rw [hpa]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt α₂ hreal_d
    exact hexp_d.mul hg_d
  have hInt1 : IntervalIntegrable
      (fun α₂ : ℝ ↦ (-Complex.I * (j.2 : ℂ) * Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ))) *
        ((torusLift g (α₁, α₂) : ℝ) : ℂ)) volume 0 (2 * π) :=
    ((by fun_prop : Continuous fun α₂ : ℝ ↦
      -Complex.I * (j.2 : ℂ) * Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ))).mul
      (Complex.continuous_ofReal.comp
        (hg.contDiff.continuous.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable
      0 (2 * π)
  have hInt2 : IntervalIntegrable
      (fun α₂ : ℝ ↦ Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ)) *
        ((partialAlpha2 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ)) volume 0 (2 * π) :=
    ((by fun_prop : Continuous fun α₂ : ℝ ↦
      Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ))).mul
      (hs2.continuous.comp
        (continuous_const.prodMk QuotientAddGroup.continuous_mk))).intervalIntegrable 0 (2 * π)
  have hftc : ∫ α₂ in (0 : ℝ)..2 * π, H' α₂ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α₂ _ ↦ hH_deriv α₂) (hInt1.add hInt2)]
    dsimp only [H]
    have hexp_per : Complex.exp (-Complex.I * (j.2 : ℂ) * ((2 * π : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (j.2 : ℂ) * ((0 : ℝ) : ℂ)) := by
      rw [show -Complex.I * (j.2 : ℂ) * ((2 * π : ℝ) : ℂ) =
          ((-j.2 : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
      simp
    have hg_per : torusLift g (α₁, 2 * π) = torusLift g (α₁, 0) := by
      simp [torusLift_apply, AddCircle.coe_period]
    rw [hexp_per, hg_per, sub_self]
  rw [intervalIntegral.integral_add hInt1 hInt2] at hftc
  have hibp : ∫ α₂ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ)) *
          ((partialAlpha2 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ) =
      Complex.I * (j.2 : ℂ) * ∫ α₂ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ)) * ((torusLift g (α₁, α₂) : ℝ) : ℂ) := by
    have hpull : ∫ α₂ in (0 : ℝ)..2 * π,
          (-Complex.I * (j.2 : ℂ) * Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ))) *
            ((torusLift g (α₁, α₂) : ℝ) : ℂ) =
        (-Complex.I * (j.2 : ℂ)) * ∫ α₂ in (0 : ℝ)..2 * π,
          Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ)) * ((torusLift g (α₁, α₂) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hpull] at hftc
    linear_combination hftc
  have hlhs : ∫ α₂ in (0 : ℝ)..2 * π,
        torusFourier (-j) ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) *
          ((partialAlpha2 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ) =
      fourier (-j.1) (α₁ : Circle2Pi) * ∫ α₂ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ)) *
          ((partialAlpha2 g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α₂ _ ↦ ?_
    simp only [torusFourier_apply, Prod.fst_neg, Prod.snd_neg, hchar α₂]
    ring
  have hrhs : ∫ α₂ in (0 : ℝ)..2 * π,
        torusFourier (-j) ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) *
          (g ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) : ℂ) =
      fourier (-j.1) (α₁ : Circle2Pi) * ∫ α₂ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * (j.2 : ℂ) * (α₂ : ℂ)) * ((torusLift g (α₁, α₂) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α₂ _ ↦ ?_
    simp only [torusFourier_apply, Prod.fst_neg, Prod.snd_neg, hchar α₂, torusLift_apply]
    ring
  rw [hlhs, hrhs, hibp, Complex.real_smul, Complex.real_smul]
  ring

/-- Fourier multiplier formula for `dirDeriv` on smooth real torus functions. -/
theorem torusFourierCoeff_dirDeriv {g : Torus2 → ℝ} (hg : IsSmoothTorus2 g) (k : ℝ)
    (j : ℤ × ℤ) :
    torusFourierCoeff (fun x : Torus2 ↦ ((dirDeriv k g x : ℝ) : ℂ)) j =
      dirDerivMult k j * torusFourierCoeff (fun x : Torus2 ↦ (g x : ℂ)) j := by
  have hfun : (fun x : Torus2 ↦ ((dirDeriv k g x : ℝ) : ℂ)) =
      fun x : Torus2 ↦ ((partialAlpha1 g x : ℝ) : ℂ) +
        (k : ℂ) * ((partialAlpha2 g x : ℝ) : ℂ) := by
    ext x
    simp [dirDeriv_apply]
  rw [hfun, torusFourierCoeff_add hg.partialAlpha1.ofReal.integrable
    (hg.partialAlpha2.ofReal.smul (k : ℂ)).integrable,
    torusFourierCoeff_smul, torusFourierCoeff_partialAlpha1 hg,
    torusFourierCoeff_partialAlpha2 hg, dirDerivMult_apply]
  ring

private theorem signType_coe_eq_real_sign (t : ℝ) :
    ((SignType.sign t : ℝ) : ℂ) = (Real.sign t : ℂ) := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [sign_neg h, Real.sign_of_neg h]; simp
  · rw [h, sign_zero, Real.sign_zero]; simp
  · rw [sign_pos h, Real.sign_of_pos h]; simp

/-- Complexified agreement of `hilbertTransform k` on `(f.evalTorus ·).re` with
`(hilbertCLM σ k f).evalTorus` for real-valued `f ∈ AnalyticTorusFn σ` (`σ > 0`). -/
theorem ofReal_hilbertTransform_evalTorus_re {σ : ℝ} (hσ : 0 < σ) (k : ℝ)
    {f : AnalyticTorusFn σ} (hf_real : ∀ α : ℝ × ℝ, (f.evalR α).im = 0) (x : Torus2) :
    ((hilbertTransform k (fun y : Torus2 ↦ (f.evalTorus y).re) x : ℝ) : ℂ) =
      (hilbertCLM σ k f).evalTorus x := by
  have hfR_eq : (fun y : Torus2 ↦ ((f.evalTorus y).re : ℂ)) = f.evalTorus :=
    funext (ofReal_evalTorus_re hf_real)
  rw [← hilbertTransformC_real_eq, hfR_eq, hilbertTransformC_def, evalTorus_eq_tsum_torusFourier]
  refine tsum_congr fun j ↦ ?_
  rw [torusFourierCoeff_evalTorus hσ f j, coeff_hilbertCLM, hilbertMult_apply,
    signType_coe_eq_real_sign]

/-- Real-part agreement of `hilbertTransform k` on `(f.evalTorus ·).re` with
`((hilbertCLM σ k f).evalTorus ·).re` for real-valued `f ∈ AnalyticTorusFn σ` (`σ > 0`). -/
theorem hilbertTransform_evalTorus_re {σ : ℝ} (hσ : 0 < σ) (k : ℝ) {f : AnalyticTorusFn σ}
    (hf_real : ∀ α : ℝ × ℝ, (f.evalR α).im = 0) (x : Torus2) :
    hilbertTransform k (fun y : Torus2 ↦ (f.evalTorus y).re) x =
      ((hilbertCLM σ k f).evalTorus x).re := by
  have h := congrArg Complex.re (ofReal_hilbertTransform_evalTorus_re hσ k hf_real x)
  simpa using h

/-- Complexified agreement of `dirDeriv k` on `(f.evalTorus ·).re` with
`(dirDerivCLM h k f).evalTorus` for real-valued `f ∈ AnalyticTorusFn σ₁` (`0 < ρ < σ₁`). -/
theorem ofReal_dirDeriv_evalTorus_re {σ₁ ρ : ℝ} (hρ_pos : 0 < ρ) (h : ρ < σ₁) (k : ℝ)
    {f : AnalyticTorusFn σ₁} (hf_real : ∀ α : ℝ × ℝ, (f.evalR α).im = 0) (x : Torus2) :
    ((dirDeriv k (fun y : Torus2 ↦ (f.evalTorus y).re) x : ℝ) : ℂ) =
      (dirDerivCLM h k f).evalTorus x := by
  have hσ₁ : 0 < σ₁ := hρ_pos.trans h
  have hfR : IsSmoothTorus2 (fun y : Torus2 ↦ (f.evalTorus y).re) :=
    isSmoothTorus2_evalTorus_re hσ₁ f
  refine eq_of_torusFourierCoeff_eq (hfR.dirDeriv k).ofReal
    (isSmoothTorus2C_evalTorus hρ_pos (dirDerivCLM h k f)) (fun j ↦ ?_) x
  rw [torusFourierCoeff_dirDeriv hfR k j, funext (ofReal_evalTorus_re hf_real),
    torusFourierCoeff_evalTorus hσ₁ f j, torusFourierCoeff_evalTorus hρ_pos _ j,
    coeff_dirDerivCLM, dirDerivMult_apply]
  push_cast
  ring

/-- Real-part agreement of `dirDeriv k` on `(f.evalTorus ·).re` with
`((dirDerivCLM h k f).evalTorus ·).re` for real-valued `f ∈ AnalyticTorusFn σ₁` (`0 < ρ < σ₁`). -/
theorem dirDeriv_evalTorus_re {σ₁ ρ : ℝ} (hρ_pos : 0 < ρ) (h : ρ < σ₁) (k : ℝ)
    {f : AnalyticTorusFn σ₁} (hf_real : ∀ α : ℝ × ℝ, (f.evalR α).im = 0) (x : Torus2) :
    dirDeriv k (fun y : Torus2 ↦ (f.evalTorus y).re) x =
      ((dirDerivCLM h k f).evalTorus x).re := by
  have h1 := congrArg Complex.re (ofReal_dirDeriv_evalTorus_re hρ_pos h k hf_real x)
  simpa using h1

private theorem ofReal_dirDerivSq_evalTorus_re {σ₁ ρ : ℝ} (hρ_pos : 0 < ρ) (h : ρ < σ₁) (k : ℝ)
    {f : AnalyticTorusFn σ₁} (hf_real : ∀ α : ℝ × ℝ, (f.evalR α).im = 0) (x : Torus2) :
    ((dirDeriv k (dirDeriv k (fun y : Torus2 ↦ (f.evalTorus y).re)) x : ℝ) : ℂ) =
      (dirDerivSqCLM h k f).evalTorus x := by
  have hσ₁ : 0 < σ₁ := hρ_pos.trans h
  have hfR : IsSmoothTorus2 (fun y : Torus2 ↦ (f.evalTorus y).re) :=
    isSmoothTorus2_evalTorus_re hσ₁ f
  refine eq_of_torusFourierCoeff_eq ((hfR.dirDeriv k).dirDeriv k).ofReal
    (isSmoothTorus2C_evalTorus hρ_pos (dirDerivSqCLM h k f)) (fun j ↦ ?_) x
  rw [torusFourierCoeff_dirDeriv (hfR.dirDeriv k) k j, torusFourierCoeff_dirDeriv hfR k j,
    funext (ofReal_evalTorus_re hf_real), torusFourierCoeff_evalTorus hσ₁ f j,
    torusFourierCoeff_evalTorus hρ_pos _ j, coeff_dirDerivSqCLM, ← mul_assoc, dirDerivMult_sq]
  push_cast
  ring

private theorem ofReal_hilbertDirDeriv_evalTorus_re {σ₁ ρ : ℝ} (hρ_pos : 0 < ρ) (h : ρ < σ₁)
    (k : ℝ) {f : AnalyticTorusFn σ₁} (hf_real : ∀ α : ℝ × ℝ, (f.evalR α).im = 0) (x : Torus2) :
    ((dirDeriv k (hilbertTransform k (fun y : Torus2 ↦ (f.evalTorus y).re)) x : ℝ) : ℂ) =
      (hilbertDirDerivCLM h k f).evalTorus x := by
  have hσ₁ : 0 < σ₁ := hρ_pos.trans h
  have hfR : IsSmoothTorus2 (fun y : Torus2 ↦ (f.evalTorus y).re) :=
    isSmoothTorus2_evalTorus_re hσ₁ f
  refine eq_of_torusFourierCoeff_eq ((hfR.hilbertTransform k).dirDeriv k).ofReal
    (isSmoothTorus2C_evalTorus hρ_pos (hilbertDirDerivCLM h k f)) (fun j ↦ ?_) x
  rw [torusFourierCoeff_dirDeriv (hfR.hilbertTransform k) k j,
    funext (ofReal_hilbertTransform_evalTorus_re hσ₁ k hf_real),
    torusFourierCoeff_evalTorus hσ₁ _ j, coeff_hilbertCLM,
    torusFourierCoeff_evalTorus hρ_pos _ j, coeff_hilbertDirDerivCLM,
    signType_coe_eq_real_sign, ← hilbertMult_apply]
  have hcomm : dirDerivMult k j * (hilbertMult k j * f.coeff j) =
      (hilbertMult k j * dirDerivMult k j) * f.coeff j := by ring
  rw [hcomm, hilbertMult_mul_dirDerivMult]

private theorem ofReal_hilbertDirDerivSq_evalTorus_re {σ₁ ρ : ℝ} (hρ_pos : 0 < ρ) (h : ρ < σ₁)
    (k : ℝ) {f : AnalyticTorusFn σ₁} (hf_real : ∀ α : ℝ × ℝ, (f.evalR α).im = 0) (x : Torus2) :
    ((dirDeriv k (dirDeriv k
        (hilbertTransform k (fun y : Torus2 ↦ (f.evalTorus y).re))) x : ℝ) : ℂ) =
      (hilbertDirDerivSqCLM h k f).evalTorus x := by
  have hσ₁ : 0 < σ₁ := hρ_pos.trans h
  have hfR : IsSmoothTorus2 (fun y : Torus2 ↦ (f.evalTorus y).re) :=
    isSmoothTorus2_evalTorus_re hσ₁ f
  refine eq_of_torusFourierCoeff_eq (((hfR.hilbertTransform k).dirDeriv k).dirDeriv k).ofReal
    (isSmoothTorus2C_evalTorus hρ_pos (hilbertDirDerivSqCLM h k f)) (fun j ↦ ?_) x
  rw [torusFourierCoeff_dirDeriv ((hfR.hilbertTransform k).dirDeriv k) k j,
    funext (ofReal_hilbertDirDeriv_evalTorus_re hρ_pos h k hf_real),
    torusFourierCoeff_evalTorus hρ_pos _ j, coeff_hilbertDirDerivCLM,
    torusFourierCoeff_evalTorus hρ_pos _ j, coeff_hilbertDirDerivSqCLM, dirDerivMult_apply]
  push_cast
  ring

private theorem periodic_op_evalTorus_coe {σ : ℝ} (hσ : 0 < σ) {η : AnalyticTorusFn σ}
    (hη_per : η ∈ periodicSubspace σ) (hη_real : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (k α₁ α₂ : ℝ) :
    let ηR : Torus2 → ℝ := fun y ↦ (η.evalTorus y).re
    let y : Torus2 := ((α₁ : Circle2Pi), (α₂ : Circle2Pi))
    ((dirDeriv k ηR y : ℝ) : ℂ) = d1Eta1DC η α₁ ∧
      ((dirDeriv k (hilbertTransform k ηR) y : ℝ) : ℂ) = hd1Eta1DC η α₁ ∧
      ((dirDeriv k (dirDeriv k ηR) y : ℝ) : ℂ) = d2Eta1DC η α₁ ∧
      ((dirDeriv k (dirDeriv k (hilbertTransform k ηR)) y : ℝ) : ℂ) = hd2Eta1DC η α₁ := by
  intro ηR y
  have hσ2_pos : 0 < σ / 2 := half_pos hσ
  have hσ2_lt : σ / 2 < σ := half_lt_self hσ
  have hper := mem_periodicSubspace_iff.mp hη_per
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ofReal_dirDeriv_evalTorus_re hσ2_pos hσ2_lt k hη_real y, AnalyticTorusFn.evalTorus_coe,
      AnalyticTorusFn.evalR_eq_tsum, d1Eta1DC_def, AnalyticTorusFn.symbolEvalC_def]
    refine tsum_congr fun ⟨j₁, j₂⟩ ↦ ?_
    rcases eq_or_ne j₂ 0 with rfl | hj₂
    · simp [coeff_dirDerivCLM]
    · simp [hper j₁ j₂ hj₂]
  · rw [ofReal_hilbertDirDeriv_evalTorus_re hσ2_pos hσ2_lt k hη_real y,
      AnalyticTorusFn.evalTorus_coe, AnalyticTorusFn.evalR_eq_tsum, hd1Eta1DC_def,
      AnalyticTorusFn.symbolEvalC_def]
    refine tsum_congr fun ⟨j₁, j₂⟩ ↦ ?_
    rcases eq_or_ne j₂ 0 with rfl | hj₂
    · simp [coeff_hilbertDirDerivCLM]
    · simp [hper j₁ j₂ hj₂]
  · rw [ofReal_dirDerivSq_evalTorus_re hσ2_pos hσ2_lt k hη_real y, AnalyticTorusFn.evalTorus_coe,
      AnalyticTorusFn.evalR_eq_tsum, d2Eta1DC_def, AnalyticTorusFn.symbolEvalC_def]
    refine tsum_congr fun ⟨j₁, j₂⟩ ↦ ?_
    rcases eq_or_ne j₂ 0 with rfl | hj₂
    · simp [coeff_dirDerivSqCLM]
    · simp [hper j₁ j₂ hj₂]
  · rw [ofReal_hilbertDirDerivSq_evalTorus_re hσ2_pos hσ2_lt k hη_real y,
      AnalyticTorusFn.evalTorus_coe, AnalyticTorusFn.evalR_eq_tsum, hd2Eta1DC_def,
      AnalyticTorusFn.symbolEvalC_def]
    refine tsum_congr fun ⟨j₁, j₂⟩ ↦ ?_
    rcases eq_or_ne j₂ 0 with rfl | hj₂
    · simp [coeff_hilbertDirDerivSqCLM]
    · simp [hper j₁ j₂ hj₂]

private theorem evalTorus_re_projCLM {ρ : ℝ} (hρ_pos : 0 < ρ) (u : AnalyticTorusFn ρ)
    (x : Torus2) :
    ((projCLM ρ u).evalTorus x).re = projNonzero (fun y : Torus2 ↦ (u.evalTorus y).re) x := by
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  rw [projCLM_apply, AnalyticTorusFn.evalTorus_coe, AnalyticTorusFn.evalR_sub hρ_pos,
    Complex.sub_re, projNonzero_apply, AnalyticTorusFn.evalTorus_coe]
  congr 1
  have hp0 : (projZeroCLM ρ u).evalR (α₁, α₂) = u.coeff (0, 0) := by
    rw [AnalyticTorusFn.evalR_eq_tsum, tsum_eq_single ((0, 0) : ℤ × ℤ)]
    · simp
    · intro j hj; simp [hj]
  have hc0 : u.coeff (0, 0) = ∫ y : Torus2, u.evalTorus y ∂haarTorus2 := by
    rw [← torusFourierCoeff_evalTorus hρ_pos u (0, 0), torusFourierCoeff_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have h0 : -((0, 0) : ℤ × ℤ) = (0, 0) := by decide
    simp only [h0, torusFourier_zero, one_mul]
  rw [hp0, hc0, torusMean_def]
  exact (Complex.reCLM.integral_comp_comm (isSmoothTorus2C_evalTorus hρ_pos u).integrable).symm

/-- Canonical bridge between the bounded strip-analytic linearized residual `linResidualCLM` and
the smooth `Torus2` variational residual `linResidualOp` for any real-valued periodic wave profile
`η ∈ periodicSubspace σ` (`σ > 0`, `\tilde{J} \neq 0`) and real-valued perturbation
`(ηdot, τdot, bdot)`. -/
theorem evalTorus_re_linResidualCLM_eq_linResidualOp {σ σ₁ ρ : ℝ} (hσ : 0 < σ)
    {η : AnalyticTorusFn σ} (hη_per : η ∈ periodicSubspace σ)
    (hη_real : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (hJ : ∀ α : ℝ, arclengthSq1DC η α ≠ 0)
    {b : ℝ} (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) {ηdot : AnalyticTorusFn σ₁}
    (hηdot_real : ∀ α : ℝ × ℝ, (ηdot.evalR α).im = 0)
    (τdot bdot : ℝ) (x : Torus2) :
    ((linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, (τdot : ℂ), (bdot : ℂ))).evalTorus x).re =
      linResidualOp k g (fun y ↦ (η.evalTorus y).re) τ b
        (fun y ↦ (ηdot.evalTorus y).re) τdot bdot x := by
  let ηR : Torus2 → ℝ := fun y ↦ (η.evalTorus y).re
  let ηdotR : Torus2 → ℝ := fun y ↦ (ηdot.evalTorus y).re
  let qdot : AnalyticTorusFn σ₁ × ℂ × ℂ := (ηdot, (τdot : ℂ), (bdot : ℂ))
  let U : AnalyticTorusFn ρ := linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot
  rw [linResidualCLM_apply, evalTorus_re_projCLM hρ_pos U x, linResidualOp_def]
  have hB_eq : (fun y : Torus2 ↦ (U.evalTorus y).re) =
      linBernoulliExpr k g ηR τ b ηdotR τdot bdot := by
    ext y
    rcases y with ⟨y₁, y₂⟩
    obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective y₁
    obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective y₂
    set pt : Torus2 := ((α₁ : Circle2Pi), (α₂ : Circle2Pi))
    obtain ⟨hd1, hhd1, hd2, hhd2⟩ := periodic_op_evalTorus_coe hσ hη_per hη_real k α₁ α₂
    have hJ_eq : arclengthSq1DC η α₁ = ((surfaceArclengthSq k ηR pt : ℝ) : ℂ) := by
      rw [arclengthSq1DC_def, surfaceArclengthSq_def, ← hhd1, ← hd1]
      push_cast; ring
    have hJR_eq : arclengthSq1DR η α₁ = surfaceArclengthSq k ηR pt := by
      rw [arclengthSq1DR_def, hJ_eq, Complex.ofReal_re]
    have hJ_pos : 0 < surfaceArclengthSq k ηR pt :=
      hJR_eq ▸ arclengthSq1DR_pos hσ η hη_real hJ α₁
    have hinvJ32 : invArclengthPow321DC η α₁ =
        (((1 / (surfaceArclengthSq k ηR pt) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) := by
      rw [invArclengthPow321DC_ofReal η (im_arclengthSq1DC_ofReal hσ η hη_real α₁)
        (arclengthSq1DR_pos hσ η hη_real hJ α₁), hJR_eq]
      congr 1
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hJ_pos.le, one_div]
    have hκ_eq : curvature1DC η α₁ = ((surfaceCurvature k ηR pt : ℝ) : ℂ) := by
      rw [curvature1DC_def, surfaceCurvature_def, ← hhd1, ← hd2, ← hd1, ← hhd2, hinvJ32]
      push_cast; ring
    have heta_dot : ηdot.evalR (α₁, α₂) = (ηdotR pt : ℂ) :=
      (ofReal_evalTorus_re hηdot_real pt).symm
    have hd1_dot : (dirDerivCLM hρ_σ₁ k ηdot).evalR (α₁, α₂) =
        ((dirDeriv k ηdotR pt : ℝ) : ℂ) :=
      (ofReal_dirDeriv_evalTorus_re hρ_pos hρ_σ₁ k hηdot_real pt).symm
    have hhd1_dot : (hilbertDirDerivCLM hρ_σ₁ k ηdot).evalR (α₁, α₂) =
        ((dirDeriv k (hilbertTransform k ηdotR) pt : ℝ) : ℂ) :=
      (ofReal_hilbertDirDeriv_evalTorus_re hρ_pos hρ_σ₁ k hηdot_real pt).symm
    have hd2_dot : (dirDerivSqCLM hρ_σ₁ k ηdot).evalR (α₁, α₂) =
        ((dirDeriv k (dirDeriv k ηdotR) pt : ℝ) : ℂ) :=
      (ofReal_dirDerivSq_evalTorus_re hρ_pos hρ_σ₁ k hηdot_real pt).symm
    have hhd2_dot : (hilbertDirDerivSqCLM hρ_σ₁ k ηdot).evalR (α₁, α₂) =
        ((dirDeriv k (dirDeriv k (hilbertTransform k ηdotR)) pt : ℝ) : ℂ) :=
      (ofReal_hilbertDirDerivSq_evalTorus_re hρ_pos hρ_σ₁ k hηdot_real pt).symm
    have hU_eq : U.evalTorus pt =
        ((linBernoulliExpr k g ηR τ b ηdotR τdot bdot pt : ℝ) : ℂ) := by
      rw [AnalyticTorusFn.evalTorus_coe, evalR_linResidualUnprojCLM,
        linResidualUnprojPointwise_def]
      dsimp only [qdot]
      rw [hJ_eq, hκ_eq, hinvJ32, ← hhd1, ← hd1, ← hd2, ← hhd2,
        heta_dot, hd1_dot, hhd1_dot, hd2_dot, hhd2_dot,
        linBernoulliExpr_apply, linSurfaceCurvature_apply, linSurfaceArclengthSq_apply]
      push_cast
      ring
    exact (congrArg Complex.re hU_eq).trans (Complex.ofReal_re _)
  rw [hB_eq]

end Papers.arxiv_2208_05954
