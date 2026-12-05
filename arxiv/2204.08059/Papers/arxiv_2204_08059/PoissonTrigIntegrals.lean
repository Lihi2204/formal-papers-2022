module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Poisson-Kernel Fourier Integrals and Szegő Log-Cosine Integrals

This module proves the classical Poisson-kernel Fourier integrals and Szegő log-cosine integrals
used in the explicit spectral and rate-function computations for the 1D autoregressive and normal
drift Gauss–Markov examples in `arXiv:2204.08059` under standard Lean axioms:
- Fourier coefficients and total mass of the Poisson kernel on `[0, 2π]`
  (`integral_poissonKernel_mul_cexp_zero`, `integral_poissonKernel_mul_cexp`,
  `integral_poissonKernel_eq_two_pi`);
- inverse linear-cosine Fourier integrals (`integral_inv_one_sub_mul_cos_sub_mul_cexp`,
  `integral_inv_one_sub_mul_cos_mul_cexp`, `integral_inv_sub_mul_cos_mul_cexp`,
  `div_one_add_sqrt_eq_one_sub_sqrt_div`);
- Szegő log-cosine integrals (`integral_log_one_add_sq_sub_two_mul_cos`,
  `integral_log_one_sub_mul_cos`, `integral_log_one_sub_mul_cos_sub`,
  `integral_log_sub_mul_cos`, `integral_log_sub_mul_cos_sub`).

## Main declarations

- `Papers.arxiv_2204_08059.integral_poissonKernel_mul_cexp_zero`
- `Papers.arxiv_2204_08059.integral_poissonKernel_mul_cexp`
- `Papers.arxiv_2204_08059.integral_poissonKernel_eq_two_pi`
- `Papers.arxiv_2204_08059.div_one_add_sqrt_eq_one_sub_sqrt_div`
- `Papers.arxiv_2204_08059.integral_inv_one_sub_mul_cos_sub_mul_cexp`
- `Papers.arxiv_2204_08059.integral_inv_one_sub_mul_cos_mul_cexp`
- `Papers.arxiv_2204_08059.integral_inv_sub_mul_cos_mul_cexp`
- `Papers.arxiv_2204_08059.integral_log_one_add_sq_sub_two_mul_cos`
- `Papers.arxiv_2204_08059.integral_log_one_sub_mul_cos`
- `Papers.arxiv_2204_08059.integral_log_one_sub_mul_cos_sub`
- `Papers.arxiv_2204_08059.integral_log_sub_mul_cos`
- `Papers.arxiv_2204_08059.integral_log_sub_mul_cos_sub`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 1.1, 1D autoregressive example (lines 473–482): `integral_log_sub_mul_cos`,
    `integral_inv_sub_mul_cos_mul_cexp`.
  - Section 1.2, normal-drift example (lines 669–686): `integral_log_one_sub_mul_cos_sub`,
    `integral_inv_one_sub_mul_cos_sub_mul_cexp`, `div_one_add_sqrt_eq_one_sub_sqrt_div`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory Complex

/-! ### 1. Poisson-Kernel Fourier Integrals -/

section PoissonKernel

private lemma one_sub_abs_sq_le_poissonDenom (r θ : ℝ) :
    (1 - |r|) ^ 2 ≤ 1 + r ^ 2 - 2 * r * Real.cos θ := by
  have hcos : r * Real.cos θ ≤ |r| := by
    calc r * Real.cos θ ≤ |r * Real.cos θ| := le_abs_self _
      _ = |r| * |Real.cos θ| := abs_mul r (Real.cos θ)
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)
      _ = |r| := mul_one _
  have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
  nlinarith

private lemma poissonDenom_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < 1 + r ^ 2 - 2 * r * Real.cos θ :=
  lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr)) (one_sub_abs_sq_le_poissonDenom r θ)

private lemma one_sub_mul_cos_pos {ϱ : ℝ} (hϱ : |ϱ| < 1) (θ : ℝ) :
    0 < 1 - ϱ * Real.cos θ := by
  have hcos : ϱ * Real.cos θ ≤ |ϱ| := by
    calc ϱ * Real.cos θ ≤ |ϱ * Real.cos θ| := le_abs_self _
      _ = |ϱ| * |Real.cos θ| := abs_mul ϱ (Real.cos θ)
      _ ≤ |ϱ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg ϱ)
      _ = |ϱ| := mul_one _
  linarith

private lemma intervalIntegral_two_pi_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : Function.Periodic f (2 * Real.pi)) (ϑ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ - ϑ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  rw [intervalIntegral.integral_comp_sub_right f ϑ, show (0 : ℝ) - ϑ = -ϑ from zero_sub ϑ,
    show 2 * Real.pi - ϑ = -ϑ + 2 * Real.pi from sub_eq_neg_add (2 * Real.pi) ϑ,
    hf.intervalIntegral_add_eq (-ϑ) 0, zero_add]

private lemma norm_cexp_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_cexp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-θ)

private lemma cexp_I_mul_int_mul_two_pi (m : ℤ) :
    Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi : ℂ)) = 1 := by
  have h : Complex.I * (m : ℂ) * (2 * Real.pi : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma fourier_cexp_integral (m : ℤ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, ↓reduceIte, Complex.real_smul, mul_one]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    exact inv_mul_cancel₀ hpi
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hint := integral_exp_mul_complex (a := 0) (b := 2 * Real.pi) hc
    have harg : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (m : ℂ) * (2 * Real.pi : ℂ) := by push_cast; ring
    rw [hint, harg, cexp_I_mul_int_mul_two_pi m]
    simp

private lemma poissonKernel_complex_eq {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    (((1 - r ^ 2 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) =
      (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ +
        ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
          (1 - (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))⁻¹ := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  set w : ℂ := (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_ofReal θ, mul_one]
    exact hr
  have hw_norm : ‖w‖ < 1 := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_I_mul_ofReal θ, mul_one]
    exact hr
  have hz_ne : 1 - z ≠ 0 := fun h ↦ by
    have h1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hz_norm
    exact lt_irrefl (1 : ℝ) hz_norm
  have hw_ne : 1 - w ≠ 0 := fun h ↦ by
    have h1 : w = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hw_norm
    exact lt_irrefl (1 : ℝ) hw_norm
  have hzw_mul : z * w = (r : ℂ) ^ 2 := by
    dsimp [z, w]
    calc (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
        = (r : ℂ) ^ 2 *
            (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) := by ring
      _ = (r : ℂ) ^ 2 * Complex.exp (Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_add]
      _ = (r : ℂ) ^ 2 := by
        rw [show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
  have hzw_add : z + w = 2 * (r : ℂ) * (Real.cos θ : ℂ) := by
    dsimp [z, w]
    have h2cos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
        2 * (Real.cos θ : ℂ) := by
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring,
        ← Complex.two_cos, Complex.ofReal_cos]
    rw [← mul_add, h2cos]
    ring
  have hden_zw : (1 - z) * (1 - w) = ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) := by
    calc (1 - z) * (1 - w) = 1 - (z + w) + z * w := by ring
      _ = 1 + (r : ℂ) ^ 2 - 2 * (r : ℂ) * (Real.cos θ : ℂ) := by
        rw [hzw_add, hzw_mul]; ring
      _ = ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) := by push_cast; ring
  have hnum_zw : (1 - w) + w * (1 - z) = ((1 - r ^ 2 : ℝ) : ℂ) := by
    calc (1 - w) + w * (1 - z) = 1 - z * w := by ring
      _ = ((1 - r ^ 2 : ℝ) : ℂ) := by rw [hzw_mul]; push_cast; ring
  calc (((1 - r ^ 2 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ)
      = ((1 - r ^ 2 : ℝ) : ℂ) / ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) := by
        push_cast; rfl
    _ = ((1 - w) + w * (1 - z)) / ((1 - z) * (1 - w)) := by rw [hnum_zw, hden_zw]
    _ = (1 - z)⁻¹ + w * (1 - w)⁻¹ := by field_simp [hz_ne, hw_ne]

/-- Unshifted Poisson-kernel Fourier integral on `[0, 2π]`:
`(2π)⁻¹ ∫_0^{2π} ((1 - r²) / (1 + r² - 2 r cos θ)) e^{-i n θ} dθ = r^{|n|}` for `|r| < 1`. -/
theorem integral_poissonKernel_mul_cexp_zero {r : ℝ} (hr : |r| < 1) (n : ℤ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((1 - r ^ 2 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      (r : ℂ) ^ n.natAbs := by
  let z : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let w : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  let c : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  let F : ℕ → ℝ → ℂ := fun k θ ↦ (z θ ^ k + w θ ^ (k + 1)) * c θ
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hz_norm : ∀ θ : ℝ, ‖z θ‖ = |r| := fun θ ↦ by simp [z, norm_cexp_I_mul_ofReal θ]
  have hw_norm : ∀ θ : ℝ, ‖w θ‖ = |r| := fun θ ↦ by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_I_mul_ofReal θ, mul_one]
  have hc_norm : ∀ θ : ℝ, ‖c θ‖ = 1 := fun θ ↦ by
    have h : -Complex.I * (n : ℂ) * (θ : ℂ) = ((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [c]; rw [h]; exact Complex.norm_exp_ofReal_mul_I _
  have htsum : ∀ θ : ℝ, (∑' k : ℕ, F k θ) =
      (((1 - r ^ 2 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) * c θ := fun θ ↦ by
    have hz_sum : Summable fun k : ℕ ↦ z θ ^ k :=
      summable_geometric_of_norm_lt_one (by simpa [hz_norm θ] using hr)
    have hw_sum : Summable fun k : ℕ ↦ w θ ^ (k + 1) := by
      have h0 : Summable fun k : ℕ ↦ w θ ^ k :=
        summable_geometric_of_norm_lt_one (by simpa [hw_norm θ] using hr)
      simpa only [pow_succ'] using h0.mul_left (w θ)
    have hF_sum : (∑' k : ℕ, F k θ) = ((∑' k : ℕ, z θ ^ k) + ∑' k : ℕ, w θ ^ (k + 1)) * c θ := by
      simp only [F, add_mul]
      rw [(hz_sum.mul_right (c θ)).tsum_add (hw_sum.mul_right (c θ)), tsum_mul_right,
        tsum_mul_right, ← add_mul]
    have hw_tsum : (∑' k : ℕ, w θ ^ (k + 1)) = w θ * (1 - w θ)⁻¹ := by
      simp only [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by simpa [hw_norm θ] using hr)]
    rw [hF_sum, tsum_geometric_of_norm_lt_one (by simpa [hz_norm θ] using hr),
      hw_tsum, ← poissonKernel_complex_eq hr θ]
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    Continuous.integrableOn_Ioc (by dsimp [F, z, w, c]; fun_prop)
  have hF_norm_sum : Summable fun k : ℕ ↦ ∫ θ, ‖F k θ‖ ∂μ := by
    have hmono : ∀ k : ℕ, ∫ θ, ‖F k θ‖ ∂μ ≤ (2 * Real.pi) * (|r| ^ k + |r| ^ (k + 1)) := fun k ↦ by
      have hle : ∀ θ : ℝ, ‖F k θ‖ ≤ |r| ^ k + |r| ^ (k + 1) := fun θ ↦ by
        calc ‖F k θ‖ = ‖z θ ^ k + w θ ^ (k + 1)‖ * ‖c θ‖ := norm_mul _ _
          _ = ‖z θ ^ k + w θ ^ (k + 1)‖ := by rw [hc_norm θ, mul_one]
          _ ≤ ‖z θ ^ k‖ + ‖w θ ^ (k + 1)‖ := norm_add_le _ _
          _ ≤ ‖z θ‖ ^ k + ‖w θ‖ ^ (k + 1) := add_le_add (norm_pow_le _ _) (norm_pow_le _ _)
          _ = |r| ^ k + |r| ^ (k + 1) := by rw [hz_norm θ, hw_norm θ]
      calc ∫ θ, ‖F k θ‖ ∂μ ≤ ∫ _ : ℝ, (|r| ^ k + |r| ^ (k + 1)) ∂μ :=
            integral_mono (hF_int k).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hle
        _ = (2 * Real.pi) * (|r| ^ k + |r| ^ (k + 1)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity),
              sub_zero]
    have hgeom : Summable fun k : ℕ ↦ |r| ^ k := summable_geometric_of_lt_one (abs_nonneg r) hr
    exact Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hmono
      ((hgeom.add (by simpa only [pow_succ'] using hgeom.mul_left |r|)).mul_left (2 * Real.pi))
  have hhasSum := (hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum).mul_left
    ((2 * Real.pi : ℝ)⁻¹ : ℂ)
  have hIoc_eq : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ, (∑' k : ℕ, F k θ) ∂μ =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((1 - r ^ 2 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    simp_rw [htsum]
    rfl
  rw [hIoc_eq] at hhasSum
  have hterm : ∀ k : ℕ, ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ, F k θ ∂μ =
      (if (k : ℤ) = n then (r : ℂ) ^ k else 0) +
        (if -((k : ℤ) + 1) = n then (r : ℂ) ^ (k + 1) else 0) := fun k ↦ by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hF_split : ∀ θ : ℝ, F k θ =
        (r : ℂ) ^ k * Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ)) +
          (r : ℂ) ^ (k + 1) *
            Complex.exp (Complex.I * ((-((k : ℤ) + 1) - n : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
      have h1 : (k : ℂ) * (Complex.I * (θ : ℂ)) + (-Complex.I * (n : ℂ) * (θ : ℂ)) =
          Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ) := by push_cast; ring
      have h2 : ((k + 1 : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)) + (-Complex.I * (n : ℂ) * (θ : ℂ)) =
          Complex.I * ((-((k : ℤ) + 1) - n : ℤ) : ℂ) * (θ : ℂ) := by push_cast; ring
      dsimp [F, z, w, c]
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, add_mul]
      congr 1
      · rw [mul_assoc, ← Complex.exp_add, h1]
      · rw [mul_assoc, ← Complex.exp_add, h2]
    simp_rw [hF_split]
    have hi1 : IntervalIntegrable
        (fun θ : ℝ ↦ (r : ℂ) ^ k * Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (r : ℂ) ^ (k + 1) *
          Complex.exp (Complex.I * ((-((k : ℤ) + 1) - n : ℤ) : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, mul_add]
    have hmul1 : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((r : ℂ) ^ k * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ))) =
        if (k : ℤ) = n then (r : ℂ) ^ k else 0 := by
      rw [mul_left_comm, fourier_cexp_integral ((k : ℤ) - n)]
      simp only [sub_eq_zero]
      split_ifs <;> simp
    have hmul2 : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((r : ℂ) ^ (k + 1) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((-((k : ℤ) + 1) - n : ℤ) : ℂ) * (θ : ℂ))) =
        if -((k : ℤ) + 1) = n then (r : ℂ) ^ (k + 1) else 0 := by
      rw [mul_left_comm, fourier_cexp_integral (-((k : ℤ) + 1) - n)]
      simp only [sub_eq_zero]
      split_ifs <;> simp
    rw [hmul1, hmul2]
  simp_rw [hterm] at hhasSum
  have htarget : HasSum (fun k : ℕ ↦
      (if (k : ℤ) = n then (r : ℂ) ^ k else 0) +
        (if -((k : ℤ) + 1) = n then (r : ℂ) ^ (k + 1) else 0)) ((r : ℂ) ^ n.natAbs) := by
    rcases le_or_gt 0 n with hn | hn
    · have hfn : (fun k : ℕ ↦ (if (k : ℤ) = n then (r : ℂ) ^ k else 0) +
            (if -((k : ℤ) + 1) = n then (r : ℂ) ^ (k + 1) else 0)) =
          fun k : ℕ ↦ if k = n.natAbs then (r : ℂ) ^ n.natAbs else 0 := by
        ext k
        split_ifs with h1 h2
        all_goals try omega
        · rw [add_zero, show k = n.natAbs by omega]
        · rw [add_zero]
      rw [hfn]
      exact hasSum_ite_eq n.natAbs ((r : ℂ) ^ n.natAbs)
    · have hfn : (fun k : ℕ ↦ (if (k : ℤ) = n then (r : ℂ) ^ k else 0) +
            (if -((k : ℤ) + 1) = n then (r : ℂ) ^ (k + 1) else 0)) =
          fun k : ℕ ↦ if k = n.natAbs - 1 then (r : ℂ) ^ n.natAbs else 0 := by
        ext k
        split_ifs with h1 h2 h3
        all_goals try omega
        · rw [zero_add, show k + 1 = n.natAbs by omega]
        · rw [add_zero]
      rw [hfn]
      exact hasSum_ite_eq (n.natAbs - 1) ((r : ℂ) ^ n.natAbs)
  exact hhasSum.unique htarget

/-- Phase-shifted Poisson-kernel Fourier integral on `[0, 2π]`:
`(2π)⁻¹ ∫_0^{2π} ((1 - r²) / (1 + r² - 2 r cos(θ - ϑ))) e^{-i n θ} dθ = r^{|n|} e^{-i n ϑ}`
for `|r| < 1`. -/
theorem integral_poissonKernel_mul_cexp {r : ℝ} (hr : |r| < 1) (n : ℤ) (ϑ : ℝ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((1 - r ^ 2 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos (θ - ϑ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      ((r : ℂ) ^ n.natAbs) * Complex.exp (-Complex.I * (n : ℂ) * (ϑ : ℂ)) := by
  let f : ℝ → ℂ := fun φ ↦
    (((1 - r ^ 2 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos φ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))
  have hf_per : Function.Periodic f (2 * Real.pi) := fun φ ↦ by
    have harg : -Complex.I * (n : ℂ) * ((φ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (n : ℂ) * (φ : ℂ) + Complex.I * (-n : ℤ) * (2 * Real.pi : ℂ) := by
      push_cast; ring
    dsimp [f]
    rw [Real.cos_add_two_pi, harg, Complex.exp_add, cexp_I_mul_int_mul_two_pi (-n), mul_one]
  have hsplit : ∀ θ : ℝ,
      (((1 - r ^ 2 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos (θ - ϑ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
        f (θ - ϑ) * Complex.exp (-Complex.I * (n : ℂ) * (ϑ : ℂ)) := fun θ ↦ by
    have harg : -Complex.I * (n : ℂ) * (θ : ℂ) =
        -Complex.I * (n : ℂ) * ((θ - ϑ : ℝ) : ℂ) + (-Complex.I * (n : ℂ) * (ϑ : ℂ)) := by
      push_cast; ring
    dsimp [f]; rw [harg, Complex.exp_add, ← mul_assoc]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_mul_const, intervalIntegral_two_pi_sub f hf_per ϑ,
    ← mul_assoc, integral_poissonKernel_mul_cexp_zero hr n]

/-- Total mass of the Poisson kernel on `[0, 2π]`:
`∫_0^{2π} (1 - r²) / (1 + r² - 2 r cos θ) dθ = 2π` for `|r| < 1`. -/
theorem integral_poissonKernel_eq_two_pi {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) =
      2 * Real.pi := by
  have h0 := integral_poissonKernel_mul_cexp_zero hr 0
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Int.natAbs_zero, pow_zero] at h0
  rw [intervalIntegral.integral_ofReal] at h0
  have hreal : (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) = 1 := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_mul, Complex.ofReal_inv] using h0
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)
      = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    _ = 2 * Real.pi := by rw [hreal, mul_one]

end PoissonKernel

/-! ### 2. Inverse Linear-Cosine Fourier Integrals -/

section InverseCosine

/-- Algebraic rationalization identity `ϱ / (1 + √(1 - ϱ²)) = (1 - √(1 - ϱ²)) / ϱ`. -/
theorem div_one_add_sqrt_eq_one_sub_sqrt_div {ϱ : ℝ} (hϱ : ϱ ≠ 0) (hle : ϱ ^ 2 ≤ 1) :
    ϱ / (1 + Real.sqrt (1 - ϱ ^ 2)) = (1 - Real.sqrt (1 - ϱ ^ 2)) / ϱ := by
  have hs_nonneg : 0 ≤ Real.sqrt (1 - ϱ ^ 2) := Real.sqrt_nonneg _
  have hden : 1 + Real.sqrt (1 - ϱ ^ 2) ≠ 0 := by linarith
  have hs_sq : Real.sqrt (1 - ϱ ^ 2) ^ 2 = 1 - ϱ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hle)
  rw [div_eq_div_iff hden hϱ]
  nlinarith

private lemma poissonParam_abs_lt_one {ϱ : ℝ} (hϱ : |ϱ| < 1) :
    |ϱ / (1 + Real.sqrt (1 - ϱ ^ 2))| < 1 := by
  have hsq_lt : ϱ ^ 2 < 1 := by nlinarith [abs_lt.mp hϱ]
  have hs_pos : 0 < Real.sqrt (1 - ϱ ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hsq_lt)
  have hden_pos : 0 < 1 + Real.sqrt (1 - ϱ ^ 2) := by linarith
  rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
  linarith

private lemma inv_one_sub_mul_cos_eq_poisson {ϱ : ℝ} (hϱ : |ϱ| < 1) (φ : ℝ) :
    (1 - ϱ * Real.cos φ)⁻¹ =
      (Real.sqrt (1 - ϱ ^ 2))⁻¹ *
        ((1 - (ϱ / (1 + Real.sqrt (1 - ϱ ^ 2))) ^ 2) /
          (1 + (ϱ / (1 + Real.sqrt (1 - ϱ ^ 2))) ^ 2 -
            2 * (ϱ / (1 + Real.sqrt (1 - ϱ ^ 2))) * Real.cos φ)) := by
  set s : ℝ := Real.sqrt (1 - ϱ ^ 2)
  set r : ℝ := ϱ / (1 + s)
  have hsq_lt : ϱ ^ 2 < 1 := by nlinarith [abs_lt.mp hϱ]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hsq_lt)
  have hs_sq : s ^ 2 = 1 - ϱ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsq_lt.le)
  have hden_pos : 0 < 1 + s := by linarith
  have h1r : 1 + r ^ 2 = 2 / (1 + s) := by
    dsimp [r]; field_simp [hden_pos.ne']; nlinarith [hs_sq]
  have h2r : 1 - r ^ 2 = 2 * s / (1 + s) := by
    dsimp [r]; field_simp [hden_pos.ne']; nlinarith [hs_sq]
  have hcos_ne : 1 - ϱ * Real.cos φ ≠ 0 := (one_sub_mul_cos_pos hϱ φ).ne'
  have hp_id : 1 + r ^ 2 - 2 * r * Real.cos φ = (2 / (1 + s)) * (1 - ϱ * Real.cos φ) := by
    rw [h1r]; dsimp [r]; field_simp [hden_pos.ne']
  rw [h2r, hp_id]
  field_simp [hs_pos.ne', hden_pos.ne', hcos_ne]

/-- Phase-shifted inverse linear-cosine Fourier integral on `[0, 2π]`:
`(2π)⁻¹ ∫_0^{2π} (1 - ϱ cos(θ - ϑ))⁻¹ e^{-i n θ} dθ =
  (1 - ϱ²)^{-1/2} (ϱ / (1 + √(1 - ϱ²)))^{|n|} e^{-i n ϑ}` for `|ϱ| < 1`. -/
theorem integral_inv_one_sub_mul_cos_sub_mul_cexp {ϱ : ℝ} (hϱ : |ϱ| < 1) (n : ℤ) (ϑ : ℝ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((1 - ϱ * Real.cos (θ - ϑ))⁻¹ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      (((Real.sqrt (1 - ϱ ^ 2))⁻¹ : ℝ) : ℂ) *
        (((ϱ / (1 + Real.sqrt (1 - ϱ ^ 2)) : ℝ) : ℂ) ^ n.natAbs) *
        Complex.exp (-Complex.I * (n : ℂ) * (ϑ : ℂ)) := by
  set r : ℝ := ϱ / (1 + Real.sqrt (1 - ϱ ^ 2))
  have hr : |r| < 1 := poissonParam_abs_lt_one hϱ
  have hrewrite : ∀ θ : ℝ,
      (((1 - ϱ * Real.cos (θ - ϑ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
        (((Real.sqrt (1 - ϱ ^ 2))⁻¹ : ℝ) : ℂ) *
          ((((1 - r ^ 2 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos (θ - ϑ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) := fun θ ↦ by
    rw [inv_one_sub_mul_cos_eq_poisson hϱ (θ - ϑ), Complex.ofReal_mul, mul_assoc]
  simp_rw [hrewrite]
  rw [intervalIntegral.integral_const_mul, mul_left_comm,
    integral_poissonKernel_mul_cexp hr n ϑ, ← mul_assoc]

/-- Unshifted inverse linear-cosine Fourier integral on `[0, 2π]`. -/
theorem integral_inv_one_sub_mul_cos_mul_cexp {ϱ : ℝ} (hϱ : |ϱ| < 1) (n : ℤ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((1 - ϱ * Real.cos θ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      (((Real.sqrt (1 - ϱ ^ 2))⁻¹ : ℝ) : ℂ) *
        (((ϱ / (1 + Real.sqrt (1 - ϱ ^ 2)) : ℝ) : ℂ) ^ n.natAbs) := by
  simpa using integral_inv_one_sub_mul_cos_sub_mul_cexp hϱ n 0

/-- Scaled inverse linear-cosine Fourier integral `(a - b cos θ)⁻¹` on `[0, 2π]`,
for `0 < a` and `|b| < a`. -/
theorem integral_inv_sub_mul_cos_mul_cexp {a b : ℝ} (ha : 0 < a) (hb : |b| < a) (n : ℤ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((a - b * Real.cos θ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      (((Real.sqrt (a ^ 2 - b ^ 2))⁻¹ : ℝ) : ℂ) *
        (((b / (a + Real.sqrt (a ^ 2 - b ^ 2)) : ℝ) : ℂ) ^ n.natAbs) := by
  have hϱ : |b / a| < 1 := by
    rw [abs_div, abs_of_pos ha]
    exact (div_lt_one ha).mpr hb
  have hrew : ∀ θ : ℝ,
      (((a - b * Real.cos θ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
        ((a⁻¹ : ℝ) : ℂ) *
          ((((1 - (b / a) * Real.cos θ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) := fun θ ↦ by
    have h1 : (a - b * Real.cos θ)⁻¹ = a⁻¹ * (1 - (b / a) * Real.cos θ)⁻¹ := by
      rw [← mul_inv]; congr 1; field_simp [ha.ne']
    rw [h1, Complex.ofReal_mul, mul_assoc]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, mul_left_comm,
    integral_inv_one_sub_mul_cos_mul_cexp hϱ n]
  have hsq : a * Real.sqrt (1 - (b / a) ^ 2) = Real.sqrt (a ^ 2 - b ^ 2) := by
    calc a * Real.sqrt (1 - (b / a) ^ 2)
        = Real.sqrt (a ^ 2) * Real.sqrt (1 - (b / a) ^ 2) := by rw [Real.sqrt_sq ha.le]
      _ = Real.sqrt (a ^ 2 * (1 - (b / a) ^ 2)) := (Real.sqrt_mul (sq_nonneg a) _).symm
      _ = Real.sqrt (a ^ 2 - b ^ 2) := by congr 1; field_simp [ha.ne']
  have hcoef : a⁻¹ * (Real.sqrt (1 - (b / a) ^ 2))⁻¹ = (Real.sqrt (a ^ 2 - b ^ 2))⁻¹ := by
    rw [← mul_inv, hsq]
  have hpow : (b / a) / (1 + Real.sqrt (1 - (b / a) ^ 2)) =
      b / (a + Real.sqrt (a ^ 2 - b ^ 2)) := by
    rw [div_div b a _, mul_add, mul_one, hsq]
  rw [← mul_assoc, ← Complex.ofReal_mul, hcoef, hpow]

end InverseCosine

/-! ### 3. Szegő Log-Cosine Integrals -/

section LogCosine

/-- Szegő Poisson log-integral on `[0, 2π]`:
`∫_0^{2π} ln(1 + r² - 2 r cos θ) dθ = 0` for `|r| < 1`. -/
theorem integral_log_one_add_sq_sub_two_mul_cos {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (1 + r ^ 2 - 2 * r * Real.cos θ) = 0 := by
  let F : ℝ → ℝ → ℝ := fun u θ ↦ Real.log (1 + u ^ 2 - 2 * u * Real.cos θ)
  let F' : ℝ → ℝ → ℝ := fun u θ ↦ (2 * u - 2 * Real.cos θ) / (1 + u ^ 2 - 2 * u * Real.cos θ)
  let g : ℝ → ℝ := fun u ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F u θ
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hg_deriv : ∀ u₀ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g 0 u₀ := fun u₀ hu₀ ↦ by
    have hu₀_abs : |u₀| < 1 := abs_lt.mpr hu₀
    let δ : ℝ := (1 - |u₀|) / 2
    let R : ℝ := (1 + |u₀|) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hR_lt : R < 1 := by dsimp [R]; linarith
    have hs_mem : Metric.ball u₀ δ ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ hδ_pos
    have hs_abs : ∀ u ∈ Metric.ball u₀ δ, |u| < R := fun u hu ↦ by
      have hdist : |u - u₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hu
      have htri : |u| ≤ |u₀| + |u - u₀| := by
        simpa [sub_add_cancel] using abs_add_le u₀ (u - u₀)
      dsimp [δ, R] at htri hdist ⊢; linarith
    have hs_lt1 : ∀ u ∈ Metric.ball u₀ δ, |u| < 1 := fun u hu ↦ (hs_abs u hu).trans hR_lt
    have hF_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (F u) μ :=
      Filter.Eventually.mono hs_mem fun u hu ↦ Continuous.aestronglyMeasurable
        (Continuous.log (by fun_prop) fun θ ↦ (poissonDenom_pos (hs_lt1 u hu) θ).ne')
    have hF_int : Integrable (F u₀) μ := Continuous.integrableOn_Ioc
      (Continuous.log (by fun_prop) fun θ ↦ (poissonDenom_pos hu₀_abs θ).ne')
    have hF'_meas : AEStronglyMeasurable (F' u₀) μ := Continuous.aestronglyMeasurable
      (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ (poissonDenom_pos hu₀_abs θ).ne')
    let bound : ℝ → ℝ := fun _ ↦ 4 / (1 - R) ^ 2
    have h_bound : ∀ᵐ θ ∂μ, ∀ u ∈ Metric.ball u₀ δ, ‖F' u θ‖ ≤ bound θ := by
      refine Filter.Eventually.of_forall fun θ u hu ↦ ?_
      have hu_abs : |u| < R := hs_abs u hu
      have hden_lb : (1 - R) ^ 2 ≤ 1 + u ^ 2 - 2 * u * Real.cos θ := by
        have h1 : (1 - R) ^ 2 ≤ (1 - |u|) ^ 2 := by
          have : 0 ≤ 1 - R := sub_nonneg.mpr hR_lt.le
          have : 1 - R ≤ 1 - |u| := by linarith
          nlinarith
        exact h1.trans (one_sub_abs_sq_le_poissonDenom u θ)
      have hden_pos : 0 < 1 + u ^ 2 - 2 * u * Real.cos θ :=
        poissonDenom_pos (hs_lt1 u hu) θ
      have hnum_ub : |2 * u - 2 * Real.cos θ| ≤ 4 := by
        calc |2 * u - 2 * Real.cos θ| ≤ |2 * u| + |2 * Real.cos θ| := abs_sub _ _
          _ = 2 * |u| + 2 * |Real.cos θ| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * 1 + 2 * 1 := by gcongr; exacts [(hs_lt1 u hu).le, Real.abs_cos_le_one θ]
          _ = 4 := by norm_num
      dsimp [F', bound]
      rw [abs_div, abs_of_pos hden_pos]
      exact div_le_div₀ (by positivity) hnum_ub (sq_pos_of_pos (sub_pos.mpr hR_lt)) hden_lb
    have h_diff : ∀ᵐ θ ∂μ, ∀ u ∈ Metric.ball u₀ δ, HasDerivAt (F · θ) (F' u θ) u := by
      refine Filter.Eventually.of_forall fun θ u hu ↦ ?_
      have hinner : HasDerivAt (fun v : ℝ ↦ 1 + v ^ 2 - 2 * v * Real.cos θ)
          (2 * u - 2 * Real.cos θ) u := by
        have hd := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u)).sub
          (((hasDerivAt_id u).const_mul (2 : ℝ)).mul_const (Real.cos θ))
        exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
          simp only [Pi.sub_apply, Pi.add_apply, id_eq])).congr_deriv (by norm_num)
      exact hinner.log (poissonDenom_pos (hs_lt1 u hu) θ).ne'
    have hderiv_Ioc := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int
      hF'_meas h_bound (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_diff).2
    have hg_eq : (fun u ↦ ∫ θ, F u θ ∂μ) = g := by
      ext u; exact (intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).symm
    rw [hg_eq] at hderiv_Ioc
    have hval0 : ∫ θ, F' u₀ θ ∂μ = 0 := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      by_cases hu0 : u₀ = 0
      · subst hu0
        have hrew : ∀ θ : ℝ, F' 0 θ = -(2 * Real.cos θ) := fun θ ↦ by dsimp [F']; ring
        simp_rw [hrew, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
          integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, mul_zero, neg_zero]
      · have hrew : ∀ θ : ℝ,
            u₀ * F' u₀ θ = 1 - (1 - u₀ ^ 2) / (1 + u₀ ^ 2 - 2 * u₀ * Real.cos θ) := fun θ ↦ by
          have hden : 1 + u₀ ^ 2 - 2 * u₀ * Real.cos θ ≠ 0 := (poissonDenom_pos hu₀_abs θ).ne'
          dsimp [F']
          calc u₀ * ((2 * u₀ - 2 * Real.cos θ) / (1 + u₀ ^ 2 - 2 * u₀ * Real.cos θ))
              = ((1 + u₀ ^ 2 - 2 * u₀ * Real.cos θ) - (1 - u₀ ^ 2)) /
                  (1 + u₀ ^ 2 - 2 * u₀ * Real.cos θ) := by ring
            _ = 1 - (1 - u₀ ^ 2) / (1 + u₀ ^ 2 - 2 * u₀ * Real.cos θ) := by
                rw [sub_div, div_self hden]
        have hi_pk : IntervalIntegrable
            (fun θ : ℝ ↦ (1 - u₀ ^ 2) / (1 + u₀ ^ 2 - 2 * u₀ * Real.cos θ))
            volume 0 (2 * Real.pi) :=
          (Continuous.div continuous_const (by fun_prop) fun θ ↦
            (poissonDenom_pos hu₀_abs θ).ne').intervalIntegrable _ _
        have hmul0 : u₀ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F' u₀ θ = 0 := by
          rw [← intervalIntegral.integral_const_mul]
          simp_rw [hrew]
          rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hi_pk,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
            integral_poissonKernel_eq_two_pi hu₀_abs, sub_self]
        exact (mul_eq_zero.mp hmul0).resolve_left hu0
    simpa [hval0] using hderiv_Ioc
  have hg_const : g r = g 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hg_deriv u hu).deriv) (abs_lt.mp hr) (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)
  have hg0 : g 0 = 0 := by simp [g, F]
  exact hg_const.trans hg0

/-- Szegő log-cosine integral on `[0, 2π]`:
`∫_0^{2π} ln(1 - ϱ cos θ) dθ = 2π ln((1 + √(1 - ϱ²)) / 2)` for `|ϱ| < 1`. -/
theorem integral_log_one_sub_mul_cos {ϱ : ℝ} (hϱ : |ϱ| < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (1 - ϱ * Real.cos θ) =
      2 * Real.pi * Real.log ((1 + Real.sqrt (1 - ϱ ^ 2)) / 2) := by
  set s : ℝ := Real.sqrt (1 - ϱ ^ 2)
  set r : ℝ := ϱ / (1 + s)
  have hr : |r| < 1 := poissonParam_abs_lt_one hϱ
  have hsq_lt : ϱ ^ 2 < 1 := by nlinarith [abs_lt.mp hϱ]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hsq_lt)
  have hs_sq : s ^ 2 = 1 - ϱ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsq_lt.le)
  have hden_pos : 0 < 1 + s := by linarith
  have hprod : ∀ θ : ℝ,
      1 - ϱ * Real.cos θ = (1 + r ^ 2 - 2 * r * Real.cos θ) * ((1 + s) / 2) := fun θ ↦ by
    dsimp [r]; field_simp [hden_pos.ne']; nlinarith [hs_sq]
  have hlog : ∀ θ : ℝ, Real.log (1 - ϱ * Real.cos θ) =
      Real.log (1 + r ^ 2 - 2 * r * Real.cos θ) + Real.log ((1 + s) / 2) := fun θ ↦ by
    rw [hprod θ, Real.log_mul (poissonDenom_pos hr θ).ne' (by positivity)]
  simp_rw [hlog]
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ Real.log (1 + r ^ 2 - 2 * r * Real.cos θ))
      volume 0 (2 * Real.pi) :=
    (Continuous.log (by fun_prop) fun θ ↦ (poissonDenom_pos hr θ).ne').intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 (continuous_const.intervalIntegrable _ _),
    integral_log_one_add_sq_sub_two_mul_cos hr, zero_add,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Phase-shifted Szegő log-cosine integral on `[0, 2π]`:
`∫_0^{2π} ln(1 - ϱ cos(θ - ϑ)) dθ = 2π ln((1 + √(1 - ϱ²)) / 2)` for `|ϱ| < 1`. -/
theorem integral_log_one_sub_mul_cos_sub {ϱ : ℝ} (hϱ : |ϱ| < 1) (ϑ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (1 - ϱ * Real.cos (θ - ϑ)) =
      2 * Real.pi * Real.log ((1 + Real.sqrt (1 - ϱ ^ 2)) / 2) := by
  let f : ℝ → ℝ := fun φ ↦ Real.log (1 - ϱ * Real.cos φ)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun φ ↦ by simp [f, Real.cos_add_two_pi]
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ - ϑ) = _
  rw [intervalIntegral_two_pi_sub f hf_per ϑ]
  exact integral_log_one_sub_mul_cos hϱ

/-- Scaled Szegő log-cosine integral on `[0, 2π]`:
`∫_0^{2π} ln(a - b cos θ) dθ = 2π ln((a + √(a² - b²)) / 2)` for `0 < a` and `|b| < a`. -/
theorem integral_log_sub_mul_cos {a b : ℝ} (ha : 0 < a) (hb : |b| < a) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (a - b * Real.cos θ) =
      2 * Real.pi * Real.log ((a + Real.sqrt (a ^ 2 - b ^ 2)) / 2) := by
  have hϱ : |b / a| < 1 := by
    rw [abs_div, abs_of_pos ha]
    exact (div_lt_one ha).mpr hb
  have hlog : ∀ θ : ℝ,
      Real.log (a - b * Real.cos θ) = Real.log a + Real.log (1 - (b / a) * Real.cos θ) := by
    intro θ
    have hprod : a - b * Real.cos θ = a * (1 - (b / a) * Real.cos θ) := by field_simp [ha.ne']
    rw [hprod, Real.log_mul ha.ne' (one_sub_mul_cos_pos hϱ θ).ne']
  simp_rw [hlog]
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ Real.log (1 - (b / a) * Real.cos θ))
      volume 0 (2 * Real.pi) :=
    (Continuous.log (by fun_prop) fun θ ↦ (one_sub_mul_cos_pos hϱ θ).ne').intervalIntegrable _ _
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hi2,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    integral_log_one_sub_mul_cos hϱ, ← mul_add]
  have hs_pos : 0 < (1 + Real.sqrt (1 - (b / a) ^ 2)) / 2 := by
    have : 0 ≤ Real.sqrt (1 - (b / a) ^ 2) := Real.sqrt_nonneg _
    linarith
  rw [← Real.log_mul ha.ne' hs_pos.ne']
  have hsq : a * Real.sqrt (1 - (b / a) ^ 2) = Real.sqrt (a ^ 2 - b ^ 2) := by
    calc a * Real.sqrt (1 - (b / a) ^ 2)
        = Real.sqrt (a ^ 2) * Real.sqrt (1 - (b / a) ^ 2) := by rw [Real.sqrt_sq ha.le]
      _ = Real.sqrt (a ^ 2 * (1 - (b / a) ^ 2)) := (Real.sqrt_mul (sq_nonneg a) _).symm
      _ = Real.sqrt (a ^ 2 - b ^ 2) := by congr 1; field_simp [ha.ne']
  congr 2
  calc a * ((1 + Real.sqrt (1 - (b / a) ^ 2)) / 2)
      = (a + a * Real.sqrt (1 - (b / a) ^ 2)) / 2 := by ring
    _ = (a + Real.sqrt (a ^ 2 - b ^ 2)) / 2 := by rw [hsq]

/-- Phase-shifted scaled Szegő log-cosine integral on `[0, 2π]`. -/
theorem integral_log_sub_mul_cos_sub {a b : ℝ} (ha : 0 < a) (hb : |b| < a) (ϑ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (a - b * Real.cos (θ - ϑ)) =
      2 * Real.pi * Real.log ((a + Real.sqrt (a ^ 2 - b ^ 2)) / 2) := by
  let f : ℝ → ℝ := fun φ ↦ Real.log (a - b * Real.cos φ)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun φ ↦ by simp [f, Real.cos_add_two_pi]
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ - ϑ) = _
  rw [intervalIntegral_two_pi_sub f hf_per ϑ]
  exact integral_log_sub_mul_cos ha hb

end LogCosine

end Papers.arxiv_2204_08059
