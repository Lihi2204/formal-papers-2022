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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Analytic and Contour Helpers for Four-Dimensional Quasi-Modular Eigenfunctions

This module provides reusable complex contour deformation lemmas (via Green's divergence theorem
and Cauchy-Goursat on unbounded vertical strips), Laplace-Gamma integral identities, and
elementary divisor-sum bounds used in the construction of the weight-2 `-1` Fourier eigenfunction.

## Main declarations

* `sigma_one_le_two_rpow`, `summable_sigma_div_two_mul_pow_three`,
  `summable_sigma_div_add_pow_three`: elementary growth and summability of `\sigma_1(n)`.
* `integral_Ioi_sq_mul_exp_neg_mul`, `integral_Ioi_self_mul_exp_neg_mul`,
  `integral_Ioi_exp_neg_mul`: Laplace-Gamma evaluations on `(0, \infty)`.
* `exp_neg_le_div_pow_four`, `norm_cexp_I_mul_sub_one_sub_le`: elementary exponential remainder
  bounds.
* `triangle_contour_eq`, `homotopy_contour_eq`, `unbounded_rect_of_sub_const_div`,
  `integral_Ioo_zero_one_eq_integral_Ioi_one_inv`: contour deformation and improper integral
  identities.

## Source correspondence

Supports the Cauchy contour deformations, Laplace integral evaluations, and divisor-sum estimates
used in Section 2 and Section 3 of `modularv4.tex`
(`arXiv:2208.14534`).
-/

@[expose] public section

open Complex MeasureTheory Metric Nat Set
open scoped ArithmeticFunction.sigma Real Topology

namespace Papers.arxiv_2208_14534

/-- Elementary divisor-sum bound `σ₁(n) ≤ 2 n^{3/2}` for all `n : ℕ`. -/
theorem sigma_one_le_two_rpow (n : ℕ) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  rw [ArithmeticFunction.sigma_one_apply,
    ← Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ d ^ 2 ≤ n)]
  set S₁ := n.divisors.filter (fun d ↦ d ^ 2 ≤ n)
  set S₂ := n.divisors.filter (fun d ↦ ¬ d ^ 2 ≤ n)
  have hS₁_sub : S₁ ⊆ Finset.Icc 1 (Nat.sqrt n) := fun d hd ↦ by
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0, hn] at hd),
      Nat.le_sqrt.mpr (by simpa [sq] using hd.2)⟩
  have hsum₁ : ∑ d ∈ S₁, d ≤ n := by
    calc ∑ d ∈ S₁, d ≤ ∑ _d ∈ S₁, Nat.sqrt n :=
          Finset.sum_le_sum fun d hd ↦ (Finset.mem_Icc.mp (hS₁_sub hd)).2
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card * Nat.sqrt n := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_le_card hS₁_sub)
      _ ≤ n := by simpa [sq] using Nat.sqrt_le' n
  let f : ℕ → ℕ := fun d ↦ n / d
  have hS₂_img : S₂.image f ⊆ Finset.Icc 1 (Nat.sqrt n) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hmul : f d * d = n := Nat.div_mul_cancel hd.1.1
    have hfd_pos : 1 ≤ f d :=
      Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hmul; exact hn hmul.symm)
    have hsq_lt : (f d) ^ 2 < n := Nat.lt_of_mul_lt_mul_right (by
      calc (f d) ^ 2 * d ^ 2 = (f d * d) ^ 2 := by ring
        _ = n ^ 2 := by rw [hmul]
        _ < n * d ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hd.2) hn_pos)
    exact Finset.mem_Icc.mpr ⟨hfd_pos, Nat.le_sqrt.mpr (by simpa [sq] using le_of_lt hsq_lt)⟩
  have hS₂_inj : Set.InjOn f S₂ := fun d₁ hd₁ d₂ hd₂ hEq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    have hm₁ : f d₁ * d₁ = n := Nat.div_mul_cancel hd₁.1.1
    have hm₂ : f d₂ * d₂ = n := Nat.div_mul_cancel hd₂.1.1
    have hfd_pos : 0 < f d₁ :=
      Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hm₁; exact hn hm₁.symm)
    have hmul_eq : f d₁ * d₁ = f d₁ * d₂ := by
      calc f d₁ * d₁ = n := hm₁
        _ = f d₂ * d₂ := hm₂.symm
        _ = f d₁ * d₂ := by rw [hEq]
    exact Nat.eq_of_mul_eq_mul_left hfd_pos hmul_eq
  have hsum₂ : ∑ d ∈ S₂, d ≤ Nat.sqrt n * n := by
    calc ∑ d ∈ S₂, d ≤ ∑ _d ∈ S₂, n := Finset.sum_le_sum fun d hd ↦
          Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
      _ = (S₂.image f).card * n := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_image_of_injOn hS₂_inj]
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card * n :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hS₂_img)
      _ = Nat.sqrt n * n := by simp
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn_pos)
  have hrpow : Real.sqrt n * (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hreal : (∑ d ∈ S₁, d + ∑ d ∈ S₂, d : ℝ) ≤ (n : ℝ) + (Nat.sqrt n : ℝ) * (n : ℝ) := by
    exact_mod_cast Nat.add_le_add hsum₁ hsum₂
  calc ((∑ d ∈ S₁, d + ∑ d ∈ S₂, d : ℕ) : ℝ)
      = (∑ d ∈ S₁, d + ∑ d ∈ S₂, d : ℝ) := by push_cast; rfl
    _ ≤ Real.sqrt n * (n : ℝ) + Real.sqrt n * (n : ℝ) := by
        have h1 : (n : ℝ) ≤ Real.sqrt n * (n : ℝ) := le_mul_of_one_le_left (by positivity) hsqrt_ge1
        have h2 : (Nat.sqrt n : ℝ) * (n : ℝ) ≤ Real.sqrt n * (n : ℝ) := by gcongr
        linarith
    _ = 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hrpow]; ring

/-- Summability of `σ₁(n) / (2n)³` over `n : ℕ+`. -/
theorem summable_sigma_div_two_mul_pow_three :
    Summable (fun n : ℕ+ ↦ (ArithmeticFunction.sigma 1 n : ℝ) / (2 * (n : ℝ)) ^ 3) := by
  have hp : Summable (fun n : ℕ+ ↦ (1 / 4 : ℝ) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (3 / 2 : ℝ))).subtype
      (fun n : ℕ ↦ 0 < n)).mul_left (1 / 4)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hp
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hsig := sigma_one_le_two_rpow n
  have hrpow_mul : (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_add hn]; norm_num
  calc (ArithmeticFunction.sigma 1 n : ℝ) / (2 * (n : ℝ)) ^ 3
      ≤ (2 * (n : ℝ) ^ (3 / 2 : ℝ)) / (2 * (n : ℝ)) ^ 3 := by gcongr
    _ = (1 / 4 : ℝ) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_pow, ← hrpow_mul]; field_simp; ring

/-- Summability of `σ₁(n) / (r² + 2n)³` over `n : ℕ+` for every `r : ℝ`. -/
theorem summable_sigma_div_add_pow_three (r : ℝ) :
    Summable (fun n : ℕ+ ↦ (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    summable_sigma_div_two_mul_pow_three
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hden : 2 * (n : ℝ) ≤ r ^ 2 + 2 * (n : ℝ) := le_add_of_nonneg_left (sq_nonneg r)
  gcongr

/-- Evaluation of `∫ t in Ioi 0, t ^ 2 * exp (-a * t) = 2 / a ^ 3` for `a > 0`. -/
theorem integral_Ioi_sq_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-a * t) = 2 / a ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) ha
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-a * t)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (3 - 1 : ℝ) * Real.exp (-(a * x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [show (3 - 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, neg_mul]
  have hG : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  rw [hcongr, h, hG]; simp [one_div, inv_pow]; ring

/-- Evaluation of `∫ t in Ioi 0, t * exp (-a * t) = 1 / a ^ 2` for `a > 0`. -/
theorem integral_Ioi_self_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-a * t) = 1 / a ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ha
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-a * t)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 - 1 : ℝ) * Real.exp (-(a * x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by norm_num [neg_mul]
  have hG : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  rw [hcongr, h, hG]; simp [one_div, inv_pow]

/-- Evaluation of `∫ t in Ioi 0, exp (-a * t) = 1 / a` for `a > 0`. -/
theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = 1 / a := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) ha
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (1 - 1 : ℝ) * Real.exp (-(a * x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by norm_num [neg_mul]
  rw [hcongr, h, Real.Gamma_one]; simp [one_div]

/-- Elementary bound `exp (-u) ≤ 256 / u ^ 4` for `u > 0`. -/
theorem exp_neg_le_div_pow_four {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 256 / u ^ 4 := by
  have hpow : (u / 4) ^ 4 ≤ Real.exp u := by
    calc (u / 4) ^ 4 ≤ Real.exp (u / 4) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u / 4)]) 4
      _ = Real.exp u := by rw [← Real.exp_nat_mul]; ring_nf
  rw [div_pow, show (4 : ℝ) ^ 4 = 256 by norm_num] at hpow
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]; linarith

/-- Elementary quadratic remainder bound `‖exp(i a) - 1 - i a‖ ≤ ‖a‖² / 2` when `0 ≤ a.im`. -/
theorem norm_cexp_I_mul_sub_one_sub_le {a : ℂ} (ha : 0 ≤ a.im) :
    ‖Complex.exp (Complex.I * a) - 1 - Complex.I * a‖ ≤ ‖a‖ ^ 2 / 2 := by
  have hftc_step : ∀ s : ℝ, 0 ≤ s →
      Complex.exp (Complex.I * a * s) - 1 =
        ∫ u in (0 : ℝ)..s, Complex.I * a * Complex.exp (Complex.I * a * u) := fun s _ ↦ by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun v : ℝ ↦ Complex.exp (Complex.I * a * v))
          (Complex.I * a * Complex.exp (Complex.I * a * u)) u := fun u _ ↦ by
      simpa [mul_comm] using
        ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * a)).cexp
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.I * a * Complex.exp (Complex.I * a * u)).intervalIntegrable 0 s)).symm
  have h2 : Complex.exp (Complex.I * a) - 1 - Complex.I * a =
      ∫ s in (0 : ℝ)..1, Complex.I * a * (Complex.exp (Complex.I * a * s) - 1) := by
    have h1 := hftc_step 1 zero_le_one
    simp only [Complex.ofReal_one, mul_one] at h1
    rw [h1]
    have hc : Complex.I * a = ∫ _s in (0 : ℝ)..1, Complex.I * a := by simp
    conv_lhs => rhs; rw [hc]
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s : ℝ ↦
        Complex.I * a * Complex.exp (Complex.I * a * s)).intervalIntegrable 0 1)
      intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hinner : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖Complex.I * a * (Complex.exp (Complex.I * a * s) - 1)‖ ≤ s * ‖a‖ ^ 2 := by
    intro s hs
    have hnorm_sub : ‖Complex.exp (Complex.I * a * s) - 1‖ ≤ s * ‖a‖ := by
      rw [hftc_step s hs.1.le]
      have hb : ∀ u ∈ Set.Ioc (0 : ℝ) s,
          ‖Complex.I * a * Complex.exp (Complex.I * a * u)‖ ≤ ‖a‖ := by
        intro u hu
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
        have hre : (Complex.I * a * (u : ℂ)).re ≤ 0 := by
          have hrew : (Complex.I * a * (u : ℂ)).re = -(a.im * u) := by
            simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
              Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, mul_zero, sub_zero]; ring
          rw [hrew]; exact neg_nonpos.mpr (mul_nonneg ha hu.1.le)
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
        (fun u hu ↦ hb u (by rwa [Set.uIoc_of_le hs.1.le] at hu))
      rw [sub_zero, abs_of_nonneg hs.1.le] at hle
      exact hle.trans_eq (mul_comm _ _)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    calc ‖a‖ * ‖Complex.exp (Complex.I * a * s) - 1‖ ≤ ‖a‖ * (s * ‖a‖) :=
          mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg _)
      _ = s * ‖a‖ ^ 2 := by ring
  rw [h2]
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all volume fun s hs ↦ hinner s hs)
    ((by fun_prop : Continuous fun s : ℝ ↦ s * ‖a‖ ^ 2).intervalIntegrable 0 1)
  have hid : ∫ s in (0 : ℝ)..1, s * ‖a‖ ^ 2 = ‖a‖ ^ 2 / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  exact hle.trans_eq hid

/-- Cauchy's theorem on a triangle `(z₀, z₁, z₂)` for a function `F` continuous on the closed
triangle and holomorphic on the open triangle. -/
theorem triangle_contour_eq (z₀ z₁ z₂ : ℂ) (F : ℂ → ℂ)
    (hcont : ContinuousOn F ((fun p : ℝ × ℝ ↦
      z₀ + (p.2 : ℂ) * ((1 - (p.1 : ℂ)) * (z₁ - z₀) + (p.1 : ℂ) * (z₂ - z₀))) ''
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1)))
    (hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ F
        (z₀ + (t : ℂ) * ((1 - (s : ℂ)) * (z₁ - z₀) + (s : ℂ) * (z₂ - z₀)))) :
    (z₂ - z₀) * (∫ t in (0 : ℝ)..1, F (z₀ + (t : ℂ) * (z₂ - z₀))) -
    (z₁ - z₀) * (∫ t in (0 : ℝ)..1, F (z₀ + (t : ℂ) * (z₁ - z₀))) =
    (z₂ - z₁) * (∫ s in (0 : ℝ)..1, F (z₁ + (s : ℂ) * (z₂ - z₁))) := by
  let ψ₁ : ℝ × ℝ → ℂ := fun p ↦ (1 - (p.1 : ℂ)) * (z₁ - z₀) + (p.1 : ℂ) * (z₂ - z₀)
  let ψ₂ : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * (z₂ - z₁)
  let Φ : ℝ × ℝ → ℂ := fun p ↦ z₀ + (p.2 : ℂ) * ψ₁ p
  let u : ℝ × ℝ → ℂ := fun p ↦ F (Φ p) * ψ₁ p
  let v : ℝ × ℝ → ℂ := fun p ↦ -(F (Φ p) * ψ₂ p)
  have hFΦ_cont : ContinuousOn (fun p ↦ F (Φ p)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    hcont.comp (by fun_prop : Continuous Φ).continuousOn (Set.mapsTo_image Φ _)
  let L₁ : ℝ × ℝ →L[ℝ] ℂ :=
    ((z₂ - z₁) • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L₂ : ℝ × ℝ →L[ℝ] ℂ :=
    ((z₂ - z₁) • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hψ₁_deriv : ∀ p : ℝ × ℝ, HasFDerivAt ψ₁ L₁ p := fun p ↦ by
    rw [show ψ₁ = fun q : ℝ × ℝ ↦ (z₁ - z₀) + L₁ q by ext q; simp [ψ₁, L₁]; ring]
    exact L₁.hasFDerivAt.const_add (z₁ - z₀)
  have hψ₂_deriv : ∀ p : ℝ × ℝ, HasFDerivAt ψ₂ L₂ p := fun p ↦ by
    rw [show ψ₂ = fun q : ℝ × ℝ ↦ L₂ q by ext q; simp [ψ₂, L₂]; ring]
    exact L₂.hasFDerivAt
  let LΦ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p ↦
    (ψ₂ p • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ψ₁ p • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΦ_deriv : ∀ p : ℝ × ℝ, HasFDerivAt Φ (LΦ p) p := fun p ↦ by
    have hadd : HasFDerivAt Φ
        ((p.2 : ℂ) • L₁ + ψ₁ p • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt.mul
        (hψ₁_deriv p)).const_add z₀
    rwa [show ((p.2 : ℂ) • L₁ + ψ₁ p •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) = LΦ p from by
        apply ContinuousLinearMap.ext; rintro ⟨h1, h2⟩; simp [LΦ, L₁, ψ₂]; ring] at hadd
  let u' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p ↦
    ((ψ₁ p * deriv F (Φ p)) • LΦ p) + (F (Φ p) • L₁)
  let v' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p ↦
    -(((ψ₂ p * deriv F (Φ p)) • LΦ p) + (F (Φ p) • L₂))
  have hu_deriv : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, HasFDerivAt u (u' p) p := by
    intro p hp
    have hF : HasFDerivAt F
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ) (Φ p) :=
      (hdiff p.1 hp.1 p.2 hp.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hmul : HasFDerivAt u ((F ∘ Φ) p • L₁ +
        ψ₁ p • ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ ∘SL
          LΦ p)) p :=
      (hF.comp p (hΦ_deriv p)).mul (hψ₁_deriv p)
    rwa [show ((F ∘ Φ) p • L₁ + ψ₁ p •
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ ∘SL LΦ p)) =
        u' p from by apply ContinuousLinearMap.ext; rintro ⟨h1, h2⟩; simp [u']; ring] at hmul
  have hv_deriv : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, HasFDerivAt v (v' p) p := by
    intro p hp
    have hF : HasFDerivAt F
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ) (Φ p) :=
      (hdiff p.1 hp.1 p.2 hp.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hmul : HasFDerivAt v (-((F ∘ Φ) p • L₂ +
        ψ₂ p • ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ ∘SL
          LΦ p))) p :=
      ((hF.comp p (hΦ_deriv p)).mul (hψ₂_deriv p)).neg
    rwa [show (-((F ∘ Φ) p • L₂ + ψ₂ p •
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ ∘SL LΦ p))) =
        v' p from by apply ContinuousLinearMap.ext; rintro ⟨h1, h2⟩; simp [v']; ring] at hmul
  have hdiv_zero : ∀ p : ℝ × ℝ, u' p (1, 0) + v' p (0, 1) = 0 := fun p ↦ by
    simp [u', v', LΦ, L₁, L₂]; ring
  have hu_cont : ContinuousOn u (Set.uIcc 0 1 ×ˢ Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hFΦ_cont.mul (by fun_prop : Continuous ψ₁).continuousOn
  have hv_cont : ContinuousOn v (Set.uIcc 0 1 ×ˢ Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (hFΦ_cont.mul (by fun_prop : Continuous ψ₂).continuousOn).neg
  have hgreen := integral2_divergence_prod_of_hasFDerivAt_off_countable u v u' v' 0 0 1 1
    ∅ countable_empty hu_cont hv_cont (by simpa using hu_deriv) (by simpa using hv_deriv)
    (by simp_rw [hdiv_zero]; exact integrableOn_zero)
  simp_rw [hdiv_zero] at hgreen
  simp only [intervalIntegral.integral_zero] at hgreen
  have hv0 : ∫ s in (0 : ℝ)..1, v (s, 0) = 0 := by simp [v, ψ₂]
  have hv1 : ∫ s in (0 : ℝ)..1, v (s, 1) =
      -(z₂ - z₁) * ∫ s in (0 : ℝ)..1, F (z₁ + (s : ℂ) * (z₂ - z₁)) := by
    rw [show (fun s : ℝ ↦ v (s, 1)) = fun s : ℝ ↦
      -(z₂ - z₁) * F (z₁ + (s : ℂ) * (z₂ - z₁)) by
      ext s; simp only [v, Φ, ψ₁, ψ₂, Complex.ofReal_one, one_mul]
      rw [mul_comm (F _), ← neg_mul]; congr 2; ring,
      intervalIntegral.integral_const_mul]
  have hu1 : ∫ t in (0 : ℝ)..1, u (1, t) =
      (z₂ - z₀) * ∫ t in (0 : ℝ)..1, F (z₀ + (t : ℂ) * (z₂ - z₀)) := by
    rw [show (fun t : ℝ ↦ u (1, t)) = fun t : ℝ ↦
      (z₂ - z₀) * F (z₀ + (t : ℂ) * (z₂ - z₀)) by
      ext t; simp only [u, Φ, ψ₁, Complex.ofReal_one, sub_self, zero_mul, zero_add, one_mul]; ring,
      intervalIntegral.integral_const_mul]
  have hu0 : ∫ t in (0 : ℝ)..1, u (0, t) =
      (z₁ - z₀) * ∫ t in (0 : ℝ)..1, F (z₀ + (t : ℂ) * (z₁ - z₀)) := by
    rw [show (fun t : ℝ ↦ u (0, t)) = fun t : ℝ ↦
      (z₁ - z₀) * F (z₀ + (t : ℂ) * (z₁ - z₀)) by
      ext t; simp only [u, Φ, ψ₁, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero]; ring,
      intervalIntegral.integral_const_mul]
  rw [hv0, hv1, hu1, hu0] at hgreen
  rw [sub_zero] at hgreen
  linear_combination -hgreen

/-- Homotopy invariance of contour integrals for two smooth curves `γ₀, γ₁` sharing endpoints. -/
theorem homotopy_contour_eq (γ₀ γ₁ γ₀' γ₁' : ℝ → ℂ) (F : ℂ → ℂ)
    (hγ₀ : ∀ t : ℝ, HasDerivAt γ₀ (γ₀' t) t) (hγ₁ : ∀ t : ℝ, HasDerivAt γ₁ (γ₁' t) t)
    (hγ₀'_diff : Differentiable ℝ γ₀') (hγ₁'_diff : Differentiable ℝ γ₁')
    (hend₀ : γ₀ 0 = γ₁ 0) (hend₁ : γ₀ 1 = γ₁ 1)
    (hcont : ContinuousOn F ((fun p : ℝ × ℝ ↦
      (1 - (p.1 : ℂ)) * γ₀ p.2 + (p.1 : ℂ) * γ₁ p.2) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)))
    (hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ F ((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t)) :
    ∫ t in (0 : ℝ)..1, F (γ₁ t) * γ₁' t = ∫ t in (0 : ℝ)..1, F (γ₀ t) * γ₀' t := by
  let Φ : ℝ × ℝ → ℂ := fun p ↦ (1 - (p.1 : ℂ)) * γ₀ p.2 + (p.1 : ℂ) * γ₁ p.2
  let dΦs : ℝ × ℝ → ℂ := fun p ↦ γ₁ p.2 - γ₀ p.2
  let dΦt : ℝ × ℝ → ℂ := fun p ↦ (1 - (p.1 : ℂ)) * γ₀' p.2 + (p.1 : ℂ) * γ₁' p.2
  let u : ℝ × ℝ → ℂ := fun p ↦ F (Φ p) * dΦt p
  let v : ℝ × ℝ → ℂ := fun p ↦ -(F (Φ p) * dΦs p)
  have hγ₀_cont : Continuous γ₀ := continuous_iff_continuousAt.mpr fun t ↦ (hγ₀ t).continuousAt
  have hγ₁_cont : Continuous γ₁ := continuous_iff_continuousAt.mpr fun t ↦ (hγ₁ t).continuousAt
  have hγ₀'_cont : Continuous γ₀' := hγ₀'_diff.continuous
  have hγ₁'_cont : Continuous γ₁' := hγ₁'_diff.continuous
  have hFΦ_cont : ContinuousOn (fun p ↦ F (Φ p)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    hcont.comp (by fun_prop : Continuous Φ).continuousOn (Set.mapsTo_image Φ _)
  let LΦ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p ↦
    (dΦs p • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (dΦt p • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΦ_deriv : ∀ p : ℝ × ℝ, HasFDerivAt Φ (LΦ p) p := fun p ↦ by
    have hfst := (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt (x := p)
    have hsnd0 : HasFDerivAt (fun q : ℝ × ℝ ↦ γ₀ q.2)
        ((γ₀' p.2 • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      have h1 := ((hγ₀ p.2).hasFDerivAt).comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      rwa [show ((ContinuousLinearMap.toSpanSingleton ℝ (γ₀' p.2)) ∘SL
        ContinuousLinearMap.snd ℝ ℝ ℝ) =
        ((γ₀' p.2 • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) from by
        apply ContinuousLinearMap.ext; rintro ⟨h1', h2'⟩; simp; ring] at h1
    have hsnd1 : HasFDerivAt (fun q : ℝ × ℝ ↦ γ₁ q.2)
        ((γ₁' p.2 • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      have h1 := ((hγ₁ p.2).hasFDerivAt).comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      rwa [show ((ContinuousLinearMap.toSpanSingleton ℝ (γ₁' p.2)) ∘SL
        ContinuousLinearMap.snd ℝ ℝ ℝ) =
        ((γ₁' p.2 • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) from by
        apply ContinuousLinearMap.ext; rintro ⟨h1', h2'⟩; simp; ring] at h1
    convert (((hasFDerivAt_const (1 : ℂ) p).sub hfst).mul hsnd0).add (hfst.mul hsnd1) using 1
    · ext q; simp [Φ]
    · apply ContinuousLinearMap.ext; rintro ⟨h1', h2'⟩; simp [LΦ, dΦs, dΦt]; ring
  let LdΦs : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p ↦
    ((γ₁' p.2 - γ₀' p.2) • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hdΦs_deriv : ∀ p : ℝ × ℝ, HasFDerivAt dΦs (LdΦs p) p := fun p ↦ by
    have h1 := ((hγ₁ p.2).sub (hγ₀ p.2)).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    rwa [show ((ContinuousLinearMap.toSpanSingleton ℝ (γ₁' p.2 - γ₀' p.2)) ∘SL
        ContinuousLinearMap.snd ℝ ℝ ℝ) = LdΦs p from by
      apply ContinuousLinearMap.ext; rintro ⟨h1', h2'⟩; simp [LdΦs]; ring] at h1
  let LdΦt : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p ↦
    ((γ₁' p.2 - γ₀' p.2) • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (((1 - (p.1 : ℂ)) * deriv γ₀' p.2 + (p.1 : ℂ) * deriv γ₁' p.2) • Complex.ofRealCLM).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hdΦt_deriv : ∀ p : ℝ × ℝ, HasFDerivAt dΦt (LdΦt p) p := fun p ↦ by
    have hfst := (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt (x := p)
    have hsnd0 : HasFDerivAt (fun q : ℝ × ℝ ↦ γ₀' q.2)
        ((deriv γ₀' p.2 • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      have h1 := (hγ₀'_diff p.2).hasDerivAt.hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      rwa [show ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ₀' p.2)) ∘SL
        ContinuousLinearMap.snd ℝ ℝ ℝ) =
        ((deriv γ₀' p.2 • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) from by
        apply ContinuousLinearMap.ext; rintro ⟨h1', h2'⟩; simp; ring] at h1
    have hsnd1 : HasFDerivAt (fun q : ℝ × ℝ ↦ γ₁' q.2)
        ((deriv γ₁' p.2 • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      have h1 := (hγ₁'_diff p.2).hasDerivAt.hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      rwa [show ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ₁' p.2)) ∘SL
        ContinuousLinearMap.snd ℝ ℝ ℝ) =
        ((deriv γ₁' p.2 • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) from by
        apply ContinuousLinearMap.ext; rintro ⟨h1', h2'⟩; simp; ring] at h1
    convert (((hasFDerivAt_const (1 : ℂ) p).sub hfst).mul hsnd0).add (hfst.mul hsnd1) using 1
    · ext q; simp [dΦt]
    · apply ContinuousLinearMap.ext; rintro ⟨h1', h2'⟩; simp [LdΦt]; ring
  let u' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p ↦
    ((dΦt p * deriv F (Φ p)) • LΦ p) + (F (Φ p) • LdΦt p)
  let v' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p ↦
    -(((dΦs p * deriv F (Φ p)) • LΦ p) + (F (Φ p) • LdΦs p))
  have hu_deriv : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, HasFDerivAt u (u' p) p := by
    intro p hp
    have hF : HasFDerivAt F
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ) (Φ p) :=
      (hdiff p.1 hp.1 p.2 hp.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hmul : HasFDerivAt u ((F ∘ Φ) p • LdΦt p +
        dΦt p • ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ ∘SL
          LΦ p)) p :=
      (hF.comp p (hΦ_deriv p)).mul (hdΦt_deriv p)
    rwa [show ((F ∘ Φ) p • LdΦt p + dΦt p •
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ ∘SL LΦ p)) =
        u' p from by apply ContinuousLinearMap.ext; rintro ⟨h1', h2'⟩; simp [u']; ring] at hmul
  have hv_deriv : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, HasFDerivAt v (v' p) p := by
    intro p hp
    have hF : HasFDerivAt F
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ) (Φ p) :=
      (hdiff p.1 hp.1 p.2 hp.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hmul : HasFDerivAt v (-((F ∘ Φ) p • LdΦs p +
        dΦs p • ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ ∘SL
          LΦ p))) p :=
      ((hF.comp p (hΦ_deriv p)).mul (hdΦs_deriv p)).neg
    rwa [show (-((F ∘ Φ) p • LdΦs p + dΦs p •
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (Φ p))).restrictScalars ℝ ∘SL LΦ p))) =
        v' p from by apply ContinuousLinearMap.ext; rintro ⟨h1', h2'⟩; simp [v']; ring] at hmul
  have hdiv_zero : ∀ p : ℝ × ℝ, u' p (1, 0) + v' p (0, 1) = 0 := fun p ↦ by
    simp [u', v', LΦ, LdΦs, LdΦt]; ring
  have hu_cont : ContinuousOn u (Set.uIcc 0 1 ×ˢ Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hFΦ_cont.mul (by fun_prop : Continuous dΦt).continuousOn
  have hv_cont : ContinuousOn v (Set.uIcc 0 1 ×ˢ Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (hFΦ_cont.mul (by fun_prop : Continuous dΦs).continuousOn).neg
  have hgreen := integral2_divergence_prod_of_hasFDerivAt_off_countable u v u' v' 0 0 1 1
    ∅ countable_empty hu_cont hv_cont (by simpa using hu_deriv) (by simpa using hv_deriv)
    (by simp_rw [hdiv_zero]; exact integrableOn_zero)
  simp_rw [hdiv_zero] at hgreen
  simp only [intervalIntegral.integral_zero] at hgreen
  have hv0 : ∫ s in (0 : ℝ)..1, v (s, 0) = 0 := by simp [v, dΦs, hend₀]
  have hv1 : ∫ s in (0 : ℝ)..1, v (s, 1) = 0 := by simp [v, dΦs, hend₁]
  have hu1 : ∫ t in (0 : ℝ)..1, u (1, t) = ∫ t in (0 : ℝ)..1, F (γ₁ t) * γ₁' t :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [u, Φ, dΦt]
  have hu0 : ∫ t in (0 : ℝ)..1, u (0, t) = ∫ t in (0 : ℝ)..1, F (γ₀ t) * γ₀' t :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [u, Φ, dΦt]
  rw [hv0, hv1, hu1, hu0, sub_zero, zero_add] at hgreen
  exact sub_eq_zero.mp hgreen.symm

/-- Unbounded vertical strip contour identity on `[0, 1] × [1, ∞)` for functions `F` satisfying
`F(z) - c / z = O(Im z⁻²)`. -/
theorem unbounded_rect_of_sub_const_div (F : ℂ → ℂ) (c : ℂ)
    (hcont : ContinuousOn F (Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ)))
    (hdiff : ∀ z ∈ Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioi (1 : ℝ), DifferentiableAt ℂ F z)
    (hbound : ∃ C : ℝ, ∀ z ∈ Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ), ‖F z - c / z‖ ≤ C / z.im ^ 2) :
    IntegrableOn (fun t : ℝ ↦ F (1 + (t : ℂ) * Complex.I) - F ((t : ℂ) * Complex.I))
      (Set.Ioi 1) ∧
    Complex.I * (∫ t in Set.Ioi (1 : ℝ),
      F (1 + (t : ℂ) * Complex.I) - F ((t : ℂ) * Complex.I)) =
      -(∫ x in (0 : ℝ)..1, F ((x : ℂ) + Complex.I)) := by
  obtain ⟨C, hC⟩ := hbound
  let Ftilde : ℂ → ℂ := fun z ↦ F z - c / z
  have hz_ne_rect : ∀ z ∈ Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ), z ≠ 0 := fun z hz h0 ↦ by
    have him : 1 ≤ z.im := (Complex.mem_reProdIm.mp hz).2
    have him0 : z.im = 0 := by rw [h0]; rfl
    linarith
  have hcont_tilde : ContinuousOn Ftilde (Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ)) :=
    hcont.sub (ContinuousOn.div continuousOn_const continuousOn_id hz_ne_rect)
  have hdiff_tilde : ∀ z ∈ (Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) ×ℂ Set.Ioi (1 : ℝ)) \ ∅,
      DifferentiableAt ℂ Ftilde z := by
    intro z hz; rw [Set.sdiff_empty] at hz
    have hz' : z ∈ Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioi (1 : ℝ) := by simpa using hz
    have hz0 : z ≠ 0 := fun h0 ↦ by
      have him : 1 < z.im := (Complex.mem_reProdIm.mp hz').2
      have him0 : z.im = 0 := by rw [h0]; rfl
      linarith
    exact (hdiff z hz').sub ((differentiableAt_const c).div differentiableAt_id hz0)
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  have hint_vert : ∀ x : ℝ, x ∈ Set.uIcc (0 : ℝ) 1 →
      IntegrableOn (fun t : ℝ ↦ Ftilde ((x : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioi 1) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hcont_line :
        ContinuousOn (fun t : ℝ ↦ Ftilde ((x : ℂ) + (t : ℂ) * Complex.I)) (Set.Ici 1) :=
      hcont_tilde.comp
        (by fun_prop : Continuous fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I).continuousOn
        fun t ht ↦ Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simpa using ht⟩
    refine (hrpow_int.const_mul C).mono'
      ((hcont_line.aestronglyMeasurable measurableSet_Ici).mono_set Set.Ioi_subset_Ici_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hb := hC ((x : ℂ) + (t : ℂ) * Complex.I)
      ⟨by simpa [Set.uIcc_of_le zero_le_one] using hx, by simpa using ht.le⟩
    have him : ((x : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [him] at hb
    exact hb.trans_eq (by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
        div_eq_mul_inv])
  have hint1 := hint_vert 0 Set.left_mem_uIcc
  have hint2 := hint_vert 1 Set.right_mem_uIcc
  have htendsto : Filter.Tendsto Ftilde
      (Filter.comap Complex.im Filter.atTop ⊓ Filter.principal (Set.uIcc (0 : ℝ) 1 ×ℂ Set.univ))
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := max 1 (Real.sqrt (|C| / ε) + 1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_sq : |C| / ε < M ^ 2 := by
      have h1 : Real.sqrt (|C| / ε) < M := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have hsq := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at hsq
    rw [Filter.eventually_inf_principal]
    refine Filter.eventually_comap.mpr
      (Filter.eventually_atTop.mpr ⟨M, fun y hy z hz_im hz_rect ↦ ?_⟩)
    have hb := hC z
      (Complex.mem_reProdIm.mpr ⟨(Complex.mem_reProdIm.mp hz_rect).1, hz_im ▸ le_trans hM1 hy⟩)
    have hz_sq : M ^ 2 ≤ z.im ^ 2 := pow_le_pow_left₀ (by positivity) (hz_im ▸ hy) 2
    rw [dist_zero_right]
    calc ‖Ftilde z‖ ≤ C / z.im ^ 2 := hb
      _ ≤ |C| / z.im ^ 2 := div_le_div_of_nonneg_right (le_abs_self C) (sq_nonneg _)
      _ ≤ |C| / M ^ 2 := by
          rcases eq_or_lt_of_le (abs_nonneg C) with hC0 | hCpos
          · simp [← hC0]
          · exact div_le_div_of_nonneg_left hCpos.le (by positivity) hz_sq
      _ < ε := (div_lt_iff₀ (by positivity)).mpr
          (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hM_sq)
  have hunb :=
    integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
      (x₁ := 0) (x₂ := 1) (y := 1) hcont_tilde ∅ countable_empty hdiff_tilde hint1 hint2 htendsto
  have htilde_eq : Complex.I * (∫ t in Set.Ioi (1 : ℝ),
      Ftilde (1 + (t : ℂ) * Complex.I) - Ftilde ((t : ℂ) * Complex.I)) =
      -(∫ x in (0 : ℝ)..1, Ftilde ((x : ℂ) + Complex.I)) := by
    simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul,
      smul_eq_mul] at hunb hint1 hint2
    rw [add_sub_assoc, ← mul_sub, ← integral_sub hint2 hint1] at hunb
    linear_combination hunb
  have hR_int : IntegrableOn (fun t : ℝ ↦
      c / (1 + (t : ℂ) * Complex.I) - c / ((t : ℂ) * Complex.I)) (Set.Ioi 1) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
        c / (1 + (t : ℂ) * Complex.I) - c / ((t : ℂ) * Complex.I))
        (volume.restrict (Set.Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.sub ?_ ?_) measurableSet_Ioi
      · exact ContinuousOn.div continuousOn_const (by fun_prop) fun t (ht : 1 < t) h0 ↦ by
          have him := congrArg Complex.im h0; simp at him; linarith
      · exact ContinuousOn.div continuousOn_const (by fun_prop) fun t (ht : 1 < t) h0 ↦ by
          have him := congrArg Complex.im h0; simp at him; linarith
    refine (hrpow_int.const_mul ‖c‖).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have h1t0 : (1 + (t : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
    rw [show c / (1 + (t : ℂ) * Complex.I) - c / ((t : ℂ) * Complex.I) =
      -c / ((t : ℂ) * Complex.I * (1 + (t : ℂ) * Complex.I)) by field_simp; ring,
      norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]
    have him_le : |t| ≤ ‖1 + (t : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm (1 + (t : ℂ) * Complex.I)
    have ht_le : t ≤ ‖1 + (t : ℂ) * Complex.I‖ := (le_abs_self t).trans him_le
    calc ‖c‖ / (t * ‖1 + (t : ℂ) * Complex.I‖) ≤ ‖c‖ / t ^ 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left ht_le (by positivity))
      _ = ‖c‖ * t ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
            div_eq_mul_inv]
  have hF_split : (fun t : ℝ ↦ F (1 + (t : ℂ) * Complex.I) - F ((t : ℂ) * Complex.I)) =
      fun t : ℝ ↦ (Ftilde (1 + (t : ℂ) * Complex.I) - Ftilde ((t : ℂ) * Complex.I)) +
        (c / (1 + (t : ℂ) * Complex.I) - c / ((t : ℂ) * Complex.I)) := by
    ext t; simp [Ftilde]; ring
  have hF_int : IntegrableOn (fun t : ℝ ↦ F (1 + (t : ℂ) * Complex.I) - F ((t : ℂ) * Complex.I))
      (Set.Ioi 1) := by
    rw [hF_split]
    exact ((hint2.sub hint1).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi).add hR_int
  refine ⟨hF_int, ?_⟩
  have hR_eq : Complex.I * (∫ t in Set.Ioi (1 : ℝ),
      c / (1 + (t : ℂ) * Complex.I) - c / ((t : ℂ) * Complex.I)) =
      -(∫ x in (0 : ℝ)..1, c / ((x : ℂ) + Complex.I)) := by
    have hrect : ∀ M : ℝ, 1 ≤ M →
        (∫ x in (0 : ℝ)..1, c / ((x : ℂ) + Complex.I)) -
          (∫ x in (0 : ℝ)..1, c / ((x : ℂ) + (M : ℂ) * Complex.I)) +
          Complex.I * (∫ t in (1 : ℝ)..M,
            c / (1 + (t : ℂ) * Complex.I) - c / ((t : ℂ) * Complex.I)) = 0 := by
      intro M hM
      have hdiffR : DifferentiableOn ℂ (fun z : ℂ ↦ c / z)
          (Set.uIcc (Complex.I.re) ((1 + (M : ℂ) * Complex.I).re) ×ℂ
            Set.uIcc (Complex.I.im) ((1 + (M : ℂ) * Complex.I).im)) := by
        intro z hz
        have hz2 : z.im ∈ Set.uIcc Complex.I.im (1 + (M : ℂ) * Complex.I).im := hz.2
        have him : 1 ≤ z.im := (Set.mem_uIcc.mp hz2).elim
          (fun h ↦ by simpa using h.1) (fun h ↦ by simp at h; linarith)
        exact ((differentiableAt_const c).div differentiableAt_id
          (fun h0 ↦ by
            have him0 : z.im = 0 := congrArg Complex.im h0
            linarith)).differentiableWithinAt
      have hcb := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (fun z : ℂ ↦ c / z) Complex.I (1 + (M : ℂ) * Complex.I) hdiffR
      simp only [Complex.I_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.I_im, Complex.add_im,
        Complex.one_im, Complex.mul_im, mul_one, zero_add, smul_eq_mul, Complex.ofReal_one,
        Complex.ofReal_zero] at hcb
      simp only [one_mul] at hcb
      have hint_t1 : IntervalIntegrable (fun y : ℝ ↦ c / (1 + (y : ℂ) * Complex.I)) volume 1 M :=
        (ContinuousOn.div continuousOn_const (by fun_prop) fun y hy h0 ↦ by
          have hy1 : 1 ≤ y := (Set.mem_uIcc.mp hy).elim (fun h ↦ h.1) (fun h ↦ le_trans hM h.1)
          have him := congrArg Complex.im h0; simp at him; linarith).intervalIntegrable
      have hint_t2 : IntervalIntegrable (fun y : ℝ ↦ c / ((y : ℂ) * Complex.I)) volume 1 M :=
        (ContinuousOn.div continuousOn_const (by fun_prop) fun y hy h0 ↦ by
          have hy1 : 1 ≤ y := (Set.mem_uIcc.mp hy).elim (fun h ↦ h.1) (fun h ↦ le_trans hM h.1)
          have him := congrArg Complex.im h0; simp at him; linarith).intervalIntegrable
      rw [add_sub_assoc, ← mul_sub, ← intervalIntegral.integral_sub hint_t1 hint_t2] at hcb
      exact hcb
    have htend_lhs : Filter.Tendsto (fun M : ℝ ↦ Complex.I * (∫ t in (1 : ℝ)..M,
        c / (1 + (t : ℂ) * Complex.I) - c / ((t : ℂ) * Complex.I))) Filter.atTop
        (𝓝 (Complex.I * (∫ t in Set.Ioi (1 : ℝ),
          c / (1 + (t : ℂ) * Complex.I) - c / ((t : ℂ) * Complex.I)))) :=
      tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi 1 hR_int Filter.tendsto_id)
    have htend_top : Filter.Tendsto (fun M : ℝ ↦
        ∫ x in (0 : ℝ)..1, c / ((x : ℂ) + (M : ℂ) * Complex.I)) Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
        ((tendsto_const_nhds (x := ‖c‖)).div_atTop Filter.tendsto_id)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (f := fun x : ℝ ↦ c / ((x : ℂ) + (M : ℂ) * Complex.I)) (C := ‖c‖ / M) fun x _ ↦ by
          rw [norm_div]
          have him_le : |M| ≤ ‖(x : ℂ) + (M : ℂ) * Complex.I‖ := by
            simpa using Complex.abs_im_le_norm ((x : ℂ) + (M : ℂ) * Complex.I)
          have hM_le : M ≤ ‖(x : ℂ) + (M : ℂ) * Complex.I‖ := (le_abs_self M).trans him_le
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hM_le
      simpa using hle
    have htend_rhs : Filter.Tendsto (fun M : ℝ ↦
        (∫ x in (0 : ℝ)..1, c / ((x : ℂ) + (M : ℂ) * Complex.I)) -
          (∫ x in (0 : ℝ)..1, c / ((x : ℂ) + Complex.I))) Filter.atTop
        (𝓝 (-(∫ x in (0 : ℝ)..1, c / ((x : ℂ) + Complex.I)))) := by
      simpa using htend_top.sub tendsto_const_nhds
    refine tendsto_nhds_unique (htend_lhs.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩))
      htend_rhs
    linear_combination hrect M hM
  rw [hF_split]
  have hint_tilde_diff : IntegrableOn (fun t : ℝ ↦
      Ftilde (1 + (t : ℂ) * Complex.I) - Ftilde ((t : ℂ) * Complex.I)) (Set.Ioi 1) :=
    (hint2.sub hint1).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  rw [integral_add hint_tilde_diff hR_int, mul_add, htilde_eq, hR_eq]
  have hint_F_bot : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + Complex.I)) volume 0 1 :=
    (hcont.comp (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + Complex.I).continuousOn
      fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hx
        exact Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩).intervalIntegrable
  have hint_R_bot : IntervalIntegrable (fun x : ℝ ↦ c / ((x : ℂ) + Complex.I)) volume 0 1 :=
    (ContinuousOn.div continuousOn_const (by fun_prop) fun x _ h0 ↦ by
      have him := congrArg Complex.im h0; simp at him).intervalIntegrable
  rw [← neg_add, ← intervalIntegral.integral_add (hint_F_bot.sub hint_R_bot) hint_R_bot]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring

/-- Change of variables `t = u⁻¹` relating integrals on `(0, 1)` and `(1, ∞)`. -/
theorem integral_Ioo_zero_one_eq_integral_Ioi_one_inv (f : ℝ → ℂ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, f t =
      ∫ u in Set.Ioi (1 : ℝ), ((u ^ (-2 : ℝ) : ℝ) : ℂ) * f u⁻¹ := by
  have h := integral_comp_rpow_Ioi ((Set.Ioo (0 : ℝ) 1).indicator f) (by norm_num : (-1 : ℝ) ≠ 0)
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  have hL : (∫ y in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator f y) =
      ∫ y : ℝ, (Set.Ioo (0 : ℝ) 1).indicator f y := by
    rw [← integral_indicator measurableSet_Ioi, Set.indicator_indicator,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
  have hR : (∫ u in Set.Ioi (0 : ℝ),
      (|(-1 : ℝ)| * u ^ ((-1 : ℝ) - 1)) • (Set.Ioo (0 : ℝ) 1).indicator f (u ^ (-1 : ℝ))) =
      ∫ u : ℝ, (Set.Ioi (1 : ℝ)).indicator (fun u ↦ ((u ^ (-2 : ℝ) : ℝ) : ℂ) * f u⁻¹) u := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases hu0 : 0 < u
    · simp only [Set.mem_Ioi, hu0, ↓reduceIte, Real.rpow_neg_one, abs_neg, abs_one, one_mul,
        show (-1 : ℝ) - 1 = -2 by norm_num, Set.indicator_apply, Set.mem_Ioo]
      have hiff : u⁻¹ < 1 ↔ 1 < u := by
        simpa using (inv_lt_comm₀ hu0 zero_lt_one)
      by_cases h1 : u⁻¹ < 1
      · have h2 : 1 < u := hiff.mp h1
        simp [inv_pos.mpr hu0, h1, h2, Complex.real_smul]
      · have h2 : ¬ (1 < u) := fun h ↦ h1 (hiff.mpr h)
        simp [h1, h2]
    · have hu1 : ¬ (1 < u) := fun h ↦ hu0 (lt_trans zero_lt_one h)
      simp [Set.mem_Ioi, hu0, hu1]
  rw [← hL, ← hR, h]

end Papers.arxiv_2208_14534
