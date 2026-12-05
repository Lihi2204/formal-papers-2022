module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/


public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSquareApprox
public import Papers.arxiv_2212_01411.SelbergContour

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Smooth Approximate Functional Equation for `‖ζ(σ + it)‖²`

This module defines the Gaussian-Mellin cutoff `selbergGaussWeight` and smoothed double sum
`selbergDoubleSum`, establishes Mellin–Dirichlet expansions and the Stirling functional-equation
asymptotic, and proves the uniform smooth approximate functional equation for `‖ζ(σ + it)‖²`.

## Main declarations

- `selbergGaussWeight`, `selbergDoubleSum`: Gaussian-Mellin cutoff and smoothed double sum.
- `tsum_diag_selbergGaussWeight_eq_contour`: Mellin–Dirichlet expansion on `Re w = 2`.
- `exists_norm_sq_riemannZeta_smooth_afe`: smooth approximate functional equation for
  `‖ζ(σ + it)‖²` on `1/2 < σ ≤ 1`, `t ≥ 200`, with uniform `O_δ(t^{-σ + δ})` remainder.

## Source correspondence

- `Selberg_Multivariate_Rate_of_Convergence.tex`, Lemma 3: smoothed approximate functional equation.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Papers.arxiv_2212_01411

namespace RiemannZeta

open _root_.RiemannZeta

/-! ### Section 2: Gaussian-Mellin cutoff `selbergGaussWeight` and Mellin expansions -/

/-- Gaussian-Mellin cutoff function
`W(x) = (2π)⁻¹ ∫ x^{-(2 + iy)} exp((2 + iy)²) / (2 + iy) dy`. -/
noncomputable def selbergGaussWeight (x : ℝ) : ℂ :=
  (1 / (2 * (π : ℂ))) *
    ∫ y : ℝ, (x : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
      Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I)

/-- Unfolding lemma for `selbergGaussWeight`. -/
lemma selbergGaussWeight_def (x : ℝ) :
    selbergGaussWeight x =
      (1 / (2 * (π : ℂ))) *
        ∫ y : ℝ, (x : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I) := rfl

private lemma norm_cexp_sq (z : ℂ) :
    ‖Complex.exp (z ^ 2)‖ = Real.exp (z.re ^ 2) * Real.exp (-(z.im ^ 2)) := by
  have hre : (z ^ 2).re = z.re ^ 2 + -(z.im ^ 2) := by simp [sq, Complex.mul_re]; ring
  rw [Complex.norm_exp, hre, Real.exp_add]

private lemma integrable_exp_neg_sq : Integrable (fun y : ℝ ↦ Real.exp (-(y ^ 2))) := by
  simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)

/-- Smoothed double Dirichlet sum over positive integer pairs `(m, n)` with parameter `α` and
cutoff scale `t / (2π)`. -/
noncomputable def selbergDoubleSum (α t : ℝ) : ℂ :=
  ∑' p : ℕ × ℕ,
    if p.1 = 0 ∨ p.2 = 0 then 0
    else ((((p.1 * p.2 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) *
      (((p.2 : ℂ) / (p.1 : ℂ)) ^ ((t : ℂ) * I)) *
      selbergGaussWeight (((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π)))

/-- Unfolding lemma for `selbergDoubleSum`. -/
lemma selbergDoubleSum_def (α t : ℝ) :
    selbergDoubleSum α t =
      ∑' p : ℕ × ℕ,
        if p.1 = 0 ∨ p.2 = 0 then 0
        else ((((p.1 * p.2 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) *
          (((p.2 : ℂ) / (p.1 : ℂ)) ^ ((t : ℂ) * I)) *
          selbergGaussWeight (((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π))) := rfl

private lemma summable_nat_rpow_neg_of_one_lt {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-p)) := by
  refine (Real.summable_nat_rpow_inv.mpr hp).congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · simp [hn, Real.rpow_neg (Nat.cast_nonneg n)]

private lemma zeta_eq_tsum_ite {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hsum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-s)) := by
    refine Summable.of_norm ((summable_nat_rpow_neg_of_one_lt hs).congr fun n ↦ ?_)
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), neg_re]
  rw [hsum.tsum_eq_zero_add]
  simp only [↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  exact tsum_congr fun n ↦ by rw [one_div, Complex.cpow_neg, Nat.cast_add, Nat.cast_one]

private lemma prod_cpow_real_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    (a : ℂ) ^ (-w) * (b : ℂ) ^ w = ((a / b : ℝ) : ℂ) ^ (-w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos ha hb).ne'),
    ← Complex.exp_add, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
    ← Complex.ofReal_log (div_pos ha hb).le, Real.log_div ha.ne' hb.ne']
  congr 1; push_cast; ring

private lemma integral_tsum_of_gauss_bound {ι : Type*} [Countable ι]
    {term : ι → ℝ → ℂ} {c : ι → ℝ} (hc_nn : ∀ i, 0 ≤ c i) (hc_sum : Summable c)
    (hmeas : ∀ i, AEStronglyMeasurable (term i) volume)
    (hbd : ∀ i y, ‖term i y‖ ≤ c i * Real.exp (-(y ^ 2))) :
    (∫ y : ℝ, ∑' i, term i y) = ∑' i, ∫ y : ℝ, term i y := by
  refine MeasureTheory.integral_tsum hmeas ?_
  have hle : ∀ i, ∫⁻ y : ℝ, ‖term i y‖ₑ ≤ ENNReal.ofReal (c i * ∫ y : ℝ, Real.exp (-(y ^ 2))) :=
    fun i ↦ by
      calc ∫⁻ y : ℝ, ‖term i y‖ₑ
          ≤ ∫⁻ y : ℝ, ENNReal.ofReal (c i * Real.exp (-(y ^ 2))) :=
            lintegral_mono fun y ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbd i y)
        _ = ENNReal.ofReal (∫ y : ℝ, c i * Real.exp (-(y ^ 2))) :=
            (ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_sq.const_mul _)
              (Eventually.of_forall fun _ ↦ mul_nonneg (hc_nn i) (Real.exp_pos _).le)).symm
        _ = ENNReal.ofReal (c i * ∫ y : ℝ, Real.exp (-(y ^ 2))) := by rw [integral_const_mul]
  have hfin : (∑' i, ENNReal.ofReal (c i * ∫ y : ℝ, Real.exp (-(y ^ 2)))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hc_nn i)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) (hc_sum.mul_right _)]
    exact ENNReal.ofReal_lt_top
  exact ne_top_of_le_ne_top hfin.ne (tsum_le_tsum hle)

private lemma contour_zeta_mul_zeta_eq_selbergDoubleSum {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) :
    (1 / (2 * (π : ℂ))) *
      (∫ y : ℝ,
        riemannZeta ((α : ℂ) + (t : ℂ) * I + ((2 : ℂ) + (y : ℂ) * I)) *
          riemannZeta ((α : ℂ) - (t : ℂ) * I + ((2 : ℂ) + (y : ℂ) * I)) *
          ((t / (2 * π) : ℝ) : ℂ) ^ ((2 : ℂ) + (y : ℂ) * I) *
          Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I)) =
      selbergDoubleSum α t := by
  set X : ℝ := t / (2 * π)
  have hX : 0 < X := by positivity
  let term : ℕ × ℕ → ℝ → ℂ := fun p y ↦
    if p.1 = 0 ∨ p.2 = 0 then 0
    else ((((p.1 * p.2 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) * (((p.2 : ℂ) / (p.1 : ℂ)) ^ ((t : ℂ) * I)) *
      ((((p.1 * p.2 : ℕ) : ℝ) / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
      Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I)
  have hpt_sum : ∀ y : ℝ,
      riemannZeta ((α : ℂ) + (t : ℂ) * I + ((2 : ℂ) + (y : ℂ) * I)) *
        riemannZeta ((α : ℂ) - (t : ℂ) * I + ((2 : ℂ) + (y : ℂ) * I)) *
        (X : ℂ) ^ ((2 : ℂ) + (y : ℂ) * I) *
        Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I) =
      ∑' p : ℕ × ℕ, term p y := fun y ↦ by
    set w : ℂ := (2 : ℂ) + (y : ℂ) * I
    have hre1 : 1 < ((α : ℂ) + (t : ℂ) * I + w).re := by simp [w]; linarith
    have hre2 : 1 < ((α : ℂ) - (t : ℂ) * I + w).re := by simp [w]; linarith
    have hs : ∀ s : ℂ, 1 < s.re →
        Summable (fun m : ℕ ↦ ‖if m = 0 then (0 : ℂ) else (m : ℂ) ^ (-s)‖) :=
      fun s hs ↦ (summable_nat_rpow_neg_of_one_lt hs).congr fun m ↦ by
        by_cases hm : m = 0
        · simp [hm]
        · simp only [hm, ↓reduceIte, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)), neg_re]
    rw [zeta_eq_tsum_ite hre1, zeta_eq_tsum_ite hre2,
      tsum_mul_tsum_of_summable_norm (hs _ hre1) (hs _ hre2), ← tsum_mul_right, ← tsum_mul_right,
      ← tsum_div_const]
    refine tsum_congr fun p ↦ ?_
    dsimp only [term]; by_cases hp : p.1 = 0 ∨ p.2 = 0
    · rcases hp with h | h <;> simp [h]
    · push Not at hp
      have hm_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp.1)
      have hn_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp.2)
      have hmn_pos : (0 : ℝ) < (p.1 * p.2 : ℕ) := by push_cast; positivity
      simp only [hp.1, hp.2, or_self, ↓reduceIte]
      have hprod : (p.1 : ℂ) ^ (-((α : ℂ) + (t : ℂ) * I + w)) *
          (p.2 : ℂ) ^ (-((α : ℂ) - (t : ℂ) * I + w)) * (X : ℂ) ^ w =
          ((((p.1 * p.2 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) * (((p.2 : ℂ) / (p.1 : ℂ)) ^ ((t : ℂ) * I)) *
            ((((p.1 * p.2 : ℕ) : ℝ) / X : ℝ) : ℂ) ^ (-w) := by
        rw [← prod_cpow_real_pos hmn_pos hX w, ← Complex.ofReal_natCast p.1,
          ← Complex.ofReal_natCast p.2,
          show ((p.2 : ℝ) : ℂ) / ((p.1 : ℝ) : ℂ) = (((p.2 : ℝ) / (p.1 : ℝ) : ℝ) : ℂ) by
            push_cast; rfl,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hmn_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hn_pos hm_pos).ne'),
          Real.rpow_def_of_pos hmn_pos, Complex.ofReal_exp, ← Complex.ofReal_log hm_pos.le,
          ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hmn_pos.le,
          ← Complex.ofReal_log (div_pos hn_pos hm_pos).le, Nat.cast_mul,
          Real.log_mul hm_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hm_pos.ne']
        simp only [← mul_assoc]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hprod]
  simp_rw [hpt_sum]
  let c : ℕ × ℕ → ℝ := fun p ↦ if p.1 = 0 ∨ p.2 = 0 then 0 else
    X ^ (2 : ℝ) * Real.exp 4 * ((p.1 : ℝ) ^ (-2 : ℝ) * (p.2 : ℝ) ^ (-2 : ℝ))
  have hc_sum : Summable c := by
    have h1 := summable_nat_rpow_neg_of_one_lt (by norm_num : (1 : ℝ) < 2)
    refine ((h1.mul_of_nonneg h1 (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> positivity)).mul_left (X ^ (2 : ℝ) * Real.exp 4)).congr fun p ↦ ?_
    dsimp only [c]; by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0 <;> simp [h1, h2]
  have hmeas : ∀ p, AEStronglyMeasurable (term p) volume := fun p ↦ by
    dsimp only [term]; by_cases hp : p.1 = 0 ∨ p.2 = 0
    · simp only [hp, ↓reduceIte]; exact aestronglyMeasurable_const
    · simp only [hp, ↓reduceIte]; push Not at hp
      have hpos : (0 : ℝ) < (p.1 * p.2 : ℕ) := by
        push_cast; exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp.1))
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp.2))
      have hne := Complex.ofReal_ne_zero.mpr (div_pos hpos hX).ne'
      exact (Continuous.div (Continuous.mul (Continuous.mul continuous_const
        (Continuous.const_cpow (by fun_prop) (Or.inl hne))) (by fun_prop)) (by fun_prop)
        fun y h0 ↦ by have := congrArg Complex.re h0; simp at this).aestronglyMeasurable
  have hbd : ∀ p y, ‖term p y‖ ≤ c p * Real.exp (-(y ^ 2)) := fun p y ↦ by
    dsimp only [term, c]; by_cases hp : p.1 = 0 ∨ p.2 = 0
    · simp [hp]
    · push Not at hp; simp only [hp.1, hp.2, or_self, ↓reduceIte]
      have hm_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp.1)
      have hn_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp.2)
      have hmn_pos : (0 : ℝ) < (p.1 * p.2 : ℕ) := by push_cast; positivity
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hmn_pos.le _),
        show ((p.2 : ℂ) / (p.1 : ℂ)) = (((p.2 : ℝ) / (p.1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hn_pos hm_pos),
        show ((t : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hmn_pos hX), norm_cexp_sq]
      simp only [neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, Real.div_rpow hmn_pos.le hX.le,
        Real.rpow_neg hX.le, div_inv_eq_mul,
        show ((p.1 * p.2 : ℕ) : ℝ) ^ (-2 : ℝ) = (p.1 : ℝ) ^ (-2 : ℝ) * (p.2 : ℝ) ^ (-2 : ℝ) by
          rw [Nat.cast_mul, Real.mul_rpow hm_pos.le hn_pos.le]]
      have hden : (1 : ℝ) ≤ ‖(2 : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((2 : ℂ) + (y : ℂ) * I); simp at this; linarith
      have hα_le : ((p.1 * p.2 : ℕ) : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.1 hp.2)) (neg_nonpos.mpr hα)
      exact (div_le_self (by positivity) hden).trans ((mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) hα_le) (by positivity)).trans_eq (by ring))
  rw [integral_tsum_of_gauss_bound (fun _ ↦ by dsimp only [c]; split_ifs <;> positivity)
    hc_sum hmeas hbd, ← tsum_mul_left, selbergDoubleSum_def]
  refine tsum_congr fun p ↦ ?_
  dsimp only [term]; by_cases hp : p.1 = 0 ∨ p.2 = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte, selbergGaussWeight_def, X]
    have hpull : ∀ y : ℝ,
        ((((p.1 * p.2 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) * (((p.2 : ℂ) / (p.1 : ℂ)) ^ ((t : ℂ) * I)) *
          ((((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π)) : ℝ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
          Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I) =
        (((((p.1 * p.2 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) * (((p.2 : ℂ) / (p.1 : ℂ)) ^ ((t : ℂ) * I))) *
          (((((p.1 * p.2 : ℕ) : ℝ) / (t / (2 * π)) : ℝ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I)) *
            Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I)) :=
      fun _ ↦ by ring
    simp_rw [hpull, integral_const_mul]; ring

/-- Mellin–Dirichlet expansion for the diagonal sum along `Re w = 2`. -/
theorem tsum_diag_selbergGaussWeight_eq_contour {α A : ℝ} (hα : 0 ≤ α) (hA : 0 < A) :
    (∑' r : ℕ, if r = 0 then (0 : ℂ)
      else ((((r : ℝ) ^ (-2 * α) : ℝ) : ℂ)) * selbergGaussWeight (((r : ℝ) ^ 2) / A)) =
    (1 / (2 * (π : ℂ))) *
      (∫ y : ℝ,
        riemannZeta (((2 * α : ℝ) : ℂ) + 2 * ((2 : ℂ) + (y : ℂ) * I)) *
          (A : ℂ) ^ ((2 : ℂ) + (y : ℂ) * I) *
          Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I)) := by
  let term : ℕ → ℝ → ℂ := fun r y ↦ if r = 0 then 0 else ((((r : ℝ) ^ (-2 * α) : ℝ) : ℂ)) *
    ((((r : ℝ) ^ 2 / A : ℝ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I))) *
    Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I)
  have hpt : ∀ y : ℝ,
      riemannZeta (((2 * α : ℝ) : ℂ) + 2 * ((2 : ℂ) + (y : ℂ) * I)) *
        (A : ℂ) ^ ((2 : ℂ) + (y : ℂ) * I) *
        Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I) =
      ∑' r : ℕ, term r y := fun y ↦ by
    set w : ℂ := (2 : ℂ) + (y : ℂ) * I
    rw [zeta_eq_tsum_ite (by simp [w]; linarith), ← tsum_mul_right, ← tsum_mul_right,
      ← tsum_div_const]
    refine tsum_congr fun r ↦ ?_
    dsimp only [term]; by_cases hr : r = 0
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
      have hpow : (r : ℂ) ^ (-(((2 * α : ℝ) : ℂ) + 2 * w)) * (A : ℂ) ^ w =
          ((((r : ℝ) ^ (-2 * α) : ℝ) : ℂ)) * ((((r : ℝ) ^ 2 / A : ℝ) : ℂ) ^ (-w)) := by
        rw [← prod_cpow_real_pos hr2_pos hA w, ← Complex.ofReal_natCast r,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr2_pos.ne'),
          Real.rpow_def_of_pos hr_pos, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add,
          ← Complex.ofReal_log hr_pos.le, ← Complex.ofReal_log hr2_pos.le, Real.log_pow]
        congr 2; push_cast; ring
      rw [hpow]
  let c : ℕ → ℝ := fun r ↦ if r = 0 then 0 else A ^ (2 : ℝ) * Real.exp 4 * (r : ℝ) ^ (-4 : ℝ)
  have hc_sum : Summable c := by
    refine ((summable_nat_rpow_neg_of_one_lt (by norm_num : (1 : ℝ) < 4)).mul_left
      (A ^ (2 : ℝ) * Real.exp 4)).congr fun r ↦ ?_
    dsimp only [c]; by_cases hr : r = 0 <;> simp [hr]
  have hmeas : ∀ r, AEStronglyMeasurable (term r) volume := fun r ↦ by
    dsimp only [term]; by_cases hr : r = 0
    · simp only [hr, ↓reduceIte]; exact aestronglyMeasurable_const
    · simp only [hr, ↓reduceIte]
      have hne : ((((r : ℝ) ^ 2 / A : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (div_pos (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)) 2) hA).ne'
      exact (Continuous.div (Continuous.mul (Continuous.mul continuous_const
        (Continuous.const_cpow (by fun_prop) (Or.inl hne))) (by fun_prop)) (by fun_prop)
        fun y h0 ↦ by have := congrArg Complex.re h0; simp at this).aestronglyMeasurable
  have hbd : ∀ r y, ‖term r y‖ ≤ c r * Real.exp (-(y ^ 2)) := fun r y ↦ by
    dsimp only [term, c]; by_cases hr : r = 0
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _),
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hr2_pos hA), norm_cexp_sq]
      simp only [neg_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, Real.div_rpow hr2_pos.le hA.le, Real.rpow_neg hA.le,
        div_inv_eq_mul, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_mul hr_pos.le,
        show (2 : ℕ) * (-2 : ℝ) = -4 by norm_num]
      have hden : (1 : ℝ) ≤ ‖(2 : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((2 : ℂ) + (y : ℂ) * I); simp at this; linarith
      have hα_le : (r : ℝ) ^ (-2 * α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hr)) (by linarith)
      calc _ ≤ (r : ℝ) ^ (-2 * α) * ((r : ℝ) ^ (-4 : ℝ) * A ^ (2 : ℝ)) *
            (Real.exp 4 * Real.exp (-(y ^ 2))) := div_le_self (by positivity) hden
        _ ≤ 1 * ((r : ℝ) ^ (-4 : ℝ) * A ^ (2 : ℝ)) * (Real.exp 4 * Real.exp (-(y ^ 2))) := by gcongr
        _ = _ := by ring
  simp_rw [hpt]
  rw [integral_tsum_of_gauss_bound (fun _ ↦ by dsimp only [c]; split_ifs <;> positivity)
    hc_sum hmeas hbd, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  dsimp only [term]; by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte, selbergGaussWeight_def]
    have hpull : ∀ y : ℝ, ((((r : ℝ) ^ (-2 * α) : ℝ) : ℂ)) *
        ((((r : ℝ) ^ 2 / A : ℝ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I))) *
        Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I) =
        ((((r : ℝ) ^ (-2 * α) : ℝ) : ℂ)) *
        (((((r : ℝ) ^ 2 / A : ℝ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * I))) *
          Complex.exp (((2 : ℂ) + (y : ℂ) * I) ^ 2) / ((2 : ℂ) + (y : ℂ) * I)) :=
      fun _ ↦ by ring
    simp_rw [hpull, integral_const_mul]; ring

/-! ### Section 3: Stirling asymptotic and smooth AFE for `‖ζ(σ + it)‖²` -/

private noncomputable def selbergChi (z : ℂ) : ℂ :=
  (2 : ℂ) * (2 * (π : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) *
    Complex.cos ((π : ℂ) * (1 - z) / 2)

private lemma riemannZeta_eq_selbergChi_mul {z : ℂ} (hz : z.re < 1) (hz0 : z ≠ 0) :
    riemannZeta z = selbergChi z * riemannZeta (1 - z) := by
  have hfe := riemannZeta_one_sub (s := 1 - z) (fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun h ↦ hz0 (by linear_combination -h))
  rw [show 1 - (1 - z) = z by ring] at hfe; exact hfe

private lemma exists_norm_selbergChi_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 1 / 2 →
      ‖selbergChi z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 - z.re) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_chi_factor_le (B := 3 / 2) (by norm_num)
  refine ⟨C, hC, fun z hz1 hz2 ↦ ?_⟩
  have hre : (1 - z).re = 1 - z.re := by simp
  have h := hbd (1 - z) (by rw [hre]; linarith) (by rw [hre]; linarith)
  simpa only [selbergChi, sub_im, one_im, zero_sub, abs_neg, sub_re, one_re,
    show 1 - z.re - 1 / 2 = 1 / 2 - z.re by ring] using h

private lemma log_mul_I_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.log (I * z) = ((π / 2 : ℝ) : ℂ) * I + Complex.log z := by
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [Complex.log_mul Complex.I_ne_zero hz_ne
    ⟨by rw [Complex.arg_I]; linarith [Real.pi_pos], by rw [Complex.arg_I]; linarith⟩,
    Complex.log_I, Complex.ofReal_div, Complex.ofReal_ofNat]

private lemma log_mul_neg_I_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.log ((-I) * z) = -(((π / 2 : ℝ) : ℂ) * I) + Complex.log z := by
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [Complex.log_mul (neg_ne_zero.mpr Complex.I_ne_zero) hz_ne
    ⟨by rw [Complex.arg_neg_I]; linarith, by rw [Complex.arg_neg_I]; linarith [Real.pi_pos]⟩,
    Complex.log_neg_I, Complex.ofReal_div, Complex.ofReal_ofNat]; ring

private lemma chi_log_stirling_err {z₀ : ℂ} {t : ℝ} (hz_re : 1 < z₀.re)
    (ht : 200 ≤ t) (hz_le : ‖z₀‖ ≤ Real.sqrt t / 4) (hy_le : |z₀.im| ≤ t / 100) :
    let w₁ : ℂ := z₀ - (t : ℂ) * I
    let w₂ : ℂ := z₀ + (t : ℂ) * I
    w₁ ∈ slitPlane ∧ w₂ ∈ slitPlane ∧
    ‖TauCeti.logGamma w₁ + TauCeti.logGamma w₂ + ((π * t : ℝ) : ℂ) -
      ((2 * z₀ - 1) * ((Real.log t : ℝ) : ℂ) + ((Real.log (2 * π) : ℝ) : ℂ))‖ ≤
      (8 + 5 * ‖z₀‖ ^ 2 + 2 * ‖z₀‖) / t := by
  intro w₁ w₂
  have ht_pos : 0 < t := by linarith
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hsq_le : Real.sqrt t ≤ t / 10 := by
    have := Real.sq_sqrt ht_pos.le; nlinarith [Real.sqrt_nonneg t]
  have hw₁_re : 0 < w₁.re := by simp [w₁]; linarith
  have hw₂_re : 0 < w₂.re := by simp [w₂]; linarith
  have hw₁_slit : w₁ ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw₁_re)
  have hw₂_slit : w₂ ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw₂_re)
  refine ⟨hw₁_slit, hw₂_slit, ?_⟩
  have hst : ∀ w : ℂ, 0 < w.re → t / 2 ≤ ‖w‖ →
      ‖TauCeti.logGamma w - ((w - 1 / 2) * Complex.log w - w +
        ((Real.log (2 * π) / 2 : ℝ) : ℂ))‖ ≤ 4 / t := fun w hre hnm ↦ by
    have h1 := TauCeti.norm_logGamma_sub_stirling_le (s := w) (δ := π / 2) (by positivity)
      (half_lt_self Real.pi_pos)
      (by have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre); linarith)
      (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hre)))
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at h1
    exact h1.trans
      ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hnm).trans_eq (by ring))
  have hst₁ := hst w₁ hw₁_re (by
    have h := Complex.abs_im_le_norm w₁; have him : w₁.im = z₀.im - t := by simp [w₁]
    rw [him, abs_sub_comm, abs_of_pos (by linarith [(abs_le.mp hy_le).2])] at h
    linarith [(abs_le.mp hy_le).2])
  have hst₂ := hst w₂ hw₂_re (by
    have h := Complex.abs_im_le_norm w₂; have him : w₂.im = z₀.im + t := by simp [w₂]
    rw [him, abs_of_pos (by linarith [(abs_le.mp hy_le).1])] at h; linarith [(abs_le.mp hy_le).1])
  set v₁ : ℂ := I * z₀ / (t : ℂ)
  set v₂ : ℂ := -I * z₀ / (t : ℂ)
  have hv₁_n : ‖v₁‖ = ‖z₀‖ / t := by simp [v₁, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hv₂_n : ‖v₂‖ = ‖z₀‖ / t := by simp [v₂, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hv_half : ‖z₀‖ / t ≤ 1 / 2 := (div_le_iff₀ ht_pos).mpr (by linarith)
  have h1v_re : ∀ v : ℂ, ‖v‖ ≤ 1 / 2 → 0 < (1 + v).re := fun v hv ↦ by
    have := abs_le.mp ((Complex.abs_re_le_norm v).trans hv); simp; linarith
  have hlog_w₁ : Complex.log w₁ = ((Real.log t : ℝ) : ℂ) - ((π / 2 : ℝ) : ℂ) * I +
      Complex.log (1 + v₁) := by
    have hfac : w₁ = (t : ℂ) * ((-I) * (1 + v₁)) := by
      dsimp only [w₁, v₁]; field_simp [ht_ne]; ring_nf; simp [Complex.I_sq]
    have h1ne : 1 + v₁ ≠ 0 := fun h ↦ lt_irrefl 0 (by simpa [h] using h1v_re v₁ (by linarith))
    rw [hfac, Complex.log_ofReal_mul ht_pos (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h1ne),
      log_mul_neg_I_of_re_pos (h1v_re v₁ (by linarith))]; ring
  have hlog_w₂ : Complex.log w₂ = ((Real.log t : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I +
      Complex.log (1 + v₂) := by
    have hfac : w₂ = (t : ℂ) * (I * (1 + v₂)) := by
      dsimp only [w₂, v₂]; field_simp [ht_ne]; ring_nf; simp [Complex.I_sq]
    have h1ne : 1 + v₂ ≠ 0 := fun h ↦ lt_irrefl 0 (by simpa [h] using h1v_re v₂ (by linarith))
    rw [hfac, Complex.log_ofReal_mul ht_pos (mul_ne_zero Complex.I_ne_zero h1ne),
      log_mul_I_of_re_pos (h1v_re v₂ (by linarith))]; ring
  have hdecomp : TauCeti.logGamma w₁ + TauCeti.logGamma w₂ + ((π * t : ℝ) : ℂ) -
      ((2 * z₀ - 1) * ((Real.log t : ℝ) : ℂ) + ((Real.log (2 * π) : ℝ) : ℂ)) =
      (TauCeti.logGamma w₁ - ((w₁ - 1 / 2) * Complex.log w₁ - w₁ +
        ((Real.log (2 * π) / 2 : ℝ) : ℂ))) +
      (TauCeti.logGamma w₂ - ((w₂ - 1 / 2) * Complex.log w₂ - w₂ +
        ((Real.log (2 * π) / 2 : ℝ) : ℂ))) +
      ((-((t : ℂ) * I)) * (Complex.log (1 + v₁) - v₁) +
        ((t : ℂ) * I) * (Complex.log (1 + v₂) - v₂) +
        (z₀ - 1 / 2) * (Complex.log (1 + v₁) + Complex.log (1 + v₂))) := by
    rw [hlog_w₁, hlog_w₂]
    have htv₁ : (-(t : ℂ) * I) * v₁ = z₀ := by
      dsimp only [v₁]; field_simp [ht_ne]; ring_nf; simp [Complex.I_sq]
    have htv₂ : ((t : ℂ) * I) * v₂ = z₀ := by
      dsimp only [v₂]; field_simp [ht_ne]; ring_nf; simp [Complex.I_sq]
    dsimp only [w₁, w₂]; push_cast
    linear_combination htv₁ + htv₂ + ((π : ℂ) * (t : ℂ)) * Complex.I_sq
  have hlog_sub : ∀ v : ℂ, ‖v‖ = ‖z₀‖ / t → ‖Complex.log (1 + v) - v‖ ≤ ‖z₀‖ ^ 2 / t ^ 2 :=
    fun v hv ↦ by
      have hinv : (1 - ‖v‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc ‖Complex.log (1 + v) - v‖ ≤ ‖v‖ ^ 2 * (1 - ‖v‖)⁻¹ / 2 :=
            Complex.norm_log_one_add_sub_self_le (by linarith)
        _ ≤ ‖v‖ ^ 2 * 2 / 2 := by gcongr
        _ = ‖z₀‖ ^ 2 / t ^ 2 := by rw [hv, div_pow]; ring
  have ht1 : ‖(-((t : ℂ) * I)) * (Complex.log (1 + v₁) - v₁)‖ ≤ ‖z₀‖ ^ 2 / t := by
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      Complex.norm_I, mul_one]
    exact (mul_le_mul_of_nonneg_left (hlog_sub v₁ hv₁_n) ht_pos.le).trans_eq
      (by field_simp [ht_pos.ne'])
  have ht2 : ‖((t : ℂ) * I) * (Complex.log (1 + v₂) - v₂)‖ ≤ ‖z₀‖ ^ 2 / t := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      Complex.norm_I, mul_one]
    exact (mul_le_mul_of_nonneg_left (hlog_sub v₂ hv₂_n) ht_pos.le).trans_eq
      (by field_simp [ht_pos.ne'])
  have ht3 : ‖(z₀ - 1 / 2) * (Complex.log (1 + v₁) + Complex.log (1 + v₂))‖ ≤
      (‖z₀‖ + 1 / 2) * (3 * ‖z₀‖ / t) := by
    rw [norm_mul]
    have h1 : ‖z₀ - 1 / 2‖ ≤ ‖z₀‖ + 1 / 2 := (norm_sub_le _ _).trans (by norm_num)
    have hl1 := Complex.norm_log_one_add_half_le_self (by linarith : ‖v₁‖ ≤ 1 / 2)
    have hl2 := Complex.norm_log_one_add_half_le_self (by linarith : ‖v₂‖ ≤ 1 / 2)
    rw [hv₁_n] at hl1; rw [hv₂_n] at hl2
    exact mul_le_mul h1 ((norm_add_le _ _).trans ((add_le_add hl1 hl2).trans_eq (by ring)))
      (norm_nonneg _) (by positivity)
  rw [hdecomp]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hst₁ hst₂))
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ht1 ht2)) ht3)))).trans ?_
  rw [show 4 / t + 4 / t + (‖z₀‖ ^ 2 / t + ‖z₀‖ ^ 2 / t + (‖z₀‖ + 1 / 2) * (3 * ‖z₀‖ / t)) =
    (8 + 5 * ‖z₀‖ ^ 2 + 3 / 2 * ‖z₀‖) / t by ring]
  gcongr; nlinarith [norm_nonneg z₀]

private lemma chi_mul_chi_small_y_bound {δ σ t y : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hσ2 : σ ≤ 1)
    (ht : 200 ≤ t) (hy : |y| ≤ Real.sqrt t / 10) :
    let u : ℂ := ((σ + δ : ℝ) : ℂ) + (y : ℂ) * I
    ‖selbergChi ((σ : ℂ) - u + (t : ℂ) * I) * selbergChi ((σ : ℂ) - u - (t : ℂ) * I) *
        ((t / (2 * π) : ℝ) : ℂ) ^ (-u) -
      ((t / (2 * π) : ℝ) : ℂ) ^ (((1 - 2 * σ : ℝ) : ℂ) + u)‖ ≤
      120 * t ^ (-σ + δ) * (1 + |y|) ^ 2 := by
  intro u
  have ht_pos : 0 < t := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have ht2pi_pos : (0 : ℝ) < t / (2 * π) := div_pos ht_pos h2pi_pos
  have hsq_ge : 10 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) ht_pos.le).mpr (by linarith)
  have hsq_le : Real.sqrt t ≤ t / 10 := by
    have := Real.sq_sqrt ht_pos.le; nlinarith [Real.sqrt_nonneg t]
  set z₀ : ℂ := ((1 + δ : ℝ) : ℂ) + (y : ℂ) * I
  set w₁ : ℂ := z₀ - (t : ℂ) * I
  set w₂ : ℂ := z₀ + (t : ℂ) * I
  have hz₀_norm : ‖z₀‖ ≤ (1 + δ) + |y| := by
    have h := Complex.norm_le_abs_re_add_abs_im z₀
    simp only [z₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, abs_of_pos (by linarith : 0 < 1 + δ)] at h; exact h
  have hz₀_sq : ‖z₀‖ ≤ Real.sqrt t / 4 := by linarith
  obtain ⟨hw₁_slit, hw₂_slit, hE_bd⟩ := chi_log_stirling_err (z₀ := z₀) (t := t)
    (by simp [z₀]; linarith) ht hz₀_sq (by simp [z₀]; linarith)
  set E_tot : ℂ := TauCeti.logGamma w₁ + TauCeti.logGamma w₂ + ((π * t : ℝ) : ℂ) -
    ((2 * z₀ - 1) * ((Real.log t : ℝ) : ℂ) + ((Real.log (2 * π) : ℝ) : ℂ))
  have hE_le1 : ‖E_tot‖ ≤ 1 := by
    refine hE_bd.trans ((div_le_one ht_pos).mpr ?_)
    have := pow_le_pow_left₀ (norm_nonneg z₀) hz₀_sq 2
    rw [div_pow, Real.sq_sqrt ht_pos.le] at this; nlinarith [norm_nonneg z₀]
  set e₁ : ℂ := Complex.exp (-I * (π : ℂ) * w₁)
  set e₂ : ℂ := Complex.exp (I * (π : ℂ) * w₂)
  have he₁_bd : ‖e₁‖ ≤ 1 / t := by
    have hre : (-I * (π : ℂ) * w₁).re = π * (y - t) := by simp [w₁, z₀, Complex.mul_re]
    rw [Complex.norm_exp, hre]
    have hy_lt : y ≤ t / 100 := (abs_le.mp (by linarith : |y| ≤ t / 100)).2
    exact (Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three] : π * (y - t) ≤ -t)).trans
      (by rw [Real.exp_neg, one_div]; exact inv_anti₀ ht_pos (by linarith [Real.add_one_le_exp t]))
  have he₂_bd : ‖e₂‖ ≤ 1 / t := by
    have hre : (I * (π : ℂ) * w₂).re = -(π * (y + t)) := by simp [w₂, z₀, Complex.mul_re]
    rw [Complex.norm_exp, hre]
    have hy_gt : -(t / 100) ≤ y := (abs_le.mp (by linarith : |y| ≤ t / 100)).1
    exact (Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three] : -(π * (y + t)) ≤ -t)).trans
      (by rw [Real.exp_neg, one_div]; exact inv_anti₀ ht_pos (by linarith [Real.add_one_le_exp t]))
  have hchi_eq : selbergChi ((σ : ℂ) - u + (t : ℂ) * I) * selbergChi ((σ : ℂ) - u - (t : ℂ) * I) *
        ((t / (2 * π) : ℝ) : ℂ) ^ (-u) =
      ((t / (2 * π) : ℝ) : ℂ) ^ (((1 - 2 * σ : ℝ) : ℂ) + u) *
        (Complex.exp E_tot * (1 + e₁) * (1 + e₂)) := by
    have hcos_prod : 4 * Complex.cos ((π : ℂ) * w₁ / 2) * Complex.cos ((π : ℂ) * w₂ / 2) =
        Complex.exp ((π * t : ℝ) : ℂ) * (1 + e₁) * (1 + e₂) := by
      have hc1 : 2 * Complex.cos ((π : ℂ) * w₁ / 2) =
          Complex.exp (I * (π : ℂ) * w₁ / 2) * (1 + e₁) := by
        rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero, mul_add, mul_one, ← Complex.exp_add]
        congr 1 <;> (congr 1; ring)
      have hc2 : 2 * Complex.cos ((π : ℂ) * w₂ / 2) =
          Complex.exp (-I * (π : ℂ) * w₂ / 2) * (1 + e₂) := by
        rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero]
        have hR : Complex.exp (-I * (π : ℂ) * w₂ / 2) * (1 + e₂) =
            Complex.exp (-I * (π : ℂ) * w₂ / 2) +
              Complex.exp (-I * (π : ℂ) * w₂ / 2 + I * (π : ℂ) * w₂) := by
          dsimp only [e₂]; rw [mul_add, mul_one, ← Complex.exp_add]
        rw [hR, add_comm]; congr 1 <;> (congr 1; ring)
      have hcomb : Complex.exp (I * (π : ℂ) * w₁ / 2) * Complex.exp (-I * (π : ℂ) * w₂ / 2) =
          Complex.exp ((π * t : ℝ) : ℂ) := by
        rw [← Complex.exp_add]; congr 1
        dsimp only [w₁, w₂]; push_cast; ring_nf; simp [Complex.I_sq]
      calc 4 * Complex.cos ((π : ℂ) * w₁ / 2) * Complex.cos ((π : ℂ) * w₂ / 2)
          = (2 * Complex.cos ((π : ℂ) * w₁ / 2)) * (2 * Complex.cos ((π : ℂ) * w₂ / 2)) := by ring
        _ = (Complex.exp (I * (π : ℂ) * w₁ / 2) * Complex.exp (-I * (π : ℂ) * w₂ / 2)) *
              (1 + e₁) * (1 + e₂) := by rw [hc1, hc2]; ring
        _ = _ := by rw [hcomb]
    have hG_prod : (2 * (π : ℂ)) ^ (-w₁) * (2 * (π : ℂ)) ^ (-w₂) *
        Complex.Gamma w₁ * Complex.Gamma w₂ * Complex.exp ((π * t : ℝ) : ℂ) =
        ((t / (2 * π) : ℝ) : ℂ) ^ (2 * z₀ - 1) * Complex.exp E_tot := by
      have h2pi_ne := mul_ne_zero (two_ne_zero' ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      rw [← TauCeti.exp_logGamma hw₁_slit, ← TauCeti.exp_logGamma hw₂_slit,
        ← Complex.cpow_add _ _ h2pi_ne, show -w₁ + -w₂ = -(2 * z₀) by dsimp only [w₁, w₂]; ring,
        Complex.cpow_def_of_ne_zero h2pi_ne,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht2pi_pos.ne'),
        mul_assoc (Complex.exp _), mul_assoc (Complex.exp _),
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log h2pi_pos.le, ← Complex.ofReal_log ht2pi_pos.le,
        Real.log_div ht_pos.ne' h2pi_pos.ne']
      congr 1; dsimp only [E_tot]; push_cast; ring
    have hexp_pow : ((t / (2 * π) : ℝ) : ℂ) ^ (2 * z₀ - 1) * ((t / (2 * π) : ℝ) : ℂ) ^ (-u) =
        ((t / (2 * π) : ℝ) : ℂ) ^ (((1 - 2 * σ : ℝ) : ℂ) + u) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht2pi_pos.ne')]
      congr 1; dsimp only [z₀, u]; push_cast; ring
    dsimp only [selbergChi]
    rw [show 1 - ((σ : ℂ) - u + (t : ℂ) * I) = w₁ by dsimp only [w₁, z₀, u]; push_cast; ring,
      show 1 - ((σ : ℂ) - u - (t : ℂ) * I) = w₂ by dsimp only [w₂, z₀, u]; push_cast; ring]
    calc _ = ((2 * (π : ℂ)) ^ (-w₁) * (2 * (π : ℂ)) ^ (-w₂) * Complex.Gamma w₁ * Complex.Gamma w₂ *
            (4 * Complex.cos ((π : ℂ) * w₁ / 2) * Complex.cos ((π : ℂ) * w₂ / 2))) *
            ((t / (2 * π) : ℝ) : ℂ) ^ (-u) := by ring
      _ = (((t / (2 * π) : ℝ) : ℂ) ^ (2 * z₀ - 1) * ((t / (2 * π) : ℝ) : ℂ) ^ (-u)) *
            (Complex.exp E_tot * (1 + e₁) * (1 + e₂)) := by
          rw [hcos_prod, show ∀ a b c d : ℂ, a * (b * c * d) = (a * b) * c * d by intros; ring,
            hG_prod]; ring
      _ = _ := by rw [hexp_pow]
  rw [hchi_eq, show ∀ a b : ℂ, a * b - a = a * (b - 1) by intros; ring, norm_mul]
  have hmain : ‖((t / (2 * π) : ℝ) : ℂ) ^ (((1 - 2 * σ : ℝ) : ℂ) + u)‖ ≤ t ^ (1 - σ + δ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht2pi_pos,
      show (((1 - 2 * σ : ℝ) : ℂ) + u).re = 1 - σ + δ by simp [u]; ring]
    exact Real.rpow_le_rpow ht2pi_pos.le (div_le_self ht_pos.le (by linarith [Real.pi_gt_three]))
      (by linarith)
  have hrem : ‖Complex.exp E_tot * (1 + e₁) * (1 + e₂) - 1‖ ≤ 120 * (1 + |y|) ^ 2 / t := by
    rw [show Complex.exp E_tot * (1 + e₁) * (1 + e₂) - 1 =
      (Complex.exp E_tot - 1) + Complex.exp E_tot * (e₁ + e₂ + e₁ * e₂) by ring]
    have hexp_s := Complex.norm_exp_sub_one_le hE_le1
    have hexp_b : ‖Complex.exp E_tot‖ ≤ 3 := by
      have h1 := norm_le_insert' (Complex.exp E_tot) (1 : ℂ); rw [norm_one] at h1; linarith
    have he_s : ‖e₁ + e₂ + e₁ * e₂‖ ≤ 3 / t := by
      have h12 : ‖e₁ * e₂‖ ≤ 1 / t := by
        rw [norm_mul]; exact (mul_le_mul he₁_bd he₂_bd (norm_nonneg _) (by positivity)).trans
          (mul_le_of_le_one_right (by positivity) ((div_le_one ht_pos).mpr (by linarith)))
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        ((add_le_add (add_le_add he₁_bd he₂_bd) h12).trans_eq (by ring))
    have h1y2 : (1 : ℝ) ≤ (1 + |y|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg y])
    have hz_p : 8 + 5 * ‖z₀‖ ^ 2 + 2 * ‖z₀‖ ≤ 32 * (1 + |y|) ^ 2 := by
      have h1 : ‖z₀‖ ≤ 2 * (1 + |y|) := by linarith [abs_nonneg y]
      have h2 := pow_le_pow_left₀ (norm_nonneg z₀) h1 2
      nlinarith [norm_nonneg z₀, abs_nonneg y]
    have h9 : 3 * (3 / t) ≤ 9 * (1 + |y|) ^ 2 / t := by
      rw [show 3 * (3 / t) = 9 * 1 / t by ring]; gcongr
    calc _ ≤ 2 * ((8 + 5 * ‖z₀‖ ^ 2 + 2 * ‖z₀‖) / t) + 3 * (3 / t) :=
          ((norm_add_le _ _).trans (add_le_add le_rfl (norm_mul _ _).le)).trans
            (add_le_add (hexp_s.trans (mul_le_mul_of_nonneg_left hE_bd zero_le_two))
              (mul_le_mul hexp_b he_s (norm_nonneg _) (by norm_num)))
      _ ≤ 2 * (32 * (1 + |y|) ^ 2 / t) + 9 * (1 + |y|) ^ 2 / t := add_le_add (by gcongr) h9
      _ ≤ 120 * (1 + |y|) ^ 2 / t := by
          rw [show 2 * (32 * (1 + |y|) ^ 2 / t) + 9 * (1 + |y|) ^ 2 / t =
            73 * (1 + |y|) ^ 2 / t by ring]; gcongr; norm_num
  calc _ ≤ t ^ (1 - σ + δ) * (120 * (1 + |y|) ^ 2 / t) :=
        mul_le_mul hmain hrem (norm_nonneg _) (by positivity)
    _ = 120 * t ^ (-σ + δ) * (1 + |y|) ^ 2 := by
        rw [show t ^ (1 - σ + δ) * (120 * (1 + |y|) ^ 2 / t) =
            120 * (t ^ (1 - σ + δ) * t ^ (-1 : ℝ)) * (1 + |y|) ^ 2 by rw [Real.rpow_neg_one]; ring,
          ← Real.rpow_add ht_pos, show 1 - σ + δ + -1 = -σ + δ by ring]

private lemma exists_norm_chi_diff_mul_gauss_le :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∀ σ : ℝ, (1 / 2 : ℝ) < σ → σ ≤ 1 → ∀ t : ℝ, 200 ≤ t → ∀ y : ℝ,
        let u : ℂ := ((σ + δ : ℝ) : ℂ) + (y : ℂ) * I
        ‖(selbergChi ((σ : ℂ) - u + (t : ℂ) * I) * selbergChi ((σ : ℂ) - u - (t : ℂ) * I) *
            ((t / (2 * π) : ℝ) : ℂ) ^ (-u) -
          ((t / (2 * π) : ℝ) : ℂ) ^ (((1 - 2 * σ : ℝ) : ℂ) + u)) *
          Complex.exp (u ^ 2)‖ ≤
          C * t ^ (-σ + δ) * (1 + |y|) ^ 2 * Real.exp (-(y ^ 2 / 2)) := by
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_norm_selbergChi_le
  set C : ℝ := Real.exp 4 * max 120 (200 * (Cχ ^ 2 * 4 * (2 * π) ^ (2 : ℝ) + 1))
  refine ⟨C, by positivity, fun δ hδ0 hδ4 σ hσ1 hσ2 t ht y ↦ ?_⟩
  intro u
  have ht_pos : 0 < t := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have ht2pi_pos : (0 : ℝ) < t / (2 * π) := div_pos ht_pos h2pi_pos
  have hexp_u : ‖Complex.exp (u ^ 2)‖ ≤ Real.exp 4 * Real.exp (-(y ^ 2)) := by
    rw [norm_cexp_sq]; simp only [u, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]; gcongr; nlinarith
  rw [norm_mul]
  by_cases hy : |y| ≤ Real.sqrt t / 10
  · have hsmall := chi_mul_chi_small_y_bound hδ0 hδ4 hσ2 ht hy
    have hexp_h : Real.exp (-(y ^ 2)) ≤ Real.exp (-(y ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
    calc _ ≤ (120 * t ^ (-σ + δ) * (1 + |y|) ^ 2) * (Real.exp 4 * Real.exp (-(y ^ 2 / 2))) :=
          mul_le_mul hsmall (hexp_u.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = (Real.exp 4 * 120) * t ^ (-σ + δ) * (1 + |y|) ^ 2 * Real.exp (-(y ^ 2 / 2)) := by ring
      _ ≤ C * t ^ (-σ + δ) * (1 + |y|) ^ 2 * Real.exp (-(y ^ 2 / 2)) := by
          gcongr; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hy
    have hy2 : t / 200 ≤ y ^ 2 / 2 := by
      have := pow_le_pow_left₀ (by positivity) hy.le 2
      rw [div_pow, Real.sq_sqrt ht_pos.le, sq_abs] at this; linarith
    have hexp_split : Real.exp (-(y ^ 2)) ≤ (200 / t) * Real.exp (-(y ^ 2 / 2)) := by
      rw [show -(y ^ 2) = -(y ^ 2 / 2) + -(y ^ 2 / 2) by ring, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc Real.exp (-(y ^ 2 / 2)) ≤ Real.exp (-(t / 200)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 200 / t := by
            rw [Real.exp_neg, show (200 : ℝ) / t = (t / 200)⁻¹ by field_simp]
            exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t / 200)])
    have hχ_pm : ∀ sgn : ℝ, |sgn| = 1 →
        ‖selbergChi ((σ : ℂ) - u + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
          Cχ * (2 * t) ^ (1 / 2 + δ) * (1 + |y|) := fun sgn hs ↦ by
      have h := hχ ((σ : ℂ) - u + ((sgn * t : ℝ) : ℂ) * I)
        (by simp [u]; linarith) (by simp [u]; linarith)
      simp only [u, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, sub_add_cancel_left,
        Complex.add_im, Complex.sub_im, Complex.mul_im, zero_sub, zero_add] at h
      rw [show 1 / 2 - -δ = 1 / 2 + δ by ring] at h
      have h1 : 1 + |-y + sgn * t| ≤ (2 * t) * (1 + |y|) := by
        have htri := (abs_add_le (-y) (sgn * t)).trans_eq
          (by rw [abs_neg, abs_mul, hs, one_mul, abs_of_pos ht_pos])
        nlinarith [abs_nonneg y]
      exact h.trans (by
        rw [mul_assoc]; gcongr
        exact (Real.rpow_le_rpow (by positivity) h1 (by linarith)).trans
          ((Real.mul_rpow (by positivity) (by positivity)).le.trans
            (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le
              (by linarith [abs_nonneg y]) (by linarith : 1 / 2 + δ ≤ 1)).trans_eq
                (Real.rpow_one _)) (by positivity))))
    have hχ1' : ‖selbergChi ((σ : ℂ) - u + (t : ℂ) * I)‖ ≤
        Cχ * (2 * t) ^ (1 / 2 + δ) * (1 + |y|) := by simpa using hχ_pm 1 (by norm_num)
    have hχ2' : ‖selbergChi ((σ : ℂ) - u - (t : ℂ) * I)‖ ≤
        Cχ * (2 * t) ^ (1 / 2 + δ) * (1 + |y|) := by
      simpa [sub_eq_add_neg, neg_mul] using hχ_pm (-1) (by norm_num)
    have htu_norm : ‖((t / (2 * π) : ℝ) : ℂ) ^ (-u)‖ ≤ (2 * π) ^ (2 : ℝ) * t ^ (-σ - δ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht2pi_pos, show (-u).re = -(σ + δ) by simp [u],
        Real.div_rpow ht_pos.le h2pi_pos.le, Real.rpow_neg h2pi_pos.le, div_inv_eq_mul, mul_comm,
        show -(σ + δ) = -σ - δ by ring]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith))
        (by positivity)
    have hterm1 : ‖selbergChi ((σ : ℂ) - u + (t : ℂ) * I) * selbergChi ((σ : ℂ) - u - (t : ℂ) * I) *
        ((t / (2 * π) : ℝ) : ℂ) ^ (-u)‖ ≤
        Cχ ^ 2 * 4 * (2 * π) ^ (2 : ℝ) * t ^ (1 - σ + δ) * (1 + |y|) ^ 2 := by
      rw [norm_mul, norm_mul]
      have h2t : (2 * t) ^ (1 / 2 + δ) * (2 * t) ^ (1 / 2 + δ) =
          (2 : ℝ) ^ (1 + 2 * δ) * t ^ (1 + 2 * δ) := by
        rw [← Real.rpow_add (by positivity), show 1 / 2 + δ + (1 / 2 + δ) = 1 + 2 * δ by ring,
          Real.mul_rpow zero_le_two ht_pos.le]
      have h2p : (2 : ℝ) ^ (1 + 2 * δ) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 + 2 * δ ≤ 2)).trans_eq
          (by norm_num)
      calc _ ≤ (Cχ * (2 * t) ^ (1 / 2 + δ) * (1 + |y|)) * (Cχ * (2 * t) ^ (1 / 2 + δ) * (1 + |y|)) *
            ((2 * π) ^ (2 : ℝ) * t ^ (-σ - δ)) := by gcongr
        _ = Cχ ^ 2 * (2 : ℝ) ^ (1 + 2 * δ) * (t ^ (1 + 2 * δ) * t ^ (-σ - δ)) *
            (2 * π) ^ (2 : ℝ) * (1 + |y|) ^ 2 := by
            rw [show (Cχ * (2 * t) ^ (1 / 2 + δ) * (1 + |y|)) *
                (Cχ * (2 * t) ^ (1 / 2 + δ) * (1 + |y|)) * ((2 * π) ^ (2 : ℝ) * t ^ (-σ - δ)) =
              Cχ ^ 2 * ((2 * t) ^ (1 / 2 + δ) * (2 * t) ^ (1 / 2 + δ)) * t ^ (-σ - δ) *
                (2 * π) ^ (2 : ℝ) * (1 + |y|) ^ 2 by ring, h2t]; ring
        _ ≤ Cχ ^ 2 * 4 * t ^ (1 - σ + δ) * (2 * π) ^ (2 : ℝ) * (1 + |y|) ^ 2 := by
            rw [← Real.rpow_add ht_pos, show 1 + 2 * δ + (-σ - δ) = 1 - σ + δ by ring]; gcongr
        _ = _ := by ring
    have hterm2 : ‖((t / (2 * π) : ℝ) : ℂ) ^ (((1 - 2 * σ : ℝ) : ℂ) + u)‖ ≤
        t ^ (1 - σ + δ) * (1 + |y|) ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht2pi_pos,
        show (((1 - 2 * σ : ℝ) : ℂ) + u).re = 1 - σ + δ by simp [u]; ring]
      have h1 := Real.rpow_le_rpow ht2pi_pos.le
        (div_le_self ht_pos.le (by linarith [Real.pi_gt_three])) (by linarith : 0 ≤ 1 - σ + δ)
      have h2 : (1 : ℝ) ≤ (1 + |y|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg y])
      nlinarith [Real.rpow_nonneg ht_pos.le (1 - σ + δ)]
    have hdiff_le : ‖_‖ ≤ (Cχ ^ 2 * 4 * (2 * π) ^ (2 : ℝ) + 1) * t ^ (1 - σ + δ) * (1 + |y|) ^ 2 :=
      (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
    calc _ ≤ ((Cχ ^ 2 * 4 * (2 * π) ^ (2 : ℝ) + 1) * t ^ (1 - σ + δ) * (1 + |y|) ^ 2) *
            (Real.exp 4 * ((200 / t) * Real.exp (-(y ^ 2 / 2)))) :=
          mul_le_mul hdiff_le (hexp_u.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = (Real.exp 4 * (200 * (Cχ ^ 2 * 4 * (2 * π) ^ (2 : ℝ) + 1))) *
            (t ^ (1 - σ + δ) * t ^ (-1 : ℝ)) * (1 + |y|) ^ 2 * Real.exp (-(y ^ 2 / 2)) := by
          rw [Real.rpow_neg_one]; ring
      _ ≤ C * t ^ (-σ + δ) * (1 + |y|) ^ 2 * Real.exp (-(y ^ 2 / 2)) := by
          rw [← Real.rpow_add ht_pos, show 1 - σ + δ + -1 = -σ + δ by ring]
          gcongr; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

private lemma norm_sq_riemannZeta_eq_mul (σ t : ℝ) :
    ((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
      riemannZeta ((σ : ℂ) + (t : ℂ) * I) * riemannZeta ((σ : ℂ) - (t : ℂ) * I) := by
  have hconj : starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * I) = (σ : ℂ) - (t : ℂ) * I := by
    simp [sub_eq_add_neg]
  rw [← hconj, riemannZeta_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma zeta_mul_zeta_first_shift {Cs Bs : ℝ} (hCs : 0 < Cs) (hBs : 0 ≤ Bs)
    (hζ_strip : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 4 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ Cs * (1 + |s.im|) ^ Bs)
    {δ σ t : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hσ1 : (1 / 2 : ℝ) < σ) (hσ2 : σ ≤ 1)
    (ht : 200 ≤ t) :
    let X : ℝ := t / (2 * π)
    let s₁ : ℂ := (σ : ℂ) + (t : ℂ) * I
    let s₂ : ℂ := (σ : ℂ) - (t : ℂ) * I
    let F : ℂ → ℂ := fun w ↦
      riemannZeta (s₁ + w) * riemannZeta (s₂ + w) * (X : ℂ) ^ w * Complex.exp (w ^ 2) / w
    let p₁ : ℂ := 1 - s₁
    let p₂ : ℂ := 1 - s₂
    Integrable (fun y : ℝ ↦ F (((-(σ + δ) : ℝ) : ℂ) + (y : ℂ) * I)) ∧
    selbergDoubleSum σ t -
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F (((-(σ + δ) : ℝ) : ℂ) + (y : ℂ) * I)) =
      riemannZeta s₁ * riemannZeta s₂ +
      riemannZeta (s₂ + p₁) * (X : ℂ) ^ p₁ * Complex.exp (p₁ ^ 2) / p₁ +
      riemannZeta (s₁ + p₂) * (X : ℂ) ^ p₂ * Complex.exp (p₂ ^ 2) / p₂ := by
  intro X s₁ s₂ F p₁ p₂
  have ht_pos : 0 < t := by linarith
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hp₁_re : p₁.re = 1 - σ := by simp [p₁, s₁]
  have hp₂_re : p₂.re = 1 - σ := by simp [p₂, s₂]
  have hp₁_ne0 : p₁ ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp [p₁, s₁] at this; linarith
  have hp₂_ne0 : p₂ ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp [p₂, s₂] at this; linarith
  have hp₁_ne₂ : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg Complex.im h; simp [p₁, p₂, s₁, s₂] at this; linarith
  set P : Finset ℂ := {0, p₁, p₂}
  set res : ℂ → ℂ := fun p ↦
    if p = 0 then riemannZeta s₁ * riemannZeta s₂
    else if p = p₁ then riemannZeta (s₂ + p₁) * (X : ℂ) ^ p₁ * Complex.exp (p₁ ^ 2) / p₁
    else riemannZeta (s₁ + p₂) * (X : ℂ) ^ p₂ * Complex.exp (p₂ ^ 2) / p₂
  set a : ℝ := -(σ + δ)
  set U0 : Set ℂ := {w : ℂ | a - 1 / 8 < w.re ∧ w.re < 2 + 1 / 8}
  have hU0 : IsOpen U0 := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hsingle_diff : ∀ s₀ : ℂ, DifferentiableOn ℂ
      (fun w ↦ riemannZeta (s₀ + w) * (X : ℂ) ^ w * Complex.exp (w ^ 2) / w) ({0, 1 - s₀}ᶜ) :=
    fun s₀ w hw ↦ by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
      have hs0 : s₀ + w ≠ 1 := fun h ↦ hw.2 (by linear_combination h)
      exact ((((differentiableAt_riemannZeta hs0).comp w (differentiableAt_id.const_add s₀)).mul
        (differentiableAt_id.const_cpow (Or.inl hX_ne))).mul
        (Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.pow 2))).div
        differentiableAt_id hw.1 |>.differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F (U0 \ (P : Set ℂ)) := fun w hw ↦ by
    have hwP : w ∉ P := hw.2
    have hw0 : w ≠ 0 := fun h ↦ hwP (by simp [P, h])
    have hs1 : s₁ + w ≠ 1 := fun h ↦
      hwP (by simp [P, show w = p₁ by dsimp only [p₁]; linear_combination h])
    have hs2 : s₂ + w ≠ 1 := fun h ↦
      hwP (by simp [P, show w = p₂ by dsimp only [p₂]; linear_combination h])
    exact (((((differentiableAt_riemannZeta hs1).comp w (differentiableAt_id.const_add s₁)).mul
      ((differentiableAt_riemannZeta hs2).comp w (differentiableAt_id.const_add s₂))).mul
      (differentiableAt_id.const_cpow (Or.inl hX_ne))).mul
      (Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.pow 2))).div
      differentiableAt_id hw0 |>.differentiableWithinAt
  have hV_open : ∀ q₁ q₂ : ℂ, IsOpen (({q₁, q₂} : Set ℂ)ᶜ) := fun _ _ ↦
    (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hR_holo : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R U0 ∧
      ∀ w, a - 1 / 8 < w.re → w.re < 2 + 1 / 8 → w ∉ P →
        R w = F w - ∑ p ∈ P, res p * (w - p)⁻¹ := by
    obtain ⟨R, hRd, hReq⟩ := exists_holo_sub_simple_poles hU0 (P := P) (F := F) (res := res) hF_diff
      fun p hp _ ↦ by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · set H : ℂ → ℂ := fun w ↦
            riemannZeta (s₁ + w) * riemannZeta (s₂ + w) * (X : ℂ) ^ w * Complex.exp (w ^ 2)
          have hHd : DifferentiableOn ℂ H ({p₁, p₂}ᶜ) := fun w hw ↦ by
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
            have hs1 : s₁ + w ≠ 1 := fun h ↦ hw.1 (by dsimp only [p₁]; linear_combination h)
            have hs2 : s₂ + w ≠ 1 := fun h ↦ hw.2 (by dsimp only [p₂]; linear_combination h)
            exact ((((differentiableAt_riemannZeta hs1).comp w
              (differentiableAt_id.const_add s₁)).mul
              ((differentiableAt_riemannZeta hs2).comp w (differentiableAt_id.const_add s₂))).mul
              (differentiableAt_id.const_cpow (Or.inl hX_ne))).mul
              (Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.pow 2))
              |>.differentiableWithinAt
          obtain ⟨g, hgd, hgEq⟩ := div_id_simple_pole (hV_open p₁ p₂)
            (by simp [hp₁_ne0.symm, hp₂_ne0.symm]) hHd
          exact ⟨g, hgd, by filter_upwards [hgEq] with w hw; simpa [F, H, res] using hw⟩
        · set H₁ : ℂ → ℂ := fun w ↦ riemannZeta (s₂ + w) * (X : ℂ) ^ w * Complex.exp (w ^ 2) / w
          obtain ⟨g, hgd, hgEq⟩ := riemannZeta_simple_pole_mul (a := s₁) (b := 1) (p := p₁)
            (H := H₁) one_ne_zero (by dsimp only [p₁]; ring) (hV_open 0 p₂)
            (by simp [hp₁_ne0, hp₁_ne₂]) (hsingle_diff s₂)
          refine ⟨g, hgd, ?_⟩; filter_upwards [hgEq] with w hw
          have hF₁ : F w = riemannZeta (s₁ + 1 * w) * H₁ w := by
            dsimp only [F, H₁]; rw [one_mul]; ring
          rw [hF₁, hw]; simp only [res, hp₁_ne0, ↓reduceIte, H₁, inv_one, one_mul]
        · set H₂ : ℂ → ℂ := fun w ↦ riemannZeta (s₁ + w) * (X : ℂ) ^ w * Complex.exp (w ^ 2) / w
          obtain ⟨g, hgd, hgEq⟩ := riemannZeta_simple_pole_mul (a := s₂) (b := 1) (p := p₂)
            (H := H₂) one_ne_zero (by dsimp only [p₂]; ring) (hV_open 0 p₁)
            (by simp [hp₂_ne0, hp₁_ne₂.symm]) (hsingle_diff s₁)
          refine ⟨g, hgd, ?_⟩; filter_upwards [hgEq] with w hw
          have hF₂ : F w = riemannZeta (s₂ + 1 * w) * H₂ w := by
            dsimp only [F, H₂]; rw [one_mul]; ring
          rw [hF₂, hw]; simp only [res, hp₂_ne0, hp₁_ne₂.symm, ↓reduceIte, H₂, inv_one, one_mul]
    exact ⟨R, hRd, fun w h1 h2 h3 ↦ hReq w ⟨h1, h2⟩ h3⟩
  have hF_bd : ∀ x y : ℝ, a ≤ x → x ≤ 2 → t + 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (Cs ^ 2 * (1 + t) ^ (2 * Bs) * (max 1 X ^ (2 : ℝ) * max 1 X⁻¹ ^ (2 : ℝ)) * Real.exp 4) *
          (1 + |y|) ^ (2 * Bs) * Real.exp (-(y ^ 2)) := fun x y hxa hxb hy ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have hz_pm : ∀ sgn : ℝ, |sgn| = 1 →
        ‖riemannZeta ((σ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + w)‖ ≤
          Cs * ((1 + t) * (1 + |y|)) ^ Bs := fun sgn hs ↦ by
      have hre_eq : ((σ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + w).re = σ + x := by simp [w]
      have him_eq : ((σ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + w).im = sgn * t + y := by simp [w]
      have him1 : 1 ≤ |sgn * t + y| := by
        have h := abs_add_le (sgn * t + y) (-(sgn * t))
        rw [show sgn * t + y + -(sgn * t) = y by ring, abs_neg, abs_mul, hs, one_mul,
          abs_of_pos ht_pos] at h; linarith
      have h1y : 1 + |sgn * t + y| ≤ (1 + t) * (1 + |y|) := by
        have h := abs_add_le (sgn * t) y
        rw [abs_mul, hs, one_mul, abs_of_pos ht_pos] at h; nlinarith [abs_nonneg y]
      have hbd := hζ_strip ((σ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + w)
        (by rw [hre_eq]; linarith) (by rw [hre_eq]; linarith) (by rw [him_eq]; exact him1)
      rw [him_eq] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1y hBs) hCs.le)
    have hz1 : ‖riemannZeta (s₁ + w)‖ ≤ Cs * ((1 + t) * (1 + |y|)) ^ Bs := by
      simpa [s₁] using hz_pm 1 (by norm_num)
    have hz2 : ‖riemannZeta (s₂ + w)‖ ≤ Cs * ((1 + t) * (1 + |y|)) ^ Bs := by
      simpa [s₂, sub_eq_add_neg, neg_mul] using hz_pm (-1) (by norm_num)
    have hXw : ‖(X : ℂ) ^ w‖ ≤ max 1 X ^ (2 : ℝ) * max 1 X⁻¹ ^ (2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show w.re = x by simp [w]]
      by_cases hx0 : 0 ≤ x
      · exact ((Real.rpow_le_rpow hX_pos.le (le_max_right _ _) hx0).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hxb)).trans
            (le_mul_of_one_le_right (by positivity)
              (Real.one_le_rpow (le_max_left _ _) (by norm_num)))
      · push Not at hx0
        rw [show X ^ x = X⁻¹ ^ (-x) by
          rw [Real.inv_rpow hX_pos.le, ← Real.rpow_neg hX_pos.le, neg_neg]]
        exact ((Real.rpow_le_rpow (inv_nonneg.mpr hX_pos.le) (le_max_right _ _) (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith))).trans
            (le_mul_of_one_le_left (by positivity)
              (Real.one_le_rpow (le_max_left _ _) (by norm_num)))
    have hexp : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp 4 * Real.exp (-(y ^ 2)) := by
      rw [norm_cexp_sq]; simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      gcongr; nlinarith [sq_le_sq' (by linarith : -2 ≤ x) hxb]
    have hden : 1 ≤ ‖w‖ := by have := Complex.abs_im_le_norm w; simp [w] at this; linarith
    dsimp only [F]; rw [norm_div, norm_mul, norm_mul, norm_mul]
    calc _ ≤ ‖riemannZeta (s₁ + w)‖ * ‖riemannZeta (s₂ + w)‖ * ‖(X : ℂ) ^ w‖ *
          ‖Complex.exp (w ^ 2)‖ := div_le_self (by positivity) hden
      _ ≤ (Cs * ((1 + t) * (1 + |y|)) ^ Bs) * (Cs * ((1 + t) * (1 + |y|)) ^ Bs) *
            (max 1 X ^ (2 : ℝ) * max 1 X⁻¹ ^ (2 : ℝ)) * (Real.exp 4 * Real.exp (-(y ^ 2))) := by
          gcongr
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          have h1 : (1 + t) ^ Bs * (1 + t) ^ Bs = (1 + t) ^ (2 * Bs) := by
            rw [← Real.rpow_add (by positivity), show Bs + Bs = 2 * Bs by ring]
          have h2 : (1 + |y|) ^ Bs * (1 + |y|) ^ Bs = (1 + |y|) ^ (2 * Bs) := by
            rw [← Real.rpow_add (by positivity), show Bs + Bs = 2 * Bs by ring]
          calc _ = Cs ^ 2 * ((1 + t) ^ Bs * (1 + t) ^ Bs) * ((1 + |y|) ^ Bs * (1 + |y|) ^ Bs) *
                (max 1 X ^ (2 : ℝ) * max 1 X⁻¹ ^ (2 : ℝ)) * Real.exp 4 * Real.exp (-(y ^ 2)) := by
                ring
            _ = _ := by rw [h1, h2]; ring
  obtain ⟨_, hint_a, hshift⟩ := vertical_shift_simple_poles (F := F) (P := P) (res := res)
    (a := a) (b := 2) (η := 1 / 8)
    (C := Cs ^ 2 * (1 + t) ^ (2 * Bs) * (max 1 X ^ (2 : ℝ) * max 1 X⁻¹ ^ (2 : ℝ)) * Real.exp 4)
    (B := 2 * Bs) (Y₀ := t + 1) (by linarith) (by norm_num) (by positivity) (by positivity)
    (by linarith) (fun p hp ↦ by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [Complex.zero_re]; exact ⟨by linarith, by norm_num⟩
      · rw [hp₁_re]; exact ⟨by linarith, by linarith⟩
      · rw [hp₂_re]; exact ⟨by linarith, by linarith⟩) hR_holo hF_bd
  have hsum_res : ∑ p ∈ P, res p = riemannZeta s₁ * riemannZeta s₂ +
      riemannZeta (s₂ + p₁) * (X : ℂ) ^ p₁ * Complex.exp (p₁ ^ 2) / p₁ +
      riemannZeta (s₁ + p₂) * (X : ℂ) ^ p₂ * Complex.exp (p₂ ^ 2) / p₂ := by
    dsimp only [P]
    rw [Finset.sum_insert (by simp [hp₁_ne0.symm, hp₂_ne0.symm]),
      Finset.sum_insert (by simp [hp₁_ne₂]), Finset.sum_singleton]
    simp only [res, ↓reduceIte, hp₁_ne0, hp₂_ne0, hp₁_ne₂.symm]; ring
  have hS1 : (1 / (2 * (π : ℂ))) * ∫ y : ℝ, F (((2 : ℝ) : ℂ) + (y : ℂ) * I) =
      selbergDoubleSum σ t := by
    simpa only [F, s₁, s₂, X, Complex.ofReal_ofNat] using
      contour_zeta_mul_zeta_eq_selbergDoubleSum (by linarith : 0 ≤ σ) ht_pos
  rw [hS1, hsum_res] at hshift
  exact ⟨hint_a, hshift⟩

private lemma zeta_mul_zeta_second_shift {δ σ t : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hσ1 : (1 / 2 : ℝ) < σ) (hσ2 : σ ≤ 1) (ht : 200 ≤ t) :
    let X : ℝ := t / (2 * π)
    let F₂ : ℂ → ℂ := fun u ↦
      riemannZeta (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I + u) *
        riemannZeta (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I + u) *
        (X : ℂ) ^ u * Complex.exp (u ^ 2) / u
    Integrable (fun y : ℝ ↦ F₂ (((σ + δ : ℝ) : ℂ) + (y : ℂ) * I)) ∧
    (1 / (2 * (π : ℂ))) * ∫ y : ℝ, F₂ (((σ + δ : ℝ) : ℂ) + (y : ℂ) * I) =
      selbergDoubleSum (1 - σ) t := by
  intro X F₂
  have ht_pos : 0 < t := by linarith
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hF₂_diff : DifferentiableOn ℂ F₂
      {u : ℂ | (σ + δ) - δ / 2 < u.re ∧ u.re < 2 + δ / 2} := fun u hu ↦ by
    have hu_re := hu.1
    have hu0 : u ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hu_re; linarith
    have h1 : (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I + u) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have h2 : (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I + u) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    exact (((((differentiableAt_riemannZeta h1).comp u (differentiableAt_id.const_add _)).mul
      ((differentiableAt_riemannZeta h2).comp u (differentiableAt_id.const_add _))).mul
      (differentiableAt_id.const_cpow (Or.inl hX_ne))).mul
      (Complex.differentiable_exp.differentiableAt.comp u (differentiableAt_id.pow 2))).div
      differentiableAt_id hu0 |>.differentiableWithinAt
  have hF₂_bd : ∀ x y : ℝ, σ + δ ≤ x → x ≤ 2 → 1 ≤ |y| →
      ‖F₂ ((x : ℂ) + (y : ℂ) * I)‖ ≤
        ((1 + 1 / δ) ^ 2 * max 1 X ^ (2 : ℝ) * Real.exp 4) *
          (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) := fun x y hx1 hx2 hy ↦ by
    set u : ℂ := (x : ℂ) + (y : ℂ) * I
    have hre1 : (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I + u).re = 1 - σ + x := by simp [u]
    have hre2 : (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I + u).re = 1 - σ + x := by simp [u]
    have hz1 : ‖riemannZeta (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I + u)‖ ≤ 1 + 1 / δ := by
      have h := norm_riemannZeta_le_one_add_inv (by rw [hre1]; linarith)
      have hd := one_div_le_one_div_of_le hδ0 (by linarith : δ ≤ 1 - σ + x - 1)
      rw [hre1] at h; linarith
    have hz2 : ‖riemannZeta (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I + u)‖ ≤ 1 + 1 / δ := by
      have h := norm_riemannZeta_le_one_add_inv (by rw [hre2]; linarith)
      have hd := one_div_le_one_div_of_le hδ0 (by linarith : δ ≤ 1 - σ + x - 1)
      rw [hre2] at h; linarith
    have hXu : ‖(X : ℂ) ^ u‖ ≤ max 1 X ^ (2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show u.re = x by simp [u]]
      exact (Real.rpow_le_rpow hX_pos.le (le_max_right _ _) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hx2)
    have hexp : ‖Complex.exp (u ^ 2)‖ ≤ Real.exp 4 * Real.exp (-(y ^ 2)) := by
      rw [norm_cexp_sq]; simp only [u, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]; gcongr; nlinarith
    have hden : 1 ≤ ‖u‖ := by have := Complex.abs_im_le_norm u; simp [u] at this; linarith
    dsimp only [F₂]; rw [norm_div, norm_mul, norm_mul, norm_mul, Real.rpow_zero, mul_one]
    exact (div_le_self (by positivity) hden).trans ((by gcongr : _ ≤ (1 + 1 / δ) * (1 + 1 / δ) *
      max 1 X ^ (2 : ℝ) * (Real.exp 4 * Real.exp (-(y ^ 2)))).trans_eq (by ring))
  obtain ⟨_, hint_F₂, hshift2⟩ := vertical_shift_simple_poles (F := F₂) (P := ∅) (res := fun _ ↦ 0)
    (a := σ + δ) (b := 2) (η := δ / 2)
    (C := (1 + 1 / δ) ^ 2 * max 1 X ^ (2 : ℝ) * Real.exp 4) (B := 0) (Y₀ := 1)
    (by linarith) (by positivity) (by positivity) le_rfl le_rfl (by simp)
    ⟨F₂, hF₂_diff, fun _ _ _ _ ↦ by simp⟩ hF₂_bd
  simp only [Finset.sum_empty] at hshift2
  refine ⟨hint_F₂, ?_⟩
  rw [← sub_eq_zero.mp hshift2]
  simpa only [F₂, X, Complex.ofReal_ofNat] using
    contour_zeta_mul_zeta_eq_selbergDoubleSum (by linarith : 0 ≤ 1 - σ) ht_pos

private lemma norm_afe_pole_res_le {δ σ t sgn : ℝ} (hδ0 : 0 < δ) (hσ1 : (1 / 2 : ℝ) < σ)
    (hσ2 : σ ≤ 1) (ht : 200 ≤ t) (hs : |sgn| = 1) :
    let p : ℂ := ((1 - σ : ℝ) : ℂ) + ((sgn * t : ℝ) : ℂ) * I
    ‖riemannZeta (((1 : ℝ) : ℂ) + ((2 * sgn * t : ℝ) : ℂ) * I) *
      ((t / (2 * π) : ℝ) : ℂ) ^ p * Complex.exp (p ^ 2) / p‖ ≤
      10 * Real.exp 1 * t ^ (-σ + δ) := by
  intro p
  have ht_pos : 0 < t := by linarith
  have hX_pos : (0 : ℝ) < t / (2 * π) := by positivity
  have him2 : |2 * sgn * t| = 2 * t := by
    rw [show 2 * sgn * t = sgn * (2 * t) by ring, abs_mul, hs, one_mul, abs_of_pos (by linarith)]
  have hz_bd : ‖riemannZeta (((1 : ℝ) : ℂ) + ((2 * sgn * t : ℝ) : ℂ) * I)‖ ≤ 10 * t := by
    have h := norm_riemannZeta_le_of_half_le_re (s := ((1 : ℝ) : ℂ) + ((2 * sgn * t : ℝ) : ℂ) * I)
      (by simp; norm_num) (by simp [him2]; linarith)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.add_re, Complex.mul_re,
      sub_zero, him2] at h; linarith
  have hXp : ‖((t / (2 * π) : ℝ) : ℂ) ^ p‖ ≤ t := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show p.re = 1 - σ by simp [p]]
    exact (Real.rpow_le_rpow hX_pos.le (div_le_self ht_pos.le (by linarith [Real.pi_gt_three]))
      (by linarith)).trans ((Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith : 1 - σ ≤ 1)).trans_eq (Real.rpow_one t))
  have hexp_p : ‖Complex.exp (p ^ 2)‖ ≤ Real.exp 1 * t ^ (-2 : ℝ) := by
    rw [norm_cexp_sq]; simp only [p, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    rw [show (sgn * t) ^ 2 = t ^ 2 by rw [mul_pow, ← sq_abs sgn, hs]; ring]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
      (by rw [Real.exp_neg, Real.rpow_neg ht_pos.le, Real.rpow_two]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t ^ 2)]))
      (Real.exp_pos _).le (Real.exp_pos _).le
  have hp_ge : t ≤ ‖p‖ := by
    have := Complex.abs_im_le_norm p
    simp only [p, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at this
    rwa [abs_mul, hs, one_mul, abs_of_pos ht_pos] at this
  rw [norm_div, norm_mul, norm_mul]
  calc _ ≤ (10 * t) * t * (Real.exp 1 * t ^ (-2 : ℝ)) / t :=
        div_le_div₀ (by positivity) (by gcongr) ht_pos hp_ge
    _ = 10 * Real.exp 1 * t ^ (-1 : ℝ) := by
        rw [show t ^ (-2 : ℝ) = t ^ (-1 : ℝ) * t ^ (-1 : ℝ) by
            rw [← Real.rpow_add ht_pos]; norm_num,
          Real.rpow_neg_one]; field_simp [ht_pos.ne']
    _ ≤ 10 * Real.exp 1 * t ^ (-σ + δ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (by positivity)

/-- **Smooth Gaussian-Mellin approximate functional equation for `‖ζ(σ + it)‖²`**:
for every `0 < δ ≤ 1/4`, there exists `C > 0` such that uniformly for `1/2 < σ ≤ 1` and `t ≥ 200`,
`‖ζ(σ + it)‖² = selbergDoubleSum σ t + (t/(2π))^(1-2σ) selbergDoubleSum (1-σ) t + O_δ(t^{-σ+δ})`. -/
theorem exists_norm_sq_riemannZeta_smooth_afe {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, (1 / 2 : ℝ) < σ → σ ≤ 1 →
      ∀ t : ℝ, 200 ≤ t →
        ‖((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) -
          (selbergDoubleSum σ t +
            (((t / (2 * π)) ^ (1 - 2 * σ) : ℝ) : ℂ) * selbergDoubleSum (1 - σ) t)‖ ≤
          C * t ^ (-σ + δ) := by
  obtain ⟨Cs, Bs, hCs, hBs, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1 / 2) 4
  obtain ⟨Cχd, hCχd, hχd⟩ := exists_norm_chi_diff_mul_gauss_le
  set I2 : ℝ := ∫ y : ℝ, (1 + |y|) ^ 2 * Real.exp (-(y ^ 2 / 2))
  have hI2_int : Integrable (fun y : ℝ ↦ (1 + |y|) ^ 2 * Real.exp (-(y ^ 2 / 2))) := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 8).mono'
      (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + |y|) ^ 2 ≤ 8 * Real.exp (y ^ 2 / 4) := by
      have h2 := Real.add_one_le_exp (y ^ 2 / 4); nlinarith [sq_abs y]
    calc (1 + |y|) ^ 2 * Real.exp (-(y ^ 2 / 2))
        ≤ 8 * Real.exp (y ^ 2 / 4) * Real.exp (-(y ^ 2 / 2)) := by gcongr
      _ = 8 * Real.exp (-(1 / 4) * y ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ by positivity
  set C_rem : ℝ := 1 / π * (1 + 1 / δ) ^ 2 * Cχd * I2
  refine ⟨20 * Real.exp 1 + C_rem + 1, by positivity, fun σ hσ1 hσ2 t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hX_pos : (0 : ℝ) < t / (2 * π) := by positivity
  have hX_ne : ((t / (2 * π) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  set X : ℝ := t / (2 * π)
  set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (σ : ℂ) - (t : ℂ) * I
  set F : ℂ → ℂ := fun w ↦
    riemannZeta (s₁ + w) * riemannZeta (s₂ + w) * (X : ℂ) ^ w * Complex.exp (w ^ 2) / w
  set F₂ : ℂ → ℂ := fun u ↦
    riemannZeta (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I + u) *
      riemannZeta (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I + u) * (X : ℂ) ^ u * Complex.exp (u ^ 2) / u
  obtain ⟨hint_a, hshift1⟩ := zeta_mul_zeta_first_shift hCs hBs hζ_strip hδ0 hδ4 hσ1 hσ2 ht
  obtain ⟨hint_F₂, hS2⟩ := zeta_mul_zeta_second_shift hδ0 hδ4 hσ1 hσ2 ht
  have hneg_arg : ∀ y : ℝ, (((-(σ + δ) : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
      -(((σ + δ : ℝ) : ℂ) + (y : ℂ) * I) := fun y ↦ by push_cast; ring
  have hneg_y : (∫ y : ℝ, F (((-(σ + δ) : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ, F (-(((σ + δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
    rw [← MeasureTheory.integral_neg_eq_self (fun y : ℝ ↦ F (((-(σ + δ) : ℝ) : ℂ) + (y : ℂ) * I))]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ congrArg F (hneg_arg y))
  have hint_neg_y : Integrable (fun y : ℝ ↦ F (-(((σ + δ : ℝ) : ℂ) + (y : ℂ) * I))) :=
    hint_a.comp_neg.congr (Eventually.of_forall fun y ↦ congrArg F (hneg_arg y))
  set Rem_fn : ℝ → ℂ := fun y ↦
    let u : ℂ := ((σ + δ : ℝ) : ℂ) + (y : ℂ) * I
    (selbergChi ((σ : ℂ) - u + (t : ℂ) * I) * selbergChi ((σ : ℂ) - u - (t : ℂ) * I) *
        (X : ℂ) ^ (-u) - (X : ℂ) ^ (((1 - 2 * σ : ℝ) : ℂ) + u)) *
      riemannZeta (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I + u) *
      riemannZeta (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I + u) * Complex.exp (u ^ 2) / u
  have hRem_eq : ∀ y : ℝ, -F (-(((σ + δ : ℝ) : ℂ) + (y : ℂ) * I)) -
      ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * F₂ (((σ + δ : ℝ) : ℂ) + (y : ℂ) * I) = Rem_fn y := fun y ↦ by
    set u : ℂ := ((σ + δ : ℝ) : ℂ) + (y : ℂ) * I
    have hfe1 := riemannZeta_eq_selbergChi_mul (z := s₁ + -u) (by simp [s₁, u]; linarith)
      (fun h ↦ by have := congrArg Complex.re h; simp [s₁, u] at this; linarith)
    have hfe2 := riemannZeta_eq_selbergChi_mul (z := s₂ + -u) (by simp [s₂, u]; linarith)
      (fun h ↦ by have := congrArg Complex.re h; simp [s₂, u] at this; linarith)
    have hXp : ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * (X : ℂ) ^ u =
        (X : ℂ) ^ (((1 - 2 * σ : ℝ) : ℂ) + u) := by
      rw [Complex.ofReal_cpow hX_pos.le, ← Complex.cpow_add _ _ hX_ne]
    dsimp only [F, F₂, Rem_fn]
    rw [hfe1, hfe2, show s₁ + -u = (σ : ℂ) - u + (t : ℂ) * I by dsimp only [s₁]; ring,
      show s₂ + -u = (σ : ℂ) - u - (t : ℂ) * I by dsimp only [s₂]; ring,
      show 1 - ((σ : ℂ) - u + (t : ℂ) * I) = ((1 - σ : ℝ) : ℂ) - (t : ℂ) * I + u by push_cast; ring,
      show 1 - ((σ : ℂ) - u - (t : ℂ) * I) = ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I + u by push_cast; ring,
      neg_sq, div_neg, neg_neg, ← hXp]; ring
  have hRem_int : Integrable Rem_fn :=
    (hint_neg_y.neg.sub (hint_F₂.const_mul _)).congr (Eventually.of_forall hRem_eq)
  have hRem_bd : ‖(1 / (2 * (π : ℂ))) * ∫ y : ℝ, Rem_fn y‖ ≤ C_rem * t ^ (-σ + δ) := by
    have hpt : ∀ y : ℝ, ‖Rem_fn y‖ ≤
        (2 * (1 + 1 / δ) ^ 2 * Cχd * t ^ (-σ + δ)) * ((1 + |y|) ^ 2 * Real.exp (-(y ^ 2 / 2))) :=
      fun y ↦ by
        set u : ℂ := ((σ + δ : ℝ) : ℂ) + (y : ℂ) * I
        have hu_ge : (1 / 2 : ℝ) ≤ ‖u‖ := by
          have h1 := Complex.abs_re_le_norm u; have hre : u.re = σ + δ := by simp [u]
          rw [hre, abs_of_pos (by linarith)] at h1; linarith
        have hre1 : (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I + u).re = 1 + δ := by simp [u]; ring
        have hre2 : (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I + u).re = 1 + δ := by simp [u]; ring
        have hz1 : ‖riemannZeta (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I + u)‖ ≤ 1 + 1 / δ := by
          have h := norm_riemannZeta_le_one_add_inv (by rw [hre1]; linarith)
          rwa [hre1, add_sub_cancel_left] at h
        have hz2 : ‖riemannZeta (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I + u)‖ ≤ 1 + 1 / δ := by
          have h := norm_riemannZeta_le_one_add_inv (by rw [hre2]; linarith)
          rwa [hre2, add_sub_cancel_left] at h
        have hχ_bd := hχd δ hδ0 hδ4 σ hσ1 hσ2 t ht y
        rw [show Rem_fn y = ((selbergChi ((σ : ℂ) - u + (t : ℂ) * I) *
            selbergChi ((σ : ℂ) - u - (t : ℂ) * I) * (X : ℂ) ^ (-u) -
            (X : ℂ) ^ (((1 - 2 * σ : ℝ) : ℂ) + u)) * Complex.exp (u ^ 2)) *
            riemannZeta (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I + u) *
            riemannZeta (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I + u) / u by dsimp only [Rem_fn, u]; ring,
          norm_div, norm_mul, norm_mul]
        calc _ ≤ ((Cχd * t ^ (-σ + δ) * (1 + |y|) ^ 2 * Real.exp (-(y ^ 2 / 2))) *
              (1 + 1 / δ) * (1 + 1 / δ)) / (1 / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by norm_num) hu_ge
          _ = _ := by ring
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hI := (norm_integral_le_integral_norm _).trans ((integral_mono hRem_int.norm
      (hI2_int.const_mul _) hpt).trans_eq (integral_const_mul _ _))
    calc 1 / (2 * π) * ‖∫ y : ℝ, Rem_fn y‖
        ≤ 1 / (2 * π) * (2 * (1 + 1 / δ) ^ 2 * Cχd * t ^ (-σ + δ) * I2) := by gcongr
      _ = C_rem * t ^ (-σ + δ) := by dsimp only [C_rem]; ring
  have hident : ((‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) -
      (selbergDoubleSum σ t + ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * selbergDoubleSum (1 - σ) t) =
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, Rem_fn y) -
      riemannZeta (s₂ + (1 - s₁)) * (X : ℂ) ^ (1 - s₁) * Complex.exp ((1 - s₁) ^ 2) / (1 - s₁) -
      riemannZeta (s₁ + (1 - s₂)) * (X : ℂ) ^ (1 - s₂) * Complex.exp ((1 - s₂) ^ 2) / (1 - s₂) := by
    have hInt_eq : (1 / (2 * (π : ℂ))) * (∫ y : ℝ, Rem_fn y) =
        -(1 / (2 * (π : ℂ))) * (∫ y : ℝ, F (((-(σ + δ) : ℝ) : ℂ) + (y : ℂ) * I)) -
          ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * selbergDoubleSum (1 - σ) t := by
      have h1 : ∫ y : ℝ, Rem_fn y = -(∫ y : ℝ, F (-(((σ + δ : ℝ) : ℂ) + (y : ℂ) * I))) -
          ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * ∫ y : ℝ, F₂ (((σ + δ : ℝ) : ℂ) + (y : ℂ) * I) := by
        have hneg_i : Integrable (fun y : ℝ ↦ -F (-(((σ + δ : ℝ) : ℂ) + (y : ℂ) * I))) :=
          hint_neg_y.neg
        have hmul_i : Integrable (fun y : ℝ ↦
            ((X ^ (1 - 2 * σ) : ℝ) : ℂ) * F₂ (((σ + δ : ℝ) : ℂ) + (y : ℂ) * I)) :=
          hint_F₂.const_mul _
        rw [← integral_neg, ← integral_const_mul, ← integral_sub hneg_i hmul_i]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ (hRem_eq y).symm)
      rw [h1, ← hneg_y, ← hS2]; ring
    rw [norm_sq_riemannZeta_eq_mul, hInt_eq]; linear_combination -hshift1
  rw [hident]
  have h1 := norm_afe_pole_res_le (sgn := -1) hδ0 hσ1 hσ2 ht (by norm_num)
  have h2 := norm_afe_pole_res_le (sgn := 1) hδ0 hσ1 hσ2 ht (by norm_num)
  rw [show (((1 - σ : ℝ) : ℂ) + ((-1 * t : ℝ) : ℂ) * I) = 1 - s₁ by
      dsimp only [s₁]; push_cast; ring,
    show (((1 : ℝ) : ℂ) + ((2 * (-1) * t : ℝ) : ℂ) * I) = s₂ + (1 - s₁) by
      dsimp only [s₁, s₂]; push_cast; ring] at h1
  rw [show (((1 - σ : ℝ) : ℂ) + ((1 * t : ℝ) : ℂ) * I) = 1 - s₂ by
      dsimp only [s₂]; push_cast; ring,
    show (((1 : ℝ) : ℂ) + ((2 * 1 * t : ℝ) : ℂ) * I) = s₁ + (1 - s₂) by
      dsimp only [s₁, s₂]; push_cast; ring] at h2
  set R₁ : ℂ :=
    riemannZeta (s₂ + (1 - s₁)) * (X : ℂ) ^ (1 - s₁) * Complex.exp ((1 - s₁) ^ 2) / (1 - s₁)
  set R₂ : ℂ :=
    riemannZeta (s₁ + (1 - s₂)) * (X : ℂ) ^ (1 - s₂) * Complex.exp ((1 - s₂) ^ 2) / (1 - s₂)
  calc ‖(1 / (2 * (π : ℂ))) * (∫ y : ℝ, Rem_fn y) - R₁ - R₂‖
      ≤ ‖(1 / (2 * (π : ℂ))) * (∫ y : ℝ, Rem_fn y)‖ + ‖R₁‖ + ‖R₂‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ C_rem * t ^ (-σ + δ) + 10 * Real.exp 1 * t ^ (-σ + δ) + 10 * Real.exp 1 * t ^ (-σ + δ) :=
        add_le_add (add_le_add hRem_bd h1) h2
    _ ≤ (20 * Real.exp 1 + C_rem + 1) * t ^ (-σ + δ) := by
        nlinarith [Real.rpow_pos_of_pos ht_pos (-σ + δ)]

end RiemannZeta

end Papers.arxiv_2212_01411
