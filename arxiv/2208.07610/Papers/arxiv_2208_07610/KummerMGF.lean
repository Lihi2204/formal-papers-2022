module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import TauCeti.Probability.Distributions.Wishart.Bartlett

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.InverseGaussian.Basic

/-!
# Kummer and Tricomi Moment-Generating Function Formulas for Bartlett Coordinates

This module formalizes the confluent hypergeometric moment-generating function (MGF) identities of
Appendix A (Numerical Computation Remark) of Pérez-Ortiz, Lardy, de Heide, and Grünwald
(arXiv:2208.07610), together with their direct instantiation on the diagonal and product
coordinates of the Bartlett decomposition (`TauCeti.Probability.bartlettCoordinateMeasure`):

1. **Kummer `₁F₁` representation of the chi MGF (`chi_mgf_eq_kummerM`)**: for every `0 < k` and
   `a : ℝ`, termwise Laplace integration of `exp(a √x)` against the chi-squared kernel yields
   `₁F₁(k / 2; 1 / 2; a² / 2) + √2 a (Γ((k + 1) / 2) / Γ(k / 2)) ₁F₁((k + 1) / 2; 3 / 2; a² / 2)`
   via `Complex.kummerM`.
2. **Tricomi `U` representation of the chi MGF (`chi_mgf_eq_kummerU`)**: for `0 < k` and `a < 0`,
   combining the inverse-Gaussian Laplace identity with Tonelli's theorem and Legendre's Gamma
   duplication formula identifies the same MGF with
   `(Γ(k) / (2 ^ (k - 1) * Γ(k / 2))) * U(k / 2, 1 / 2, a² / 2)` via `Complex.kummerU`.
3. **Direct Bartlett coordinate and product evaluation**: change-of-variables identification of the
   diagonal Bartlett coordinate MGF with the chi Laplace integral (`bartlettDiag_mgf_eq_integral`),
   direct `₁F₁` and `U` formulas on `bartlettCoordinateMeasure` (`bartlettDiag_mgf_eq_kummerM`,
   `bartlettDiag_mgf_eq_kummerU`), full product evaluation over `lowerTriangle d` into standard
   normal off-diagonal factors and confluent hypergeometric diagonal factors
   (`prod_bartlettCoordinateMeasure_mgf_eq`), and concrete `2 × 2` intended-domain witnesses
   (`bartlettDiag_mgf_degree_lt_succ_witness`, `witness_chi_mgf_kummer`).

## Main declarations

* `Papers.«arxiv-2208.07610».chi_mgf_eq_kummerM`, `Papers.«arxiv-2208.07610».chi_mgf_eq_kummerU`.
* `Papers.«arxiv-2208.07610».bartlettDiag_mgf_eq_integral`,
  `Papers.«arxiv-2208.07610».bartlettDiag_mgf_eq_kummerM`,
  `Papers.«arxiv-2208.07610».bartlettDiag_mgf_eq_kummerU`.
* `Papers.«arxiv-2208.07610».prod_bartlettCoordinateMeasure_mgf_eq`.
* `Papers.«arxiv-2208.07610».bartlettDiag_mgf_degree_lt_succ_witness`,
  `Papers.«arxiv-2208.07610».witness_chi_mgf_kummer`.

## Source correspondence

* `HaarPaper.tex` (`sec:deriv-likel-ratios`, Numerical Computation
  Remark, lines 2380–2431):
  - Integral and Kummer `₁F₁` representation of the diagonal Bartlett MGF:
    `Papers.«arxiv-2208.07610».chi_mgf_eq_kummerM`,
    `Papers.«arxiv-2208.07610».bartlettDiag_mgf_eq_integral`,
    `Papers.«arxiv-2208.07610».bartlettDiag_mgf_eq_kummerM`.
  - Tricomi `U` representation for negative argument `a < 0`:
    `Papers.«arxiv-2208.07610».chi_mgf_eq_kummerU`,
    `Papers.«arxiv-2208.07610».bartlettDiag_mgf_eq_kummerU`.
  - Combined off-diagonal Gaussian and diagonal confluent hypergeometric product formula:
    `Papers.«arxiv-2208.07610».prod_bartlettCoordinateMeasure_mgf_eq`,
    `Papers.«arxiv-2208.07610».witness_chi_mgf_kummer`.

## Formalization notes

* In `HaarPaper.tex` (`arXiv:2208.07610`, Appendix A, Numerical Computation Remark, line 2407),
  after defining `k_i = (m + 1) - i + 1` on line 2405 for the Bartlett law `\mathbf{P}_{m + 1}^T`
  of lines 2383–2403, the left-hand side of the aligned display prints
  `\mathbf{P}_m^T[\mathrm{e}^{a_{ii} T_{ii}}]` with subscript `m` instead of `m + 1`. Under
  `\mathbf{P}_m^T`, `T_{ii}^2` has `m - i + 1` rather than `k_i = (m + 1) - i + 1` degrees of
  freedom; for `d = 2`, `m = 2`, the second diagonal entry (`i = 1` in `0`-indexed `Fin 2`), and
  `a = 1 ≥ 0`, `Papers.«arxiv-2208.07610».bartlettDiag_mgf_degree_lt_succ_witness` verifies that the
  `\mathbf{P}_m^T` expectation is strictly smaller than the printed `k_i` integral, while
  `Papers.«arxiv-2208.07610».bartlettDiag_mgf_eq_integral` and
  `Papers.«arxiv-2208.07610».bartlettDiag_mgf_eq_kummerM` establish the exact identity for
  `\mathbf{P}_{m + 1}^T` (`n = m + 1`).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix Nat

namespace Papers.arxiv_2208_07610

/-! ### Part 1: Kummer `₁F₁` Representation of the Chi-Distribution MGF -/

section KummerM

private lemma ascPochhammer_half_div_factorial (n : ℕ) :
    ((ascPochhammer ℂ n).eval (1 / 2 : ℂ) * (n ! : ℂ)) =
      ((2 * n)! : ℂ) / (4 : ℂ) ^ n := by
  have hG : Complex.Gamma ((1 / 2 : ℂ) + n) =
      (ascPochhammer ℂ n).eval (1 / 2 : ℂ) * Complex.Gamma (1 / 2 : ℂ) := by
    have hne : ∀ k : ℕ, (1 / 2 : ℂ) ≠ -k := fun k h ↦ by
      have := congrArg Complex.re h
      simp at this
      linarith
    exact (div_eq_iff (Complex.Gamma_ne_zero hne)).mp (Complex.Gamma_add_nat_div_Gamma_eq _ hne)
  have hreal := Real.Gamma_nat_add_half_eq_factorial n
  have hG2 : Complex.Gamma ((1 / 2 : ℂ) + n) =
      (((2 * n)! : ℂ) * (Real.sqrt π : ℂ)) / ((4 : ℂ) ^ n * (n ! : ℂ)) := by
    have hcast : ((1 / 2 : ℂ) + n) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.Gamma_ofReal, hreal]; push_cast; ring
  have hGhalf : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt π : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  rw [hG2, hGhalf] at hG
  have hpi : (Real.sqrt π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pi_pos).ne'
  have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg (· * (n ! : ℂ)) hG
  field_simp [hpi, h4, hfac] at hmul ⊢
  linear_combination -hmul

private lemma ascPochhammer_three_halves_div_factorial (n : ℕ) :
    ((ascPochhammer ℂ n).eval (3 / 2 : ℂ) * (n ! : ℂ)) =
      ((2 * n + 1)! : ℂ) / (4 : ℂ) ^ n := by
  have hshift : (ascPochhammer ℂ (n + 1)).eval (1 / 2 : ℂ) =
      (1 / 2 : ℂ) * (ascPochhammer ℂ n).eval (3 / 2 : ℂ) := by
    have h1 : (Polynomial.X + 1 : ℂ[X]) = (Polynomial.X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by
      simp
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
      ascPochhammer_eval_comp]; norm_num
  have hnext := ascPochhammer_half_div_factorial (n + 1)
  rw [hshift, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ (2 * n + 1),
    Nat.factorial_succ n, pow_succ] at hnext
  push_cast at hnext
  have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h4] at hnext
  have hzero : ((ascPochhammer ℂ n).eval (3 / 2 : ℂ) * (n ! : ℂ) * (4 : ℂ) ^ n -
      ((2 * n + 1)! : ℂ)) * (4 * ((n : ℂ) + 1)) = 0 := by linear_combination hnext
  have hn1 : (4 : ℂ) * ((n : ℂ) + 1) ≠ 0 := mul_ne_zero (by norm_num) (by norm_cast)
  exact (eq_div_iff h4).mpr (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hn1))

private lemma hasSum_chi_mgf_moments {k : ℝ} (hk : 0 < k) (a : ℝ) :
    HasSum (fun n : ℕ ↦
        (a ^ n * (2 : ℝ) ^ ((n : ℝ) / 2) / (n ! : ℝ)) *
          (Real.Gamma ((k + n) / 2) / Real.Gamma (k / 2)))
      ((1 / ((2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2))) *
        ∫ x in Ioi (0 : ℝ), x ^ (k / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x)) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦
    x ^ (k / 2 - 1) * Real.exp (-x / 2) * ((a * Real.sqrt x) ^ n / (n ! : ℝ))
  let B : ℕ → ℝ → ℝ := fun n x ↦
    x ^ (k / 2 - 1) * Real.exp (-x / 2) * ((|a| * Real.sqrt x) ^ n / (n ! : ℝ))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := fun n ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((continuousOn_id.rpow_const fun _ (hx : 0 < _) ↦ Or.inl hx.ne').mul
      (Continuous.continuousOn (by fun_prop))).mul (Continuous.continuousOn (by fun_prop))
  have h_bound : ∀ n, ∀ᵐ x ∂volume.restrict (Ioi 0), ‖F n x‖ ≤ B n x := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    dsimp only [F, B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hx.le _), abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg x), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hB_sum : ∀ᵐ x ∂volume.restrict (Ioi 0), Summable fun n ↦ B n x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    exact (Real.summable_pow_div_factorial (|a| * Real.sqrt x)).mul_left _
  have hB_tsum : ∀ x > 0, (∑' n, B n x) =
      x ^ (k / 2 - 1) * Real.exp (-x / 2 + |a| * Real.sqrt x) := by
    intro x _
    have hexp : (∑' n : ℕ, (|a| * Real.sqrt x) ^ n / (n ! : ℝ)) =
        Real.exp (|a| * Real.sqrt x) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [B, tsum_mul_left, hexp, Real.exp_add]
    ring
  have hB_int : Integrable (fun x ↦ ∑' n, B n x) (volume.restrict (Ioi 0)) := by
    have hdom : IntegrableOn
        (fun x : ℝ ↦ Real.exp (a ^ 2) * (x ^ (k / 2 - 1) * Real.exp (-((1 / 4 : ℝ) * x))))
        (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := k / 2) (r := 1 / 4)
        (half_pos hk) (by norm_num)).const_mul _
    refine hdom.mono' ?_ ?_
    · refine AEStronglyMeasurable.congr ?_ (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hB_tsum x hx).symm)
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (continuousOn_id.rpow_const fun _ (hx : 0 < _) ↦ Or.inl hx.ne').mul
        (Continuous.continuousOn (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [hB_tsum x hx, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))]
      have hquad : -x / 2 + |a| * Real.sqrt x ≤ a ^ 2 + -((1 / 4 : ℝ) * x) := by
        have hsq : 0 ≤ (Real.sqrt x / 2 - |a|) ^ 2 := sq_nonneg _
        have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
        have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
        nlinarith
      calc x ^ (k / 2 - 1) * Real.exp (-x / 2 + |a| * Real.sqrt x)
          ≤ x ^ (k / 2 - 1) * Real.exp (a ^ 2 + -((1 / 4 : ℝ) * x)) := by gcongr
        _ = Real.exp (a ^ 2) * (x ^ (k / 2 - 1) * Real.exp (-((1 / 4 : ℝ) * x))) := by
            rw [Real.exp_add]; ring
  have hlim : ∀ᵐ x ∂volume.restrict (Ioi 0),
      HasSum (fun n ↦ F n x) (x ^ (k / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hexp : HasSum (fun n : ℕ ↦ (a * Real.sqrt x) ^ n / (n ! : ℝ))
        (Real.exp (a * Real.sqrt x)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (a * Real.sqrt x)).hasSum
    have hmul := hexp.mul_left (x ^ (k / 2 - 1) * Real.exp (-x / 2))
    convert hmul using 1
    rw [Real.exp_add]; ring
  have hsum_int : HasSum (fun n ↦ ∫ x in Ioi (0 : ℝ), F n x)
      (∫ x in Ioi (0 : ℝ), x ^ (k / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x)) :=
    hasSum_integral_of_dominated_convergence B hF_meas h_bound hB_sum hB_int hlim
  refine (hsum_int.mul_left (1 / ((2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2)))).congr_fun fun n ↦ ?_
  have hFeq : ∫ x in Ioi (0 : ℝ), F n x =
      (a ^ n / (n ! : ℝ)) *
        ∫ x in Ioi (0 : ℝ), x ^ ((k + n) / 2 - 1) * Real.exp (-((1 / 2 : ℝ) * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    dsimp only [F]
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) n,
      ← Real.rpow_mul hx.le]
    have hxpow : x ^ (k / 2 - 1) * x ^ ((1 / 2 : ℝ) * (n : ℝ)) = x ^ ((k + n) / 2 - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have he : -x / 2 = -((1 / 2 : ℝ) * x) := by ring
    rw [he, ← hxpow]; ring
  rw [hFeq, Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k + n) / 2) (r := 1 / 2)
      (by positivity) (by norm_num),
    one_div_one_div, show (k + (n : ℝ)) / 2 = k / 2 + (n : ℝ) / 2 by ring,
    Real.rpow_add two_pos]
  have h2pos : (2 : ℝ) ^ (k / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hΓpos : Real.Gamma (k / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hk)).ne'
  field_simp [h2pos, hΓpos]

private lemma chi_mgf_even_term (k a : ℝ) (hk : 0 < k) (n : ℕ) :
    (a ^ (2 * n) * (2 : ℝ) ^ (((2 * n : ℕ) : ℝ) / 2) / ((2 * n)! : ℝ)) *
        (Real.Gamma ((k + ((2 * n : ℕ) : ℝ)) / 2) / Real.Gamma (k / 2)) =
      ((ascPochhammer ℂ n).eval ((k / 2 : ℝ) : ℂ) /
        ((ascPochhammer ℂ n).eval ((1 / 2 : ℝ) : ℂ) * (n ! : ℂ)) *
        ((a ^ 2 / 2 : ℝ) : ℂ) ^ n).re := by
  have hpoch_k : (ascPochhammer ℂ n).eval ((k / 2 : ℝ) : ℂ) =
      ((Real.Gamma (k / 2 + n) / Real.Gamma (k / 2) : ℝ) : ℂ) := by
    have hk_ne : ∀ j : ℕ, ((k / 2 : ℝ) : ℂ) ≠ -j := fun j h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    rw [← Complex.Gamma_add_nat_div_Gamma_eq _ hk_ne,
      show (((k / 2 : ℝ) : ℂ) + (n : ℂ)) = ((k / 2 + (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_div]
  have hpoch_half : (ascPochhammer ℂ n).eval ((1 / 2 : ℝ) : ℂ) * (n ! : ℂ) =
      ((((2 * n)! : ℝ) / (4 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; ring,
      ascPochhammer_half_div_factorial n]; push_cast; ring
  rw [hpoch_k, hpoch_half, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have harg : (k + ((2 * n : ℕ) : ℝ)) / 2 = k / 2 + n := by push_cast; ring
  have h2n : (2 : ℝ) ^ (((2 * n : ℕ) : ℝ) / 2) = (2 : ℝ) ^ n := by
    rw [show (((2 * n : ℕ) : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [harg, h2n, div_pow, pow_mul, h4]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfacne : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hΓk_ne : Real.Gamma (k / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hk)).ne'
  field_simp [hΓk_ne, h2ne, hfacne]

private lemma chi_mgf_odd_term (k a : ℝ) (hk : 0 < k) (n : ℕ) :
    (a ^ (2 * n + 1) * (2 : ℝ) ^ (((2 * n + 1 : ℕ) : ℝ) / 2) / ((2 * n + 1)! : ℝ)) *
        (Real.Gamma ((k + ((2 * n + 1 : ℕ) : ℝ)) / 2) / Real.Gamma (k / 2)) =
      (((Real.sqrt 2 * a * (Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2)) : ℝ) : ℂ) *
        ((ascPochhammer ℂ n).eval (((k + 1) / 2 : ℝ) : ℂ) /
          ((ascPochhammer ℂ n).eval ((3 / 2 : ℝ) : ℂ) * (n ! : ℂ)) *
          ((a ^ 2 / 2 : ℝ) : ℂ) ^ n)).re := by
  have hpoch_k : (ascPochhammer ℂ n).eval (((k + 1) / 2 : ℝ) : ℂ) =
      ((Real.Gamma ((k + 1) / 2 + n) / Real.Gamma ((k + 1) / 2) : ℝ) : ℂ) := by
    have hk_ne : ∀ j : ℕ, (((k + 1) / 2 : ℝ) : ℂ) ≠ -j := fun j h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    rw [← Complex.Gamma_add_nat_div_Gamma_eq _ hk_ne,
      show ((((k + 1) / 2 : ℝ) : ℂ) + (n : ℂ)) = (((k + 1) / 2 + (n : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_div]
  have hpoch_32 : (ascPochhammer ℂ n).eval ((3 / 2 : ℝ) : ℂ) * (n ! : ℂ) =
      ((((2 * n + 1)! : ℝ) / (4 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by push_cast; ring,
      ascPochhammer_three_halves_div_factorial n]; push_cast; ring
  rw [hpoch_k, hpoch_32, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have harg : (k + ((2 * n + 1 : ℕ) : ℝ)) / 2 = (k + 1) / 2 + n := by push_cast; ring
  have h2n : (2 : ℝ) ^ (((2 * n + 1 : ℕ) : ℝ) / 2) = Real.sqrt 2 * (2 : ℝ) ^ n := by
    rw [show (((2 * n + 1 : ℕ) : ℝ) / 2) = 1 / 2 + (n : ℝ) by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hΓk1_ne : Real.Gamma ((k + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓk_ne : Real.Gamma (k / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hk)).ne'
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfacne : ((2 * n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [harg, h2n, div_pow, pow_succ, pow_mul, h4]
  field_simp [hΓk1_ne, hΓk_ne, h2ne, hfacne]

/-- **Kummer `₁F₁` representation of the chi-distribution MGF**:
for `0 < k` and any `a : ℝ`, the normalized Laplace-type integral of the chi distribution with `k`
degrees of freedom equals the real part of
`₁F₁(k / 2; 1 / 2; a² / 2) + √2 a (Γ((k + 1) / 2) / Γ(k / 2)) ₁F₁((k + 1) / 2; 3 / 2; a² / 2)`. -/
theorem chi_mgf_eq_kummerM {k : ℝ} (hk : 0 < k) (a : ℝ) :
    (1 / ((2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2))) *
        ∫ x in Ioi (0 : ℝ), x ^ (k / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x) =
      (Complex.kummerM ((k / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((a ^ 2 / 2 : ℝ) : ℂ) +
        ((Real.sqrt 2 * a * (Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2)) : ℝ) : ℂ) *
          Complex.kummerM (((k + 1) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
            ((a ^ 2 / 2 : ℝ) : ℂ)).re := by
  have h12 : ∀ n : ℕ, ((1 / 2 : ℝ) : ℂ) + n ≠ 0 := fun n ↦ by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h32 : ∀ n : ℕ, ((3 / 2 : ℝ) : ℂ) + n ≠ 0 := fun n ↦ by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  let g : ℕ → ℝ := fun m ↦
    (a ^ m * (2 : ℝ) ^ ((m : ℝ) / 2) / (m ! : ℝ)) *
      (Real.Gamma ((k + (m : ℝ)) / 2) / Real.Gamma (k / 2))
  have he : HasSum (fun n : ℕ ↦ g (2 * n))
      (Complex.kummerM ((k / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((a ^ 2 / 2 : ℝ) : ℂ)).re :=
    (Complex.hasSum_re
      (Complex.hasSum_kummerM ((k / 2 : ℝ) : ℂ) h12 ((a ^ 2 / 2 : ℝ) : ℂ))).congr_fun
      fun n ↦ chi_mgf_even_term k a hk n
  have ho : HasSum (fun n : ℕ ↦ g (2 * n + 1))
      (((Real.sqrt 2 * a * (Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2)) : ℝ) : ℂ) *
        Complex.kummerM (((k + 1) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
          ((a ^ 2 / 2 : ℝ) : ℂ)).re :=
    (Complex.hasSum_re
      ((Complex.hasSum_kummerM (((k + 1) / 2 : ℝ) : ℂ) h32 ((a ^ 2 / 2 : ℝ) : ℂ)).mul_left
        ((Real.sqrt 2 * a * (Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2)) : ℝ) : ℂ))).congr_fun
      fun n ↦ chi_mgf_odd_term k a hk n
  have huniq := (hasSum_chi_mgf_moments hk a).unique (HasSum.even_add_odd (f := g) he ho)
  rwa [← Complex.add_re] at huniq

end KummerM

/-! ### Part 2: Tricomi `U` Representation of the Chi-Distribution MGF (`a < 0`) -/

section KummerU

/-- **Inverse-Gaussian Laplace identity**: for `c > 0`,
`exp (-c) = (1 / √π) * ∫ t in Ioi 0, t ^ (-(1/2)) * exp (-t - c^2 / (4 * t))`,
derived from normalization of `TauCeti.Probability.inverseGaussianPDFReal`. -/
private lemma exp_neg_eq_integral_Ioi {c : ℝ} (hc : 0 < c) :
    Real.exp (-c) =
      (1 / Real.sqrt π) *
        ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - c ^ 2 / (4 * t)) := by
  have hμ : 0 < c / 2 := half_pos hc
  have hlam : 0 < c ^ 2 / 2 := by positivity
  have hint1 : ∫ u in Ioi (0 : ℝ), inverseGaussianPDFReal (c / 2) (c ^ 2 / 2) u = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx ↦ inverseGaussianPDFReal_of_nonpos (not_lt.mp hx) _ _]
    exact integral_inverseGaussianPDFReal hμ hlam
  have hstep1 : ∫ u in Ioi (0 : ℝ), u ^ (-(3 / 2 : ℝ)) * Real.exp (-u - c ^ 2 / (4 * u)) =
      (2 * Real.sqrt π / c) * Real.exp (-c) := by
    have hcongr : ∀ u ∈ Ioi (0 : ℝ),
        inverseGaussianPDFReal (c / 2) (c ^ 2 / 2) u =
          (c / (2 * Real.sqrt π) * Real.exp c) *
            (u ^ (-(3 / 2 : ℝ)) * Real.exp (-u - c ^ 2 / (4 * u))) := by
      intro u (hu : 0 < u)
      rw [inverseGaussianPDFReal_of_pos hμ hlam hu]
      have hsqrt : Real.sqrt (c ^ 2 / 2 / (2 * π * u ^ 3)) =
          c / (2 * Real.sqrt π) * u ^ (-(3 / 2 : ℝ)) := by
        have harg : c ^ 2 / 2 / (2 * π * u ^ 3) = (c / 2) ^ 2 * (π⁻¹ * (u ^ 3)⁻¹) := by
          field_simp [pi_pos.ne', hu.ne']
        rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ.le, Real.sqrt_mul (by positivity),
          Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_eq_rpow (u ^ 3), ← Real.rpow_natCast u 3,
          ← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
        have he : -((3 : ℕ) * (1 / 2 : ℝ)) = -(3 / 2 : ℝ) := by norm_num
        rw [he]; ring
      have hexp : -((c ^ 2 / 2) * (u - c / 2) ^ 2) / (2 * (c / 2) ^ 2 * u) =
          c + (-u - c ^ 2 / (4 * u)) := by
        field_simp [hc.ne', hu.ne']; ring
      rw [hsqrt, hexp, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hint1
    have hmul := congrArg (fun z ↦ (2 * Real.sqrt π / c * Real.exp (-c)) * z) hint1
    simp only [mul_one] at hmul
    rw [← mul_assoc] at hmul
    have hcancel : (2 * Real.sqrt π / c * Real.exp (-c)) *
        (c / (2 * Real.sqrt π) * Real.exp c) = 1 := by
      have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
      calc (2 * Real.sqrt π / c * Real.exp (-c)) * (c / (2 * Real.sqrt π) * Real.exp c)
          = (2 * Real.sqrt π / c * (c / (2 * Real.sqrt π))) *
              (Real.exp (-c) * Real.exp c) := by ring
        _ = 1 * 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            field_simp [hc.ne', hpi]
        _ = 1 := one_mul 1
    rw [hcancel, one_mul] at hmul
    exact hmul
  have hsub1 := integral_comp_rpow_Ioi
    (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ)) * Real.exp (-v - c ^ 2 / (4 * v))) (p := -1) (by norm_num)
  have hsub2 := integral_comp_mul_left_Ioi
    (fun w : ℝ ↦ w ^ (-(3 / 2 : ℝ)) * Real.exp (-w - c ^ 2 / (4 * w))) 0
    (show (0 : ℝ) < c ^ 2 / 4 by positivity)
  rw [mul_zero, smul_eq_mul] at hsub2
  have hcongr2 : ∀ v ∈ Ioi (0 : ℝ),
      ((c ^ 2 / 4 * v) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(c ^ 2 / 4 * v) - c ^ 2 / (4 * (c ^ 2 / 4 * v)))) =
        (c ^ 2 / 4) ^ (-(3 / 2 : ℝ)) *
          (v ^ (-(3 / 2 : ℝ)) * Real.exp (-v⁻¹ - c ^ 2 / 4 * v)) := by
    intro v (hv : 0 < v)
    rw [Real.mul_rpow (by positivity) hv.le]
    have hexp : -(c ^ 2 / 4 * v) - c ^ 2 / (4 * (c ^ 2 / 4 * v)) = -v⁻¹ - c ^ 2 / 4 * v := by
      field_simp [hc.ne', hv.ne']; ring
    rw [hexp]; ring
  have hcongr1 : ∀ t ∈ Ioi (0 : ℝ),
      (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) •
        ((t ^ (-1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(t ^ (-1 : ℝ)) - c ^ 2 / (4 * t ^ (-1 : ℝ)))) =
      t ^ (-(3 / 2 : ℝ)) * Real.exp (-t⁻¹ - c ^ 2 / 4 * t) := by
    intro t (ht : 0 < t)
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one]
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv, ← mul_assoc, ← Real.rpow_add ht]
    have he1 : (-1 : ℝ) - 1 + 1 / 2 = -(3 / 2 : ℝ) := by norm_num
    have he2 : -t⁻¹ - c ^ 2 / (4 * t⁻¹) = -t⁻¹ - c ^ 2 / 4 * t := by field_simp [ht.ne']
    rw [he1, he2]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr2, integral_const_mul, hstep1] at hsub2
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr1] at hsub1
  have hpow_c : (c ^ 2 / 4) ^ (-(3 / 2 : ℝ)) = 8 / c ^ 3 := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow (sq_nonneg c) (by norm_num),
      ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le,
      show (2 : ℕ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul two_pos.le, show (2 : ℕ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  rw [hpow_c] at hsub2
  have hIntEq : ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - c ^ 2 / (4 * t)) =
      Real.sqrt π * Real.exp (-c) := by
    rw [← hsub1]
    have hmul := congrArg (fun z ↦ (c ^ 3 / 8) * z) hsub2
    have hc8 : c ^ 3 / 8 * (8 / c ^ 3) = 1 := by field_simp [hc.ne']
    have hlhs : c ^ 3 / 8 * (8 / c ^ 3 * ∫ v in Ioi (0 : ℝ),
        v ^ (-(3 / 2 : ℝ)) * Real.exp (-v⁻¹ - c ^ 2 / 4 * v)) =
        ∫ v in Ioi (0 : ℝ), v ^ (-(3 / 2 : ℝ)) * Real.exp (-v⁻¹ - c ^ 2 / 4 * v) := by
      rw [← mul_assoc, hc8, one_mul]
    have hrhs : c ^ 3 / 8 * ((c ^ 2 / 4)⁻¹ * (2 * Real.sqrt π / c * Real.exp (-c))) =
        Real.sqrt π * Real.exp (-c) := by field_simp [hc.ne']; ring
    rwa [hlhs, hrhs] at hmul
  rw [hIntEq]
  have hpi_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  field_simp [hpi_ne]

private lemma ofReal_chi_mgf_eq_common_lintegral {k : ℝ} (hk : 0 < k) {a : ℝ} (ha : a < 0) :
    ENNReal.ofReal ((1 / ((2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2))) *
        ∫ x in Ioi (0 : ℝ), x ^ (k / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x)) =
      ENNReal.ofReal (1 / Real.sqrt π) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((k - 1) / 2) *
          (t + (-a) ^ 2 / 2) ^ (-(k / 2)) * Real.exp (-t)) := by
  set b : ℝ := -a
  have hb : 0 < b := neg_pos.mpr ha
  have hba : a = -b := (neg_neg a).symm
  have hint_lhs : IntegrableOn
      (fun x : ℝ ↦ x ^ (k / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x)) (Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := k / 2) (r := 1 / 2)
      (half_pos hk) (by norm_num)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (continuousOn_id.rpow_const fun _ (hx : 0 < _) ↦ Or.inl hx.ne').mul
        (Continuous.continuousOn (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _)
        (Real.exp_nonneg _))]
      have hle : -x / 2 + a * Real.sqrt x ≤ -((1 / 2 : ℝ) * x) := by
        have : a * Real.sqrt x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (Real.sqrt_nonneg x)
        linarith
      gcongr
  have hΓk_pos : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (half_pos hk)
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_lhs (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))]
  have hexp_lint : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (x ^ (k / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x)) =
        ENNReal.ofReal (1 / Real.sqrt π) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (k / 2 - 1) * t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-t) * Real.exp (-((1 / 2 + b ^ 2 / (4 * t)) * x))) := by
    intro x (hx : 0 < x)
    have hcx : 0 < b * Real.sqrt x := mul_pos hb (Real.sqrt_pos.mpr hx)
    have hiden := exp_neg_eq_integral_Ioi hcx
    have hint_t : IntegrableOn (fun t : ℝ ↦
        t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - (b * Real.sqrt x) ^ 2 / (4 * t))) (Ioi 0) := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1)
        (by norm_num) zero_lt_one).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact (continuousOn_id.rpow_const fun _ (ht : 0 < _) ↦ Or.inl ht.ne').mul
          ((continuousOn_id.neg.sub (continuousOn_const.div
            (continuousOn_const.mul continuousOn_id)
            fun _ (ht : 0 < _) ↦ mul_ne_zero four_ne_zero ht.ne')).rexp)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
          (Real.exp_nonneg _)), show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, one_mul]
        have hle : -t - (b * Real.sqrt x) ^ 2 / (4 * t) ≤ -t := by
          have : 0 ≤ (b * Real.sqrt x) ^ 2 / (4 * t) := by positivity
          linarith
        gcongr
    have hprod_eq : x ^ (k / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x) =
        (1 / Real.sqrt π) *
          ((x ^ (k / 2 - 1) * Real.exp (-x / 2)) *
            ∫ t in Ioi (0 : ℝ),
              t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - (b * Real.sqrt x) ^ 2 / (4 * t))) := by
      have harg : -x / 2 + a * Real.sqrt x = -x / 2 + -(b * Real.sqrt x) := by rw [hba]; ring
      rw [harg, Real.exp_add, hiden]
      ring
    have hwx_nn : 0 ≤ x ^ (k / 2 - 1) * Real.exp (-x / 2) :=
      mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _)
    rw [hprod_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hwx_nn,
      ofReal_integral_eq_lintegral_ofReal hint_t (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))]
    congr 1
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [← ENNReal.ofReal_mul hwx_nn]
    congr 1
    have hsq : (b * Real.sqrt x) ^ 2 = b ^ 2 * x := by rw [mul_pow, Real.sq_sqrt hx.le]
    rw [hsq]
    calc x ^ (k / 2 - 1) * Real.exp (-x / 2) *
          (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t - b ^ 2 * x / (4 * t)))
        = x ^ (k / 2 - 1) * t ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-x / 2) * Real.exp (-t - b ^ 2 * x / (4 * t))) := by ring
      _ = x ^ (k / 2 - 1) * t ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-t) * Real.exp (-((1 / 2 + b ^ 2 / (4 * t)) * x))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; field_simp [ht.ne']; ring
      _ = x ^ (k / 2 - 1) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
            Real.exp (-((1 / 2 + b ^ 2 / (4 * t)) * x)) := by ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hexp_lint,
    lintegral_const_mul _ (by
      refine Measurable.lintegral_prod_right ?_
      exact ENNReal.measurable_ofReal.comp (by fun_prop)),
    ← mul_assoc, mul_comm (ENNReal.ofReal (1 / ((2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2)))),
    mul_assoc]
  congr 1
  rw [lintegral_lintegral_swap (by
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable),
    ← lintegral_const_mul _ (by
      refine Measurable.lintegral_prod_right ?_
      exact ENNReal.measurable_ofReal.comp (by fun_prop))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hr_pos : 0 < 1 / 2 + b ^ 2 / (4 * t) := by positivity
  have hinner : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (k / 2 - 1) * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-t) * Real.exp (-((1 / 2 + b ^ 2 / (4 * t)) * x))) =
      ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
        ((1 / (1 / 2 + b ^ 2 / (4 * t))) ^ (k / 2) * Real.Gamma (k / 2))) := by
    have hcongr : ∀ x ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (x ^ (k / 2 - 1) * t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-t) * Real.exp (-((1 / 2 + b ^ 2 / (4 * t)) * x))) =
          ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) *
            ENNReal.ofReal (x ^ (k / 2 - 1) * Real.exp (-((1 / 2 + b ^ 2 / (4 * t)) * x))) := by
      intro x (hx : 0 < x)
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal
        (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos hk) hr_pos) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
          exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _)),
      Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hk) hr_pos,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hinner, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hrat : 1 / (1 / 2 + b ^ 2 / (4 * t)) = 2 * t * (t + b ^ 2 / 2)⁻¹ := by
    have hden : t + b ^ 2 / 2 ≠ 0 := by positivity
    field_simp [ht.ne', hden]; ring
  rw [hrat, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow two_pos.le ht.le, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity)]
  have ht_comb : t ^ (-(1 / 2 : ℝ)) * t ^ (k / 2) = t ^ ((k - 1) / 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have h2ne : (2 : ℝ) ^ (k / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  calc 1 / ((2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2)) *
        (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
          ((2 : ℝ) ^ (k / 2) * t ^ (k / 2) * (t + b ^ 2 / 2) ^ (-(k / 2)) *
            Real.Gamma (k / 2)))
      = ((2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2) / ((2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2))) *
          ((t ^ (-(1 / 2 : ℝ)) * t ^ (k / 2)) * (t + b ^ 2 / 2) ^ (-(k / 2)) *
            Real.exp (-t)) := by ring
    _ = t ^ ((k - 1) / 2) * (t + b ^ 2 / 2) ^ (-(k / 2)) * Real.exp (-t) := by
        rw [div_self (mul_ne_zero h2ne hΓk_pos.ne'), one_mul, ht_comb]

private lemma ofReal_kummerU_rhs_eq_common_lintegral {k : ℝ} (hk : 0 < k) {a : ℝ} (ha : a < 0) :
    ENNReal.ofReal ((Real.Gamma k / ((2 : ℝ) ^ (k - 1) * Real.Gamma (k / 2))) *
        (Complex.kummerU ((k / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((a ^ 2 / 2 : ℝ) : ℂ)).re) =
      ENNReal.ofReal (1 / Real.sqrt π) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((k - 1) / 2) *
          (t + (-a) ^ 2 / 2) ^ (-(k / 2)) * Real.exp (-t)) := by
  set b : ℝ := -a
  have hb : 0 < b := neg_pos.mpr ha
  have ha2 : a ^ 2 = b ^ 2 := by rw [show a = -b from (neg_neg a).symm, neg_sq]
  have hU_re : (Complex.kummerU ((k / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((a ^ 2 / 2 : ℝ) : ℂ)).re =
      (Real.Gamma (k / 2))⁻¹ *
        ∫ s in Ioi (0 : ℝ), Real.exp (-(b ^ 2 / 2) * s) * s ^ (k / 2 - 1) *
          (1 + s) ^ (-((k + 1) / 2)) := by
    rw [Complex.kummerU_def, Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    congr 1
    have hcongr : ∀ s ∈ Ioi (0 : ℝ),
        Complex.exp (-((a ^ 2 / 2 : ℝ) : ℂ) * (s : ℂ)) * (s : ℂ) ^ (((k / 2 : ℝ) : ℂ) - 1) *
          (1 + (s : ℂ)) ^ (((1 / 2 : ℝ) : ℂ) - ((k / 2 : ℝ) : ℂ) - 1) =
        ((Real.exp (-(b ^ 2 / 2) * s) * s ^ (k / 2 - 1) *
          (1 + s) ^ (-((k + 1) / 2)) : ℝ) : ℂ) := by
      intro s (hs : 0 < s)
      have h1 : Complex.exp (-((a ^ 2 / 2 : ℝ) : ℂ) * (s : ℂ)) =
          ((Real.exp (-(b ^ 2 / 2) * s) : ℝ) : ℂ) := by
        rw [ha2, Complex.ofReal_exp]; congr 1; push_cast; ring
      have h2 : (s : ℂ) ^ (((k / 2 : ℝ) : ℂ) - 1) = ((s ^ (k / 2 - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hs.le]; congr 1; push_cast; ring
      have h3 : (1 + (s : ℂ)) ^ (((1 / 2 : ℝ) : ℂ) - ((k / 2 : ℝ) : ℂ) - 1) =
          (((1 + s) ^ (-((k + 1) / 2)) : ℝ) : ℂ) := by
        rw [show (1 : ℂ) + (s : ℂ) = ((1 + s : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_cpow (by linarith)]
        congr 1; push_cast; ring
      rw [h1, h2, h3]; push_cast; ring
    have hint_real : ∫ s in Ioi (0 : ℝ),
          ((Real.exp (-(b ^ 2 / 2) * s) * s ^ (k / 2 - 1) *
            (1 + s) ^ (-((k + 1) / 2)) : ℝ) : ℂ) =
        ((∫ s in Ioi (0 : ℝ), Real.exp (-(b ^ 2 / 2) * s) * s ^ (k / 2 - 1) *
          (1 + s) ^ (-((k + 1) / 2)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint_real, Complex.ofReal_re]
  have hΓk_pos : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (half_pos hk)
  have hΓk1_pos : 0 < Real.Gamma ((k + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hdup : Real.Gamma k / ((2 : ℝ) ^ (k - 1) * Real.Gamma (k / 2)) =
      Real.Gamma ((k + 1) / 2) / Real.sqrt π := by
    have hleg := Real.Gamma_mul_Gamma_add_half (k / 2)
    rw [show 2 * (k / 2) = k by ring, show k / 2 + 1 / 2 = (k + 1) / 2 by ring,
      show (1 : ℝ) - k = -(k - 1) by ring, Real.rpow_neg two_pos.le] at hleg
    have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    field_simp [h2ne, hΓk_pos.ne', hpi] at hleg ⊢
    linarith
  rw [hdup, hU_re]
  have hint_s : IntegrableOn (fun s : ℝ ↦
      Real.exp (-(b ^ 2 / 2) * s) * s ^ (k / 2 - 1) * (1 + s) ^ (-((k + 1) / 2))) (Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos hk)
      (show 0 < b ^ 2 / 2 by positivity)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_id.rpow_const fun _ (hs : 0 < _) ↦ Or.inl hs.ne')).mul
        ((continuousOn_const.add continuousOn_id).rpow_const fun _ (hs : 0 < _) ↦
          Or.inl (by dsimp; linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1s : (1 + s) ^ (-((k + 1) / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      calc Real.exp (-(b ^ 2 / 2) * s) * s ^ (k / 2 - 1) * (1 + s) ^ (-((k + 1) / 2))
          ≤ Real.exp (-(b ^ 2 / 2) * s) * s ^ (k / 2 - 1) * 1 := by gcongr
        _ = s ^ (k / 2 - 1) * Real.exp (-(b ^ 2 / 2 * s)) := by ring_nf
  rw [← mul_assoc,
    show Real.Gamma ((k + 1) / 2) / Real.sqrt π * (Real.Gamma (k / 2))⁻¹ =
      (1 / Real.sqrt π) * (Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2)) by ring,
    mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_s (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      positivity)]
  congr 1
  rw [← lintegral_const_mul _ (by fun_prop)]
  have hgam_t : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2)) *
        ENNReal.ofReal (Real.exp (-(b ^ 2 / 2) * s) * s ^ (k / 2 - 1) *
          (1 + s) ^ (-((k + 1) / 2))) =
      ENNReal.ofReal ((Real.Gamma (k / 2))⁻¹) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((k - 1) / 2) * Real.exp (-t) *
          (s ^ (k / 2 - 1) * Real.exp (-((t + b ^ 2 / 2) * s)))) := by
    intro s (hs : 0 < s)
    have h1s_pos : 0 < 1 + s := by linarith
    have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k + 1) / 2) (r := 1 + s)
      (by linarith) h1s_pos
    have hpow_1s : (1 / (1 + s)) ^ ((k + 1) / 2) = (1 + s) ^ (-((k + 1) / 2)) := by
      rw [one_div, Real.inv_rpow h1s_pos.le, Real.rpow_neg h1s_pos.le]
    rw [hpow_1s, show (k + 1) / 2 - 1 = (k - 1) / 2 by ring] at hG
    have hint_Gs : IntegrableOn
        (fun t : ℝ ↦ t ^ ((k - 1) / 2) * Real.exp (-((1 + s) * t))) (Ioi 0) := by
      have h0 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
        (a := (k + 1) / 2) (r := 1 + s) (by linarith) h1s_pos
      simpa only [show (k + 1) / 2 - 1 = (k - 1) / 2 by ring] using h0
    have hG_lint : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ ((k - 1) / 2) * Real.exp (-((1 + s) * t))) =
        ENNReal.ofReal ((1 + s) ^ (-((k + 1) / 2)) * Real.Gamma ((k + 1) / 2)) := by
      rw [← hG]
      exact (ofReal_integral_eq_lintegral_ofReal hint_Gs (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))).symm
    have hcongr_t : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ ((k - 1) / 2) * Real.exp (-t) *
            (s ^ (k / 2 - 1) * Real.exp (-((t + b ^ 2 / 2) * s)))) =
          ENNReal.ofReal (Real.exp (-(b ^ 2 / 2) * s) * s ^ (k / 2 - 1)) *
            ENNReal.ofReal (t ^ ((k - 1) / 2) * Real.exp (-((1 + s) * t))) := by
      intro t (ht : 0 < t)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc t ^ ((k - 1) / 2) * Real.exp (-t) *
            (s ^ (k / 2 - 1) * Real.exp (-((t + b ^ 2 / 2) * s)))
          = t ^ ((k - 1) / 2) * s ^ (k / 2 - 1) *
              (Real.exp (-t) * Real.exp (-((t + b ^ 2 / 2) * s))) := by ring
        _ = t ^ ((k - 1) / 2) * s ^ (k / 2 - 1) *
              (Real.exp (-(b ^ 2 / 2) * s) * Real.exp (-((1 + s) * t))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = Real.exp (-(b ^ 2 / 2) * s) * s ^ (k / 2 - 1) *
              (t ^ ((k - 1) / 2) * Real.exp (-((1 + s) * t))) := by ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_t, lintegral_const_mul _ (by fun_prop),
      hG_lint, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hgam_t,
    lintegral_const_mul _ (by
      refine Measurable.lintegral_prod_right ?_
      exact ENNReal.measurable_ofReal.comp (by fun_prop)),
    lintegral_lintegral_swap (by
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable),
    ← lintegral_const_mul _ (by
      refine Measurable.lintegral_prod_right ?_
      exact ENNReal.measurable_ofReal.comp (by fun_prop))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have htb_pos : 0 < t + b ^ 2 / 2 := by positivity
  have hcongr_s : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ ((k - 1) / 2) * Real.exp (-t) *
          (s ^ (k / 2 - 1) * Real.exp (-((t + b ^ 2 / 2) * s)))) =
        ENNReal.ofReal (t ^ ((k - 1) / 2) * Real.exp (-t)) *
          ENNReal.ofReal (s ^ (k / 2 - 1) * Real.exp (-((t + b ^ 2 / 2) * s))) := by
    intro s (hs : 0 < s)
    rw [← ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_s, lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos hk) htb_pos) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        exact mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_nonneg _)),
    Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hk) htb_pos,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [one_div, Real.inv_rpow htb_pos.le, Real.rpow_neg htb_pos.le]
  field_simp [hΓk_pos.ne']

/-- **Tricomi `U` representation of the chi-distribution MGF for `a < 0`**:
for `0 < k` and `a < 0`, the normalized Laplace-type integral of the chi distribution with `k`
degrees of freedom equals `(Γ(k) / (2 ^ (k - 1) * Γ(k / 2))) * (U(k / 2, 1 / 2, a² / 2)).re`. -/
theorem chi_mgf_eq_kummerU {k : ℝ} (hk : 0 < k) {a : ℝ} (ha : a < 0) :
    (1 / ((2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2))) *
        ∫ x in Ioi (0 : ℝ), x ^ (k / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x) =
      (Real.Gamma k / ((2 : ℝ) ^ (k - 1) * Real.Gamma (k / 2))) *
        (Complex.kummerU ((k / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((a ^ 2 / 2 : ℝ) : ℂ)).re := by
  have hLHS_enn := ofReal_chi_mgf_eq_common_lintegral hk ha
  have hRHS_enn := ofReal_kummerU_rhs_eq_common_lintegral hk ha
  have hLHS_nn : 0 ≤ (1 / ((2 : ℝ) ^ (k / 2) * Real.Gamma (k / 2))) *
      ∫ x in Ioi (0 : ℝ), x ^ (k / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x) := by
    have hΓk_pos : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (half_pos hk)
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_nonneg _)
  have hRHS_nn : 0 ≤ (Real.Gamma k / ((2 : ℝ) ^ (k - 1) * Real.Gamma (k / 2))) *
      (Complex.kummerU ((k / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((a ^ 2 / 2 : ℝ) : ℂ)).re := by
    have hΓk_pos : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (half_pos hk)
    have hΓ_pos : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
    have ha2_pos : 0 < a ^ 2 / 2 := by
      have hne : a ≠ 0 := ha.ne
      positivity
    have hU_pos : 0 < (Complex.kummerU ((k / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
        ((a ^ 2 / 2 : ℝ) : ℂ)).re :=
      Complex.kummerU_ofReal_re_pos (half_pos hk) (1 / 2) ha2_pos
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hLHS_nn hRHS_nn).mp (hLHS_enn.trans hRHS_enn.symm)

end KummerU

/-! ### Part 3: End-to-End Instantiation on `bartlettCoordinateMeasure` -/

section BartlettCoordinateMGF

/-- **Integral representation of the diagonal Bartlett coordinate MGF**:
for `d : ℕ`, `i : Fin d`, real degree `n` with `(i : ℝ) < n`, and any `a : ℝ`, the MGF of the `i`-th
diagonal Bartlett coordinate `bartlettCoordinateMeasure n ⟨(i, i), le_rfl⟩` equals the chi-squared
square-root integral with `k = n - i` degrees of freedom. -/
theorem bartlettDiag_mgf_eq_integral {d : ℕ} {n : ℝ} {i : Fin d} (hi : (i : ℝ) < n) (a : ℝ) :
    ∫ s, Real.exp (a * s) ∂bartlettCoordinateMeasure (p := d) n ⟨(i, i), le_rfl⟩ =
      (1 / ((2 : ℝ) ^ ((n - i) / 2) * Real.Gamma ((n - i) / 2))) *
        ∫ x in Ioi (0 : ℝ),
          x ^ ((n - i) / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x) := by
  have hk : 0 < n - (i : ℝ) := sub_pos.mpr hi
  rw [bartlettCoordinateMeasure_of_eq n (ij := ⟨(i, i), le_rfl⟩) rfl,
    ← map_sqrt_chiSquaredMeasure hk,
    integral_map (by fun_prop) (by fun_prop),
    chiSquaredMeasure_eq_gammaMeasure hk,
    integral_gammaMeasure_eq_integral_Ioi (half_pos hk) (by norm_num : (0 : ℝ) < 1 / 2),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [smul_eq_mul]
  have hpow : (1 / 2 : ℝ) ^ ((n - (i : ℝ)) / 2) = 1 / (2 : ℝ) ^ ((n - (i : ℝ)) / 2) := by
    rw [Real.div_rpow zero_le_one two_pos.le, Real.one_rpow]
  rw [hpow]
  calc 1 / (2 : ℝ) ^ ((n - (i : ℝ)) / 2) / Real.Gamma ((n - (i : ℝ)) / 2) *
        x ^ ((n - (i : ℝ)) / 2 - 1) * Real.exp (-((1 / 2 : ℝ) * x)) * Real.exp (a * Real.sqrt x)
      = 1 / ((2 : ℝ) ^ ((n - (i : ℝ)) / 2) * Real.Gamma ((n - (i : ℝ)) / 2)) *
          (x ^ ((n - (i : ℝ)) / 2 - 1) *
            (Real.exp (-((1 / 2 : ℝ) * x)) * Real.exp (a * Real.sqrt x))) := by ring
    _ = 1 / ((2 : ℝ) ^ ((n - (i : ℝ)) / 2) * Real.Gamma ((n - (i : ℝ)) / 2)) *
          (x ^ ((n - (i : ℝ)) / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x)) := by
        rw [← Real.exp_add]
        congr 3
        ring

/-- **Kummer `₁F₁` representation of the diagonal Bartlett coordinate MGF**:
for `(i : ℝ) < n` and any `a : ℝ`, the MGF of the `i`-th diagonal Bartlett coordinate is given in
closed form by `Complex.kummerM` with `k_i = n - i` degrees of freedom. -/
theorem bartlettDiag_mgf_eq_kummerM {d : ℕ} {n : ℝ} {i : Fin d} (hi : (i : ℝ) < n) (a : ℝ) :
    ∫ s, Real.exp (a * s) ∂bartlettCoordinateMeasure (p := d) n ⟨(i, i), le_rfl⟩ =
      (Complex.kummerM (((n - i) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((a ^ 2 / 2 : ℝ) : ℂ) +
        ((Real.sqrt 2 * a *
            (Real.Gamma ((n - i + 1) / 2) / Real.Gamma ((n - i) / 2)) : ℝ) : ℂ) *
          Complex.kummerM (((n - i + 1) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
            ((a ^ 2 / 2 : ℝ) : ℂ)).re := by
  rw [bartlettDiag_mgf_eq_integral hi a, chi_mgf_eq_kummerM (sub_pos.mpr hi) a]

/-- **Tricomi `U` representation of the diagonal Bartlett coordinate MGF for `a < 0`**:
for `(i : ℝ) < n` and `a < 0`, the MGF of the `i`-th diagonal Bartlett coordinate is given in
closed form by `Complex.kummerU` with `k_i = n - i` degrees of freedom. -/
theorem bartlettDiag_mgf_eq_kummerU {d : ℕ} {n : ℝ} {i : Fin d} (hi : (i : ℝ) < n)
    {a : ℝ} (ha : a < 0) :
    ∫ s, Real.exp (a * s) ∂bartlettCoordinateMeasure (p := d) n ⟨(i, i), le_rfl⟩ =
      (Real.Gamma (n - i) / ((2 : ℝ) ^ (n - i - 1) * Real.Gamma ((n - i) / 2))) *
        (Complex.kummerU (((n - i) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((a ^ 2 / 2 : ℝ) : ℂ)).re := by
  rw [bartlettDiag_mgf_eq_integral hi a, chi_mgf_eq_kummerU (sub_pos.mpr hi) ha]

/-- **Complete closed-form evaluation of the Bartlett coordinate MGF product**:
for `(d : ℝ) - 1 < n` and `x, y : Fin d → ℝ`, the product of coordinate MGFs
`∏ ij : lowerTriangle d, ∫ s, exp (x_{i} y_{j} s) ∂(bartlettCoordinateMeasure n ij)` equals the
product of standard-normal MGFs `exp ((x_i y_j)² / 2)` over strictly lower-triangular indices
`j < i` times the product over diagonal indices `i : Fin d` of Tricomi's `U` formula when
`x_i y_i < 0` and Kummer's `₁F₁` formula when `0 ≤ x_i y_i`. -/
theorem prod_bartlettCoordinateMeasure_mgf_eq {d : ℕ} {n : ℝ} (hn : (d : ℝ) - 1 < n)
    (x y : Fin d → ℝ) :
    (∏ ij : lowerTriangle d,
        ∫ s, Real.exp (x ij.1.1 * y ij.1.2 * s)
          ∂bartlettCoordinateMeasure (p := d) n ij) =
      (∏ ij ∈ Finset.univ.filter (fun ij : lowerTriangle d ↦ ij.1.1 ≠ ij.1.2),
          Real.exp ((x ij.1.1 * y ij.1.2) ^ 2 / 2)) *
        ∏ i : Fin d,
          if x i * y i < 0 then
            (Real.Gamma (n - i) / ((2 : ℝ) ^ (n - i - 1) * Real.Gamma ((n - i) / 2))) *
              (Complex.kummerU (((n - i) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
                (((x i * y i) ^ 2 / 2 : ℝ) : ℂ)).re
          else
            (Complex.kummerM (((n - i) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
                (((x i * y i) ^ 2 / 2 : ℝ) : ℂ) +
              ((Real.sqrt 2 * (x i * y i) *
                  (Real.Gamma ((n - i + 1) / 2) / Real.Gamma ((n - i) / 2)) : ℝ) : ℂ) *
                Complex.kummerM (((n - i + 1) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
                  (((x i * y i) ^ 2 / 2 : ℝ) : ℂ)).re := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun ij : lowerTriangle d ↦ ij.1.1 ≠ ij.1.2)]
  congr 1
  · refine Finset.prod_congr rfl fun ij hij ↦ ?_
    have hne : ij.1.1 ≠ ij.1.2 := (Finset.mem_filter.mp hij).2
    rw [bartlettCoordinateMeasure_of_ne n hne]
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (x ij.1.1 * y ij.1.2)
  · symm
    refine Finset.prod_bij (fun (i : Fin d) _ ↦ (⟨(i, i), le_rfl⟩ : lowerTriangle d))
      (fun i _ ↦ by simp) (fun i₁ _ i₂ _ h ↦ congrArg (fun ij : lowerTriangle d ↦ ij.1.1) h)
      (fun ij hij ↦ ?_) (fun i _ ↦ ?_)
    · have heq : ij.1.1 = ij.1.2 := not_ne_iff.mp (Finset.mem_filter.mp hij).2
      exact ⟨ij.1.1, Finset.mem_univ _, Subtype.ext (Prod.ext rfl heq)⟩
    · have hi_le : ((i : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
      have hi : ((i : ℕ) : ℝ) < n := by linarith
      dsimp only
      split_ifs with ha
      · exact (bartlettDiag_mgf_eq_kummerU hi ha).symm
      · exact (bartlettDiag_mgf_eq_kummerM hi (x i * y i)).symm

/-! ### Part 4: Discrepancy Witness and Concrete Non-Vacuity Witnesses -/

/-- Discrepancy witness for the minor subscript typo `\mathbf{P}_m^T` vs `\mathbf{P}_{m + 1}^T` in
Appendix A (`HaarPaper.tex`, line 2407): on the non-degenerate `2 × 2` lower-triangular carrier
(`d = 2`) with `m = 2` (`(d : ℝ) - 1 < m`), diagonal index `i = 1` (`k_2 = (m + 1) - 1 = 2`), and
`a = 1 ≥ 0`, the expectation under `\mathbf{P}_m^T` (`n = 2`, degree `1`) is strictly smaller than
the printed chi integral with `k_2 = 2` degrees of freedom (which equals the `\mathbf{P}_{m + 1}^T`
expectation at `n = 3` by `bartlettDiag_mgf_eq_integral`). -/
theorem bartlettDiag_mgf_degree_lt_succ_witness :
    ∫ s, Real.exp (1 * s) ∂bartlettCoordinateMeasure (p := 2) 2 ⟨(1, 1), le_rfl⟩ <
      (1 / ((2 : ℝ) ^ ((2 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 2))) *
        ∫ x in Ioi (0 : ℝ),
          x ^ ((2 : ℝ) / 2 - 1) * Real.exp (-x / 2 + 1 * Real.sqrt x) := by
  have hi : (((1 : Fin 2) : ℕ) : ℝ) < 2 := by norm_num
  rw [bartlettDiag_mgf_eq_integral (d := 2) (n := 2) (i := 1) hi 1,
    show (2 : ℝ) - (((1 : Fin 2) : ℕ) : ℝ) = 1 by norm_num]
  have h1 := hasSum_chi_mgf_moments (k := 1) zero_lt_one 1
  have h2 := hasSum_chi_mgf_moments (k := 2) two_pos 1
  have hratio_le : ∀ n : ℕ,
      Real.Gamma ((1 + (n : ℝ)) / 2) / Real.Gamma (1 / 2) ≤
        Real.Gamma ((2 + (n : ℝ)) / 2) / Real.Gamma (2 / 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · simp only [Nat.cast_zero, add_zero]
        rw [div_self (Real.Gamma_pos_of_pos (by norm_num)).ne',
          div_self (Real.Gamma_pos_of_pos (by norm_num)).ne']
      · push_cast
        rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by ring,
          show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one,
          Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
        have hsqrt_pos : 0 < Real.sqrt π := Real.sqrt_pos.mpr pi_pos
        rw [div_le_iff₀ hsqrt_pos]
        nlinarith [Real.mul_self_sqrt pi_pos.le, Real.pi_gt_three]
      · have hm := ih m (by omega)
        have hstep1 : Real.Gamma ((1 + ((m + 2 : ℕ) : ℝ)) / 2) / Real.Gamma (1 / 2) =
            ((1 + (m : ℝ)) / 2) * (Real.Gamma ((1 + (m : ℝ)) / 2) / Real.Gamma (1 / 2)) := by
          rw [show (1 + ((m + 2 : ℕ) : ℝ)) / 2 = (1 + (m : ℝ)) / 2 + 1 by push_cast; ring,
            Real.Gamma_add_one (by positivity)]; ring
        have hstep2 : Real.Gamma ((2 + ((m + 2 : ℕ) : ℝ)) / 2) / Real.Gamma (2 / 2) =
            ((2 + (m : ℝ)) / 2) * (Real.Gamma ((2 + (m : ℝ)) / 2) / Real.Gamma (2 / 2)) := by
          rw [show (2 + ((m + 2 : ℕ) : ℝ)) / 2 = (2 + (m : ℝ)) / 2 + 1 by push_cast; ring,
            Real.Gamma_add_one (by positivity)]; ring
        rw [hstep1, hstep2]
        have hnn : 0 ≤ Real.Gamma ((1 + (m : ℝ)) / 2) / Real.Gamma (1 / 2) :=
          div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
            (Real.Gamma_pos_of_pos (by norm_num)).le
        exact mul_le_mul (by linarith) hm hnn (by positivity)
  have hle : ∀ n : ℕ,
      (1 ^ n * (2 : ℝ) ^ ((n : ℝ) / 2) / (n ! : ℝ)) *
          (Real.Gamma ((1 + (n : ℝ)) / 2) / Real.Gamma (1 / 2)) ≤
        (1 ^ n * (2 : ℝ) ^ ((n : ℝ) / 2) / (n ! : ℝ)) *
          (Real.Gamma ((2 + (n : ℝ)) / 2) / Real.Gamma (2 / 2)) :=
    fun n ↦ mul_le_mul_of_nonneg_left (hratio_le n) (by positivity)
  have hlt1 : (1 ^ 1 * (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) / ((1 ! : ℕ) : ℝ)) *
        (Real.Gamma ((1 + ((1 : ℕ) : ℝ)) / 2) / Real.Gamma (1 / 2)) <
      (1 ^ 1 * (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) / ((1 ! : ℕ) : ℝ)) *
        (Real.Gamma ((2 + ((1 : ℕ) : ℝ)) / 2) / Real.Gamma (2 / 2)) := by
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    push_cast
    rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by ring,
      show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr pi_pos)]
    nlinarith [Real.mul_self_sqrt pi_pos.le, Real.pi_gt_three]
  rw [← h1.tsum_eq, ← h2.tsum_eq]
  exact Summable.tsum_lt_tsum hle hlt1 h1.summable h2.summable

/-- Concrete non-vacuity witness at `k = 2` (`d = 2`, `n = 3`, diagonal coordinate `i = 1 : Fin 2`)
for both `a = 1` and `a = -1`, simultaneously instantiating `bartlettDiag_mgf_eq_kummerM`,
`bartlettDiag_mgf_eq_kummerU`, and the diagonal exponential reduction
`Complex.kummerM (3 / 2) (3 / 2) (1 / 2) = Complex.exp (1 / 2)`. -/
theorem witness_chi_mgf_kummer :
    ∫ s, Real.exp s ∂bartlettCoordinateMeasure (p := 2) 3 ⟨(1, 1), le_rfl⟩ =
        (Complex.kummerM 1 (1 / 2) (1 / 2) +
          ((Real.sqrt π / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (1 / 2)).re ∧
      ∫ s, Real.exp (-s) ∂bartlettCoordinateMeasure (p := 2) 3 ⟨(1, 1), le_rfl⟩ =
        (1 / 2 : ℝ) * (Complex.kummerU 1 (1 / 2) (1 / 2)).re ∧
      ∫ s, Real.exp (-s) ∂bartlettCoordinateMeasure (p := 2) 3 ⟨(1, 1), le_rfl⟩ =
        (Complex.kummerM 1 (1 / 2) (1 / 2) -
          ((Real.sqrt π / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (1 / 2)).re ∧
      0 < ∫ s, Real.exp (-s) ∂bartlettCoordinateMeasure (p := 2) 3 ⟨(1, 1), le_rfl⟩ := by
  have hi : (((1 : Fin 2) : ℕ) : ℝ) < 3 := by norm_num
  have h32 : ∀ n : ℕ, (3 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hself : Complex.kummerM (3 / 2 : ℂ) (3 / 2 : ℂ) (1 / 2 : ℂ) = Complex.exp (1 / 2 : ℂ) :=
    Complex.kummerM_self h32 (1 / 2 : ℂ)
  have hgam : Real.Gamma (3 / 2) / Real.Gamma 1 = Real.sqrt π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, Real.Gamma_one]; ring
  have hcoef : Real.sqrt 2 * (Real.sqrt π / 2) = Real.sqrt π / Real.sqrt 2 := by
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [h2]; rw [Real.sq_sqrt two_pos.le]
  have hpos_arg := bartlettDiag_mgf_eq_kummerM (d := 2) (n := 3) (i := 1) hi 1
  have hneg_M := bartlettDiag_mgf_eq_kummerM (d := 2) (n := 3) (i := 1) hi (-1)
  have hneg_U := bartlettDiag_mgf_eq_kummerU (d := 2) (n := 3) (i := 1) hi
    (by norm_num : (-1 : ℝ) < 0)
  simp only [one_mul, neg_one_mul] at hpos_arg hneg_M hneg_U
  have hk_simp : (3 : ℝ) - (((1 : Fin 2) : ℕ) : ℝ) = 2 := by norm_num
  rw [hk_simp] at hpos_arg hneg_M hneg_U
  have hG2 : Real.Gamma 2 = 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpos_arg]
    congr 1
    rw [show (2 : ℝ) / 2 = 1 by norm_num, show (2 + 1 : ℝ) / 2 = 3 / 2 by norm_num,
      show ((1 : ℝ) ^ 2 / 2 : ℝ) = 1 / 2 by norm_num, hgam,
      show Real.sqrt 2 * 1 * (Real.sqrt π / 2) = Real.sqrt π / Real.sqrt 2 by
        linarith [hcoef]]
    push_cast
    rw [hself]
  · rw [hneg_U, hG2]
    norm_num
  · rw [hneg_M]
    congr 1
    rw [show (2 : ℝ) / 2 = 1 by norm_num, show (2 + 1 : ℝ) / 2 = 3 / 2 by norm_num,
      show ((-1 : ℝ) ^ 2 / 2 : ℝ) = 1 / 2 by norm_num, hgam,
      show Real.sqrt 2 * -1 * (Real.sqrt π / 2) = -(Real.sqrt π / Real.sqrt 2) by
        linarith [hcoef]]
    push_cast
    rw [hself]
    ring
  · rw [hneg_U, hG2]
    have hU_pos : 0 < (Complex.kummerU (1 : ℂ) (1 / 2 : ℂ) (1 / 2 : ℂ)).re := by
      simpa using Complex.kummerU_ofReal_re_pos (a := 1) zero_lt_one (1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2)
    norm_num
    linarith

end BartlettCoordinateMGF

end Papers.arxiv_2208_07610
