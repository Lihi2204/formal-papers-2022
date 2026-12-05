module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Generalized
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Exponential-Integral Weights, Pearson Equation, and Real Mellin Transform

This module formalizes Section 1 and the foundational real Mellin transform infrastructure of
Walter Van Assche and Thomas Wolfs, *"Multiple orthogonal polynomials associated with the
exponential integral"* (`arXiv:2211.04858`), proved under standard Lean axioms:

1. **Exponential integral & incomplete Gamma bridge**: defines `expIntegral ν x` on `ℝ`, connects
   it to `Complex.expIntegralTail` and `Real.upperIncompleteGamma`, and establishes positivity,
   recurrence, differentiation, the `ν = 0` evaluation, exponential decay bounds, the Kummer/Gamma
   power-series expansion for `ν ∉ ℕ`, and boundary asymptotics at `0⁺` and `+∞`.
2. **Weight system `(w₁, w₂)` and Section 1 identities**: defines `gammaWeight` and `expIntWeight`,
   computes their Mellin transforms and moments, establishes the Nikishin Stieltjes representation
   for `ν > -1`, the repaired shifted Stieltjes + rational decomposition for `ν = -n + v`, the
   polynomial-dependence identity for `ν ∈ ℤ_{≤ -1}`, the matrix Pearson differential equation,
   linear independence of `(e^{-x}, E_{ν+1}(x))` over `ℝ[X]` when `ν ∉ ℤ_{≤ -1}`, and the
   Stieltjes representation of `x ^ (β - α)` for `0 < α - β < 1`.
3. **Real Mellin transform API & uniqueness**: defines `realMellin` and establishes linearity,
   power shifts, explicit evaluations for `e^{-x}` and `E_{ν+1}(x)`, public bridges to Mathlib's
   `mellin` and `MeasureTheory.mellinMulConv`, multiplicative Mellin convolution, and pointwise
   uniqueness on `(0, ∞)` for continuous functions whose real Mellin transforms agree on `(s₀, ∞)`.

## Main declarations

- `expIntegral`, `expIntegral_def`,
  `expIntegral_eq_re_expIntegralTail`,
  `expIntegral_eq_rpow_mul_upperIncompleteGamma`,
  `expIntegral_pos`, `expIntegral_recurrence`,
  `hasDerivAt_expIntegral`, `expIntegral_zero`,
  `expIntegral_le_exp_neg_div`,
  `hasSum_expIntegral_add_one_sub`,
  `expIntegral_add_one_eq_Gamma_sub_tsum`,
  `tendsto_rpow_mul_expIntegral_atTop`,
  `tendsto_rpow_mul_expIntegral_nhdsGT_zero`.
- `gammaWeight`, `expIntWeight`,
  `integrableOn_rpow_mul_exp_neg`,
  `integral_rpow_mul_exp_neg`,
  `integrableOn_rpow_mul_expIntegral`,
  `integral_rpow_mul_expIntegral`,
  `moment_gammaWeight`, `moment_expIntWeight`,
  `expIntWeight_div_gammaWeight_eq_stieltjes`,
  `expIntWeight_div_gammaWeight_shift`,
  `expIntWeight_ratio_shift_literal_counterexample`,
  `expIntWeight_ratio_neg_nat`,
  `hasDerivAt_mul_gammaWeight`,
  `hasDerivAt_mul_expIntWeight`, `pearsonMatrix`, `pearsonMatrix_def`,
  `deriv_mul_weightVec`,
  `linearIndependent_exp_expIntegral_over_poly`,
  `not_linearIndependent_gammaWeight_expIntWeight_neg_nat`,
  `rpow_sub_eq_stieltjes`.
- `realMellin`, `realMellin_def`,
  `realMellin_congr_Ioi`, `realMellin_add`,
  `realMellin_const_mul`, `realMellin_mul_pow`,
  `realMellin_exp_neg`, `realMellin_expIntegral`,
  `mellinConvergent_ofReal_of_integrableOn`,
  `mellin_ofReal_eq_realMellin`,
  `mellinMulConv_ofReal`, `realMellin_mellinMulConv`,
  `realMellin_mellinMulConv_eq`,
  `eqOn_Ioi_of_realMellin_eq`.

## Source correspondence

Corresponds to `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
- Section 1 (lines 100–105): `expIntegral`, `expIntegral_eq_rpow_mul_upperIncompleteGamma`.
- Section 1 (lines 109–117): `gammaWeight`, `expIntWeight`, `moment_gammaWeight`,
  `moment_expIntWeight`, `linearIndependent_exp_expIntegral_over_poly`,
  `not_linearIndependent_gammaWeight_expIntWeight_neg_nat`.
- Section 1 (lines 120–125): `expIntWeight_div_gammaWeight_eq_stieltjes`,
  `expIntWeight_div_gammaWeight_shift`, `expIntWeight_ratio_neg_nat`.
- Section 1 (lines 126–129): `hasDerivAt_mul_gammaWeight`, `hasDerivAt_mul_expIntWeight`,
  `pearsonMatrix`, `deriv_mul_weightVec`.
- Section 1 (lines 134–136): `rpow_sub_eq_stieltjes`.
- Section 2.1 (lines 158–160, 209–212): `realMellin`, `mellin_ofReal_eq_realMellin`,
  `realMellin_mellinMulConv`, `realMellin_mellinMulConv_eq`, `eqOn_Ioi_of_realMellin_eq`.

## Formalization Notes

In Section 1 (line 123 of `MOP_ExpInt_Rev.tex`), the shifted ratio identity for `ν = -n + v`
(`n ∈ ℕ`, `-1 < v ≤ 0`) omits a prefactor `Γ(n - v)` before the finite rational sum
`∑_{j=0}^{n-1} x^j / Γ(j - v + 1)`. The repaired identity is proved in
`expIntWeight_div_gammaWeight_shift`, and the discrepancy at
`α = 2, n = 2, v = -1 / 2, x = 1` (`ν = -5 / 2`) is proved in
`expIntWeight_ratio_shift_literal_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter MeasureTheory Polynomial Set
open scoped Interval Matrix Nat Topology

/-! ### Exponential Integral and Incomplete Gamma Bridge -/

/-- The real generalized exponential integral
$E_\nu(x) = \int_1^\infty e^{-x t} / t^\nu \, dt$. -/
def expIntegral (ν x : ℝ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), Real.exp (-(x * t)) / t ^ ν

/-- Definitional unfolding of `expIntegral`. -/
theorem expIntegral_def (ν x : ℝ) :
    expIntegral ν x = ∫ t in Ioi (1 : ℝ), Real.exp (-(x * t)) / t ^ ν := by
  rfl

/-- Bridge to `Complex.expIntegralTail`: for `0 < x`, `expIntegral ν x` equals the real part of
`Complex.expIntegralTail (ν : ℂ) x`. -/
theorem expIntegral_eq_re_expIntegralTail (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    expIntegral ν x = (Complex.expIntegralTail (ν : ℂ) x).re := by
  rw [expIntegral_def, Complex.expIntegralTail_ofReal_re ν hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [Real.rpow_neg ht0.le, div_eq_mul_inv, mul_comm]

/-- Relation with the upper incomplete Gamma function: for `0 < x`,
$E_\nu(x) = x^{\nu - 1} \Gamma(-\nu + 1, x)$. -/
theorem expIntegral_eq_rpow_mul_upperIncompleteGamma (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    expIntegral ν x = x ^ (ν - 1) * Real.upperIncompleteGamma (-ν + 1) x := by
  have h := Real.integral_Ioi_one_rpow_mul_exp_neg_mul (-ν + 1) hx
  rw [Real.scaledUpperGamma_def, show -(-ν + 1) = ν - 1 by ring] at h
  rw [expIntegral_def, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [show -ν + 1 - 1 = -ν by ring, Real.rpow_neg ht0.le, div_eq_mul_inv, mul_comm]

/-- Strict positivity `0 < expIntegral ν x` for every real order `ν` and `0 < x`. -/
theorem expIntegral_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < expIntegral ν x := by
  rw [expIntegral_eq_re_expIntegralTail ν hx]
  exact Complex.expIntegralTail_ofReal_re_pos ν hx

/-- Recurrence relation `ν * E_{ν+1}(x) + x * E_ν(x) = e^{-x}` for every `ν : ℝ` and `0 < x`. -/
theorem expIntegral_recurrence (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ν * expIntegral (ν + 1) x + x * expIntegral ν x = Real.exp (-x) := by
  have h := congr_arg Complex.re (Complex.expIntegralTail_recurrence (ν : ℂ) hx)
  simp only [Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re] at h
  rw [expIntegral_eq_re_expIntegralTail (ν + 1) hx, expIntegral_eq_re_expIntegralTail ν hx]
  exact h

/-- Derivative of `expIntegral ν` with respect to `x > 0`:
$\frac{d}{dx} E_\nu(x) = -E_{\nu - 1}(x)$. -/
theorem hasDerivAt_expIntegral (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (expIntegral ν) (-expIntegral (ν - 1) x) x := by
  have hC := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Complex.hasDerivAt_expIntegralTail_arg (ν : ℂ) hx))
  have hval : Complex.reCLM (-Complex.expIntegralTail ((ν : ℂ) - 1) x) =
      -expIntegral (ν - 1) x := by
    change (-(Complex.expIntegralTail ((ν : ℂ) - 1) x)).re = -expIntegral (ν - 1) x
    rw [Complex.neg_re, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      expIntegral_eq_re_expIntegralTail (ν - 1) hx]
  rw [hval] at hC
  refine hC.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact expIntegral_eq_re_expIntegralTail ν hy

/-- Exact evaluation at order `0`: `E_0(x) = e^{-x} / x` for `0 < x`. -/
theorem expIntegral_zero {x : ℝ} (hx : 0 < x) : expIntegral 0 x = Real.exp (-x) / x := by
  have h := expIntegral_recurrence 0 hx
  rw [zero_mul, zero_add] at h
  exact eq_div_of_mul_eq hx.ne' (by linarith)

/-- Exponential upper bound `E_ν(x) ≤ e^{-x} / x` for `0 ≤ ν` and `0 < x`. -/
theorem expIntegral_le_exp_neg_div {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    expIntegral ν x ≤ Real.exp (-x) / x := by
  have h := Complex.norm_expIntegralTail_le_of_nonneg (z := (ν : ℂ)) (by simpa using hν) hx
  rw [expIntegral_eq_re_expIntegralTail ν hx]
  exact (Complex.re_le_norm _).trans h

private lemma complex_ascPochhammer_div_succ {u : ℂ} (hu : ∀ k : ℕ, u + (k : ℂ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval u / (ascPochhammer ℂ n).eval (u + 1) = u / (u + (n : ℂ)) := by
  induction n with
  | zero => simp [div_self (show u ≠ 0 by simpa using hu 0)]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih,
      show u + 1 + (m : ℂ) = u + ((m + 1 : ℕ) : ℂ) by push_cast; ring]
    field_simp [hu m, hu (m + 1)]

/-- Power-series expansion for `E_{ν + 1}(x)` (`HasSum` form): for `0 < x` and `ν ∉ ℕ`,
$\sum_{k=0}^\infty \frac{(-x)^k}{k!(k - \nu)} = \Gamma(-\nu) x^\nu - E_{\nu + 1}(x)$. -/
theorem hasSum_expIntegral_add_one_sub {ν x : ℝ} (hν : ∀ k : ℕ, ν ≠ (k : ℝ)) (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ (-x) ^ k / ((k ! : ℝ) * ((k : ℝ) - ν)))
      (Real.Gamma (-ν) * x ^ ν - expIntegral (ν + 1) x) := by
  have hz : ∀ k : ℕ, (1 : ℂ) - ((ν + 1 : ℝ) : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congr_arg Complex.re hk
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.neg_re,
      Complex.natCast_re] at hre
    exact hν k (by linarith)
  have h1 : (1 : ℂ) - ((ν + 1 : ℝ) : ℂ) = -(ν : ℂ) := by push_cast; ring
  have h2 : (2 : ℂ) - ((ν + 1 : ℝ) : ℂ) = -(ν : ℂ) + 1 := by push_cast; ring
  have hu : ∀ k : ℕ, (-(ν : ℂ)) + (k : ℂ) ≠ 0 := fun k hk ↦ by
    rw [← h1] at hk
    exact hz k (by linear_combination hk)
  have hν0 : -(ν : ℂ) ≠ 0 := by simpa using hu 0
  have hb : ∀ n : ℕ, (2 - ((ν + 1 : ℝ) : ℂ)) + (n : ℂ) ≠ 0 := fun n hn ↦ by
    rw [h2] at hn
    exact hu (n + 1) (by push_cast; linear_combination hn)
  have hEq := Complex.expIntegralTail_eq_Gamma_sub_kummerM hz hx
  have hsumC : HasSum
      (fun k : ℕ ↦ (-(x : ℂ)) ^ k / ((k ! : ℂ) * ((k : ℂ) - (ν : ℂ))))
      ((1 / (1 - ((ν + 1 : ℝ) : ℂ))) *
        Complex.kummerM (1 - ((ν + 1 : ℝ) : ℂ)) (2 - ((ν + 1 : ℝ) : ℂ)) (-(x : ℂ))) := by
    have hkm := (Complex.hasSum_kummerM (1 - ((ν + 1 : ℝ) : ℂ)) hb (-(x : ℂ))).mul_left
      (1 / (1 - ((ν + 1 : ℝ) : ℂ)))
    refine hkm.congr_fun fun k ↦ ?_
    have hrat := complex_ascPochhammer_div_succ hu k
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hden : (k : ℂ) - (ν : ℂ) ≠ 0 := by
      simpa [show (k : ℂ) - (ν : ℂ) = -(ν : ℂ) + (k : ℂ) by ring] using hu k
    have hdiv : (ascPochhammer ℂ k).eval (-(ν : ℂ)) /
        ((ascPochhammer ℂ k).eval (-(ν : ℂ) + 1) * (k ! : ℂ)) =
        (-(ν : ℂ)) / (((k : ℂ) - (ν : ℂ)) * (k ! : ℂ)) := by
      rw [← div_div, hrat, div_div, show -(ν : ℂ) + (k : ℂ) = (k : ℂ) - (ν : ℂ) by ring]
    rw [h1, h2, hdiv]
    have hν_ne : (ν : ℂ) ≠ 0 := neg_ne_zero.mp hν0
    field_simp [hν0, hν_ne, hk_ne, hden]
  have hsum_re : HasSum
      (fun k : ℕ ↦ ((-(x : ℂ)) ^ k / ((k ! : ℂ) * ((k : ℂ) - (ν : ℂ)))).re)
      ((1 / (1 - ((ν + 1 : ℝ) : ℂ))) *
        Complex.kummerM (1 - ((ν + 1 : ℝ) : ℂ)) (2 - ((ν + 1 : ℝ) : ℂ)) (-(x : ℂ))).re :=
    Complex.reCLM.hasSum hsumC
  have hrhs : ((1 / (1 - ((ν + 1 : ℝ) : ℂ))) *
      Complex.kummerM (1 - ((ν + 1 : ℝ) : ℂ)) (2 - ((ν + 1 : ℝ) : ℂ)) (-(x : ℂ))).re =
      Real.Gamma (-ν) * x ^ ν - expIntegral (ν + 1) x := by
    have hsub : (1 / (1 - ((ν + 1 : ℝ) : ℂ))) *
        Complex.kummerM (1 - ((ν + 1 : ℝ) : ℂ)) (2 - ((ν + 1 : ℝ) : ℂ)) (-(x : ℂ)) =
        Complex.Gamma (1 - ((ν + 1 : ℝ) : ℂ)) * (x : ℂ) ^ (((ν + 1 : ℝ) : ℂ) - 1) -
          Complex.expIntegralTail ((ν + 1 : ℝ) : ℂ) x := by
      rw [hEq]; ring
    rw [hsub, Complex.sub_re, expIntegral_eq_re_expIntegralTail (ν + 1) hx]
    congr 1
    rw [show (1 : ℂ) - ((ν + 1 : ℝ) : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring,
      show ((ν + 1 : ℝ) : ℂ) - 1 = (ν : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs] at hsum_re
  refine hsum_re.congr_fun fun k ↦ ?_
  have hcast : (-(x : ℂ)) ^ k / ((k ! : ℂ) * ((k : ℂ) - (ν : ℂ))) =
      (((-x) ^ k / ((k ! : ℝ) * ((k : ℝ) - ν)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Power-series representation of `E_{ν + 1}(x)` for `0 < x` and `ν ∉ ℕ`:
$E_{\nu + 1}(x) = \Gamma(-\nu) x^\nu - \sum_{k=0}^\infty \frac{(-x)^k}{k!(k - \nu)}$. -/
theorem expIntegral_add_one_eq_Gamma_sub_tsum {ν x : ℝ} (hν : ∀ k : ℕ, ν ≠ (k : ℝ))
    (hx : 0 < x) :
    expIntegral (ν + 1) x =
      Real.Gamma (-ν) * x ^ ν - ∑' k : ℕ, (-x) ^ k / ((k ! : ℝ) * ((k : ℝ) - ν)) := by
  have h := (hasSum_expIntegral_add_one_sub hν hx).tsum_eq
  linarith

/-- Rapid decay at `+∞`: `x ^ p * E_ν(x) → 0` as `x → +∞` for all `ν, p : ℝ`. -/
theorem tendsto_rpow_mul_expIntegral_atTop (ν p : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ p * expIntegral ν x) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := Complex.exists_norm_expIntegralTail_le ν zero_lt_one
  refine squeeze_zero_norm' ?_
    (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1 / 2) (by norm_num)).const_mul C).trans
      (by simp))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 p),
    abs_of_pos (expIntegral_pos ν hx0), expIntegral_eq_re_expIntegralTail ν hx0]
  have hbound : (Complex.expIntegralTail (ν : ℂ) x).re ≤ C * Real.exp (-x / 2) :=
    (Complex.re_le_norm _).trans (hC (ν : ℂ) le_rfl x hx)
  calc x ^ p * (Complex.expIntegralTail (ν : ℂ) x).re
    _ ≤ x ^ p * (C * Real.exp (-x / 2)) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hx0.le p)
    _ = C * (x ^ p * Real.exp (-(1 / 2) * x)) := by ring_nf

private lemma tendsto_rpow_mul_expIntegral_nhdsGT_zero_of_lt_one {ν p : ℝ} (hν : ν < 1)
    (hpν : 1 - ν < p) :
    Tendsto (fun x : ℝ ↦ x ^ p * expIntegral ν x) (𝓝[>] 0) (𝓝 0) := by
  have hpos : 0 < -ν + 1 := by linarith
  have hexp : 0 < p + ν - 1 := by linarith
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (p + ν - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ x ^ (p + ν - 1)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hexp.le
    simpa [Real.zero_rpow hexp.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun x : ℝ ↦ x ^ (p + ν - 1) * Real.upperIncompleteGamma (-ν + 1) x)
      (𝓝[>] 0) (𝓝 (0 * Real.upperIncompleteGamma (-ν + 1) 0)) :=
    hpow.mul ((Real.continuous_upperIncompleteGamma hpos).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [expIntegral_eq_rpow_mul_upperIncompleteGamma ν hx, ← mul_assoc, ← Real.rpow_add hx]
  congr 2; ring

/-- Boundary decay at `0⁺`: `x ^ p * E_ν(x) → 0` as `x → 0⁺` whenever `0 < p` and `1 - ν < p`. -/
theorem tendsto_rpow_mul_expIntegral_nhdsGT_zero {ν p : ℝ} (hp : 0 < p) (hpν : 1 - ν < p) :
    Tendsto (fun x : ℝ ↦ x ^ p * expIntegral ν x) (𝓝[>] 0) (𝓝 0) := by
  by_cases hν : ν < 1
  · exact tendsto_rpow_mul_expIntegral_nhdsGT_zero_of_lt_one hν hpν
  · push Not at hν
    let ν₀ : ℝ := 1 - p / 2
    have hmaj : Tendsto (fun x : ℝ ↦ x ^ p * expIntegral ν₀ x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_rpow_mul_expIntegral_nhdsGT_zero_of_lt_one (by dsimp [ν₀]; linarith)
        (by dsimp [ν₀]; linarith)
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_nonneg (Real.rpow_nonneg hx.le p) (expIntegral_pos ν hx).le
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.le p)
      rw [expIntegral_eq_re_expIntegralTail ν hx, expIntegral_eq_re_expIntegralTail ν₀ hx]
      exact (Complex.strictAnti_expIntegralTail_ofReal_re hx).antitone (by dsimp [ν₀]; linarith)

/-! ### Weight System `(w₁, w₂)`, Moments, and Stieltjes Representations -/

/-- The gamma weight $w_1(x) = x^\alpha e^{-x}$. -/
def gammaWeight (α x : ℝ) : ℝ :=
  x ^ α * Real.exp (-x)

/-- Definitional unfolding of `gammaWeight`. -/
theorem gammaWeight_def (α x : ℝ) : gammaWeight α x = x ^ α * Real.exp (-x) := by
  rfl

/-- The exponential-integral weight $w_2(x) = x^\alpha E_{\nu + 1}(x)$. -/
def expIntWeight (α ν x : ℝ) : ℝ :=
  x ^ α * expIntegral (ν + 1) x

/-- Definitional unfolding of `expIntWeight`. -/
theorem expIntWeight_def (α ν x : ℝ) : expIntWeight α ν x = x ^ α * expIntegral (ν + 1) x := by
  rfl

/-- Integrability of `x ↦ x ^ (s - 1) * exp (-x)` on `(0, ∞)` for `0 < s`. -/
theorem integrableOn_rpow_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * Real.exp (-x)) (Ioi 0) :=
  Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hs le_rfl

/-- Gamma integral evaluation `∫ x in (0, ∞), x ^ (s - 1) * exp (-x) = Γ(s)` for `0 < s`. -/
theorem integral_rpow_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-x) = Real.Gamma s := by
  rw [Real.Gamma_eq_integral hs]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

private lemma expIntegral_prod_integrable {ν s : ℝ} (hs : 0 < s) (hsν : 0 < s + ν) :
    Integrable
      (fun p : ℝ × ℝ ↦ p.1 ^ (s - 1) * (Real.exp (-(p.1 * p.2)) / p.2 ^ (ν + 1)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 ^ (s - 1) * (Real.exp (-(p.1 * p.2)) / p.2 ^ (ν + 1)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    refine ((continuousOn_fst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) _).rpow_const
      fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (1 : ℝ)) ↦ Or.inl hp.1.ne').mul ?_
    exact (Real.continuous_exp.comp (continuous_fst.mul continuous_snd).neg).continuousOn.div
      ((continuousOn_snd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) _).rpow_const
        fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (1 : ℝ)) ↦ Or.inl (zero_lt_one.trans hp.2).ne')
      fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (1 : ℝ)) ↦
        (Real.rpow_pos_of_pos (zero_lt_one.trans hp.2) _).ne'
  rw [integrable_prod_iff' hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hint : IntegrableOn
        (fun x : ℝ ↦ x ^ (s - 1) * Real.exp (-(t * x)) / t ^ (ν + 1)) (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs ht0 le_rfl).div_const (t ^ (ν + 1))
    refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [mul_comm t x, mul_div_assoc]
  · have hint_outer : IntegrableOn (fun t : ℝ ↦ Real.Gamma s * t ^ (-(s + ν + 1))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (Real.Gamma s)
    refine hint_outer.congr_fun (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hnn : ∀ x ∈ Ioi (0 : ℝ),
        ‖x ^ (s - 1) * (Real.exp (-(x * t)) / t ^ (ν + 1))‖ =
          (x ^ (s - 1) * Real.exp (-(t * x))) / t ^ (ν + 1) := fun x (hx : 0 < x) ↦ by
      rw [Real.norm_of_nonneg (by positivity), mul_comm x t, mul_div_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hnn, integral_div,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hs ht0]
    dsimp only
    rw [mul_comm (t ^ (-s)), mul_div_assoc, ← Real.rpow_sub ht0]
    congr 2; ring

/-- Integrability of `x ↦ x ^ (s - 1) * E_{ν + 1}(x)` on `(0, ∞)` whenever `0 < s` and
`0 < s + ν`. -/
theorem integrableOn_rpow_mul_expIntegral {ν s : ℝ} (hs : 0 < s) (hsν : 0 < s + ν) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * expIntegral (ν + 1) x) (Ioi 0) := by
  have hprod : IntegrableOn
      (fun x : ℝ ↦ ∫ t in Ioi (1 : ℝ), x ^ (s - 1) * (Real.exp (-(x * t)) / t ^ (ν + 1)))
      (Ioi 0) :=
    (expIntegral_prod_integrable hs hsν).integral_prod_left
  refine hprod.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [expIntegral_def, integral_const_mul]

/-- Mellin transform of the exponential integral: for `0 < s` and `0 < s + ν`,
$\int_0^\infty x^{s - 1} E_{\nu + 1}(x) \, dx = \Gamma(s) / (s + \nu)$. -/
theorem integral_rpow_mul_expIntegral {ν s : ℝ} (hs : 0 < s) (hsν : 0 < s + ν) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * expIntegral (ν + 1) x = Real.Gamma s / (s + ν) := by
  have hprod := expIntegral_prod_integrable hs hsν
  calc ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * expIntegral (ν + 1) x
    _ = ∫ x in Ioi (0 : ℝ), ∫ t in Ioi (1 : ℝ),
          x ^ (s - 1) * (Real.exp (-(x * t)) / t ^ (ν + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [expIntegral_def, integral_const_mul]
    _ = ∫ t in Ioi (1 : ℝ), ∫ x in Ioi (0 : ℝ),
          x ^ (s - 1) * (Real.exp (-(x * t)) / t ^ (ν + 1)) := integral_integral_swap hprod
    _ = ∫ t in Ioi (1 : ℝ), Real.Gamma s * t ^ (-(s + ν + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hrew : ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * (Real.exp (-(x * t)) / t ^ (ν + 1)) =
          (∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-(t * x))) / t ^ (ν + 1) := by
        rw [← integral_div]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          rw [mul_comm x t, mul_div_assoc]
      rw [hrew, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hs ht0, mul_comm (t ^ (-s)),
        mul_div_assoc, ← Real.rpow_sub ht0]
      congr 2; ring
    _ = Real.Gamma s / (s + ν) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
        Real.one_rpow, show -(s + ν + 1) + 1 = -(s + ν) by ring]
      field_simp [hsν.ne']

/-- Exact moments of the gamma weight $w_1(x) = x^\alpha e^{-x}$ for `-1 < α`:
$\int_0^\infty x^k w_1(x) \, dx = \Gamma(k + \alpha + 1)$. -/
theorem moment_gammaWeight {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * gammaWeight α x = Real.Gamma ((k : ℝ) + α + 1) := by
  have hs : 0 < (k : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← integral_rpow_mul_exp_neg hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [gammaWeight_def, ← mul_assoc, ← Real.rpow_natCast x k, ← Real.rpow_add hx]
  congr 2; ring

/-- Exact moments of the exponential-integral weight $w_2(x) = x^\alpha E_{\nu + 1}(x)$ for
`-1 < α` and `-1 < α + ν`:
$\int_0^\infty x^k w_2(x) \, dx = \Gamma(k + \alpha + 1) / (k + \alpha + \nu + 1)$. -/
theorem moment_expIntWeight {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * expIntWeight α ν x =
      Real.Gamma ((k : ℝ) + α + 1) / ((k : ℝ) + α + ν + 1) := by
  have hs : 0 < (k : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsν : 0 < ((k : ℝ) + α + 1) + ν := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := integral_rpow_mul_expIntegral hs hsν
  rw [show ((k : ℝ) + α + 1) + ν = (k : ℝ) + α + ν + 1 by ring] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [expIntWeight_def, ← mul_assoc, ← Real.rpow_natCast x k, ← Real.rpow_add hx]
  congr 2; ring

private lemma integral_Ioi_comp_add_one (g : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), g (s + 1) = ∫ t in Ioi (1 : ℝ), g t := by
  have hind : (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ g (x + 1)) =
      fun x : ℝ ↦ (Ioi (1 : ℝ)).indicator g (x + 1) := by
    ext x
    by_cases hx : (0 : ℝ) < x
    · rw [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 (by linarith))]
    · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
        indicator_of_notMem (show x + 1 ∉ Ioi (1 : ℝ) by simp; linarith)]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, hind]
  exact integral_add_right_eq_self ((Ioi (1 : ℝ)).indicator g) 1

/-- Nikishin Stieltjes representation (Section 1): for `-1 < ν` and `0 < x`,
$w_2(x) / w_1(x) = \Gamma(\nu + 1)^{-1} \int_{-\infty}^0 \frac{(-t)^\nu e^t}{x - t} \, dt$. -/
theorem expIntWeight_div_gammaWeight_eq_stieltjes {α ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    expIntWeight α ν x / gammaWeight α x =
      (Real.Gamma (ν + 1))⁻¹ * ∫ t in Iio (0 : ℝ), (-t) ^ ν * Real.exp t / (x - t) := by
  have hν1 : 0 < ν + 1 := by linarith
  have hGpos : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos hν1
  have hxa : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx α).ne'
  have hLHS : expIntWeight α ν x / gammaWeight α x = Real.exp x * expIntegral (ν + 1) x := by
    rw [expIntWeight_def, gammaWeight_def, mul_div_mul_left _ _ hxa, div_eq_mul_inv,
      ← Real.exp_neg, neg_neg, mul_comm]
  rw [hLHS]
  have hneg : ∫ t in Iio (0 : ℝ), (-t) ^ ν * Real.exp t / (x - t) =
      ∫ u in Ioi (0 : ℝ), u ^ ν * Real.exp (-u) / (x + u) := by
    rw [← integral_Iic_eq_integral_Iio, ← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [sub_neg_eq_add]
  rw [hneg]
  have hinner_eq : ∀ u ∈ Ioi (0 : ℝ),
      ∫ s in Ioi (0 : ℝ), u ^ ν * Real.exp (-u) * Real.exp (-(x + u) * s) =
        u ^ ν * Real.exp (-u) / (x + u) := fun u (hu : 0 < u) ↦ by
    have hxu : 0 < x + u := add_pos hx hu
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hxu) 0,
      mul_zero, Real.exp_zero]
    field_simp [hxu.ne']
  have hprod : Integrable
      (fun p : ℝ × ℝ ↦ p.1 ^ ν * Real.exp (-p.1) * Real.exp (-(x + p.1) * p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ p.1 ^ ν * Real.exp (-p.1) * Real.exp (-(x + p.1) * p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      refine (((continuousOn_fst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) _).rpow_const
        fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ Or.inl hp.1.ne').mul
        (Real.continuous_exp.comp continuous_fst.neg).continuousOn).mul
        (Real.continuous_exp.comp
          ((continuous_const.add continuous_fst).neg.mul continuous_snd)).continuousOn
    rw [integrable_prod_iff hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos hx hu)) 0).const_mul _
    · have hint_u : IntegrableOn (fun u : ℝ ↦ (u ^ ν * Real.exp (-u)) / x) (Ioi 0) :=
        ((integrableOn_rpow_mul_exp_neg hν1).congr_fun
          (fun _ _ ↦ by simp only [add_sub_cancel_right]) measurableSet_Ioi).div_const x
      have hcont_fn : ContinuousOn (fun u : ℝ ↦ u ^ ν * Real.exp (-u) / (x + u)) (Ioi 0) :=
        ((continuousOn_id.rpow_const fun u (hu : 0 < u) ↦ Or.inl hu.ne').mul
          (Real.continuous_exp.comp continuous_neg).continuousOn).div
          (continuous_const.add continuous_id).continuousOn
          fun u (hu : 0 < u) ↦ (add_pos hx hu).ne'
      have hint_div : IntegrableOn (fun u : ℝ ↦ u ^ ν * Real.exp (-u) / (x + u)) (Ioi 0) := by
        refine hint_u.mono' (hcont_fn.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left (by positivity) hx (by linarith)
      refine hint_div.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      have hnn : ∀ s ∈ Ioi (0 : ℝ),
          ‖u ^ ν * Real.exp (-u) * Real.exp (-(x + u) * s)‖ =
            u ^ ν * Real.exp (-u) * Real.exp (-(x + u) * s) := fun s _ ↦
        Real.norm_of_nonneg (by positivity)
      rw [setIntegral_congr_fun measurableSet_Ioi hnn, hinner_eq u hu]
  have hFub : ∫ u in Ioi (0 : ℝ), u ^ ν * Real.exp (-u) / (x + u) =
      Real.Gamma (ν + 1) * (Real.exp x * expIntegral (ν + 1) x) := by
    calc ∫ u in Ioi (0 : ℝ), u ^ ν * Real.exp (-u) / (x + u)
      _ = ∫ u in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
            u ^ ν * Real.exp (-u) * Real.exp (-(x + u) * s) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (hinner_eq u hu).symm
      _ = ∫ s in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
            u ^ ν * Real.exp (-u) * Real.exp (-(x + u) * s) := integral_integral_swap hprod
      _ = ∫ s in Ioi (0 : ℝ), Real.Gamma (ν + 1) *
            (Real.exp (-(x * s)) / (s + 1) ^ (ν + 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        have hs1 : 0 < s + 1 := by linarith
        have hrew : ∫ u in Ioi (0 : ℝ), u ^ ν * Real.exp (-u) * Real.exp (-(x + u) * s) =
            Real.exp (-(x * s)) *
              ∫ u in Ioi (0 : ℝ), u ^ ((ν + 1) - 1) * Real.exp (-((s + 1) * u)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          rw [add_sub_cancel_right]
          have hexp : Real.exp (-u) * Real.exp (-(x + u) * s) =
              Real.exp (-(x * s)) * Real.exp (-((s + 1) * u)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc u ^ ν * Real.exp (-u) * Real.exp (-(x + u) * s)
            _ = u ^ ν * (Real.exp (-u) * Real.exp (-(x + u) * s)) := mul_assoc _ _ _
            _ = u ^ ν * (Real.exp (-(x * s)) * Real.exp (-((s + 1) * u))) := by rw [hexp]
            _ = Real.exp (-(x * s)) * (u ^ ν * Real.exp (-((s + 1) * u))) := by ring
        rw [hrew, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hν1 hs1,
          Real.rpow_neg hs1.le, div_eq_mul_inv]
        ring
      _ = Real.Gamma (ν + 1) * ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) / (s + 1) ^ (ν + 1) :=
        integral_const_mul _ _
      _ = Real.Gamma (ν + 1) * (Real.exp x * expIntegral (ν + 1) x) := by
        congr 1
        have hshift : ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) / (s + 1) ^ (ν + 1) =
            ∫ t in Ioi (1 : ℝ), Real.exp x * (Real.exp (-(x * t)) / t ^ (ν + 1)) := by
          rw [← integral_Ioi_comp_add_one
            (fun t : ℝ ↦ Real.exp x * (Real.exp (-(x * t)) / t ^ (ν + 1)))]
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          have hexp : Real.exp x * Real.exp (-(x * (s + 1))) = Real.exp (-(x * s)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← mul_div_assoc, hexp]
        rw [hshift, integral_const_mul, expIntegral_def]
  rw [hFub, inv_mul_cancel_left₀ hGpos.ne']

/-- Repaired shifted ratio identity (Section 1, line 123): for `n : ℕ`, `-1 < v ≤ 0`, and `0 < x`,
$$\frac{w_2(x)}{w_1(x)} = \frac{(-v)_n}{x^n} e^x E_{v + 1}(x) +
  \frac{\Gamma(n - v)}{x^n} \sum_{j = 0}^{n - 1} \frac{x^j}{\Gamma(j - v + 1)}$$
where `w₂` has parameter `ν = -n + v`. Compared to line 123 of `MOP_ExpInt_Rev.tex`, the finite
rational sum carries the missing factor `Γ(n - v)`. -/
theorem expIntWeight_div_gammaWeight_shift (α : ℝ) (n : ℕ) {v x : ℝ} (hv1 : -1 < v) (hv2 : v ≤ 0)
    (hx : 0 < x) :
    expIntWeight α (-(n : ℝ) + v) x / gammaWeight α x =
      ((ascPochhammer ℝ n).eval (-v) / x ^ n) * (Real.exp x * expIntegral (v + 1) x) +
        (Real.Gamma ((n : ℝ) - v) / x ^ n) *
          ∑ j ∈ Finset.range n, x ^ j / Real.Gamma ((j : ℝ) - v + 1) := by
  have hxa : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx α).ne'
  have hLHS : expIntWeight α (-(n : ℝ) + v) x / gammaWeight α x =
      Real.exp x * expIntegral (-(n : ℝ) + v + 1) x := by
    rw [expIntWeight_def, gammaWeight_def, mul_div_mul_left _ _ hxa, div_eq_mul_inv,
      ← Real.exp_neg, neg_neg, mul_comm]
  rw [hLHS]
  suffices hcore : ∀ m : ℕ,
      Real.exp x * expIntegral (-(m : ℝ) + v + 1) x =
        ((ascPochhammer ℝ m).eval (-v) / x ^ m) * (Real.exp x * expIntegral (v + 1) x) +
          (Real.Gamma ((m : ℝ) - v) / x ^ m) *
            ∑ j ∈ Finset.range m, x ^ j / Real.Gamma ((j : ℝ) - v + 1) from hcore n
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := expIntegral_recurrence (-((m + 1 : ℕ) : ℝ) + v + 1) hx
    have hstep : (-((m + 1 : ℕ) : ℝ) + v + 1) + 1 = -(m : ℝ) + v + 1 := by push_cast; ring
    rw [hstep] at hrec
    have hexp_eq : Real.exp x * expIntegral (-((m + 1 : ℕ) : ℝ) + v + 1) x =
        x⁻¹ * (1 + ((m : ℝ) - v) * (Real.exp x * expIntegral (-(m : ℝ) + v + 1) x)) := by
      have h1 : x * (Real.exp x * expIntegral (-((m + 1 : ℕ) : ℝ) + v + 1) x) =
          1 + ((m : ℝ) - v) * (Real.exp x * expIntegral (-(m : ℝ) + v + 1) x) := by
        have hmul := congr_arg (Real.exp x * ·) hrec
        rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        push_cast at hmul ⊢
        linarith
      rw [← h1, inv_mul_cancel_left₀ hx.ne']
    rw [hexp_eq, ih, Finset.sum_range_succ, ascPochhammer_succ_eval]
    by_cases hmv : (m : ℝ) - v = 0
    · have hm0 : m = 0 := by exact_mod_cast (show (m : ℝ) = 0 by linarith)
      subst hm0
      have hv0 : v = 0 := by linarith
      subst hv0
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, sub_zero, neg_zero, ascPochhammer_zero,
        eval_one, mul_zero, zero_mul, add_zero, Finset.range_zero, Finset.sum_empty, pow_zero,
        pow_one, Real.Gamma_one, div_one, zero_div, mul_one, one_div]
    · have hGm_pos : 0 < (m : ℝ) - v + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hG_pos : 0 < (m : ℝ) - v :=
        lt_of_le_of_ne (by linarith [Nat.cast_nonneg (α := ℝ) m]) (Ne.symm hmv)
      have hG_ne : Real.Gamma ((m : ℝ) - v) ≠ 0 := (Real.Gamma_pos_of_pos hG_pos).ne'
      have hG_add : Real.Gamma ((m : ℝ) - v + 1) = ((m : ℝ) - v) * Real.Gamma ((m : ℝ) - v) :=
        Real.Gamma_add_one hmv
      have hG_succ' : Real.Gamma (((m + 1 : ℕ) : ℝ) - v) =
          Real.Gamma ((m : ℝ) - v + 1) := by
        congr 1; push_cast; ring
      rw [hG_succ', hG_add, pow_succ]
      have hxpow : x ^ m ≠ 0 := pow_ne_zero m hx.ne'
      field_simp [hx.ne', hxpow, hG_ne, hmv]
      ring

/-- Disproof of the literal unscaled sum in line 123 of `MOP_ExpInt_Rev.tex` under all Section 1
standing assumptions (`α = 2, n = 2, v = -1 / 2, x = 1`, so `ν = -5 / 2 ∉ ℤ_{≤ -1}`, `-1 < α`,
and `-1 < α + ν = -1 / 2`). -/
theorem expIntWeight_ratio_shift_literal_counterexample :
    ∃ α v x : ℝ, ∃ n : ℕ, -1 < α ∧ -1 < α + (-(n : ℝ) + v) ∧
      (∀ k : ℕ, -(n : ℝ) + v ≠ -((k + 1 : ℕ) : ℝ)) ∧
      1 ≤ n ∧ -1 < v ∧ v ≤ 0 ∧ 0 < x ∧
      expIntWeight α (-(n : ℝ) + v) x / gammaWeight α x ≠
        ((ascPochhammer ℝ n).eval (-v) / x ^ n) * (Real.exp x * expIntegral (v + 1) x) +
          ((1 : ℝ) / x ^ n) *
            ∑ j ∈ Finset.range n, x ^ j / Real.Gamma ((j : ℝ) - v + 1) := by
  refine ⟨2, -1 / 2, 1, 2, by norm_num, by norm_num, ?_, by decide, by norm_num, by norm_num,
    zero_lt_one, ?_⟩
  · intro k hk
    have : -(2 : ℝ) + (-1 / 2 : ℝ) = -((k : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hk
    have hk_lt : (k : ℝ) < 2 := by linarith
    have hk_gt : (1 : ℝ) < (k : ℝ) := by linarith
    have hk1 : 1 < k := by exact_mod_cast hk_gt
    have hk2 : k < 2 := by exact_mod_cast hk_lt
    omega
  · have hshift := expIntWeight_div_gammaWeight_shift (2 : ℝ) 2
      (v := (-1 / 2 : ℝ)) (x := 1) (by norm_num) (by norm_num) zero_lt_one
    rw [hshift]
    have hG32 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG52 : Real.Gamma ((5 : ℝ) / 2) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) := by
      rw [show (5 : ℝ) / 2 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG12 : Real.Gamma (1 / 2 : ℝ) = √Real.pi := Real.Gamma_one_half_eq
    have hpi : (3 : ℝ) < Real.pi := by
      have hsin := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
      rw [Real.sin_pi_div_six] at hsin
      linarith
    have hsqrt_gt : (4 / 3 : ℝ) < √Real.pi := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hG52_gt1 : 1 < Real.Gamma (5 / 2 : ℝ) := by
      rw [hG52, hG32, hG12]
      linarith
    have hsum_pos : 0 < ∑ j ∈ Finset.range 2,
        (1 : ℝ) ^ j / Real.Gamma ((j : ℝ) - (-1 / 2 : ℝ) + 1) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.cast_zero, Nat.cast_one, one_pow]
      have harg0 : (0 : ℝ) - (-1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
      have harg1 : (1 : ℝ) - (-1 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
      rw [harg0, harg1]
      positivity
    have hG_arg : ((2 : ℕ) : ℝ) - (-1 / 2 : ℝ) = 5 / 2 := by norm_num
    intro heq
    have hcancel : (Real.Gamma (((2 : ℕ) : ℝ) - (-1 / 2 : ℝ)) / (1 : ℝ) ^ 2) *
        ∑ j ∈ Finset.range 2, (1 : ℝ) ^ j / Real.Gamma ((j : ℝ) - (-1 / 2 : ℝ) + 1) =
        ((1 : ℝ) / (1 : ℝ) ^ 2) *
          ∑ j ∈ Finset.range 2, (1 : ℝ) ^ j / Real.Gamma ((j : ℝ) - (-1 / 2 : ℝ) + 1) := by
      linarith
    rw [hG_arg, one_pow, div_one, div_one] at hcancel
    have hdiff : (Real.Gamma (5 / 2 : ℝ) - 1) *
        ∑ j ∈ Finset.range 2, (1 : ℝ) ^ j / Real.Gamma ((j : ℝ) - (-1 / 2 : ℝ) + 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hdiff with hzero | hzero
    · linarith
    · linarith

/-- Polynomial-times-exponential reduction for negative integer orders `ν = -n` (`n ≥ 1`):
$x^n E_{-n + 1}(x) = e^{-x} (n - 1)! \sum_{j = 0}^{n - 1} x^j / j!$. -/
theorem expIntWeight_ratio_neg_nat {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    x ^ n * expIntegral (-(n : ℝ) + 1) x =
      Real.exp (-x) * ((n - 1)! : ℝ) * ∑ j ∈ Finset.range n, x ^ j / (j ! : ℝ) := by
  have h := expIntWeight_div_gammaWeight_shift 0 n (v := 0) (x := x) (by norm_num) le_rfl hx
  have hL : expIntWeight 0 (-(n : ℝ) + 0) x / gammaWeight 0 x =
      Real.exp x * expIntegral (-(n : ℝ) + 1) x := by
    rw [expIntWeight_def, gammaWeight_def, add_zero, Real.rpow_zero, one_mul, one_mul,
      div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
  rw [hL, neg_zero, ascPochhammer_ne_zero_eval_zero ℝ (by omega), zero_div, zero_mul,
    zero_add, sub_zero] at h
  have hG : Real.Gamma (n : ℝ) = ((n - 1)! : ℝ) := by
    have hn1 : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      exact_mod_cast this.symm
    rw [hn1, Real.Gamma_nat_eq_factorial]
  have hsum : (∑ j ∈ Finset.range n, x ^ j / Real.Gamma ((j : ℝ) - 0 + 1)) =
      ∑ j ∈ Finset.range n, x ^ j / (j ! : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_zero, Real.Gamma_nat_eq_factorial]
  rw [hG, hsum] at h
  have hxpow : x ^ n ≠ 0 := pow_ne_zero n hx.ne'
  have hmul : Real.exp x * (x ^ n * expIntegral (-(n : ℝ) + 1) x) =
      ((n - 1)! : ℝ) * ∑ j ∈ Finset.range n, x ^ j / (j ! : ℝ) := by
    calc Real.exp x * (x ^ n * expIntegral (-(n : ℝ) + 1) x)
      _ = x ^ n * (Real.exp x * expIntegral (-(n : ℝ) + 1) x) := by ring
      _ = x ^ n * (((n - 1)! : ℝ) / x ^ n * ∑ j ∈ Finset.range n, x ^ j / (j ! : ℝ)) := by rw [h]
      _ = ((n - 1)! : ℝ) * ∑ j ∈ Finset.range n, x ^ j / (j ! : ℝ) := by
        field_simp [hxpow]
  calc x ^ n * expIntegral (-(n : ℝ) + 1) x
    _ = Real.exp (-x) * (Real.exp x * (x ^ n * expIntegral (-(n : ℝ) + 1) x)) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-x) * ((n - 1)! : ℝ) * ∑ j ∈ Finset.range n, x ^ j / (j ! : ℝ) := by
      rw [hmul, mul_assoc]

/-! ### Matrix Pearson Differential Equation -/

/-- First Pearson equation: `(x w₁(x))' = (α + 1 - x) w₁(x)` for `0 < x`. -/
theorem hasDerivAt_mul_gammaWeight (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ t * gammaWeight α t) ((α + 1 - x) * gammaWeight α x) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1)) ((α + 1) * x ^ α) x := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hx.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hmul : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1) * Real.exp (-t))
      ((α + 1 - x) * gammaWeight α x) x := by
    refine (hd1.mul hd2).congr_deriv ?_
    rw [gammaWeight_def, Real.rpow_add_one hx.ne']
    ring
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t (ht : 0 < t)
  rw [gammaWeight_def, ← mul_assoc, Real.rpow_add_one ht.ne']
  ring

/-- Second Pearson equation: `(x w₂(x))' = -w₁(x) + (α + ν + 1) w₂(x)` for `0 < x`. -/
theorem hasDerivAt_mul_expIntWeight (α ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ t * expIntWeight α ν t)
      (-gammaWeight α x + (α + ν + 1) * expIntWeight α ν x) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1)) ((α + 1) * x ^ α) x := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hx.ne')
  have hd2 : HasDerivAt (expIntegral (ν + 1)) (-expIntegral ν x) x := by
    simpa [add_sub_cancel_right] using hasDerivAt_expIntegral (ν + 1) hx
  have hrec := expIntegral_recurrence ν hx
  have hmul : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1) * expIntegral (ν + 1) t)
      (-gammaWeight α x + (α + ν + 1) * expIntWeight α ν x) x := by
    refine (hd1.mul hd2).congr_deriv ?_
    rw [gammaWeight_def, expIntWeight_def, Real.rpow_add_one hx.ne']
    linear_combination -x ^ α * hrec
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t (ht : 0 < t)
  rw [expIntWeight_def, ← mul_assoc, Real.rpow_add_one ht.ne']
  ring

/-- The `2 × 2` Pearson coefficient matrix
`[[α + 1 - x, 0], [-1, α + ν + 1]]` for the weight vector `(w₁, w₂)`. -/
def pearsonMatrix (α ν x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => α + 1 - x
    | 0, 1 => 0
    | 1, 0 => -1
    | 1, 1 => α + ν + 1

/-- Definitional unfolding of `pearsonMatrix`. -/
theorem pearsonMatrix_def (α ν x : ℝ) :
    pearsonMatrix α ν x =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => α + 1 - x
        | 0, 1 => 0
        | 1, 0 => -1
        | 1, 1 => α + ν + 1 := by
  rfl

/-- Matrix Pearson differential equation (Section 1, lines 127–129): for `0 < x`,
`HasDerivAt (fun t ↦ t • ![gammaWeight α t, expIntWeight α ν t])`
`(pearsonMatrix α ν x *ᵥ ![gammaWeight α x, expIntWeight α ν x]) x`. -/
theorem deriv_mul_weightVec (α ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t • ![gammaWeight α t, expIntWeight α ν t])
      (pearsonMatrix α ν x *ᵥ ![gammaWeight α x, expIntWeight α ν x]) x := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [pearsonMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      hasDerivAt_mul_gammaWeight α hx
  · simpa [pearsonMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      hasDerivAt_mul_expIntWeight α ν hx

/-! ### Linear Independence Over Polynomials -/

private lemma gamma_add_nat_eq_ascPochhammer_mul_gamma {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.Gamma (s + (k : ℝ)) = (ascPochhammer ℝ k).eval s * Real.Gamma s := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsm : s + (m : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hsm, ih, ascPochhammer_succ_eval]
    ring

private lemma poly_mellin_exp_neg (A : ℝ[X]) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * (A.eval x * Real.exp (-x))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * (A.eval x * Real.exp (-x)) =
        Real.Gamma s * ∑ k ∈ Finset.range (A.natDegree + 1),
          A.coeff k * (ascPochhammer ℝ k).eval s := by
  have hpt : EqOn (fun x : ℝ ↦ x ^ (s - 1) * (A.eval x * Real.exp (-x)))
      (fun x : ℝ ↦ ∑ k ∈ Finset.range (A.natDegree + 1),
        A.coeff k * (x ^ ((s + (k : ℝ)) - 1) * Real.exp (-x))) (Ioi 0) := fun x (hx : 0 < x) ↦ by
    dsimp only
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_natCast x k, show s + (k : ℝ) - 1 = (s - 1) + (k : ℝ) by ring,
      Real.rpow_add hx]
    ring
  have hterm : ∀ k ∈ Finset.range (A.natDegree + 1),
      IntegrableOn (fun x : ℝ ↦ A.coeff k * (x ^ ((s + (k : ℝ)) - 1) * Real.exp (-x))) (Ioi 0) :=
    fun k _ ↦ (integrableOn_rpow_mul_exp_neg (by linarith [Nat.cast_nonneg (α := ℝ) k])).const_mul _
  have hIntSum : IntegrableOn
      (fun x : ℝ ↦ ∑ k ∈ Finset.range (A.natDegree + 1),
        A.coeff k * (x ^ ((s + (k : ℝ)) - 1) * Real.exp (-x))) (Ioi 0) :=
    integrable_finsetSum _ hterm
  refine ⟨hIntSum.congr_fun (fun x hx ↦ (hpt hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_finsetSum _ hterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_rpow_mul_exp_neg (by linarith [Nat.cast_nonneg (α := ℝ) k]),
    gamma_add_nat_eq_ascPochhammer_mul_gamma hs k]
  ring

private lemma poly_mellin_expIntegral (B : ℝ[X]) {ν s : ℝ} (hs : 0 < s) (hsν : 0 < s + ν) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * (B.eval x * expIntegral (ν + 1) x)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * (B.eval x * expIntegral (ν + 1) x) =
        Real.Gamma s * ∑ l ∈ Finset.range (B.natDegree + 1),
          B.coeff l * (ascPochhammer ℝ l).eval s / (s + (l : ℝ) + ν) := by
  have hpt : EqOn (fun x : ℝ ↦ x ^ (s - 1) * (B.eval x * expIntegral (ν + 1) x))
      (fun x : ℝ ↦ ∑ l ∈ Finset.range (B.natDegree + 1),
        B.coeff l * (x ^ ((s + (l : ℝ)) - 1) * expIntegral (ν + 1) x)) (Ioi 0) :=
    fun x (hx : 0 < x) ↦ by
      dsimp only
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Real.rpow_natCast x l, show s + (l : ℝ) - 1 = (s - 1) + (l : ℝ) by ring,
        Real.rpow_add hx]
      ring
  have hterm : ∀ l ∈ Finset.range (B.natDegree + 1),
      IntegrableOn
        (fun x : ℝ ↦ B.coeff l * (x ^ ((s + (l : ℝ)) - 1) * expIntegral (ν + 1) x)) (Ioi 0) :=
    fun l _ ↦ (integrableOn_rpow_mul_expIntegral (by linarith [Nat.cast_nonneg (α := ℝ) l])
      (by linarith [Nat.cast_nonneg (α := ℝ) l])).const_mul _
  have hIntSum : IntegrableOn
      (fun x : ℝ ↦ ∑ l ∈ Finset.range (B.natDegree + 1),
        B.coeff l * (x ^ ((s + (l : ℝ)) - 1) * expIntegral (ν + 1) x)) (Ioi 0) :=
    integrable_finsetSum _ hterm
  refine ⟨hIntSum.congr_fun (fun x hx ↦ (hpt hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_finsetSum _ hterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul,
    integral_rpow_mul_expIntegral (by linarith [Nat.cast_nonneg (α := ℝ) l])
      (by linarith [Nat.cast_nonneg (α := ℝ) l]),
    gamma_add_nat_eq_ascPochhammer_mul_gamma hs l]
  ring

/-- Linear independence of `(e^{-x}, E_{ν + 1}(x))` over `ℝ[X]` whenever `ν ∉ ℤ_{≤ -1}`:
if `A(x) e^{-x} + B(x) E_{ν + 1}(x) = 0` for all `x > 0`, then `A = 0` and `B = 0`. -/
theorem linearIndependent_exp_expIntegral_over_poly {ν : ℝ}
    (hν : ∀ n : ℕ, ν ≠ -((n + 1 : ℕ) : ℝ)) {A B : ℝ[X]}
    (hAB : ∀ x > 0, A.eval x * Real.exp (-x) + B.eval x * expIntegral (ν + 1) x = 0) :
    A = 0 ∧ B = 0 := by
  have hB : B = 0 := by
    by_contra hBne
    set d : ℕ := B.natDegree
    let Q : ℝ[X] := ∏ l ∈ Finset.range (d + 1), (X + C ((l : ℝ) + ν))
    let P : ℝ[X] :=
      (∑ k ∈ Finset.range (A.natDegree + 1), C (A.coeff k) * ascPochhammer ℝ k) * Q +
        ∑ l ∈ Finset.range (d + 1),
          C (B.coeff l) * ascPochhammer ℝ l *
            ∏ j ∈ (Finset.range (d + 1)).erase l, (X + C ((j : ℝ) + ν))
    have hP_eval : ∀ s : ℝ, max 0 (-ν) < s → P.eval s = 0 := by
      intro s hs
      have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
      have hsν : 0 < s + ν := by linarith [(le_max_right 0 (-ν)).trans_lt hs]
      obtain ⟨hIntA, hA_val⟩ := poly_mellin_exp_neg A hs0
      obtain ⟨hIntB, hB_val⟩ := poly_mellin_expIntegral B hs0 hsν
      have hzero : ∫ x in Ioi (0 : ℝ),
          (x ^ (s - 1) * (A.eval x * Real.exp (-x)) +
            x ^ (s - 1) * (B.eval x * expIntegral (ν + 1) x)) = 0 := by
        have heq : EqOn
            (fun x : ℝ ↦ x ^ (s - 1) * (A.eval x * Real.exp (-x)) +
              x ^ (s - 1) * (B.eval x * expIntegral (ν + 1) x))
            (fun _ ↦ 0) (Ioi 0) := fun x hx ↦ by
          dsimp only; rw [← mul_add, hAB x hx, mul_zero]
        rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_zero]
      rw [integral_add hIntA hIntB, hA_val, hB_val, ← mul_add] at hzero
      have hinner : (∑ k ∈ Finset.range (A.natDegree + 1),
            A.coeff k * (ascPochhammer ℝ k).eval s) +
          ∑ l ∈ Finset.range (d + 1),
            B.coeff l * (ascPochhammer ℝ l).eval s / (s + (l : ℝ) + ν) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (Real.Gamma_pos_of_pos hs0).ne'
      have hmulQ := congr_arg (· * Q.eval s) hinner
      rw [zero_mul, add_mul] at hmulQ
      have hPeval : P.eval s =
          (∑ k ∈ Finset.range (A.natDegree + 1), A.coeff k * (ascPochhammer ℝ k).eval s) *
            Q.eval s +
          (∑ l ∈ Finset.range (d + 1),
            B.coeff l * (ascPochhammer ℝ l).eval s / (s + (l : ℝ) + ν)) * Q.eval s := by
        simp only [P, eval_add, eval_mul, eval_finsetSum]
        congr 1
        · simp only [eval_C, Finset.sum_mul]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hden : s + ((l : ℝ) + ν) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) l]
          have hQsplit : Q.eval s = (s + ((l : ℝ) + ν)) *
              ∏ j ∈ (Finset.range (d + 1)).erase l, (s + ((j : ℝ) + ν)) := by
            simp only [Q, eval_prod, eval_add, eval_X, eval_C]
            exact (Finset.mul_prod_erase (Finset.range (d + 1))
              (fun j ↦ s + ((j : ℝ) + ν)) hl).symm
          rw [hQsplit, show s + (l : ℝ) + ν = s + ((l : ℝ) + ν) by ring]
          simp only [eval_C, eval_prod, eval_add, eval_X]
          field_simp [hden]
      rw [hPeval, hmulQ]
    have hP0 : P = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot P
        ((Set.Ioi_infinite (max 0 (-ν))).mono (t := {x | P.IsRoot x})
          fun s hs ↦ hP_eval s (Set.mem_Ioi.mp hs))
    have hroot : P.eval (-(d : ℝ) - ν) = 0 := by rw [hP0, eval_zero]
    have hQ0 : Q.eval (-(d : ℝ) - ν) = 0 := by
      simp only [Q, eval_prod, eval_add, eval_X, eval_C]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self d)) ?_
      ring
    have hP_at_root : P.eval (-(d : ℝ) - ν) =
        B.coeff d * (ascPochhammer ℝ d).eval (-(d : ℝ) - ν) *
          ∏ j ∈ (Finset.range (d + 1)).erase d, (-(d : ℝ) - ν + ((j : ℝ) + ν)) := by
      simp only [P, eval_add, eval_mul, eval_finsetSum, hQ0, mul_zero, zero_add]
      rw [Finset.sum_eq_single d]
      · simp only [eval_C, eval_prod, eval_add, eval_X]
      · intro l _ hld
        simp only [eval_C, eval_prod, eval_add, eval_X]
        have hprod0 :
            ∏ j ∈ (Finset.range (d + 1)).erase l, (-(d : ℝ) - ν + ((j : ℝ) + ν)) = 0 := by
          refine Finset.prod_eq_zero
            (Finset.mem_erase.mpr ⟨Ne.symm hld, Finset.mem_range.mpr (Nat.lt_succ_self d)⟩) ?_
          ring
        rw [hprod0, mul_zero]
      · intro hd
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
    rw [hP_at_root] at hroot
    have hcoeff : B.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hBne
    have hpoch : (ascPochhammer ℝ d).eval (-(d : ℝ) - ν) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨r, hr, hzero⟩
      have hpos : 1 ≤ d - r := by omega
      have hnu_eq : ν = -(((d - r - 1) + 1 : ℕ) : ℝ) := by
        have hcast : ((d - r - 1 + 1 : ℕ) : ℝ) = (d : ℝ) - (r : ℝ) := by
          rw [Nat.sub_add_cancel hpos, Nat.cast_sub hr.le]
        rw [hcast]; linarith
      exact hν (d - r - 1) hnu_eq
    have hprod_ne :
        ∏ j ∈ (Finset.range (d + 1)).erase d, (-(d : ℝ) - ν + ((j : ℝ) + ν)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj h0
      exact (Finset.mem_erase.mp hj).1
        (Nat.cast_injective (show (j : ℝ) = (d : ℝ) by linarith))
    exact mul_ne_zero (mul_ne_zero hcoeff hpoch) hprod_ne hroot
  have hA : A = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot A
      ((Set.Ioi_infinite (0 : ℝ)).mono fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ by
        have h := hAB x hx
        rw [hB, eval_zero, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (Real.exp_pos _).ne')
  exact ⟨hA, hB⟩

/-- Polynomial linear dependence of `(w₁, w₂)` at negative integer orders `ν = -(n + 1)`
(Section 1, lines 117–125): for every `α : ℝ` and `n : ℕ`, there exist nonzero polynomials
`A, B : ℝ[X]` such that `A(x) w₁(x) + B(x) w₂(x) = 0` for all `x > 0`. -/
theorem not_linearIndependent_gammaWeight_expIntWeight_neg_nat (α : ℝ) (n : ℕ) :
    ∃ A B : ℝ[X], (A ≠ 0 ∧ B ≠ 0) ∧
      ∀ x ∈ Ioi (0 : ℝ),
        A.eval x * gammaWeight α x +
          B.eval x * expIntWeight α (-((n + 1 : ℕ) : ℝ)) x = 0 := by
  let A : ℝ[X] :=
    -∑ j ∈ Finset.range (n + 1), C ((n ! : ℝ) / (j ! : ℝ)) * X ^ j
  let B : ℝ[X] := X ^ (n + 1)
  have hB : B ≠ 0 := pow_ne_zero (n + 1) X_ne_zero
  have hA : A ≠ 0 := by
    intro hA0
    have heval := congr_arg (fun P : ℝ[X] ↦ P.eval 0) hA0
    simp only [A, eval_neg, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero] at heval
    rw [Finset.sum_eq_single 0] at heval
    · simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, neg_eq_zero] at heval
      exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) heval
    · intro j _ hj0
      simp [hj0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  refine ⟨A, B, ⟨hA, hB⟩, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hratio := expIntWeight_ratio_neg_nat (Nat.succ_pos n) hx0
  have hBeval : B.eval x = x ^ (n + 1) := by simp only [B, eval_pow, eval_X]
  have hAeval : A.eval x = -((n ! : ℝ) * ∑ j ∈ Finset.range (n + 1), x ^ j / (j ! : ℝ)) := by
    simp only [A, eval_neg, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hAeval, hBeval, gammaWeight_def, expIntWeight_def]
  calc -((n ! : ℝ) * ∑ j ∈ Finset.range (n + 1), x ^ j / (j ! : ℝ)) * (x ^ α * Real.exp (-x)) +
        x ^ (n + 1) * (x ^ α * expIntegral (-((n + 1 : ℕ) : ℝ) + 1) x)
      = x ^ α * (x ^ (n + 1) * expIntegral (-((n + 1 : ℕ) : ℝ) + 1) x -
          Real.exp (-x) * (n ! : ℝ) * ∑ j ∈ Finset.range (n + 1), x ^ j / (j ! : ℝ)) := by ring
    _ = 0 := by rw [hratio, Nat.succ_sub_one, sub_self, mul_zero]

/-! ### Stieltjes Representation of `x ^ (β - α)` -/

/-- Stieltjes representation of the power ratio (Section 1, line 135): for `0 < α - β < 1` and
`0 < x`,
$$x^{\beta - \alpha} = \frac{1}{\Gamma(1 - \alpha + \beta)\Gamma(\alpha - \beta)}
  \int_{-\infty}^0 \frac{(-t)^{\beta - \alpha}}{x - t} \, dt.$$ -/
theorem rpow_sub_eq_stieltjes {α β x : ℝ} (h1 : 0 < α - β) (h2 : α - β < 1) (hx : 0 < x) :
    x ^ (β - α) =
      (Real.Gamma (1 - α + β) * Real.Gamma (α - β))⁻¹ *
        ∫ t in Iio (0 : ℝ), (-t) ^ (β - α) / (x - t) := by
  set p : ℝ := 1 - α + β
  set q : ℝ := α - β
  have hp : 0 < p := by dsimp [p]; linarith
  have hq : 0 < q := h1
  have hpq : p + q = 1 := by dsimp [p, q]; ring
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
  have hneg : ∫ t in Iio (0 : ℝ), (-t) ^ (β - α) / (x - t) =
      ∫ u in Ioi (0 : ℝ), u ^ (p - 1) / (x + u) := by
    rw [← integral_Iic_eq_integral_Iio, ← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [neg_neg, sub_neg_eq_add, show p - 1 = β - α by dsimp [p]; ring]
  have hscale : ∫ u in Ioi (0 : ℝ), u ^ (p - 1) / (x + u) =
      x ^ (β - α) * ∫ v in Ioi (0 : ℝ), v ^ (p - 1) / (1 + v) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ (p - 1) / (x + u)) (0 : ℝ) hx
    rw [mul_zero, smul_eq_mul] at hcomp
    have hrew : ∫ v in Ioi (0 : ℝ), (x * v) ^ (p - 1) / (x + x * v) =
        x ^ (β - α - 1) * ∫ v in Ioi (0 : ℝ), v ^ (p - 1) / (1 + v) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
      have hxp : x ^ (p - 1) / x = x ^ (β - α - 1) := by
        rw [show p - 1 = β - α by dsimp [p]; ring,
          show β - α - 1 = (β - α) + (-1) by ring, Real.rpow_add hx, Real.rpow_neg_one,
          div_eq_mul_inv]
      rw [Real.mul_rpow hx.le hv.le, show x + x * v = x * (1 + v) by ring,
        mul_div_mul_comm, hxp]
    rw [hrew] at hcomp
    have hmul : ∫ u in Ioi (0 : ℝ), u ^ (p - 1) / (x + u) =
        x * (x ^ (β - α - 1) * ∫ v in Ioi (0 : ℝ), v ^ (p - 1) / (1 + v)) := by
      have h1 := congr_arg (x * ·) hcomp.symm
      rwa [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at h1
    rw [hmul, ← mul_assoc]
    congr 1
    rw [show x * x ^ (β - α - 1) = x ^ (1 : ℝ) * x ^ (β - α - 1) by rw [Real.rpow_one],
      ← Real.rpow_add hx]
    congr 1; ring
  have hbeta : ∫ v in Ioi (0 : ℝ), v ^ (p - 1) / (1 + v) = Real.Gamma p * Real.Gamma q := by
    have himg : (fun w : ℝ ↦ w / (1 - w)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
      ext v
      simp only [mem_image, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
        exact div_pos hw0 (sub_pos.mpr hw1)
      · intro hv
        refine ⟨v / (1 + v),
          ⟨div_pos hv (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        field_simp [show (1 : ℝ) + v ≠ 0 by linarith]
        ring
    have hderiv : ∀ w ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun y : ℝ ↦ y / (1 - y)) (1 / (1 - w) ^ 2) (Ioo 0 1) w := fun w hw ↦ by
      have hw1 : 1 - w ≠ 0 := (sub_pos.mpr hw.2).ne'
      have hd := (hasDerivAt_id w).div ((hasDerivAt_id w).const_sub 1) hw1
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      dsimp only [id_eq]
      field_simp [hw1]; ring
    have hinj : InjOn (fun w : ℝ ↦ w / (1 - w)) (Ioo (0 : ℝ) 1) := by
      intro w₁ hw₁ w₂ hw₂ h
      have h1 : 1 - w₁ ≠ 0 := (sub_pos.mpr hw₁.2).ne'
      have h2 : 1 - w₂ ≠ 0 := (sub_pos.mpr hw₂.2).ne'
      rw [div_eq_div_iff h1 h2] at h
      linarith
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    have hcongr : ∫ w in Ioo (0 : ℝ) 1, |1 / (1 - w) ^ 2| •
          ((w / (1 - w)) ^ (p - 1) / (1 + w / (1 - w))) =
        ∫ w in Ioo (0 : ℝ) 1, w ^ (p - 1) * (1 - w) ^ (q - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
      have hw0 : 0 < w := hw.1
      have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
      rw [abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos hw1)), smul_eq_mul,
        Real.div_rpow hw0.le hw1.le,
        show 1 + w / (1 - w) = 1 / (1 - w) by field_simp [hw1.ne']; ring]
      have hpow_eq : (1 - w) ^ (q - 1) = ((1 - w) ^ p)⁻¹ := by
        rw [show q - 1 = -p by linarith, Real.rpow_neg hw1.le]
      have hpow_split : (1 - w) ^ p = (1 - w) ^ (p - 1) * (1 - w) := by
        rw [← Real.rpow_add_one hw1.ne', sub_add_cancel]
      have hpow_ne : (1 - w) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hw1 _).ne'
      rw [hpow_eq, hpow_split]
      field_simp [hw1.ne', hpow_ne]
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hC := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (p : ℂ)) (t := (q : ℂ))
      (by simpa using hp) (by simpa using hq)
    rw [← Complex.ofReal_add, hpq, Complex.ofReal_one, Complex.Gamma_one, one_mul,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul] at hC
    have hre := congr_arg Complex.re hC
    rw [Complex.ofReal_re, Complex.betaIntegral] at hre
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (Complex.betaIntegral_convergent (u := (p : ℂ)) (v := (q : ℂ))
        (by simpa using hp) (by simpa using hq))
    change Real.Gamma p * Real.Gamma q =
      Complex.reCLM (∫ w in (0 : ℝ)..1, (w : ℂ) ^ ((p : ℂ) - 1) * (1 - (w : ℂ)) ^ ((q : ℂ) - 1))
      at hre
    rw [← hcomm] at hre
    rw [hre]
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae : ∀ᵐ w ∂volume, w ∈ Ι (0 : ℝ) 1 → w ∈ Ioo (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_iff.mpr (show volume {w : ℝ | ¬ w ≠ 1} = 0 by simp)] with w hw1 hw
      exact ⟨hw.1, lt_of_le_of_ne hw.2 hw1⟩
    filter_upwards [h_ae] with w hw hmem
    obtain ⟨hw0, hw1⟩ := hw hmem
    change w ^ (p - 1) * (1 - w) ^ (q - 1) =
      ((w : ℂ) ^ ((p : ℂ) - 1) * (1 - (w : ℂ)) ^ ((q : ℂ) - 1)).re
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hw0.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hw1.le),
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hneg, hscale, hbeta]
  field_simp [hGp.ne', hGq.ne']

/-! ### Real Mellin Transform API and Uniqueness -/

/-- The real Mellin transform $\mathcal{M}[f](s) = \int_0^\infty f(x) x^{s - 1} \, dx$. -/
def realMellin (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), f x * x ^ (s - 1)

/-- Definitional unfolding of `realMellin`. -/
theorem realMellin_def (f : ℝ → ℝ) (s : ℝ) :
    realMellin f s = ∫ x in Ioi (0 : ℝ), f x * x ^ (s - 1) := by
  rfl

/-- `realMellin f s` depends only on the values of `f` on `(0, ∞)`. -/
theorem realMellin_congr_Ioi {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0)) (s : ℝ) :
    realMellin f s = realMellin g s := by
  rw [realMellin_def, realMellin_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [h hx]

/-- Additivity of `realMellin`. -/
theorem realMellin_add {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun x ↦ f x * x ^ (s - 1)) (Ioi 0))
    (hg : IntegrableOn (fun x ↦ g x * x ^ (s - 1)) (Ioi 0)) :
    realMellin (fun x ↦ f x + g x) s = realMellin f s + realMellin g s := by
  rw [realMellin_def, realMellin_def, realMellin_def, ← integral_add hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ add_mul (f x) (g x) _

/-- Scalar homogeneity of `realMellin`. -/
theorem realMellin_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    realMellin (fun x ↦ c * f x) s = c * realMellin f s := by
  rw [realMellin_def, realMellin_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_assoc c (f x) _

/-- Power-shift identity `realMellin (fun x ↦ x ^ a * f x) s = realMellin f (s + a)`. -/
theorem realMellin_mul_pow (a : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    realMellin (fun x ↦ x ^ a * f x) s = realMellin f (s + a) := by
  rw [realMellin_def, realMellin_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [mul_comm (x ^ a), mul_assoc, ← Real.rpow_add hx, show a + (s - 1) = s + a - 1 by ring]

/-- Real Mellin transform of `x ↦ exp (-x)`:
`realMellin (fun x ↦ exp (-x)) s = Γ(s)` for `0 < s`. -/
theorem realMellin_exp_neg {s : ℝ} (hs : 0 < s) :
    realMellin (fun x ↦ Real.exp (-x)) s = Real.Gamma s := by
  rw [realMellin_def, ← integral_rpow_mul_exp_neg hs]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-- Real Mellin transform of `E_{ν + 1}`: for `0 < s` and `0 < s + ν`,
`realMellin (expIntegral (ν + 1)) s = Γ(s) / (s + ν)`. -/
theorem realMellin_expIntegral {ν s : ℝ} (hs : 0 < s) (hsν : 0 < s + ν) :
    realMellin (expIntegral (ν + 1)) s = Real.Gamma s / (s + ν) := by
  rw [realMellin_def, ← integral_rpow_mul_expIntegral hs hsν]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-- Real Mellin integrability on `(0, ∞)` at `z.re` implies complex Mellin convergence
`MellinConvergent (fun x ↦ (f x : ℂ)) z` in Mathlib's `MeasureTheory` API. -/
theorem mellinConvergent_ofReal_of_integrableOn {f : ℝ → ℝ} {z : ℂ}
    (hf : IntegrableOn (fun x : ℝ ↦ f x * x ^ (z.re - 1)) (Ioi 0)) :
    MellinConvergent (fun x : ℝ ↦ (f x : ℂ)) z := by
  have hreal_meas : AEStronglyMeasurable (fun x : ℝ ↦ (f x : ℂ)) (volume.restrict (Ioi 0)) := by
    have hpow : ContinuousOn (fun x : ℝ ↦ x ^ (1 - z.re)) (Ioi 0) :=
      continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne'
    have hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
      refine (hf.aestronglyMeasurable.mul (hpow.aestronglyMeasurable measurableSet_Ioi)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      change f x * x ^ (z.re - 1) * x ^ (1 - z.re) = f x
      rw [mul_assoc, ← Real.rpow_add hx, show z.re - 1 + (1 - z.re) = 0 by ring,
        Real.rpow_zero, mul_one]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable hfm
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hreal_meas]
  have hfn : IntegrableOn (fun x : ℝ ↦ ‖f x * x ^ (z.re - 1)‖) (Ioi 0) := hf.norm
  refine hfn.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _), Complex.norm_real,
    Real.norm_eq_abs, mul_comm]

/-- Canonical bridge between Mathlib's `mellin` and `realMellin`: when `x ↦ f x * x ^ (s - 1)` is
integrable on `(0, ∞)`, `mellin (fun x ↦ (f x : ℂ)) (s : ℂ) = (realMellin f s : ℂ)`. -/
theorem mellin_ofReal_eq_realMellin {f : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun x : ℝ ↦ f x * x ^ (s - 1)) (Ioi 0)) :
    mellin (fun x : ℝ ↦ (f x : ℂ)) (s : ℂ) = (realMellin f s : ℂ) := by
  rw [mellin, realMellin_def]
  have hcomm := Complex.ofRealCLM.integral_comp_comm hf
  change _ = Complex.ofRealCLM (∫ x in Ioi (0 : ℝ), f x * x ^ (s - 1))
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  change (x : ℂ) ^ ((s : ℂ) - 1) • (f x : ℂ) = ((f x * x ^ (s - 1) : ℝ) : ℂ)
  rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.le,
    ← Complex.ofReal_mul, mul_comm]

/-- Pointwise bridge between `MeasureTheory.mellinMulConv` on `ℂ` and the real multiplicative
Mellin convolution integral for real-valued functions `f, g : ℝ → ℝ`. -/
theorem mellinMulConv_ofReal (f g : ℝ → ℝ) (x : ℝ) :
    MeasureTheory.mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x =
      ((∫ t in Ioi (0 : ℝ), t⁻¹ * (f (x / t) * g t) : ℝ) : ℂ) := by
  rw [MeasureTheory.mellinMulConv_eq_integral]
  have hrew : (fun t : ℝ ↦ t⁻¹ • ((f (x / t) : ℂ) * (g t : ℂ))) =
      fun t : ℝ ↦ ((t⁻¹ * (f (x / t) * g t) : ℝ) : ℂ) := by
    ext t; rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [hrew]
  exact integral_ofReal

/-- Multiplicative property of the real Mellin convolution: for functions `f, g : ℝ → ℝ` whose
real Mellin integrals converge absolutely at `s`, the real Mellin transform of
`x ↦ ∫ t in Ioi 0, t⁻¹ * (f (x / t) * g t)` equals `realMellin f s * realMellin g s`. -/
theorem realMellin_mellinMulConv {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun x : ℝ ↦ f x * x ^ (s - 1)) (Ioi 0))
    (hg : IntegrableOn (fun x : ℝ ↦ g x * x ^ (s - 1)) (Ioi 0)) :
    realMellin (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), t⁻¹ * (f (x / t) * g t)) s =
      realMellin f s * realMellin g s := by
  have hfc : MellinConvergent (fun x : ℝ ↦ (f x : ℂ)) (s : ℂ) :=
    mellinConvergent_ofReal_of_integrableOn (by simpa using hf)
  have hgc : MellinConvergent (fun x : ℝ ↦ (g x : ℂ)) (s : ℂ) :=
    mellinConvergent_ofReal_of_integrableOn (by simpa using hg)
  have hconv := MeasureTheory.hasMellin_mellinMulConv hfc hgc
  have hpt := mellinMulConv_ofReal f g
  have hm := hconv.2
  rw [mellin_ofReal_eq_realMellin hf, mellin_ofReal_eq_realMellin hg] at hm
  have hconv_real_int : IntegrableOn
      (fun x : ℝ ↦ (∫ t in Ioi (0 : ℝ), t⁻¹ * (f (x / t) * g t)) * x ^ (s - 1)) (Ioi 0) := by
    have h1 : IntegrableOn
        (fun x : ℝ ↦ (((∫ t in Ioi (0 : ℝ), t⁻¹ * (f (x / t) * g t)) * x ^ (s - 1) : ℝ) : ℂ))
        (Ioi 0) := by
      refine hconv.1.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [hpt x, smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, mul_comm]
    have hre : IntegrableOn
        (fun x : ℝ ↦ Complex.reCLM
          (((∫ t in Ioi (0 : ℝ), t⁻¹ * (f (x / t) * g t)) * x ^ (s - 1) : ℝ) : ℂ))
        (Ioi 0) :=
      Complex.reCLM.integrable_comp h1
    exact hre.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi
  have hLHS : mellin
      (MeasureTheory.mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ))) (s : ℂ) =
      (realMellin (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), t⁻¹ * (f (x / t) * g t)) s : ℂ) := by
    rw [show MeasureTheory.mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) =
        fun x : ℝ ↦ ((∫ t in Ioi (0 : ℝ), t⁻¹ * (f (x / t) * g t) : ℝ) : ℂ) from funext hpt]
    exact mellin_ofReal_eq_realMellin hconv_real_int
  rw [hLHS, ← Complex.ofReal_mul, Complex.ofReal_inj] at hm
  exact hm

/-- Bridge between `realMellin` and `MeasureTheory.mellinMulConv`: for functions `f, g : ℝ → ℝ`
whose real Mellin integrals converge absolutely at `s`, the real Mellin transform of the real
part of `MeasureTheory.mellinMulConv (f · : ℂ) (g · : ℂ)` equals
`realMellin f s * realMellin g s`. -/
theorem realMellin_mellinMulConv_eq {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun x : ℝ ↦ f x * x ^ (s - 1)) (Ioi 0))
    (hg : IntegrableOn (fun x : ℝ ↦ g x * x ^ (s - 1)) (Ioi 0)) :
    realMellin (fun x : ℝ ↦
        (MeasureTheory.mellinMulConv (fun t : ℝ ↦ (f t : ℂ))
          (fun t : ℝ ↦ (g t : ℂ)) x).re) s =
      realMellin f s * realMellin g s := by
  have hfun : (fun x : ℝ ↦
        (MeasureTheory.mellinMulConv (fun t : ℝ ↦ (f t : ℂ))
          (fun t : ℝ ↦ (g t : ℂ)) x).re) =
      fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), t⁻¹ * (f (x / t) * g t) := by
    funext x
    rw [mellinMulConv_ofReal, Complex.ofReal_re]
  rw [hfun]
  exact realMellin_mellinMulConv hf hg

private lemma differentiableOn_mellin_of_integrableOn {h : ℝ → ℝ} {s₀ : ℝ}
    (hh : ∀ s : ℝ, s₀ < s → IntegrableOn (fun x : ℝ ↦ h x * x ^ (s - 1)) (Ioi 0)) :
    DifferentiableOn ℂ (mellin (fun x : ℝ ↦ (h x : ℂ))) {z : ℂ | s₀ < z.re} := by
  intro z₀ hz₀
  have hz₀_gt : s₀ < z₀.re := hz₀
  set δ : ℝ := (z₀.re - s₀) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have ha : s₀ < z₀.re - 2 * δ := by dsimp [δ]; linarith
  have hb : s₀ < z₀.re + 2 * δ := by dsimp [δ]; linarith
  let F : ℂ → ℝ → ℂ := fun z x ↦ (x : ℂ) ^ (z - 1) * (h x : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z x ↦ Complex.log (x : ℂ) * (x : ℂ) ^ (z - 1) * (h x : ℂ)
  let bound : ℝ → ℝ := fun x ↦
    δ⁻¹ * (‖h x * x ^ (z₀.re - 2 * δ - 1)‖ + ‖h x * x ^ (z₀.re + 2 * δ - 1)‖)
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    ((hh (z₀.re - 2 * δ) ha).norm.add (hh (z₀.re + 2 * δ) hb).norm).const_mul δ⁻¹
  have hF_meas : ∀ z ∈ Metric.ball z₀ δ,
      AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := fun z hz ↦ by
    have hre : s₀ < z.re := by
      have hdist : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have habs : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      linarith [(abs_le.mp (habs.trans hdist.le)).1]
    exact (mellinConvergent_ofReal_of_integrableOn (hh z.re hre)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) := by
    have hlog : ContinuousOn (fun x : ℝ ↦ Complex.log (x : ℂ)) (Ioi 0) :=
      continuousOn_of_forall_continuousAt fun x (hx : 0 < x) ↦
        (continuousAt_clog (Complex.ofReal_mem_slitPlane.mpr hx)).comp
          Complex.continuous_ofReal.continuousAt
    have hFz₀ : AEStronglyMeasurable (F z₀) (volume.restrict (Ioi 0)) :=
      (mellinConvergent_ofReal_of_integrableOn (hh z₀.re hz₀_gt)).aestronglyMeasurable
    refine ((hlog.aestronglyMeasurable measurableSet_Ioi).mul hFz₀).congr ?_
    filter_upwards with x; dsimp [F, F']; ring
  have hle : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ∀ z ∈ Metric.ball z₀ δ, ‖F' z x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z hz
    have hdist : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have habs : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have hre_lo : z₀.re - δ ≤ z.re := by linarith [(abs_le.mp (habs.trans hdist.le)).1]
    have hre_hi : z.re ≤ z₀.re + δ := by linarith [(abs_le.mp (habs.trans hdist.le)).2]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, ← Complex.ofReal_log hx.le, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.sub_re, Complex.one_re,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx _), abs_of_pos (Real.rpow_pos_of_pos hx _)]
    have hlog_bound : |Real.log x| * x ^ (z.re - 1) ≤
        δ⁻¹ * (x ^ (z₀.re - 2 * δ - 1) + x ^ (z₀.re + 2 * δ - 1)) := by
      rcases le_or_gt 1 x with hx1 | hx1
      · rw [abs_of_nonneg (Real.log_nonneg hx1)]
        have h1 := Real.log_le_rpow_div hx.le hδ
        have h2 : x ^ δ / δ * x ^ (z.re - 1) = δ⁻¹ * x ^ (z.re + δ - 1) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hx, div_eq_inv_mul]
          congr 2; ring
        have h3 : x ^ (z.re + δ - 1) ≤ x ^ (z₀.re + 2 * δ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        calc Real.log x * x ^ (z.re - 1)
          _ ≤ x ^ δ / δ * x ^ (z.re - 1) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx.le _)
          _ = δ⁻¹ * x ^ (z.re + δ - 1) := h2
          _ ≤ δ⁻¹ * x ^ (z₀.re + 2 * δ - 1) :=
            mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hδ.le)
          _ ≤ δ⁻¹ * (x ^ (z₀.re - 2 * δ - 1) + x ^ (z₀.re + 2 * δ - 1)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))
              (inv_nonneg.mpr hδ.le)
      · rw [abs_of_nonpos (Real.log_nonpos hx.le hx1.le), ← Real.log_inv]
        have h1 := Real.log_le_rpow_div (inv_pos.mpr hx).le hδ
        rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at h1
        have h2 : x ^ (-δ) / δ * x ^ (z.re - 1) = δ⁻¹ * x ^ (z.re - δ - 1) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hx, div_eq_inv_mul]
          congr 2; ring
        have h3 : x ^ (z.re - δ - 1) ≤ x ^ (z₀.re - 2 * δ - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith)
        calc Real.log x⁻¹ * x ^ (z.re - 1)
          _ ≤ x ^ (-δ) / δ * x ^ (z.re - 1) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx.le _)
          _ = δ⁻¹ * x ^ (z.re - δ - 1) := h2
          _ ≤ δ⁻¹ * x ^ (z₀.re - 2 * δ - 1) :=
            mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hδ.le)
          _ ≤ δ⁻¹ * (x ^ (z₀.re - 2 * δ - 1) + x ^ (z₀.re + 2 * δ - 1)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
              (inv_nonneg.mpr hδ.le)
    calc |Real.log x| * x ^ (z.re - 1) * |h x|
      _ ≤ δ⁻¹ * (x ^ (z₀.re - 2 * δ - 1) + x ^ (z₀.re + 2 * δ - 1)) * |h x| :=
        mul_le_mul_of_nonneg_right hlog_bound (abs_nonneg _)
      _ = δ⁻¹ * (|h x| * x ^ (z₀.re - 2 * δ - 1) + |h x| * x ^ (z₀.re + 2 * δ - 1)) := by ring
  have hdiff : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (F · x) (F' z x) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z _
    have h1 := (Complex.hasStrictDerivAt_const_cpow (y := z - 1)
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).hasDerivAt
    have h2 := h1.comp z ((hasDerivAt_id z).sub_const (1 : ℂ))
    refine (h2.mul_const (h x : ℂ)).congr_deriv ?_
    dsimp only [F']; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) hF_meas)
    (mellinConvergent_ofReal_of_integrableOn (hh z₀.re hz₀_gt))
    hF'_meas hle hbound_int hdiff).2
  exact hres.differentiableAt.differentiableWithinAt

/-- **Uniqueness of the real Mellin transform on `(0, ∞)`**: if `f, g : ℝ → ℝ` are continuous on
`(0, ∞)`, `x ↦ f x * x ^ (s - 1)` and `x ↦ g x * x ^ (s - 1)` are integrable on `(0, ∞)` for all
`s > s₀`, and `realMellin f s = realMellin g s` for all `s > s₀`, then `f x = g x` for all
`x > 0`. -/
theorem eqOn_Ioi_of_realMellin_eq {f g : ℝ → ℝ} {s₀ : ℝ}
    (hfc : ContinuousOn f (Ioi 0)) (hgc : ContinuousOn g (Ioi 0))
    (hf : ∀ s : ℝ, s₀ < s → IntegrableOn (fun x ↦ f x * x ^ (s - 1)) (Ioi 0))
    (hg : ∀ s : ℝ, s₀ < s → IntegrableOn (fun x ↦ g x * x ^ (s - 1)) (Ioi 0))
    (heq : ∀ s : ℝ, s₀ < s → realMellin f s = realMellin g s) :
    EqOn f g (Ioi 0) := by
  let h : ℝ → ℝ := fun x ↦ f x - g x
  have hh_int : ∀ s : ℝ, s₀ < s → IntegrableOn (fun x ↦ h x * x ^ (s - 1)) (Ioi 0) :=
    fun s hs ↦ ((hf s hs).sub (hg s hs)).congr_fun (fun x _ ↦ (sub_mul (f x) (g x) _).symm)
      measurableSet_Ioi
  have hh_mellin_real : ∀ s : ℝ, s₀ < s → mellin (fun x ↦ (h x : ℂ)) (s : ℂ) = 0 := by
    intro s hs
    rw [mellin_ofReal_eq_realMellin (hh_int s hs)]
    have hrm : realMellin h s = 0 := by
      rw [realMellin_def]
      have : ∫ x in Ioi (0 : ℝ), (f x - g x) * x ^ (s - 1) =
          realMellin f s - realMellin g s := by
        rw [realMellin_def, realMellin_def, ← integral_sub (hf s hs) (hg s hs)]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ sub_mul (f x) (g x) _
      rw [this, heq s hs, sub_self]
    rw [hrm, Complex.ofReal_zero]
  let U : Set ℂ := {z : ℂ | s₀ < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt s₀).isPreconnected
  have hM_an : AnalyticOnNhd ℂ (mellin (fun x : ℝ ↦ (h x : ℂ))) U :=
    (differentiableOn_mellin_of_integrableOn hh_int).analyticOnNhd hU_open
  let σ : ℝ := s₀ + 1
  have hσ_mem : (σ : ℂ) ∈ U := by change s₀ < (σ : ℂ).re; simp [σ]
  have hfreq : ∃ᶠ z in 𝓝[≠] (σ : ℂ), mellin (fun x : ℝ ↦ (h x : ℂ)) z = 0 := by
    have hT : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] σ) (𝓝[≠] (σ : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t (ht : t ≠ σ) ↦
          fun h ↦ ht (Complex.ofReal_injective h))⟩
    refine hT.frequently ?_
    refine ((Eventually.filter_mono nhdsWithin_le_nhds) ?_).frequently
    filter_upwards [eventually_gt_nhds (show s₀ < σ by dsimp [σ]; linarith)] with t ht
    exact hh_mellin_real t ht
  have hM_zero : EqOn (mellin (fun x : ℝ ↦ (h x : ℂ))) (fun _ ↦ 0) U :=
    hM_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hU_conn hσ_mem hfreq
  have hvert_zero : ∀ y : ℝ, mellin (fun x : ℝ ↦ (h x : ℂ)) ((σ : ℂ) + (y : ℂ) * Complex.I) = 0 :=
    fun y ↦ hM_zero (by change s₀ < ((σ : ℂ) + (y : ℂ) * Complex.I).re; simp [σ])
  have hFf : Complex.VerticalIntegrable (mellin (fun x : ℝ ↦ (h x : ℂ))) σ := by
    simp [Complex.VerticalIntegrable, hvert_zero]
  have hconv_σ : MellinConvergent (fun x : ℝ ↦ (h x : ℂ)) (σ : ℂ) :=
    mellinConvergent_ofReal_of_integrableOn (by simpa [σ] using hh_int σ (by dsimp [σ]; linarith))
  have hhc : ContinuousOn (fun x : ℝ ↦ (h x : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (hfc.sub hgc)
  intro x (hx : 0 < x)
  have hinv := mellinInv_mellin_eq σ (fun t : ℝ ↦ (h t : ℂ)) hx hconv_σ hFf
    (hhc.continuousAt (isOpen_Ioi.mem_nhds hx))
  have hm0 : mellinInv σ (mellin (fun t : ℝ ↦ (h t : ℂ))) x = 0 := by
    simp [mellinInv, hvert_zero]
  rw [hm0] at hinv
  have hhx : h x = 0 := Complex.ofReal_eq_zero.mp hinv.symm
  exact sub_eq_zero.mp hhx

end Papers.arxiv_2211_04858

end
