module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, John M. Campbell,
   "Generalizations and variants of Knuth's old sum", arXiv:2205.05905 (v1),
   https://arxiv.org/abs/2205.05905. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Papers.arxiv_2205_05905.ComplexGammaBinomial
public import Papers.arxiv_2205_05905.Defs

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Papers.arxiv_2205_05905.HypergeometricProofs
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Binomial-Harmonic Summations (`arXiv:2205.05905v1`, §3, Part I)

This module formalizes under standard Lean axioms the first part of Section 3 of Arjun K. Rathie
and John M. Campbell, *Generalizations and variants of Knuth's old sum* (`arXiv:2205.05905v1`):
the digamma Gauss series expansion (`\eqref{psidef}`) and Euler–Mascheroni limit, Example 1
(`\label{3Hk2H2k}`, `\eqref{equation3Hk}`) obtained by differentiating both Proposition 1 and
Proposition 2 at $\ell = 0$, and the hypergeometric and generating-function setup for Corollary 1
(`\label{mCorollary}`, `main.tex`, lines 304–320, 338). The full even- and odd-index antiderivative
evaluations completing Corollary 1 are formalized in the companion module
`Papers.arxiv_2205_05905.Corollary1`.

## Main declarations

* `Papers.arxiv_2205_05905.logDeriv_Gamma_eq_digamma`,
  `Papers.arxiv_2205_05905.summable_digamma_series`,
  `Papers.arxiv_2205_05905.digamma_eq_neg_eulerMascheroni_add_tsum`,
  `Papers.arxiv_2205_05905.tendsto_harmonic_sub_log_eulerMascheroni`: digamma Gauss series
  `\eqref{psidef}` and Euler–Mascheroni limit.
* `Papers.arxiv_2205_05905.example1_reedDawson_harmonic`,
  `Papers.arxiv_2205_05905.example1_reedDawson_harmonic_real`,
  `Papers.arxiv_2205_05905.example1_reedDawson_harmonic_via_prop2`,
  `Papers.arxiv_2205_05905.example1_witness_two`: Example 1 (`\eqref{equation3Hk}`) proved by
  differentiating Proposition 1 and Proposition 2 at $\ell = 0$, plus rational witness at `n = 2`.
* `Papers.arxiv_2205_05905.cor1_deriv_prop1_at_half`,
  `Papers.arxiv_2205_05905.cor1_sq_sum_eq_threeFtwo`,
  `Papers.arxiv_2205_05905.cor1_generating_sum`,
  `Papers.arxiv_2205_05905.cor1_binomial_identity`: intermediate `₃F₂(2)`, generating-function,
  and binomial-absorption identities in the proof of Corollary 1.

## Source correspondence

* `main.tex`, `\eqref{psidef}` (lines 268–272):
  `Papers.arxiv_2205_05905.logDeriv_Gamma_eq_digamma`,
  `Papers.arxiv_2205_05905.summable_digamma_series`,
  `Papers.arxiv_2205_05905.digamma_eq_neg_eulerMascheroni_add_tsum`,
  `Papers.arxiv_2205_05905.tendsto_harmonic_sub_log_eulerMascheroni`.
* `main.tex`, Example 1 (`\label{3Hk2H2k}`, `\eqref{equation3Hk}`,
  lines 274–282 & 382–383): `Papers.arxiv_2205_05905.example1_reedDawson_harmonic`,
  `Papers.arxiv_2205_05905.example1_reedDawson_harmonic_real`,
  `Papers.arxiv_2205_05905.example1_reedDawson_harmonic_via_prop2`,
  `Papers.arxiv_2205_05905.example1_witness_two`.
* `main.tex`, Corollary 1 (`\label{mCorollary}`, lines 304–320,
  338): `Papers.arxiv_2205_05905.cor1_deriv_prop1_at_half`,
  `Papers.arxiv_2205_05905.cor1_sq_sum_eq_threeFtwo`,
  `Papers.arxiv_2205_05905.cor1_generating_sum`,
  `Papers.arxiv_2205_05905.cor1_binomial_identity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05905

open Finset Filter Topology
open scoped Nat

/-! ### 1. Digamma Gauss Series (`\eqref{psidef}`) and Euler–Mascheroni Limit -/

/-- The logarithmic derivative of Euler's Gamma function equals the complex digamma function
away from the non-positive integers (`\eqref{psidef}`). -/
theorem logDeriv_Gamma_eq_digamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    logDeriv Complex.Gamma z = Complex.digamma z := by
  rw [logDeriv_apply, (hasDerivAt_Gamma_eq_Gamma_mul_digamma hz).deriv,
    mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero hz)]

/-- Summability of the Gauss series `\sum_{n=0}^{\infty} (z - 1) / ((n + 1)(n + z))` for every
complex `z` (`\eqref{psidef}`). -/
theorem summable_digamma_series (z : ℂ) :
    Summable fun n : ℕ ↦ (z - 1) / (((n : ℂ) + 1) * ((n : ℂ) + z)) := by
  refine (Complex.summable_gaussSeries z).congr_cofinite ?_
  have hfin : {n : ℕ | (n : ℂ) + z = 0}.Finite := Set.Subsingleton.finite fun m hm n hn ↦ by
    have hmn : (m : ℂ) + z = (n : ℂ) + z := hm.trans hn.symm
    exact Nat.cast_injective (add_right_cancel hmn)
  refine Filter.mem_cofinite.mpr (hfin.subset fun n hn ↦ ?_)
  change ¬(1 / ((n : ℂ) + 1) - 1 / (z + (n : ℂ)) =
      (z - 1) / (((n : ℂ) + 1) * ((n : ℂ) + z))) at hn
  by_contra hnz
  apply hn
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n : ℂ) + z ≠ 0 := hnz
  rw [add_comm z (n : ℂ)]
  field_simp [h1, h2]
  ring

/-- Gauss series expansion `\eqref{psidef}` of the complex digamma function away from `-ℕ`. -/
theorem digamma_eq_neg_eulerMascheroni_add_tsum {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.digamma z =
      -Real.eulerMascheroniConstant +
        ∑' n : ℕ, (z - 1) / (((n : ℂ) + 1) * ((n : ℂ) + z)) := by
  rw [Complex.digamma_eq_gaussSeries hz]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n : ℂ) + z ≠ 0 := fun h ↦ hz n (by linear_combination h)
  rw [add_comm z (n : ℂ)]
  field_simp [h1, h2]
  ring

/-- Euler–Mascheroni limit `\gamma = \lim_{n \to \infty} (H_n - \ln n)` (lines 271–272). -/
theorem tendsto_harmonic_sub_log_eulerMascheroni :
    Filter.Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log n)
      Filter.atTop (nhds Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

/-! ### 2. Example 1 (`\label{3Hk2H2k}`, `\eqref{equation3Hk}`) -/

private lemma two_mul_add_one_ne_neg_nat_of_ball_zero {ℓ : ℂ}
    (hℓ : ℓ ∈ Metric.ball (0 : ℂ) (1 / 2)) (m : ℕ) : 2 * ℓ + 1 ≠ -(m : ℂ) := by
  intro hm
  have hnorm : ‖ℓ‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hℓ
  have hre_le : |ℓ.re| ≤ ‖ℓ‖ := Complex.abs_re_le_norm ℓ
  have hre : 2 * ℓ.re + 1 = -(m : ℝ) := by simpa using congrArg Complex.re hm
  have hlt : -(1 / 2 : ℝ) < ℓ.re := (abs_lt.mp (lt_of_le_of_lt hre_le hnorm)).1
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma two_mul_add_one_ne_neg_nat_of_ball_half {ℓ : ℂ}
    (hℓ : ℓ ∈ Metric.ball (1 / 2 : ℂ) (1 / 2)) (m : ℕ) : 2 * ℓ + 1 ≠ -(m : ℂ) := by
  intro hm
  have hnorm : ‖ℓ - 1 / 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hℓ
  have hre_le : |(ℓ - 1 / 2).re| ≤ ‖ℓ - 1 / 2‖ := Complex.abs_re_le_norm (ℓ - 1 / 2)
  have hre : 2 * ℓ.re + 1 = -(m : ℝ) := by simpa using congrArg Complex.re hm
  have hsub : (ℓ - 1 / 2).re = ℓ.re - 1 / 2 := by simp
  have hlt : -(1 / 2 : ℝ) < ℓ.re - 1 / 2 := (abs_lt.mp (hsub ▸ lt_of_le_of_lt hre_le hnorm)).1
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma one_ne_neg_nat (m : ℕ) : (0 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma two_mul_zero_add_one_ne_neg_nat (m : ℕ) : 2 * (0 : ℂ) + 1 ≠ -(m : ℂ) := by
  simpa using one_ne_neg_nat m

private lemma half_add_one_ne_neg_nat (m : ℕ) : (1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma two_mul_half_add_one_ne_neg_nat (m : ℕ) : 2 * (1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma digamma_nat_add_one_sub (a b : ℕ) :
    Complex.digamma ((a : ℂ) + 1) - Complex.digamma ((b : ℂ) + 1) =
      (harmonic a : ℂ) - (harmonic b : ℂ) := by
  rw [Complex.digamma_nat_add_one a, Complex.digamma_nat_add_one b]
  ring

private lemma example1_complex (n : ℕ) :
    ∑ k ∈ range (2 * n + 1),
        (-1 / 2 : ℂ) ^ k * ((2 * k).choose k : ℂ) * ((2 * n).choose k : ℂ) *
          (3 * (harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ)) =
      (1 / 4 : ℂ) ^ n * ((2 * n).choose n : ℂ) * (harmonic n : ℂ) := by
  have heq :
      (fun ℓ : ℂ ↦ ∑ k ∈ range (2 * n + 1),
          (-1 / 2 : ℂ) ^ k * gammaChoose ((2 * n : ℕ) + ℓ) ((k : ℂ) + ℓ) *
            gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ)) =ᶠ[nhds (0 : ℂ)]
        fun ℓ : ℂ ↦ gammaChoose ((2 * n : ℕ) + ℓ) (n : ℂ) / (2 : ℂ) ^ (2 * n) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with ℓ hℓ
    have hp := prop1_knuthOldSum_gammaChoose (2 * n) (two_mul_add_one_ne_neg_nat_of_ball_zero hℓ)
    simpa [even_two_mul n, Nat.mul_div_right n two_pos] using hp
  have hd_lhs :
      HasDerivAt
        (fun ℓ : ℂ ↦ ∑ k ∈ range (2 * n + 1),
            (-1 / 2 : ℂ) ^ k * gammaChoose ((2 * n : ℕ) + ℓ) ((k : ℂ) + ℓ) *
              gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ))
        (∑ k ∈ range (2 * n + 1),
            (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * ((2 * k).choose k : ℂ) *
              ((harmonic (2 * n) : ℂ) -
                (3 * (harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ)))) 0 := by
    have hsum := HasDerivAt.fun_sum (u := range (2 * n + 1)) fun k _ ↦ by
      have h1 := hasDerivAt_gammaChoose_add_nat_add (2 * n) k one_ne_neg_nat
      have h2 := hasDerivAt_gammaChoose_two_mul_add_two_mul k
        two_mul_zero_add_one_ne_neg_nat
      exact ((h1.const_mul ((-1 / 2 : ℂ) ^ k)).mul h2)
    refine hsum.congr_deriv ?_
    refine sum_congr rfl fun k _ ↦ ?_
    have h2k : 2 * (k : ℂ) = ((2 * k : ℕ) : ℂ) := by push_cast; ring
    simp only [add_zero, mul_zero, h2k, gammaChoose_natCast]
    rw [show ((2 * n : ℕ) : ℂ) + 1 = ((2 * n : ℕ) : ℂ) + 1 from rfl,
      digamma_nat_add_one_sub (2 * n) k, digamma_nat_add_one_sub (2 * k) k]
    ring
  have hd_rhs :
      HasDerivAt (fun ℓ : ℂ ↦ gammaChoose ((2 * n : ℕ) + ℓ) (n : ℂ) / (2 : ℂ) ^ (2 * n))
        (((2 * n).choose n : ℂ) * ((harmonic (2 * n) : ℂ) - (harmonic n : ℂ)) /
          (2 : ℂ) ^ (2 * n)) 0 := by
    have h1 := hasDerivAt_gammaChoose_add_nat_const (n := 2 * n) (k := n) (by omega)
      one_ne_neg_nat
    refine (h1.div_const ((2 : ℂ) ^ (2 * n))).congr_deriv ?_
    have hsub : 2 * n - n = n := by omega
    simp only [add_zero, hsub, gammaChoose_natCast]
    rw [digamma_nat_add_one_sub (2 * n) n]
  have hderiv :
      ∑ k ∈ range (2 * n + 1),
          (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * ((2 * k).choose k : ℂ) *
            ((harmonic (2 * n) : ℂ) -
              (3 * (harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ))) =
        ((2 * n).choose n : ℂ) * ((harmonic (2 * n) : ℂ) - (harmonic n : ℂ)) /
          (2 : ℂ) ^ (2 * n) :=
    (hd_lhs.congr_of_eventuallyEq heq.symm).unique hd_rhs
  have hsplit :
      ∑ k ∈ range (2 * n + 1),
          (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * ((2 * k).choose k : ℂ) *
            ((harmonic (2 * n) : ℂ) -
              (3 * (harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ))) =
        (harmonic (2 * n) : ℂ) *
            (∑ k ∈ range (2 * n + 1),
              (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * ((2 * k).choose k : ℂ)) -
          ∑ k ∈ range (2 * n + 1),
            (-1 / 2 : ℂ) ^ k * ((2 * k).choose k : ℂ) * ((2 * n).choose k : ℂ) *
              (3 * (harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  have hrd := reedDawson_knuthOldSum (K := ℂ) (2 * n)
  simp only [even_two_mul n, ↓reduceIte, Nat.mul_div_right n two_pos] at hrd
  rw [hsplit, hrd] at hderiv
  have hpow : (2 : ℂ)⁻¹ ^ (2 * n) = (1 / 4 : ℂ) ^ n := by
    rw [pow_mul]
    norm_num
  have hdiv : ((2 : ℂ) ^ (2 * n))⁻¹ = (1 / 4 : ℂ) ^ n := by
    rw [← inv_pow, hpow]
  rw [div_eq_mul_inv (((2 * n).choose n : ℂ) * _), hdiv, hpow] at hderiv
  linear_combination -hderiv

/-- **Example 1 (`arXiv:2205.05905v1`, `\eqref{equation3Hk}`)** in `ℚ`, proved
by differentiating Proposition 1 (`prop1_knuthOldSum_gammaChoose`) at `ℓ = 0`. -/
theorem example1_reedDawson_harmonic (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1),
        (-1 / 2 : ℚ) ^ k * ((2 * k).choose k : ℚ) * ((2 * n).choose k : ℚ) *
          (3 * harmonic k - 2 * harmonic (2 * k)) =
      (1 / 4 : ℚ) ^ n * ((2 * n).choose n : ℚ) * harmonic n := by
  apply Rat.cast_injective (α := ℂ)
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_neg, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_sub] using example1_complex n

/-- Real-valued form of Example 1 (`\eqref{equation3Hk}`). -/
theorem example1_reedDawson_harmonic_real (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1),
        (-1 / 2 : ℝ) ^ k * ((2 * k).choose k : ℝ) * ((2 * n).choose k : ℝ) *
          (3 * (harmonic k : ℝ) - 2 * (harmonic (2 * k) : ℝ)) =
      (1 / 4 : ℝ) ^ n * ((2 * n).choose n : ℝ) * (harmonic n : ℝ) := by
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (example1_reedDawson_harmonic n)
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_neg, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_sub] using h

/-- Second proof of Example 1 (`\eqref{equation3Hk}`) obtained by differentiating Proposition 2
(`prop2_knuthOldSum_ratio_gammaChoose`) at `ℓ = 0` (`main.tex`, lines 382–383). -/
theorem example1_reedDawson_harmonic_via_prop2 (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1),
        (-1 / 2 : ℚ) ^ k * ((2 * k).choose k : ℚ) * ((2 * n).choose k : ℚ) *
          (3 * harmonic k - 2 * harmonic (2 * k)) =
      (1 / 4 : ℚ) ^ n * ((2 * n).choose n : ℚ) * harmonic n := by
  apply Rat.cast_injective (α := ℂ)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_neg, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_sub]
  have heq :
      (fun ℓ : ℂ ↦ ∑ k ∈ range (2 * n + 1),
          (-1 / 2 : ℂ) ^ k *
            (((2 * n).choose k : ℂ) * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) /
              gammaChoose ((k : ℂ) + ℓ) (k : ℂ))) =ᶠ[nhds (0 : ℂ)]
        fun ℓ : ℂ ↦
          (2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ) /
            gammaChoose ((n : ℂ) + ℓ) (n : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with ℓ hℓ
    have hp := prop2_knuthOldSum_ratio_gammaChoose (2 * n)
      (two_mul_add_one_ne_neg_nat_of_ball_zero hℓ)
    simpa [even_two_mul n, Nat.mul_div_right n two_pos] using hp
  have hgk_zero (k : ℕ) : gammaChoose ((k : ℂ) + 0) (k : ℂ) = 1 := by
    simp [gammaChoose_natCast]
  have hgk_deriv (k : ℕ) :
      HasDerivAt (fun ℓ : ℂ ↦ gammaChoose ((k : ℂ) + ℓ) (k : ℂ)) (harmonic k : ℂ) 0 := by
    have h := hasDerivAt_gammaChoose_add_nat_const (n := k) (k := k) le_rfl one_ne_neg_nat
    refine h.congr_deriv ?_
    simp only [add_zero, Nat.sub_self, Nat.cast_zero, zero_add, gammaChoose_natCast,
      Nat.choose_self, Nat.cast_one, one_mul, Complex.digamma_nat_add_one, Complex.digamma_one]
    ring
  have hd_lhs :
      HasDerivAt
        (fun ℓ : ℂ ↦ ∑ k ∈ range (2 * n + 1),
            (-1 / 2 : ℂ) ^ k *
              (((2 * n).choose k : ℂ) * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) /
                gammaChoose ((k : ℂ) + ℓ) (k : ℂ)))
        (-(∑ k ∈ range (2 * n + 1),
            (-1 / 2 : ℂ) ^ k * ((2 * k).choose k : ℂ) * ((2 * n).choose k : ℂ) *
              (3 * (harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ)))) 0 := by
    have hsum := HasDerivAt.fun_sum (u := range (2 * n + 1)) fun k _ ↦ by
      have hnum := (hasDerivAt_gammaChoose_two_mul_add_two_mul k
        two_mul_zero_add_one_ne_neg_nat).const_mul ((2 * n).choose k : ℂ)
      have hden := hgk_deriv k
      exact (hnum.div hden (by rw [hgk_zero k]; exact one_ne_zero)).const_mul ((-1 / 2 : ℂ) ^ k)
    refine hsum.congr_deriv ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have h2k : 2 * (k : ℂ) = ((2 * k : ℕ) : ℂ) := by push_cast; ring
    simp only [add_zero, mul_zero, h2k, gammaChoose_natCast, Nat.choose_self, Nat.cast_one,
      one_pow, div_one, mul_one]
    rw [digamma_nat_add_one_sub (2 * k) k]
    ring
  have hd_rhs :
      HasDerivAt
        (fun ℓ : ℂ ↦ (2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ) /
          gammaChoose ((n : ℂ) + ℓ) (n : ℂ))
        (-((1 / 4 : ℂ) ^ n * ((2 * n).choose n : ℂ) * (harmonic n : ℂ))) 0 := by
    have h := (hasDerivAt_const (0 : ℂ) ((2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ))).div
      (hgk_deriv n) (by rw [hgk_zero n]; exact one_ne_zero)
    refine h.congr_deriv ?_
    have hpow : (2 : ℂ)⁻¹ ^ (2 * n) = (1 / 4 : ℂ) ^ n := by rw [pow_mul]; norm_num
    simp only [hgk_zero n, zero_mul, zero_sub, one_pow, div_one, hpow]
  have hderiv := (hd_lhs.congr_of_eventuallyEq heq.symm).unique hd_rhs
  exact neg_inj.mp hderiv

/-! ### 3. Corollary 1: Differentiation at `ℓ = 1 / 2` and `₃F₂(2)` -/

private lemma digamma_nat_add_three_halves_sub (k : ℕ) :
    Complex.digamma ((k : ℂ) + 1 / 2 + 1) - Complex.digamma ((1 / 2 : ℂ) + 1) =
      2 * (harmonic (2 * k + 2) : ℂ) - (harmonic (k + 1) : ℂ) - 2 := by
  have h1 : (k : ℂ) + 1 / 2 + 1 = ((k + 1 : ℕ) : ℂ) + 1 / 2 := by push_cast; ring
  have h2 : (1 / 2 : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 / 2 := by push_cast; ring
  rw [h1, h2, digamma_nat_add_half (k + 1), digamma_nat_add_half 1]
  have hodd : ∑ j ∈ range (k + 1), (2 * (j : ℂ) + 1)⁻¹ = (oddHarmonicNum (k + 1) : ℂ) := by
    rw [oddHarmonicNum_def, Rat.cast_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hodd, oddHarmonicNum_eq_harmonic (k + 1), show 2 * (k + 1) = 2 * k + 2 by omega]
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_add, inv_one, Rat.cast_sub,
    Rat.cast_div, Rat.cast_ofNat]
  ring

private lemma ascPochhammer_eval_one {K : Type*} [CommSemiring K] (k : ℕ) :
    (ascPochhammer K k).eval 1 = (k ! : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_two {K : Type*} [CommSemiring K] (k : ℕ) :
    (ascPochhammer K k).eval 2 = ((k : K) + 1) * (k ! : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma gammaChoose_ratio_at_half (k : ℕ) :
    gammaChoose (2 * (k : ℂ) + 2 * (1 / 2 : ℂ)) (k : ℂ) /
        gammaChoose ((k : ℂ) + 1 / 2) (k : ℂ) =
      (4 : ℂ) ^ k / ((k : ℂ) + 1) := by
  rw [gammaChoose_two_mul_add_two_mul_div k two_mul_half_add_one_ne_neg_nat]
  have h1 : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
  have h2 : 2 * (1 / 2 : ℂ) + 1 = 2 := by norm_num
  have h4 : (2 : ℂ) ^ (2 * k) = (4 : ℂ) ^ k := by rw [pow_mul]; norm_num
  rw [h1, h2, h4, ascPochhammer_eval_one, ascPochhammer_eval_two]
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk_ne, hk1_ne]

private lemma choose_two_mul_div_gammaChoose_half (n : ℕ) :
    ((2 * n).choose n : ℂ) / gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ) =
      (4 : ℂ) ^ n / (2 * (n : ℂ) + 1) := by
  have hratio := gammaChoose_ratio_at_half n
  have htop : gammaChoose (2 * (n : ℂ) + 2 * (1 / 2 : ℂ)) (n : ℂ) =
      ((2 * n + 1).choose n : ℂ) := by
    rw [show 2 * (n : ℂ) + 2 * (1 / 2 : ℂ) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
      gammaChoose_natCast]
  rw [htop] at hratio
  have hchoose : ((2 * n + 1).choose n : ℂ) * ((n : ℂ) + 1) =
      (2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ) := by
    have hnat : (2 * n + 1) * (2 * n).choose n = (2 * n + 1).choose (n + 1) * (n + 1) :=
      Nat.add_one_mul_choose_eq (2 * n) n
    rw [Nat.choose_symm_half n] at hnat
    exact_mod_cast hnat.symm
  have hden : gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ) ≠ 0 :=
    gammaChoose_ne_zero (fun m hm ↦ half_add_one_ne_neg_nat (m + n)
        (by push_cast; linear_combination hm)) (fun m hm ↦ one_ne_neg_nat (m + n)
        (by push_cast; linear_combination hm)) (fun m hm ↦ half_add_one_ne_neg_nat m
        (by linear_combination hm))
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
  rw [div_eq_iff hden] at hratio ⊢
  apply mul_right_cancel₀ hn1
  calc
    ((2 * n).choose n : ℂ) * ((n : ℂ) + 1) =
        ((2 * n + 1).choose n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 1) / (2 * (n : ℂ) + 1) := by
          rw [eq_div_iff h2n1]; linear_combination -((n : ℂ) + 1) * hchoose
    _ = ((4 : ℂ) ^ n / ((n : ℂ) + 1) * gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ)) *
          ((n : ℂ) + 1) * ((n : ℂ) + 1) / (2 * (n : ℂ) + 1) := by rw [hratio]
    _ = (4 : ℂ) ^ n / (2 * (n : ℂ) + 1) * gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ) *
          ((n : ℂ) + 1) := by field_simp [hn1, h2n1]

/-- First intermediate identity in the proof of Corollary 1 (`main.tex`, lines 304–309), obtained by
differentiating Proposition 1 / Proposition 2 with respect to `ℓ` at `ℓ = 1 / 2`. -/
theorem cor1_deriv_prop1_at_half (n : ℕ) :
    -4 * (∑ k ∈ Finset.range (2 * n + 1),
        (-1 / 2 : ℚ) ^ k * ((2 * n).choose k : ℚ) * 4 ^ k / ((k : ℚ) + 1) ^ 2) -
      2 * (∑ k ∈ Finset.range (2 * n + 1),
        (-1 / 2 : ℚ) ^ k * ((2 * n).choose k : ℚ) * 4 ^ k * harmonic k / ((k : ℚ) + 1)) =
      2 * (harmonic (n + 1) - 2 * harmonic (2 * n + 2)) / (2 * (n : ℚ) + 1) := by
  apply Rat.cast_injective (α := ℂ)
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div,
    Rat.cast_pow, Rat.cast_one, Rat.cast_natCast, Rat.cast_add]
  have heq :
      (fun ℓ : ℂ ↦ ∑ k ∈ range (2 * n + 1),
          (-1 / 2 : ℂ) ^ k *
            (((2 * n).choose k : ℂ) * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) /
              gammaChoose ((k : ℂ) + ℓ) (k : ℂ))) =ᶠ[nhds (1 / 2 : ℂ)]
        fun ℓ : ℂ ↦
          (2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ) /
            gammaChoose ((n : ℂ) + ℓ) (n : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with ℓ hℓ
    have hp := prop2_knuthOldSum_ratio_gammaChoose (2 * n)
      (two_mul_add_one_ne_neg_nat_of_ball_half hℓ)
    simpa [even_two_mul n, Nat.mul_div_right n two_pos] using hp
  have hpow_four : (2 : ℂ)⁻¹ ^ (2 * n) * (4 : ℂ) ^ n = 1 := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have hval_half :
      ∑ k ∈ range (2 * n + 1),
          (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * (4 : ℂ) ^ k / ((k : ℂ) + 1) =
        1 / (2 * (n : ℂ) + 1) := by
    have h0 := heq.self_of_nhds
    calc
      ∑ k ∈ range (2 * n + 1),
          (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * (4 : ℂ) ^ k / ((k : ℂ) + 1)
          = ∑ k ∈ range (2 * n + 1),
              (-1 / 2 : ℂ) ^ k *
                (((2 * n).choose k : ℂ) *
                  gammaChoose (2 * (k : ℂ) + 2 * (1 / 2 : ℂ)) (k : ℂ) /
                    gammaChoose ((k : ℂ) + 1 / 2) (k : ℂ)) := by
              refine sum_congr rfl fun k _ ↦ ?_
              rw [mul_div_assoc ((2 * n).choose k : ℂ), gammaChoose_ratio_at_half k]
              ring
      _ = (2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ) /
            gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ) := h0
      _ = (2 : ℂ)⁻¹ ^ (2 * n) * ((4 : ℂ) ^ n / (2 * (n : ℂ) + 1)) := by
            rw [mul_div_assoc, choose_two_mul_div_gammaChoose_half n]
      _ = 1 / (2 * (n : ℂ) + 1) := by
            rw [← mul_div_assoc, hpow_four]
  have hden_ne (k : ℕ) : gammaChoose ((k : ℂ) + 1 / 2) (k : ℂ) ≠ 0 :=
    gammaChoose_ne_zero (fun m hm ↦ half_add_one_ne_neg_nat (m + k)
        (by push_cast; linear_combination hm)) (fun m hm ↦ one_ne_neg_nat (m + k)
        (by push_cast; linear_combination hm)) (fun m hm ↦ half_add_one_ne_neg_nat m
        (by linear_combination hm))
  have hd_term (k : ℕ) :
      HasDerivAt
        (fun ℓ : ℂ ↦ gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) /
          gammaChoose ((k : ℂ) + ℓ) (k : ℂ))
        ((4 : ℂ) ^ k / ((k : ℂ) + 1) *
          (2 - (harmonic k : ℂ) - 2 / ((k : ℂ) + 1))) (1 / 2) := by
    have hnum := hasDerivAt_gammaChoose_two_mul_add_two_mul k
      two_mul_half_add_one_ne_neg_nat
    have hden := hasDerivAt_gammaChoose_add_nat_const (n := k) (k := k) le_rfl
      half_add_one_ne_neg_nat
    refine (hnum.div hden (hden_ne k)).congr_deriv ?_
    have hsimp :
        (gammaChoose (2 * (k : ℂ) + 2 * (1 / 2 : ℂ)) (k : ℂ) *
            (2 * (Complex.digamma (2 * (k : ℂ) + 2 * (1 / 2 : ℂ) + 1) -
              Complex.digamma ((k : ℂ) + 2 * (1 / 2 : ℂ) + 1))) *
            gammaChoose ((k : ℂ) + 1 / 2) (k : ℂ) -
          gammaChoose (2 * (k : ℂ) + 2 * (1 / 2 : ℂ)) (k : ℂ) *
            (gammaChoose ((k : ℂ) + 1 / 2) (k : ℂ) *
              (Complex.digamma ((k : ℂ) + 1 / 2 + 1) -
                Complex.digamma (((k - k : ℕ) : ℂ) + 1 / 2 + 1)))) /
          gammaChoose ((k : ℂ) + 1 / 2) (k : ℂ) ^ 2 =
        (gammaChoose (2 * (k : ℂ) + 2 * (1 / 2 : ℂ)) (k : ℂ) /
            gammaChoose ((k : ℂ) + 1 / 2) (k : ℂ)) *
          (2 * (Complex.digamma (((2 * k + 1 : ℕ) : ℂ) + 1) -
              Complex.digamma (((k + 1 : ℕ) : ℂ) + 1)) -
            (Complex.digamma ((k : ℂ) + 1 / 2 + 1) - Complex.digamma ((1 / 2 : ℂ) + 1))) := by
      have ha1 : 2 * (k : ℂ) + 2 * (1 / 2 : ℂ) + 1 = ((2 * k + 1 : ℕ) : ℂ) + 1 := by
        push_cast; ring
      have ha2 : (k : ℂ) + 2 * (1 / 2 : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
      have ha3 : ((k - k : ℕ) : ℂ) + 1 / 2 + 1 = (1 / 2 : ℂ) + 1 := by simp
      rw [ha1, ha2, ha3]
      field_simp [hden_ne k]
    rw [hsimp, gammaChoose_ratio_at_half k, digamma_nat_add_one_sub (2 * k + 1) (k + 1),
      digamma_nat_add_three_halves_sub k, harmonic_succ (2 * k + 1), harmonic_succ k]
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h2k2 : (2 : ℂ) * (k : ℂ) + 1 + 1 = 2 * ((k : ℂ) + 1) := by ring
    simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast
    rw [h2k2]
    field_simp [hk1]
    ring
  have hd_lhs :
      HasDerivAt
        (fun ℓ : ℂ ↦ ∑ k ∈ range (2 * n + 1),
            (-1 / 2 : ℂ) ^ k *
              (((2 * n).choose k : ℂ) * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) /
                gammaChoose ((k : ℂ) + ℓ) (k : ℂ)))
        (∑ k ∈ range (2 * n + 1),
            (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * ((4 : ℂ) ^ k / ((k : ℂ) + 1)) *
              (2 - (harmonic k : ℂ) - 2 / ((k : ℂ) + 1))) (1 / 2) := by
    have hsum := HasDerivAt.fun_sum (u := range (2 * n + 1)) fun k _ ↦
      ((hd_term k).const_mul ((2 * n).choose k : ℂ)).const_mul ((-1 / 2 : ℂ) ^ k)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ℓ ↦ ?_)).congr_deriv ?_
    · refine sum_congr rfl fun k _ ↦ by ring
    · refine sum_congr rfl fun k _ ↦ by ring
  have hd_rhs :
      HasDerivAt
        (fun ℓ : ℂ ↦ (2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ) /
          gammaChoose ((n : ℂ) + ℓ) (n : ℂ))
        ((-(2 * (harmonic (2 * n + 2) : ℂ) - (harmonic (n + 1) : ℂ) - 2)) /
          (2 * (n : ℂ) + 1)) (1 / 2) := by
    have hden := hasDerivAt_gammaChoose_add_nat_const (n := n) (k := n) le_rfl
      half_add_one_ne_neg_nat
    have h := (hasDerivAt_const (1 / 2 : ℂ)
        ((2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ))).div hden (hden_ne n)
    refine h.congr_deriv ?_
    have hsub : ((n - n : ℕ) : ℂ) + 1 / 2 + 1 = (1 / 2 : ℂ) + 1 := by simp
    have hval : (2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ) /
        gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ) = 1 / (2 * (n : ℂ) + 1) := by
      rw [mul_div_assoc, choose_two_mul_div_gammaChoose_half n, ← mul_div_assoc, hpow_four]
    rw [hsub, digamma_nat_add_three_halves_sub n]
    have hstep :
        (0 * gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ) -
            (2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ) *
              (gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ) *
                (2 * (harmonic (2 * n + 2) : ℂ) - (harmonic (n + 1) : ℂ) - 2))) /
            gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ) ^ 2
            = -(((2 : ℂ)⁻¹ ^ (2 * n) * ((2 * n).choose n : ℂ) /
                  gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ)) *
                (2 * (harmonic (2 * n + 2) : ℂ) - (harmonic (n + 1) : ℂ) - 2)) := by
      have hg := hden_ne n
      field_simp [hg]
      ring
    rw [hstep, hval]
    ring
  have hderiv := (hd_lhs.congr_of_eventuallyEq heq.symm).unique hd_rhs
  have hsplit :
      ∑ k ∈ range (2 * n + 1),
          (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * ((4 : ℂ) ^ k / ((k : ℂ) + 1)) *
            (2 - (harmonic k : ℂ) - 2 / ((k : ℂ) + 1)) =
        2 * (∑ k ∈ range (2 * n + 1),
            (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * (4 : ℂ) ^ k / ((k : ℂ) + 1)) -
          (∑ k ∈ range (2 * n + 1),
            (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * (4 : ℂ) ^ k * (harmonic k : ℂ) /
              ((k : ℂ) + 1)) -
          2 * (∑ k ∈ range (2 * n + 1),
            (-1 / 2 : ℂ) ^ k * ((2 * n).choose k : ℂ) * (4 : ℂ) ^ k / ((k : ℂ) + 1) ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp [hk1]
  rw [hsplit, hval_half] at hderiv
  have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
  field_simp [h2n1] at hderiv ⊢
  linear_combination 2 * hderiv

private lemma ascPochhammer_eval_neg_nat {K : Type*} [Field K] [CharZero K] {m k : ℕ}
    (hkm : k ≤ m) :
    (ascPochhammer K k).eval (-(m : K)) = (-1 : K) ^ k * (m.choose k : K) * (k ! : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih (Nat.le_of_succ_le hkm)]
    have hchoose : (m.choose (k + 1) : K) * ((k + 1 : ℕ) : K) =
        (m.choose k : K) * ((m - k : ℕ) : K) := by
      exact_mod_cast Nat.choose_succ_right_eq m k
    have hsub : ((m - k : ℕ) : K) = (m : K) - (k : K) := Nat.cast_sub (Nat.le_of_succ_le hkm)
    rw [Nat.factorial_succ, pow_succ]
    push_cast at hchoose ⊢
    rw [hsub] at hchoose
    calc
      (-1 : K) ^ k * (m.choose k : K) * (k ! : K) * (-(m : K) + (k : K))
          = -((-1 : K) ^ k * (k ! : K) * ((m.choose k : K) * ((m : K) - (k : K)))) := by ring
      _ = -((-1 : K) ^ k * (k ! : K) * ((m.choose (k + 1) : K) * ((k : K) + 1))) := by
            rw [← hchoose]
      _ = (-1 : K) ^ k * (-1) * (m.choose (k + 1) : K) * (((k : K) + 1) * (k ! : K)) := by ring

/-- `₃F₂(2)` representation in the proof of Corollary 1 (`main.tex`, lines 311–316). -/
theorem cor1_sq_sum_eq_threeFtwo (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1),
        (-1 / 2 : ℝ) ^ k * ((2 * n).choose k : ℝ) * 4 ^ k / ((k : ℝ) + 1) ^ 2 =
      Hypergeometric.generalized ![1, 1, -2 * (n : ℝ)] ![2, 2] 2 := by
  have ha : (![1, 1, -2 * (n : ℝ)] : Fin 3 → ℝ) 2 = -((2 * n : ℕ) : ℝ) := by
    simp
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * n) ![2, 2] (2 : ℝ) ha,
    Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [show (-2 * (n : ℝ)) = -((2 * n : ℕ) : ℝ) by push_cast; ring,
    ascPochhammer_eval_one, ascPochhammer_eval_two, ascPochhammer_eval_neg_nat hkn]
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hpow : (-1 / 2 : ℝ) ^ k * (4 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    norm_num
  calc
    (-1 / 2 : ℝ) ^ k * ((2 * n).choose k : ℝ) * 4 ^ k / ((k : ℝ) + 1) ^ 2
        = (-1 : ℝ) ^ k * (2 : ℝ) ^ k * ((2 * n).choose k : ℝ) / ((k : ℝ) + 1) ^ 2 := by
            rw [mul_right_comm, hpow]
    _ = (k ! : ℝ) * (k ! : ℝ) * ((-1 : ℝ) ^ k * ((2 * n).choose k : ℝ) * (k ! : ℝ)) *
          (2 : ℝ) ^ k /
            ((k ! : ℝ) * (((k : ℝ) + 1) * (k ! : ℝ) * (((k : ℝ) + 1) * (k ! : ℝ)))) := by
          field_simp [hk_ne, hk1_ne]

/-- Rational generating-function sum in the proof of Corollary 1 (`main.tex`, lines 319–320). -/
theorem cor1_generating_sum (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ∑ k ∈ Finset.range (2 * n + 1),
        (-1 / 2 : ℝ) ^ k * ((2 * n).choose k : ℝ) * 4 ^ k * x ^ k / ((k : ℝ) + 1) =
      (2 * x * (1 - 2 * x) ^ (2 * n) - (1 - 2 * x) ^ (2 * n) + 1) /
        (2 * (2 * (n : ℝ) + 1) * x) := by
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hden : 2 * (2 * (n : ℝ) + 1) * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h2n1) hx
  rw [eq_div_iff hden]
  have hbin :
      (1 - 2 * x) ^ (2 * n + 1) =
        1 + ∑ k ∈ range (2 * n + 1),
          ((2 * n + 1).choose (k + 1) : ℝ) * (-2 * x) ^ (k + 1) := by
    have h := add_pow (-2 * x) (1 : ℝ) (2 * n + 1)
    rw [show (-2 * x : ℝ) + 1 = 1 - 2 * x by ring, sum_range_succ'] at h
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at h
    rw [h, add_comm]
    congr 1
    refine sum_congr rfl fun k _ ↦ by ring
  have hsum :
      (∑ k ∈ range (2 * n + 1),
          (-1 / 2 : ℝ) ^ k * ((2 * n).choose k : ℝ) * 4 ^ k * x ^ k / ((k : ℝ) + 1)) *
        (2 * (2 * (n : ℝ) + 1) * x) =
        -(∑ k ∈ range (2 * n + 1),
          ((2 * n + 1).choose (k + 1) : ℝ) * (-2 * x) ^ (k + 1)) := by
    rw [sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have hchoose : (2 * (n : ℝ) + 1) * ((2 * n).choose k : ℝ) =
        ((2 * n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (2 * n) k
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hpow : (-1 / 2 : ℝ) ^ k * (4 : ℝ) ^ k * x ^ k = (-2 * x) ^ k := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    rw [pow_succ]
    calc
      (-1 / 2 : ℝ) ^ k * ((2 * n).choose k : ℝ) * 4 ^ k * x ^ k / ((k : ℝ) + 1) *
          (2 * (2 * (n : ℝ) + 1) * x)
          = (-2 * x) ^ k * (2 * x) * ((2 * (n : ℝ) + 1) * ((2 * n).choose k : ℝ)) /
              ((k : ℝ) + 1) := by
              rw [← hpow]; ring
      _ = (-2 * x) ^ k * (2 * x) * (((2 * n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) /
            ((k : ℝ) + 1) := by rw [hchoose]
      _ = -(((2 * n + 1).choose (k + 1) : ℝ) * ((-2 * x) ^ k * (-2 * x))) := by
            field_simp [hk1]
  have hbin' :
      ∑ k ∈ range (2 * n + 1), ((2 * n + 1).choose (k + 1) : ℝ) * (-2 * x) ^ (k + 1) =
        (1 - 2 * x) ^ (2 * n + 1) - 1 := by
    linear_combination -hbin
  rw [hsum, hbin', pow_succ]
  ring

/-- Binomial absorption identity in the odd case of Corollary 1 (`main.tex`, line 338):
`(2n - k + 1) * C(2n + 1, k) / (2n + 1) = C(2n, k)`. -/
theorem cor1_binomial_identity (n k : ℕ) :
    (2 * (n : ℚ) - (k : ℚ) + 1) * ((2 * n + 1).choose k : ℚ) / (2 * (n : ℚ) + 1) =
      ((2 * n).choose k : ℚ) := by
  have h2n1 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
  rw [div_eq_iff h2n1]
  rcases le_or_gt k (2 * n + 1) with hk | hk
  · have hnat := Nat.choose_mul_succ_eq (2 * n) k
    have hcast : ((2 * n).choose k : ℚ) * ((2 * n + 1 : ℕ) : ℚ) =
        ((2 * n + 1).choose k : ℚ) * ((2 * n + 1 - k : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hk] at hcast
    push_cast at hcast
    linear_combination -hcast
  · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : 2 * n < k)]
    simp

/-- Concrete witness for Example 1 (`\eqref{equation3Hk}`) at `n = 2`. -/
theorem example1_witness_two :
    ∑ k ∈ Finset.range (2 * 2 + 1),
        (-1 / 2 : ℚ) ^ k * ((2 * k).choose k : ℚ) * (Nat.choose 4 k : ℚ) *
          (3 * harmonic k - 2 * harmonic (2 * k)) =
      9 / 16 := by
  have h := example1_reedDawson_harmonic 2
  norm_num [harmonic_succ, Nat.choose] at h ⊢
  exact h

end Papers.arxiv_2205_05905
