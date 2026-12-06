/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Karlsson, Massimiliano Pallich,
   "Volumes of spheres and special values of zeta functions of $\mathbb{Z}$ and
   $\mathbb{Z}/n\mathbb{Z}$", arXiv:2209.03590, https://arxiv.org/abs/2209.03590. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_03590.Defs
public import Papers.arxiv_2209_03590.SineAsymptotics

import PaperLib.Analysis.SpecialFunctions.CotangentSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Special Values of $\zeta_{\mathbb{Z}/n\mathbb{Z}}(s)$ and $\zeta(s)$

Formalization of Section 4 of Karlsson and Pallich,
*Volumes of spheres and special values of zeta functions of $\mathbb{Z}$ and
$\mathbb{Z}/n\mathbb{Z}$* (`arXiv:2209.03590`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_03590.zetaZMod_neg_nat_eq_sum_choose`, `zetaZMod_neg_nat_of_lt`:
  Merca's closed-form binomial evaluation of $\zeta_{\mathbb{Z}/n\mathbb{Z}}(-m)$ and the
  $m < n$ simplification $n \binom{2m}{m}$.
* `Papers.arxiv_2209_03590.zetaZMod_neg_half_sub_nat_eq_sum_cot`,
  `sum_Ico_sin_eq_cot_pi_div_two_mul`: Proposition 5, expressing
  $\zeta_{\mathbb{Z}/n\mathbb{Z}}(-1/2 - m)$ as a finite cotangent sum and specializing to
  $\sum_{k=1}^{n-1} \sin(\pi k / n) = \cot(\pi / (2n))$.
* `Papers.arxiv_2209_03590.sum_Ico_sin_asymptotic_all_orders`,
  `sum_Ico_sin_pow_even_asymptotic`, `sum_Ico_sin_cpow_neg_asymptotic` (re-exported from
  `Papers.arxiv_2209_03590.SineAsymptotics`): genuine Sidi / Friedli–Karlsson / Meiners–Vertman
  asymptotic expansions of $\sum_{k=1}^{n-1} \sin(\pi k / n)^{-s}$.
* `Papers.arxiv_2209_03590.riemannZeta_zero_from_asymptotic`,
  `riemannZeta_neg_odd_from_prop_sine`, `riemannZeta_neg_even_from_asymptotic`,
  `riemannZeta_neg_nat_from_discrete_circle`:
  deduction of $\zeta(0) = -1/2$, $\zeta(-2m) = 0$, and $\zeta(-m) = (-1)^m B_{m+1} / (m+1)$
  via Proposition 5, the cotangent Bernoulli expansion, and the sine-power asymptotics.
* `Papers.arxiv_2209_03590.riemannZeta_two_mul_from_functional_eq`,
  `riemannZeta_two`, `riemannZeta_four`: Euler's $\zeta(2m)$ formula via the functional equation.
* `Papers.arxiv_2209_03590.zetaZMod_one`, `zetaZMod_two`,
  `zetaZMod_two_counterexample_one`, `zetaZMod_two_counterexample_two`, `zetaZMod_two_ne_printed`:
  closed-form evaluations $\zeta_{\mathbb{Z}/n\mathbb{Z}}(1) = (n^2 - 1) / 12$ and
  $\zeta_{\mathbb{Z}/n\mathbb{Z}}(2) = (n^4 + 10 n^2 - 11) / 720$, together with counterexamples
  at $n = 1, 2$ and all $n \ge 1$ to the `+ 11` sign typo in the source paper.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.03590`), Section 4:
* Lines 308–309: `zetaZMod_neg_nat_eq_sum_choose`, `zetaZMod_neg_nat_of_lt`.
* Lines 311–317: `sum_Ico_sin_cpow_neg_asymptotic`, `sum_Ico_sin_pow_even_asymptotic`.
* Lines 325–358: `zetaZMod_neg_half_sub_nat_eq_sum_cot` (Proposition 5).
* Lines 359–386: `sum_Ico_sin_eq_cot_pi_div_two_mul`, `sum_Ico_sin_asymptotic_all_orders`,
  `riemannZeta_zero_from_asymptotic`, `riemannZeta_neg_odd_from_prop_sine`,
  `riemannZeta_neg_even_from_asymptotic`, `riemannZeta_neg_nat_from_discrete_circle`.
* Lines 388–390: `riemannZeta_two_mul_from_functional_eq`, `riemannZeta_two`, `riemannZeta_four`.
* Lines 399–404: `zetaZMod_one`, `zetaZMod_two`, `zetaZMod_two_counterexample_one`,
  `zetaZMod_two_counterexample_two`.

## Formalization Notes

In `main.tex` (`arXiv:2209.03590`), the formula for
$\zeta_{\mathbb{Z}/n\mathbb{Z}}(2)$ prints `(n^4 + 10 n^2 + 11) / 720` with a `+ 11` sign error;
the correct numerator is `n^4 + 10 n^2 - 11`, as witnessed by `zetaZMod_two`,
`zetaZMod_two_counterexample_one`, and `zetaZMod_two_counterexample_two`.
-/

public section

open scoped Real BigOperators Topology Nat
open Complex Filter Set Asymptotics

namespace Papers.arxiv_2209_03590

/-! ### 1. Exact Negative-Integer and Negative-Half-Integer Values -/

/-- Merca's closed-form binomial formula for $\zeta_{\mathbb{Z}/n\mathbb{Z}}(-m)$ ($n, m \ge 1$):
$$\zeta_{\mathbb{Z}/n\mathbb{Z}}(-m)
  = n \sum_{t = -\lfloor m/n \rfloor}^{\lfloor m/n \rfloor}
    (-1)^{t n} \binom{2m}{m + t n}.$$ -/
theorem zetaZMod_neg_nat_eq_sum_choose {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    zetaZMod n (-(m : ℂ)) =
      (n : ℂ) * ∑ t ∈ Finset.Icc (-((m / n : ℕ) : ℤ)) ((m / n : ℕ) : ℤ),
        (-1 : ℂ) ^ (t * (n : ℤ)) *
          (((2 * m).choose ((m : ℤ) + t * (n : ℤ)).toNat : ℕ) : ℂ) := by
  rw [zetaZMod_neg_nat]
  have hpow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
    rw [pow_mul]
    norm_num
  rw [hpow, Real.sum_Ico_sin_pow_two_mul hn hm]
  push_cast
  rfl

/-- For $1 \le m < n$, the discrete circle zeta function simplifies to
$\zeta_{\mathbb{Z}/n\mathbb{Z}}(-m) = n \binom{2m}{m}$. -/
theorem zetaZMod_neg_nat_of_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    zetaZMod n (-(m : ℂ)) = (n : ℂ) * (((2 * m).choose m : ℕ) : ℂ) := by
  rw [zetaZMod_neg_nat]
  have hpow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
    rw [pow_mul]
    norm_num
  rw [hpow, Real.sum_Ico_sin_pow_two_mul_of_lt hm hmn]
  push_cast
  rfl

/-- Closed-form finite cotangent formula for $\zeta_{\mathbb{Z}/n\mathbb{Z}}(-1/2 - m)$:
for every $n \ge 1$ and $m \ge 0$,
$$\zeta_{\mathbb{Z}/n\mathbb{Z}}\left(-\frac{1}{2} - m\right)
  = 2 \sum_{j=0}^{m} (-1)^{m-j} \binom{2m+1}{j}
    \cot\left(\frac{2m + 1 - 2j}{2n}\pi\right).$$ -/
theorem zetaZMod_neg_half_sub_nat_eq_sum_cot {n m : ℕ} (hn : 1 ≤ n) :
    zetaZMod n (-(1 / 2 : ℂ) - (m : ℂ)) =
      2 * ∑ j ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (m - j) * (((2 * m + 1).choose j : ℕ) : ℂ) *
          ((Real.cot (((2 * m + 1 - 2 * (j : ℝ)) / (2 * (n : ℝ))) * Real.pi) : ℝ) : ℂ) := by
  rw [zetaZMod_neg_half_sub_nat, Real.sum_Ico_sin_pow_two_mul_add_one hn m]
  have h24 : (2 : ℝ) ^ (2 * m + 1) * (1 / (4 : ℝ) ^ m) = 2 := by
    rw [pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have h4ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h4ne]
  rw [← mul_assoc, h24]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  ring

/-- Specialization of `zetaZMod_neg_half_sub_nat_eq_sum_cot` to $m = 0$: for $n \ge 1$,
$\sum_{k=1}^{n-1} \sin(\pi k / n) = \cot(\pi / (2n))$. -/
theorem sum_Ico_sin_eq_cot_pi_div_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) =
      Real.cot (Real.pi / (2 * (n : ℝ))) := by
  have h := Real.sum_Ico_sin_pow_two_mul_add_one hn 0
  simp only [mul_zero, zero_add, pow_one, pow_zero, div_one, one_mul, Finset.range_one,
    Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one] at h
  simpa using h

/-! ### 2. Exact Positive-Integer Values and Counterexamples to the Source Typo -/

/-- Closed-form value $\zeta_{\mathbb{Z}/n\mathbb{Z}}(1) = (n^2 - 1) / 12$ for $n \ge 1$. -/
theorem zetaZMod_one {n : ℕ} (hn : 1 ≤ n) :
    zetaZMod n 1 = ((n : ℂ) ^ 2 - 1) / 12 := by
  have h := zetaZMod_pos_nat n 1
  simp only [Nat.cast_one, pow_one, mul_one] at h
  rw [h]
  have hsum : ∑ k ∈ Finset.Ico 1 n, (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2)⁻¹ =
      ((n : ℝ) ^ 2 - 1) / 3 := by
    simpa only [one_div] using Real.sum_Ico_inv_sin_sq hn
  rw [hsum]
  push_cast
  ring

/-- Closed-form value $\zeta_{\mathbb{Z}/n\mathbb{Z}}(2) = (n^4 + 10 n^2 - 11) / 720$
for $n \ge 1$ (correcting the `+ 11` sign typo in the source paper). -/
theorem zetaZMod_two {n : ℕ} (hn : 1 ≤ n) :
    zetaZMod n 2 = ((n : ℂ) ^ 4 + 10 * (n : ℂ) ^ 2 - 11) / 720 := by
  have h := zetaZMod_pos_nat n 2
  simp only [Nat.cast_ofNat] at h
  rw [h]
  have hsum : ∑ k ∈ Finset.Ico 1 n, (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 4)⁻¹ =
      ((n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 2 - 11) / 45 := by
    simpa only [one_div] using Real.sum_Ico_inv_sin_pow_four hn
  rw [hsum]
  push_cast
  ring

/-- Counterexample at $n = 1$ to the `+ 11` typo in the source paper:
$\zeta_{\mathbb{Z}/1\mathbb{Z}}(2) = 0 \neq (1^4 + 10 \cdot 1^2 + 11) / 720 = 11 / 360$. -/
theorem zetaZMod_two_counterexample_one :
    zetaZMod 1 2 ≠ ((1 : ℂ) ^ 4 + 10 * (1 : ℂ) ^ 2 + 11) / 720 := by
  rw [zetaZMod_two (by norm_num)]
  norm_num

/-- Counterexample at $n = 2$ to the `+ 11` typo in the source paper:
$\zeta_{\mathbb{Z}/2\mathbb{Z}}(2) = 1 / 16 \neq (2^4 + 10 \cdot 2^2 + 11) / 720 = 67 / 720$. -/
theorem zetaZMod_two_counterexample_two :
    zetaZMod 2 2 ≠ ((2 : ℂ) ^ 4 + 10 * (2 : ℂ) ^ 2 + 11) / 720 := by
  rw [zetaZMod_two (by norm_num)]
  norm_num

/-- For every integer $n \ge 1$, the printed `+ 11` expression in `main.tex:403` differs from
$\zeta_{\mathbb{Z}/n\mathbb{Z}}(2)$ (by $-11 / 360 \neq 0$). -/
theorem zetaZMod_two_ne_printed {n : ℕ} (hn : 1 ≤ n) :
    zetaZMod n 2 ≠ ((n : ℂ) ^ 4 + 10 * (n : ℂ) ^ 2 + 11) / 720 := by
  rw [zetaZMod_two hn]
  intro heq
  have h0 : (-22 : ℂ) / 720 = 0 := by linear_combination heq
  norm_num at h0

/-! ### 3. Uniqueness of Asymptotic Coefficients and Special Values of $\zeta(s)$ -/

/-- If $a \cdot n^{-d} = O(n^{-(d + \delta)})$ as $n \to \infty$ with $\delta > 0$, then $a = 0$. -/
private lemma eq_zero_of_mul_zpow_isBigO {a : ℂ} {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : (fun n : ℕ ↦ a * (n : ℂ) ^ (-(d : ℤ)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-((d : ℝ) + δ)))) : a = 0 := by
  by_contra ha
  obtain ⟨C, hC⟩ := h.bound
  rw [eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set B : ℝ := (|C| / ‖a‖ + 1) ^ (δ⁻¹)
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((max N₀ 1 : ℕ) : ℝ) B)
  have hn1 : max N₀ 1 ≤ n := by
    have : ((max N₀ 1 : ℕ) : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    exact_mod_cast le_of_lt this
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn1))
  have hbn := hN₀ n (le_trans (le_max_left _ _) hn1)
  have hnorm_l : ‖a * (n : ℂ) ^ (-(d : ℤ))‖ = ‖a‖ * (n : ℝ) ^ (-(d : ℝ)) := by
    rw [norm_mul, norm_zpow, Complex.norm_natCast, Real.rpow_neg (le_of_lt hn_pos),
      zpow_neg, zpow_natCast, Real.rpow_natCast]
  have hnorm_r : ‖(n : ℝ) ^ (-((d : ℝ) + δ))‖ = (n : ℝ) ^ (-(d : ℝ)) * (n : ℝ) ^ (-δ) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _),
      show -((d : ℝ) + δ) = -(d : ℝ) + (-δ) by ring, Real.rpow_add hn_pos]
  rw [hnorm_l, hnorm_r] at hbn
  have hpow_pos : 0 < (n : ℝ) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hnd_pos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
  have h1 : ‖a‖ ≤ |C| * (n : ℝ) ^ (-δ) := by
    have hstep : ‖a‖ * (n : ℝ) ^ (-(d : ℝ)) ≤
        (|C| * (n : ℝ) ^ (-δ)) * (n : ℝ) ^ (-(d : ℝ)) := by
      have : C * ((n : ℝ) ^ (-(d : ℝ)) * (n : ℝ) ^ (-δ)) ≤
          |C| * ((n : ℝ) ^ (-(d : ℝ)) * (n : ℝ) ^ (-δ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      linarith
    exact le_of_mul_le_mul_right hstep hpow_pos
  have h2 : (n : ℝ) ^ δ ≤ |C| / ‖a‖ := by
    rw [le_div_iff₀ ha_pos]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hnd_pos)
    rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    linarith
  have h3 : B < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hB_nn : 0 ≤ |C| / ‖a‖ + 1 := by positivity
  have h4 : |C| / ‖a‖ + 1 < (n : ℝ) ^ δ := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hB_nn _) h3 hδ
    rwa [← Real.rpow_mul hB_nn, inv_mul_cancel₀ (ne_of_gt hδ), Real.rpow_one] at hpow
  linarith

/-- Value of the Riemann zeta function at $s = 0$: $\zeta(0) = -1 / 2$, deduced by specializing
`sum_Ico_sin_cpow_neg_asymptotic` to $s = 0$, where $\sum_{k=1}^{n-1} 1 = n - 1$ matches
$\frac{1}{\sqrt{\pi}} \frac{\Gamma(1/2)}{\Gamma(1)} n + 2 \zeta(0) + O(n^{-3})$. -/
theorem riemannZeta_zero_from_asymptotic : riemannZeta 0 = -1 / 2 := by
  have hasymp := sum_Ico_sin_cpow_neg_asymptotic (s := (0 : ℂ)) (by norm_num) (by norm_num)
  have hgamma : ((1 / Real.sqrt Real.pi : ℝ) : ℂ) *
      Complex.Gamma (1 / 2 - (0 : ℂ) / 2) / Complex.Gamma (1 - (0 : ℂ) / 2) = 1 := by
    simp only [zero_div, sub_zero, Complex.Gamma_one, div_one, Complex.Gamma_one_half_eq]
    have hsqrt : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
    have hinv : ((1 / Real.sqrt Real.pi : ℝ) : ℂ) = 1 / ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      push_cast; rfl
    have hsqrt_eq : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
      push_cast; rfl
    rw [hinv, hsqrt_eq]
    field_simp [hsqrt_eq ▸ hsqrt]
  have hconst : (fun n : ℕ ↦ (-1 - 2 * riemannZeta 0) * (n : ℂ) ^ (-(0 : ℕ) : ℤ))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-((0 : ℕ) : ℝ) - 3)) := by
    have hcongr : (fun n : ℕ ↦
        (∑ k ∈ Finset.Ico 1 n, ((Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) ^ (-(0 : ℂ))) -
          (((1 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.Gamma (1 / 2 - (0 : ℂ) / 2) /
              Complex.Gamma (1 - (0 : ℂ) / 2) * (n : ℂ) +
            2 * (Real.pi : ℂ) ^ (-(0 : ℂ)) * riemannZeta 0 * (n : ℂ) ^ (0 : ℂ) +
            (0 : ℂ) / 3 * (Real.pi : ℂ) ^ (2 - (0 : ℂ)) * riemannZeta (0 - 2) *
              (n : ℂ) ^ ((0 : ℂ) - 2)))
        =ᶠ[atTop] fun n : ℕ ↦ (-1 - 2 * riemannZeta 0) * (n : ℂ) ^ (-(0 : ℕ) : ℤ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hgamma]
      simp only [neg_zero, Complex.cpow_zero, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        mul_one, one_mul, zero_div, zero_mul, add_zero, Nat.cast_zero, zpow_zero]
      rw [Nat.cast_sub hn, Nat.cast_one]
      ring
    refine hasymp.congr' hcongr ?_
    exact Eventually.of_forall fun n ↦ by simp
  have hzero : -1 - 2 * riemannZeta 0 = 0 := by
    refine eq_zero_of_mul_zpow_isBigO (d := 0) (δ := 3) (by norm_num) ?_
    simpa only [show -(((0 : ℕ) : ℝ) + 3) = -((0 : ℕ) : ℝ) - 3 by ring] using hconst
  linear_combination -hzero / 2

/-- Euler's formula at negative odd integers:
$$\zeta(-(2m + 1)) = -\frac{B_{2m+2}}{2m + 2},$$
proved by matching the all-orders Euler–Maclaurin expansion `sum_Ico_sin_asymptotic_all_orders`
against `sum_Ico_sin_eq_cot_pi_div_two_mul` and the cotangent Bernoulli Laurent series
(`Real.cot_sub_partialSum_isBigO`). -/
theorem riemannZeta_neg_odd_from_prop_sine (m : ℕ) :
    riemannZeta (-((2 * m + 1 : ℕ) : ℂ)) =
      -((bernoulli (2 * m + 2) : ℂ) / ((2 * m + 2 : ℕ) : ℂ)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hM : 1 ≤ m + 1 := by omega
    have hem := sum_Ico_sin_asymptotic_all_orders (m + 1) hM
    have hcot_o := Real.cot_sub_partialSum_isBigO (m + 2)
    have htend : Tendsto (fun n : ℕ ↦ Real.pi / (2 * (n : ℝ))) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
      · have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hmul := hinv.const_mul (Real.pi / 2)
        simp only [mul_zero] at hmul
        refine hmul.congr fun n ↦ ?_
        ring
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        exact ne_of_gt (div_pos Real.pi_pos (by positivity))
    have hcot_n := hcot_o.comp_tendsto htend
    have hcot_cast :
        (fun n : ℕ ↦
          ((Real.cot (Real.pi / (2 * (n : ℝ))) : ℝ) : ℂ) -
            ((2 / (Real.pi : ℂ)) * (n : ℂ) +
              ∑ j ∈ Finset.range (m + 1),
                ((-1 : ℂ) ^ (j + 1) * (2 : ℂ) * (bernoulli (2 * j + 2) : ℂ) /
                  ((2 * j + 2).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * j + 1) *
                  (n : ℂ) ^ (-(2 * j + 1 : ℤ))))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ) + 1))) := by
      have hscale :
          (fun n : ℕ ↦ |Real.pi / (2 * (n : ℝ))| ^ (2 * ((m + 2 : ℕ) : ℤ) - 1))
            =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ) + 1))) := by
        refine IsBigO.of_bound ((Real.pi / 2) ^ (2 * (m + 1) + 1))
          (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos : 0 < Real.pi / (2 * (n : ℝ)) := div_pos Real.pi_pos (by positivity)
        have hexp_z : (2 * ((m + 2 : ℕ) : ℤ) - 1) = ((2 * (m + 1) + 1 : ℕ) : ℤ) := by omega
        rw [abs_of_pos hpos, hexp_z, zpow_natCast,
          Real.norm_of_nonneg (pow_nonneg (le_of_lt hpos) _),
          Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _),
          show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) * (n : ℝ)⁻¹ by ring,
          mul_pow, inv_pow, ← Real.rpow_natCast (n : ℝ) (2 * (m + 1) + 1),
          ← Real.rpow_neg (le_of_lt hn_pos)]
        have hr : -((2 * (m + 1) + 1 : ℕ) : ℝ) = -(2 * ((m + 1 : ℕ) : ℝ) + 1) := by
          push_cast; ring
        rw [hr]
      have hcot_c := (hcot_n.trans hscale).norm_left
      refine IsBigO.trans ?_ hcot_c
      refine IsBigO.of_bound 1 (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_shift :
          ∑ k ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) *
              (Real.pi / (2 * (n : ℝ))) ^ (2 * (k : ℤ) - 1) =
          (2 / Real.pi) * (n : ℝ) +
            ∑ j ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ (j + 1) * 2 * (bernoulli (2 * j + 2) : ℝ) /
                ((2 * j + 2).factorial : ℝ)) * Real.pi ^ (2 * j + 1) *
                (n : ℝ) ^ (-(2 * j + 1 : ℤ)) := by
        rw [Finset.sum_range_succ']
        have h0 : (-1 : ℝ) ^ 0 * (2 : ℝ) ^ (2 * 0) * (bernoulli (2 * 0) : ℝ) / ((2 * 0)! : ℝ) *
            (Real.pi / (2 * (n : ℝ))) ^ (2 * ((0 : ℕ) : ℤ) - 1) = (2 / Real.pi) * (n : ℝ) := by
          simp [bernoulli_zero, inv_div]
          ring
        rw [h0, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h2j : 2 * (j + 1) = 2 * j + 2 := by omega
        have hpow_eq : (Real.pi / (2 * (n : ℝ))) ^ (2 * ((j + 1 : ℕ) : ℤ) - 1) =
            Real.pi ^ (2 * j + 1) / ((2 : ℝ) ^ (2 * j + 1) * (n : ℝ) ^ (2 * j + 1)) := by
          have hex : 2 * ((j + 1 : ℕ) : ℤ) - 1 = ((2 * j + 1 : ℕ) : ℤ) := by omega
          rw [hex, zpow_natCast, div_pow, mul_pow]
        have hzpow : (n : ℝ) ^ (-(2 * j + 1 : ℤ)) = ((n : ℝ) ^ (2 * j + 1))⁻¹ := by
          have hex : -(2 * j + 1 : ℤ) = -((2 * j + 1 : ℕ) : ℤ) := by omega
          rw [hex, zpow_neg, zpow_natCast]
        rw [h2j, hpow_eq, hzpow]
        have h2pow : (2 : ℝ) ^ (2 * j + 2) = 2 * (2 : ℝ) ^ (2 * j + 1) := by
          rw [pow_succ']
        have h2ne : (2 : ℝ) ^ (2 * j + 1) ≠ 0 := by positivity
        have hnne : (n : ℝ) ^ (2 * j + 1) ≠ 0 := by positivity
        rw [h2pow]
        field_simp [h2ne, hnne]
      have hcast_eq :
          ((Real.cot (Real.pi / (2 * (n : ℝ))) : ℝ) : ℂ) -
            ((2 / (Real.pi : ℂ)) * (n : ℂ) +
              ∑ j ∈ Finset.range (m + 1),
                ((-1 : ℂ) ^ (j + 1) * (2 : ℂ) * (bernoulli (2 * j + 2) : ℂ) /
                  ((2 * j + 2).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * j + 1) *
                  (n : ℂ) ^ (-(2 * j + 1 : ℤ))) =
          ((Real.cot (Real.pi / (2 * (n : ℝ))) -
            ∑ k ∈ Finset.range (m + 2),
              (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) * (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) *
                (Real.pi / (2 * (n : ℝ))) ^ (2 * (k : ℤ) - 1) : ℝ) : ℂ) := by
        rw [hsum_shift]
        push_cast
        rfl
      rw [hcast_eq, Complex.norm_real, one_mul, norm_norm]
      exact le_rfl
    have hdiff := hcot_cast.sub hem
    have hdiff_simp :
        (fun n : ℕ ↦
          (2 * ((-1 : ℂ) ^ m * (Real.pi : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) *
              riemannZeta (-((2 * m + 1 : ℕ) : ℂ)) -
            ((-1 : ℂ) ^ (m + 1) * (2 : ℂ) * (bernoulli (2 * m + 2) : ℂ) /
              ((2 * m + 2).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * m + 1)) *
            (n : ℂ) ^ (-(2 * m + 1 : ℤ)))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℝ) + 2))) := by
      have hexp : -(((2 * m + 1 : ℕ) : ℝ) + 2) = -(2 * ((m + 1 : ℕ) : ℝ) + 1) := by
        push_cast; ring
      rw [hexp]
      refine hdiff.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) EventuallyEq.rfl
      dsimp only
      rw [sum_Ico_sin_eq_cot_pi_div_two_mul hn]
      have hcpow_z (j : ℕ) :
          (n : ℂ) ^ (-((2 * j + 1 : ℕ) : ℂ)) = (n : ℂ) ^ (-(2 * j + 1 : ℤ)) := by
        rw [Complex.cpow_neg, Complex.cpow_natCast,
          show -(2 * j + 1 : ℤ) = -((2 * j + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      have hcancel :
          2 * ∑ j ∈ Finset.range (m + 1),
              ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
                riemannZeta (-((2 * j + 1 : ℕ) : ℂ)) * (n : ℂ) ^ (-((2 * j + 1 : ℕ) : ℂ)) -
            ∑ j ∈ Finset.range (m + 1),
              ((-1 : ℂ) ^ (j + 1) * (2 : ℂ) * (bernoulli (2 * j + 2) : ℂ) /
                ((2 * j + 2).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * j + 1) *
                (n : ℂ) ^ (-(2 * j + 1 : ℤ)) =
          (2 * ((-1 : ℂ) ^ m * (Real.pi : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) *
              riemannZeta (-((2 * m + 1 : ℕ) : ℂ)) -
            ((-1 : ℂ) ^ (m + 1) * (2 : ℂ) * (bernoulli (2 * m + 2) : ℂ) /
              ((2 * m + 2).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * m + 1)) *
            (n : ℂ) ^ (-(2 * m + 1 : ℤ)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
        have hprev :
            2 * ∑ j ∈ Finset.range m,
                ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
                  riemannZeta (-((2 * j + 1 : ℕ) : ℂ)) * (n : ℂ) ^ (-((2 * j + 1 : ℕ) : ℂ)) =
              ∑ j ∈ Finset.range m,
                ((-1 : ℂ) ^ (j + 1) * (2 : ℂ) * (bernoulli (2 * j + 2) : ℂ) /
                  ((2 * j + 2).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * j + 1) *
                  (n : ℂ) ^ (-(2 * j + 1 : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_range] at hj
          rw [ih j hj, hcpow_z j, Nat.factorial_succ (2 * j + 1)]
          have hfac : ((2 * j + 1).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have h2j2 : ((2 * j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show (2 * j + 1 + 1 : ℕ) = 2 * j + 2 by omega, Nat.cast_mul, pow_succ]
          field_simp [hfac, h2j2]
          ring
        rw [hprev, hcpow_z m]
        ring
      linear_combination hcancel
    have hcoeff0 :
        2 * ((-1 : ℂ) ^ m * (Real.pi : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) *
            riemannZeta (-((2 * m + 1 : ℕ) : ℂ)) -
          ((-1 : ℂ) ^ (m + 1) * (2 : ℂ) * (bernoulli (2 * m + 2) : ℂ) /
            ((2 * m + 2).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * m + 1) = 0 :=
      eq_zero_of_mul_zpow_isBigO (d := 2 * m + 1) (δ := 2) (by norm_num)
        (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hdiff_simp)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfac_ne : ((2 * m + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2m2_ne : ((2 * m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlead_ne :
        2 * ((-1 : ℂ) ^ m * (Real.pi : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) ≠ 0 := by
      refine mul_ne_zero (by norm_num)
        (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hpi_ne)) hfac_ne)
    apply mul_left_cancel₀ hlead_ne
    have hfac2 :
        ((2 * m + 2).factorial : ℂ) = ((2 * m + 2 : ℕ) : ℂ) * ((2 * m + 1).factorial : ℂ) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have heq0 :
        2 * ((-1 : ℂ) ^ m * (Real.pi : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) *
          riemannZeta (-((2 * m + 1 : ℕ) : ℂ)) =
        ((-1 : ℂ) ^ (m + 1) * (2 : ℂ) * (bernoulli (2 * m + 2) : ℂ) /
          ((2 * m + 2).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * m + 1) := sub_eq_zero.mp hcoeff0
    rw [heq0, hfac2, pow_succ]
    field_simp [hfac_ne, h2m2_ne]

/-- Trivial zeros of the Riemann zeta function:
for every $m \ge 1$, $\zeta(-2m) = 0$, deduced by comparing the exact Merca identity
`zetaZMod_neg_nat_of_lt` (for $n > m$) with `sum_Ico_sin_pow_even_asymptotic`. -/
theorem riemannZeta_neg_even_from_asymptotic (m : ℕ) (hm : 1 ≤ m) :
    riemannZeta (-((2 * m : ℕ) : ℂ)) = 0 := by
  have hasymp := sum_Ico_sin_pow_even_asymptotic m hm
  have hsmall :
      (fun n : ℕ ↦
        (2 * (Real.pi : ℂ) ^ (2 * m) * riemannZeta (-((2 * m : ℕ) : ℂ))) *
          (n : ℂ) ^ (-(2 * m : ℤ)))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(((2 * m : ℕ) : ℝ) + 1))) := by
    have hneg := hasymp.neg_left
    refine hneg.congr' (eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩)
      (Eventually.of_forall fun n ↦ by push_cast; ring_nf)
    have hlt : m < n := by omega
    have hexact := zetaZMod_neg_nat_of_lt hm hlt
    rw [zetaZMod_neg_nat] at hexact
    have h4m : (2 : ℂ) ^ (2 * m) = (4 : ℂ) ^ m := by
      rw [pow_mul]; norm_num
    have h4ne : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsum_eq : ((∑ k ∈ Finset.Ico 1 n,
        Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ (2 * m) : ℝ) : ℂ) =
        (((2 * m).choose m : ℂ) / (4 : ℂ) ^ m) * (n : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, h4m] at hexact
      apply mul_left_cancel₀ h4ne
      rw [hexact]
      field_simp [h4ne]
    dsimp only
    rw [hsum_eq]
    have hpow : (n : ℂ) ^ (-((2 * m : ℕ) : ℂ)) = (n : ℂ) ^ (-(2 * m : ℤ)) := by
      rw [Complex.cpow_neg, Complex.cpow_natCast,
        show -(2 * m : ℤ) = -((2 * m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [hpow]
    ring
  have hprod0 : 2 * (Real.pi : ℂ) ^ (2 * m) * riemannZeta (-((2 * m : ℕ) : ℂ)) = 0 :=
    eq_zero_of_mul_zpow_isBigO (d := 2 * m) (δ := 1) (by norm_num)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsmall)
  have hcoef_ne : (2 : ℂ) * (Real.pi : ℂ) ^ (2 * m) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact (mul_eq_zero.mp hprod0).resolve_left hcoef_ne

/-- Combined Euler formula at all negative integers:
for every $m \ge 1$, $\zeta(-m) = (-1)^m B_{m+1} / (m + 1)$, obtained by combining
`riemannZeta_neg_odd_from_prop_sine` and `riemannZeta_neg_even_from_asymptotic`. -/
theorem riemannZeta_neg_nat_from_discrete_circle (m : ℕ) (hm : 1 ≤ m) :
    riemannZeta (-(m : ℂ)) = (-1 : ℂ) ^ m * (bernoulli (m + 1) : ℂ) / ((m : ℂ) + 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    have h2k : k + k = 2 * k := by omega
    rw [h2k]
    have h0 := riemannZeta_neg_even_from_asymptotic k hk
    have hb0 : bernoulli (2 * k + 1) = 0 := bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)
    rw [h0, hb0]
    simp
  · have hodd := riemannZeta_neg_odd_from_prop_sine k
    have hsign : (-1 : ℂ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    rw [hodd, hsign]
    push_cast
    ring

/-! ### 4. Euler's Even Positive-Integer Values via the Functional Equation -/

/-- Euler's formula for $\zeta(2m)$: for every $m \ge 1$,
$$\zeta(2m) = (-1)^{m+1} \frac{2^{2m-1} \pi^{2m} B_{2m}}{(2m)!},$$
deduced from `riemannZeta_neg_odd_from_prop_sine` via the functional equation
`riemannZeta_one_sub`. -/
theorem riemannZeta_two_mul_from_functional_eq {m : ℕ} (hm : 1 ≤ m) :
    riemannZeta (2 * (m : ℂ)) =
      (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (2 * m - 1) * (Real.pi : ℂ) ^ (2 * m) *
        (bernoulli (2 * m) : ℂ) / ((2 * m).factorial : ℂ) := by
  have hfe := riemannZeta_one_sub
    (s := (2 * (m : ℂ)))
    (fun k ↦ by
      intro h
      have hre := congr_arg Complex.re h
      simp at hre
      have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith)
    (by
      intro h
      have hre := congr_arg Complex.re h
      simp at hre
      have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith)
  have hneg_arg : 1 - 2 * (m : ℂ) = -((2 * (m - 1) + 1 : ℕ) : ℂ) := by
    have hnat : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast
    ring
  have hneg_val := riemannZeta_neg_odd_from_prop_sine (m - 1)
  have h2m_sub : 2 * (m - 1) + 2 = 2 * m := by omega
  rw [h2m_sub] at hneg_val
  rw [hneg_arg, hneg_val] at hfe
  have hgamma : Complex.Gamma (2 * (m : ℂ)) = ((2 * m - 1).factorial : ℂ) := by
    have hcast : 2 * (m : ℂ) = ((2 * m - 1 : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      push_cast
      ring
    rw [hcast, Complex.Gamma_nat_eq_factorial]
  have hcos : Complex.cos ((Real.pi : ℂ) * (2 * (m : ℂ)) / 2) = (-1 : ℂ) ^ m := by
    have harg : (Real.pi : ℂ) * (2 * (m : ℂ)) / 2 = (((m : ℝ) * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast
    rfl
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-(2 * (m : ℂ))) =
      ((2 : ℂ) ^ (2 * m) * (Real.pi : ℂ) ^ (2 * m))⁻¹ := by
    have hex : 2 * (m : ℂ) = ((2 * m : ℕ) : ℂ) := by push_cast; rfl
    rw [hex, Complex.cpow_neg, Complex.cpow_natCast, mul_pow]
  rw [hgamma, hcos, hcpow] at hfe
  have h2ne : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpine : (Real.pi : ℂ) ^ (2 * m) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfac_ne : ((2 * m - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2m_ne : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsign_ne : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac_rel : ((2 * m).factorial : ℂ) = ((2 * m : ℕ) : ℂ) * ((2 * m - 1).factorial : ℂ) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
    rw [Nat.factorial_succ, show (2 * m - 1) + 1 = 2 * m by omega, Nat.cast_mul]
  have hpow2 : (2 : ℂ) ^ (2 * m) = 2 * (2 : ℂ) ^ (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
    rw [pow_succ']
  have hcoef_ne :
      2 * ((2 : ℂ) ^ (2 * m) * (Real.pi : ℂ) ^ (2 * m))⁻¹ *
        ((2 * m - 1).factorial : ℂ) * (-1 : ℂ) ^ m ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) hfac_ne) hsign_ne
    exact inv_ne_zero (mul_ne_zero h2ne hpine)
  apply mul_left_cancel₀ hcoef_ne
  rw [← hfe, hfac_rel, hpow2, pow_succ]
  have h2m1_ne : (2 : ℂ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsign_sq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  field_simp [h2m1_ne, hpine, hfac_ne, h2m_ne]
  linear_combination (bernoulli (2 * m) : ℂ) * hsign_sq

/-- Euler's Basel identity $\zeta(2) = \pi^2 / 6$. -/
theorem riemannZeta_two : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
  have h := riemannZeta_two_mul_from_functional_eq (m := 1) le_rfl
  norm_num [Nat.factorial] at h
  rw [h]
  ring

/-- Euler's identity $\zeta(4) = \pi^4 / 90$. -/
theorem riemannZeta_four : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := by
  have h := riemannZeta_two_mul_from_functional_eq (m := 2) (by norm_num)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    norm_num [bernoulli'_four]
  norm_num [Nat.factorial, hb4] at h
  rw [h]
  ring

end Papers.arxiv_2209_03590
