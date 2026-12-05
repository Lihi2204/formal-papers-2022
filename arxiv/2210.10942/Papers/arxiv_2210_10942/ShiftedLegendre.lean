module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. M. S. Lima, "Lecture notes on Legendre
   polynomials: their origin and main properties", arXiv:2210.10942 (v2),
   https://arxiv.org/abs/2210.10942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10942.LegendreFrobenius
public import Papers.arxiv_2210_10942.LegendreOrthogonality

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Shifted Legendre Polynomials, Rodrigues Formula, Moments, and Beukers Bounds

This module formalizes shifted Legendre polynomials `Polynomial.shiftedLegendre n` over `ℝ` via
the affine pullback `1 - 2 * x` from `Polynomial.legendre`, including endpoint and midpoint
evaluations (`shiftedLegendre_aeval_zero`, `shiftedLegendre_two_mul_add_one_aeval_half`,
`shiftedLegendre_two_mul_aeval_half`), reflection symmetry about `1 / 2`, the expanded double-sum
representation, Beukers' simplified single-sum formula and low-degree evaluations
(`shiftedLegendre_zero_aeval`, `shiftedLegendre_one_aeval`, `shiftedLegendre_two_aeval`,
`shiftedLegendre_three_aeval`, `shiftedLegendre_four_aeval`, `shiftedLegendre_five_aeval`),
nonzero alternating-sign integer coefficients (`coeff_shiftedLegendre_eq_neg_one_pow_mul`),
Rodrigues' differentiation formula, the general Leibniz double sum, `[0, 1]` orthogonality and
norm (`integral_shiftedLegendre_mul_ne`, `integral_shiftedLegendre_sq`) with `hatShiftedLegendre`,
`[0, 1]` moments (`integral_shiftedLegendre_zero_interval`, `integral_shiftedLegendre_eq_zero`,
`integral_pow_mul_shiftedLegendre_eq_zero`, `integral_pow_mul_shiftedLegendre_self`), repeated
integration by parts on `[0, 1]`, and sharp Beukers integral bounds.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2210_10942

open MeasureTheory
open scoped BigOperators Interval Nat Polynomial

private lemma neg_one_pow_mul_self' (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]; norm_num

private lemma iteratedDeriv_poly_eval (p : ℝ[X]) (d : ℕ) (x : ℝ) :
    iteratedDeriv d (fun y : ℝ ↦ p.eval y) x = (Polynomial.derivative^[d] p).eval x := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun y : ℝ ↦ p.eval y) = fun y ↦ p.derivative.eval y :=
      funext fun y ↦ (p.hasDerivAt y).deriv
    rw [hd, ih]

private lemma eval_iterate_derivative_X_sub_C_pow_mul' (a : ℝ) {n k : ℕ} (hk : k < n)
    (q : ℝ[X]) :
    (Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ n * q)).eval a = 0 := by
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [Polynomial.iterate_derivative_X_sub_pow, zero_pow (by omega : n - (k - j) ≠ 0)]

private lemma eval_iterate_derivative_X_mul_one_sub_X_pow_endpoints {n k : ℕ} (hk : k < n) :
    (Polynomial.derivative^[k] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval 0 = 0 ∧
      (Polynomial.derivative^[k]
        (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [show (Polynomial.X : ℝ[X]) ^ n = (Polynomial.X - Polynomial.C (0 : ℝ)) ^ n by simp]
    exact eval_iterate_derivative_X_sub_C_pow_mul' 0 hk _
  · rw [show (Polynomial.X : ℝ[X]) ^ n * (1 - Polynomial.X : ℝ[X]) ^ n =
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ n * ((-Polynomial.X : ℝ[X]) ^ n) by
      rw [← mul_pow, ← mul_pow]; congr 1; simp; ring]
    exact eval_iterate_derivative_X_sub_C_pow_mul' 1 hk _

private lemma integral_comp_one_sub_two_mul (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, f (1 - 2 * x)) = (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, f u := by
  have h := intervalIntegral.integral_comp_sub_mul (f := f) (a := (0 : ℝ)) (b := 1)
    (c := (2 : ℝ)) (by norm_num) (1 : ℝ)
  rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num, show (1 : ℝ) - 2 * 0 = 1 by norm_num] at h
  simpa [smul_eq_mul, one_div] using h

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i t hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i t)
    have ih' := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add ih'.1, (intervalIntegral.integral_add hi_int ih'.1).trans
      (by rw [ih'.2])⟩

/-!
## Connection to `Polynomial.legendre`, Endpoints, Reflection, and Double Sum
-/

/-- Polynomial identity relating `Polynomial.shiftedLegendre n` over `ℝ` to
`Polynomial.legendre n` composed with `1 - 2 * X`. -/
theorem shiftedLegendre_map_eq_legendre_comp (n : ℕ) :
    (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ) =
      (Polynomial.legendre n).comp (1 - Polynomial.C (2 : ℝ) * Polynomial.X) := by
  apply Polynomial.funext; intro x
  rw [Polynomial.eval_comp, Polynomial.legendre_eval, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map]
  congr 1; simp

/-- Pointwise evaluation `aeval x (shiftedLegendre n) = (legendre n).eval (1 - 2 * x)`. -/
theorem shiftedLegendre_aeval_eq_legendre_eval (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      (Polynomial.legendre n).eval (1 - 2 * x) := by
  rw [Polynomial.legendre_eval, show (1 - (1 - 2 * x)) / 2 = x by ring]

/-- Normalization of `Polynomial.shiftedLegendre n` at `0`: `aeval 0 (shiftedLegendre n) = 1`. -/
theorem shiftedLegendre_aeval_zero (n : ℕ) :
    Polynomial.aeval (0 : ℝ) (Polynomial.shiftedLegendre n) = 1 := by
  rw [shiftedLegendre_aeval_eq_legendre_eval, mul_zero, sub_zero, legendre_eval_one]

/-- Endpoint evaluation of `Polynomial.shiftedLegendre n` at `1`:
`aeval 1 (shiftedLegendre n) = (-1) ^ n`. -/
theorem shiftedLegendre_aeval_one (n : ℕ) :
    Polynomial.aeval (1 : ℝ) (Polynomial.shiftedLegendre n) = (-1 : ℝ) ^ n := by
  rw [shiftedLegendre_aeval_eq_legendre_eval, mul_one, show (1 : ℝ) - 2 = -1 by norm_num,
    legendre_eval_neg_one]

/-- Reflection symmetry of `Polynomial.shiftedLegendre n` around `1 / 2`:
`aeval (1 - x) (shiftedLegendre n) = (-1) ^ n * aeval x (shiftedLegendre n)`. -/
theorem shiftedLegendre_aeval_one_sub (n : ℕ) (x : ℝ) :
    Polynomial.aeval (1 - x) (Polynomial.shiftedLegendre n) =
      (-1 : ℝ) ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n) := by
  rw [shiftedLegendre_aeval_eq_legendre_eval, shiftedLegendre_aeval_eq_legendre_eval,
    show 1 - 2 * (1 - x) = -(1 - 2 * x) by ring, legendre_eval_neg]

/-- Midpoint evaluation `aeval (1 / 2 : ℝ) (shiftedLegendre n) = (legendre n).eval 0`. -/
theorem shiftedLegendre_aeval_half (n : ℕ) :
    Polynomial.aeval (1 / 2 : ℝ) (Polynomial.shiftedLegendre n) =
      (Polynomial.legendre n).eval 0 := by
  rw [shiftedLegendre_aeval_eq_legendre_eval]; norm_num

/-- Midpoint vanishing of odd-degree shifted Legendre polynomials. -/
theorem shiftedLegendre_two_mul_add_one_aeval_half (m : ℕ) :
    Polynomial.aeval (1 / 2 : ℝ) (Polynomial.shiftedLegendre (2 * m + 1)) = 0 := by
  rw [shiftedLegendre_aeval_half, legendre_two_mul_add_one_eval_zero]

/-- Midpoint evaluation of even-degree shifted Legendre polynomials via double factorials. -/
theorem shiftedLegendre_two_mul_aeval_half (m : ℕ) :
    Polynomial.aeval (1 / 2 : ℝ) (Polynomial.shiftedLegendre (2 * m)) =
      (-1 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) / ((2 * m)‼ : ℝ) := by
  rw [shiftedLegendre_aeval_half, legendre_two_mul_eval_zero_doubleFactorial]

/-- Expanded double-sum representation of `Polynomial.shiftedLegendre n` obtained by substituting
`1 - 2 * x` into the explicit decreasing-power sum for `Polynomial.legendre n`. -/
theorem shiftedLegendre_aeval_eq_double_sum (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      (1 / (2 : ℝ) ^ n) * ∑ k ∈ Finset.range (n / 2 + 1),
        ((-1 : ℝ) ^ k / (k ! : ℝ)) * (((2 * n - 2 * k)! : ℝ) / ((n - k)! : ℝ)) *
          ∑ m ∈ Finset.range (n - 2 * k + 1),
            ((2 : ℝ) ^ m / ((m ! : ℝ) * ((n - 2 * k - m)! : ℝ))) * (-x) ^ m := by
  rw [shiftedLegendre_aeval_eq_legendre_eval, legendre_eq_explicit_sum n,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
  have h1 : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
  have h2 : ((2 * n - 2 * k).choose n : ℝ) * (n ! : ℝ) * ((n - 2 * k)! : ℝ) =
      ((2 * n - 2 * k)! : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n - 2 * k)
    rw [show 2 * n - 2 * k - n = n - 2 * k by omega] at hnat
    exact_mod_cast hnat
  have hpow : (1 - 2 * x) ^ (n - 2 * k) =
      ∑ m ∈ Finset.range (n - 2 * k + 1),
        ((n - 2 * k).choose m : ℝ) * (2 : ℝ) ^ m * (-x) ^ m := by
    rw [show 1 - 2 * x = -2 * x + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : (-2 * x : ℝ) ^ m = (2 : ℝ) ^ m * (-x) ^ m := by
      rw [show (-2 * x : ℝ) = 2 * (-x) by ring, mul_pow]
    rw [one_pow, mul_one, hmul]; ring
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hpow]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ n - 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h3 : ((n - 2 * k).choose m : ℝ) * (m ! : ℝ) * ((n - 2 * k - m)! : ℝ) =
      ((n - 2 * k)! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * k - m))]
  have hprod : (n.choose k : ℝ) * ((2 * n - 2 * k).choose n : ℝ) * ((n - 2 * k).choose m : ℝ) *
      (k ! : ℝ) * ((n - k)! : ℝ) * (m ! : ℝ) * ((n - 2 * k - m)! : ℝ) =
      ((2 * n - 2 * k)! : ℝ) := by
    rw [show (n.choose k : ℝ) * ((2 * n - 2 * k).choose n : ℝ) * ((n - 2 * k).choose m : ℝ) *
          (k ! : ℝ) * ((n - k)! : ℝ) * (m ! : ℝ) * ((n - 2 * k - m)! : ℝ) =
        ((n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ)) * ((2 * n - 2 * k).choose n : ℝ) *
          (((n - 2 * k).choose m : ℝ) * (m ! : ℝ) * ((n - 2 * k - m)! : ℝ)) by ring,
      h1, h3]
    linear_combination h2
  linear_combination ((-x) ^ m) * hprod

/-!
## Simpler Single-Sum Representation, Low-Degree Cases, and Alternating Signs
-/

/-- Beukers' simplified explicit single-sum representation for shifted Legendre polynomials:
`aeval x (shiftedLegendre n) = ∑ m ∈ range (n + 1), C(n, m) * C(n + m, m) * (-x) ^ m`. -/
theorem shiftedLegendre_aeval_eq_sum (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * ((n + m).choose m : ℝ) * (-x) ^ m := by
  rw [shiftedLegendre_aeval_eq_legendre_eval, legendre_eval_eq_sum_sub_one_div_two]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show ((1 - 2 * x) - 1) / 2 = -x by ring]

/-- Explicit shifted Legendre evaluation for degree `0`. -/
theorem shiftedLegendre_zero_aeval (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre 0) = 1 := by
  rw [shiftedLegendre_aeval_eq_sum]; simp

/-- Explicit shifted Legendre evaluation for degree `1`. -/
theorem shiftedLegendre_one_aeval (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre 1) = 1 - 2 * x := by
  rw [shiftedLegendre_aeval_eq_sum]; simp [Finset.sum_range_succ, Nat.choose]; ring

/-- Explicit shifted Legendre evaluation for degree `2`. -/
theorem shiftedLegendre_two_aeval (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre 2) = 1 - 6 * x + 6 * x ^ 2 := by
  rw [shiftedLegendre_aeval_eq_sum]; simp [Finset.sum_range_succ, Nat.choose]; ring

/-- Explicit shifted Legendre evaluation for degree `3`. -/
theorem shiftedLegendre_three_aeval (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre 3) = 1 - 12 * x + 30 * x ^ 2 - 20 * x ^ 3 := by
  rw [shiftedLegendre_aeval_eq_sum]; simp [Finset.sum_range_succ, Nat.choose]; ring

/-- Explicit shifted Legendre evaluation for degree `4`. -/
theorem shiftedLegendre_four_aeval (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre 4) =
      1 - 20 * x + 90 * x ^ 2 - 140 * x ^ 3 + 70 * x ^ 4 := by
  rw [shiftedLegendre_aeval_eq_sum]; simp [Finset.sum_range_succ, Nat.choose]; ring

/-- Explicit shifted Legendre evaluation for degree `5`. -/
theorem shiftedLegendre_five_aeval (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre 5) =
      1 - 30 * x + 210 * x ^ 2 - 560 * x ^ 3 + 630 * x ^ 4 - 252 * x ^ 5 := by
  rw [shiftedLegendre_aeval_eq_sum]; simp [Finset.sum_range_succ, Nat.choose]; ring

/-- Integer coefficient formula for `Polynomial.shiftedLegendre n`. -/
theorem coeff_shiftedLegendre_eq_neg_one_pow_mul (n k : ℕ) :
    (Polynomial.shiftedLegendre n).coeff k =
      (-1 : ℤ) ^ k * ((n.choose k * (n + k).choose k : ℕ) : ℤ) := by
  rw [Polynomial.coeff_shiftedLegendre, Nat.choose_symm_add, Nat.cast_mul]; ring

/-- Every coefficient of `Polynomial.shiftedLegendre n` of index `k ≤ n` is a nonzero integer. -/
theorem coeff_shiftedLegendre_ne_zero {n k : ℕ} (hk : k ≤ n) :
    (Polynomial.shiftedLegendre n).coeff k ≠ 0 := by
  rw [coeff_shiftedLegendre_eq_neg_one_pow_mul]
  exact mul_ne_zero (pow_ne_zero k (by norm_num))
    (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.choose_pos hk).ne'
      (Nat.choose_pos (Nat.le_add_left k n)).ne'))

/-- The coefficients of `Polynomial.shiftedLegendre n` have strict alternating signs
`(-1) ^ k * coeff k > 0` for all `k ≤ n`. -/
theorem coeff_shiftedLegendre_sign_alternating {n k : ℕ} (hk : k ≤ n) :
    0 < (-1 : ℤ) ^ k * (Polynomial.shiftedLegendre n).coeff k := by
  rw [coeff_shiftedLegendre_eq_neg_one_pow_mul, ← mul_assoc, ← mul_pow,
    show (-1 : ℤ) * -1 = 1 by norm_num, one_pow, one_mul]
  exact_mod_cast Nat.mul_pos (Nat.choose_pos hk) (Nat.choose_pos (Nat.le_add_left k n))

/-- Even-index coefficients of `Polynomial.shiftedLegendre n` are strictly positive for
`k ≤ n`. -/
theorem coeff_shiftedLegendre_even_pos {n k : ℕ} (hk : k ≤ n) (heven : Even k) :
    0 < (Polynomial.shiftedLegendre n).coeff k := by
  have h := coeff_shiftedLegendre_sign_alternating hk
  rwa [heven.neg_one_pow, one_mul] at h

/-- Odd-index coefficients of `Polynomial.shiftedLegendre n` are strictly negative for `k ≤ n`. -/
theorem coeff_shiftedLegendre_odd_neg {n k : ℕ} (hk : k ≤ n) (hodd : Odd k) :
    (Polynomial.shiftedLegendre n).coeff k < 0 := by
  have h := coeff_shiftedLegendre_sign_alternating hk
  rw [hodd.neg_one_pow, neg_one_mul] at h; linarith

/-!
## Rodrigues' Formula and General Leibniz Double Sum
-/

/-- Polynomial form of Rodrigues' formula for shifted Legendre polynomials over `ℝ`. -/
theorem shiftedLegendre_map_eq_rodrigues (n : ℕ) :
    (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ) =
      Polynomial.C (1 / (n ! : ℝ)) *
        Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n) := by
  have hcomp := Polynomial.iterate_derivative_comp_C_mul_X_add_C
    ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) (-2 : ℝ) 1 n
  have hlin : Polynomial.C (-2 : ℝ) * Polynomial.X + Polynomial.C (1 : ℝ) =
      1 - Polynomial.C (2 : ℝ) * Polynomial.X := by
    apply Polynomial.funext; intro x; simp; ring
  have hinner :
      ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n).comp
          (Polynomial.C (-2 : ℝ) * Polynomial.X + Polynomial.C 1) =
        Polynomial.C ((-4 : ℝ) ^ n) * (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n) := by
    apply Polynomial.funext; intro x
    simp only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
    rw [show (-2 * x + 1) ^ 2 - 1 = -4 * (x * (1 - x)) by ring, mul_pow, mul_pow]
  rw [hinner, Polynomial.iterate_derivative_C_mul, hlin] at hcomp
  have hpow4 : (-4 : ℝ) ^ n = (-2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hneg2 : Polynomial.C ((-2 : ℝ) ^ n) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero n (by norm_num))
  have hrod_comp :
      (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).comp
          (1 - Polynomial.C (2 : ℝ) * Polynomial.X) =
        Polynomial.C ((2 : ℝ) ^ n) *
          Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n) := by
    refine mul_left_cancel₀ hneg2 ?_
    rw [← hcomp, hpow4, Polynomial.C_mul, mul_assoc]
  rw [shiftedLegendre_map_eq_legendre_comp, legendre_eq_rodrigues n, Polynomial.mul_comp,
    Polynomial.C_comp, hrod_comp, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]

/-- Pointwise Rodrigues' formula for shifted Legendre polynomials. -/
theorem shiftedLegendre_aeval_eq_rodrigues (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      (1 / (n ! : ℝ)) * iteratedDeriv n (fun t : ℝ ↦ t ^ n * (1 - t) ^ n) x := by
  have hev := congr_arg (Polynomial.eval x) (shiftedLegendre_map_eq_rodrigues n)
  rw [Polynomial.eval_map_algebraMap, Polynomial.eval_mul, Polynomial.eval_C] at hev
  rw [hev, ← iteratedDeriv_poly_eval]
  congr 2; ext t; simp

private lemma iterate_derivative_one_sub_X_pow (n m : ℕ) :
    Polynomial.derivative^[m] ((1 - Polynomial.X : ℝ[X]) ^ n) =
      Polynomial.C ((-1 : ℝ) ^ m * (n.descFactorial m : ℝ)) *
        (1 - Polynomial.X : ℝ[X]) ^ (n - m) := by
  have hcomp := Polynomial.iterate_derivative_comp_C_mul_X_add_C
    (Polynomial.X ^ n : ℝ[X]) (-1 : ℝ) 1 m
  have hlin : Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C (1 : ℝ) =
      1 - Polynomial.X := by
    apply Polynomial.funext; intro x; simp; ring
  rw [Polynomial.pow_comp, Polynomial.X_comp, hlin,
    Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    ← mul_assoc, ← Polynomial.C_mul] at hcomp
  simpa [Polynomial.C_eq_natCast] using hcomp

/-- Intermediate Leibniz representation of `Polynomial.shiftedLegendre n` in powers of `-x` and
`1 - x`. -/
theorem shiftedLegendre_aeval_eq_sum_choose_sq_mul (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) ^ 2 * (-x) ^ (n - k) * (1 - x) ^ k := by
  have hev := congr_arg (Polynomial.eval x) (shiftedLegendre_map_eq_rodrigues n)
  rw [Polynomial.eval_map_algebraMap, Polynomial.eval_mul, Polynomial.eval_C,
    mul_comm (Polynomial.X ^ n : ℝ[X]), Polynomial.iterate_derivative_mul,
    Polynomial.eval_finsetSum, Finset.mul_sum] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    iterate_derivative_one_sub_X_pow n (n - k),
    Polynomial.iterate_derivative_X_pow_eq_C_mul, show n - (n - k) = k by omega]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.C_eq_natCast, Polynomial.eval_natCast]
  have hdesc1 : (n.descFactorial (n - k) : ℝ) = ((n - k)! : ℝ) * (n.choose k : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n (n - k)
    rw [Nat.choose_symm hk_le] at h; exact_mod_cast h
  have hdesc2 : (n.descFactorial k : ℝ) = (k ! : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
  have hfac : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
  have hnegx : (-x) ^ (n - k) = (-1 : ℝ) ^ (n - k) * x ^ (n - k) := by
    rw [← mul_pow, neg_one_mul]
  rw [hdesc1, hdesc2, hnegx]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  linear_combination ((n.choose k : ℝ) ^ 2 * (1 - x) ^ k * x ^ (n - k)) * hfac

/-- Double-sum representation of `Polynomial.shiftedLegendre n` derived from Rodrigues' formula
via the general Leibniz rule and the binomial expansion of `(1 - x) ^ k`. -/
theorem shiftedLegendre_aeval_eq_double_sum_leibniz (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) ^ 2 *
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-x) ^ (n - k + j) := by
  rw [shiftedLegendre_aeval_eq_sum_choose_sq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbin : (1 - x) ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-x) ^ j := by
    rw [show 1 - x = -x + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  rw [hbin, mul_assoc]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]; ring

/-!
## Orthonormality on `[0, 1]` and `hatShiftedLegendre`
-/

/-- Complete orthogonality and normalization relation for `Polynomial.shiftedLegendre` on
`[0, 1]`: `∫ x in 0..1, tildeP_m(x) * tildeP_n(x) = if m = n then 1 / (2 * n + 1) else 0`. -/
theorem integral_shiftedLegendre_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1,
        Polynomial.aeval x (Polynomial.shiftedLegendre m) *
          Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      if m = n then 1 / (2 * (n : ℝ) + 1) else 0 := by
  simp_rw [shiftedLegendre_aeval_eq_legendre_eval]
  have hsub := integral_comp_one_sub_two_mul
    (fun u ↦ (Polynomial.legendre m).eval u * (Polynomial.legendre n).eval u)
  rw [hsub, integral_legendre_mul m n]
  split_ifs <;> ring

/-- Orthogonality of `Polynomial.shiftedLegendre` of distinct degrees on `[0, 1]`. -/
theorem integral_shiftedLegendre_mul_ne {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (0 : ℝ)..1,
        Polynomial.aeval x (Polynomial.shiftedLegendre m) *
          Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0 := by
  rw [integral_shiftedLegendre_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hmn]

/-- Squared `L^2[0, 1]` norm of `Polynomial.shiftedLegendre n`: `1 / (2 * n + 1)`. -/
theorem integral_shiftedLegendre_sq (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (Polynomial.aeval x (Polynomial.shiftedLegendre n)) ^ 2 =
      1 / (2 * (n : ℝ) + 1) := by
  simpa [sq] using integral_shiftedLegendre_mul n n

/-- Orthonormal shifted Legendre polynomial on `[0, 1]`,
`hatShiftedLegendre n = √(2 * n + 1) * tildeP_n`. -/
@[expose] noncomputable def hatShiftedLegendre (n : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (2 * (n : ℝ) + 1)) *
    (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)

/-- Definitional unfolding of `hatShiftedLegendre`. -/
theorem hatShiftedLegendre_def (n : ℕ) :
    hatShiftedLegendre n =
      Polynomial.C (Real.sqrt (2 * (n : ℝ) + 1)) *
        (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ) := rfl

/-- Pointwise evaluation of `hatShiftedLegendre n` at `x : ℝ`. -/
@[simp] theorem hatShiftedLegendre_eval (n : ℕ) (x : ℝ) :
    (hatShiftedLegendre n).eval x =
      Real.sqrt (2 * (n : ℝ) + 1) * Polynomial.aeval x (Polynomial.shiftedLegendre n) := by
  rw [hatShiftedLegendre_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_map_algebraMap]

/-- Orthonormality of `hatShiftedLegendre` on `[0, 1]`. -/
theorem integral_hatShiftedLegendre_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, (hatShiftedLegendre m).eval x * (hatShiftedLegendre n).eval x =
      if m = n then 1 else 0 := by
  simp_rw [hatShiftedLegendre_eval, show ∀ x : ℝ,
      (Real.sqrt (2 * (m : ℝ) + 1) * Polynomial.aeval x (Polynomial.shiftedLegendre m)) *
        (Real.sqrt (2 * (n : ℝ) + 1) * Polynomial.aeval x (Polynomial.shiftedLegendre n)) =
      (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1)) *
        (Polynomial.aeval x (Polynomial.shiftedLegendre m) *
          Polynomial.aeval x (Polynomial.shiftedLegendre n)) from fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, integral_shiftedLegendre_mul]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; rw [Real.mul_self_sqrt (by positivity)]; field_simp
  · simp [hmn]

/-!
## Moments of Shifted Legendre Polynomials on `[0, 1]`
-/

/-- Integral of `tildeP_0` over `[0, 1]` equals `1`. -/
theorem integral_shiftedLegendre_zero_interval :
    ∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.shiftedLegendre 0) = 1 := by
  simp

/-- Integral of `tildeP_n` over `[0, 1]` vanishes for `1 ≤ n`. -/
theorem integral_shiftedLegendre_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0 := by
  simpa [shiftedLegendre_zero_aeval] using integral_shiftedLegendre_mul_ne (by omega : 0 ≠ n)

/-- Any polynomial of degree strictly less than `n` is orthogonal to `tildeP_n` on `[0, 1]`. -/
theorem integral_poly_mul_shiftedLegendre_eq_zero {p : ℝ[X]} {n : ℕ} (hp : p.natDegree < n) :
    ∫ x in (0 : ℝ)..1, p.eval x * Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0 := by
  let q : ℝ[X] := p.comp (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X))
  have hdeg_lin : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
      rw [show (1 - Polynomial.X : ℝ[X]) = -Polynomial.X + Polynomial.C 1 by simp; ring,
        Polynomial.natDegree_add_C, Polynomial.natDegree_neg, Polynomial.natDegree_X]
    rw [Polynomial.natDegree_C, zero_add]; exact h1
  have hq_deg : q.natDegree < n :=
    lt_of_le_of_lt (Polynomial.natDegree_comp_le.trans (by nlinarith)) hp
  have heq : ∀ x : ℝ, p.eval x * Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      q.eval (1 - 2 * x) * (Polynomial.legendre n).eval (1 - 2 * x) := fun x ↦ by
    rw [shiftedLegendre_aeval_eq_legendre_eval]; congr 1
    simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    congr 1; ring
  simp_rw [heq]
  rw [integral_comp_one_sub_two_mul (fun u ↦ q.eval u * (Polynomial.legendre n).eval u),
    integral_poly_mul_legendre_eq_zero hq_deg, mul_zero]

/-- Monomial moments `∫ x in 0..1, x ^ m * tildeP_n(x)` vanish for `m < n`. -/
theorem integral_pow_mul_shiftedLegendre_eq_zero {m n : ℕ} (hmn : m < n) :
    ∫ x in (0 : ℝ)..1, x ^ m * Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0 := by
  simpa using
    integral_poly_mul_shiftedLegendre_eq_zero (p := (Polynomial.X : ℝ[X]) ^ m) (by simpa)

/-- Leading monomial moment on `[0, 1]`:
`∫ x in 0..1, x ^ n * tildeP_n(x) = (-1) ^ n * (n!) ^ 2 / (2n + 1)!`. -/
theorem integral_pow_mul_shiftedLegendre_self (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      (-1 : ℝ) ^ n * (n ! : ℝ) ^ 2 / ((2 * n + 1)! : ℝ) := by
  have hsub := integral_comp_one_sub_two_mul (fun u ↦ u ^ n * (Polynomial.legendre n).eval u)
  simp_rw [← shiftedLegendre_aeval_eq_legendre_eval] at hsub
  rw [integral_pow_mul_legendre_self n] at hsub
  have h_one_sub_two :
      (∫ x in (0 : ℝ)..1, (1 - 2 * x) ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n)) =
        (2 : ℝ) ^ n * (n ! : ℝ) ^ 2 / ((2 * n + 1)! : ℝ) := by
    rw [hsub, pow_succ (2 : ℝ) n]; ring
  have hexpand : ∀ x : ℝ,
      (1 - 2 * x) ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ k) *
            (x ^ k * Polynomial.aeval x (Polynomial.shiftedLegendre n)) := fun x ↦ by
    have hb : (1 - 2 * x) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ k) * x ^ k := by
      rw [show 1 - 2 * x = -2 * x + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : (-2 * x : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k * x ^ k := by
        rw [show (-2 * x : ℝ) = (-1) * 2 * x by ring, mul_pow, mul_pow]
      rw [one_pow, mul_one, hmul]; ring
    rw [hb, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_fn : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable
        (fun x : ℝ ↦ ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ k) *
          (x ^ k * Polynomial.aeval x (Polynomial.shiftedLegendre n))) volume 0 1 := by
    intro k _
    refine (continuous_const.mul ((continuous_pow k).mul ?_)).intervalIntegrable 0 1
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      ((Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)).continuous
  simp_rw [hexpand] at h_one_sub_two
  rw [(intervalIntegral_finset_sum _ hint_fn).2] at h_one_sub_two
  have hsingle :
      (∑ k ∈ Finset.range (n + 1),
        ∫ x in (0 : ℝ)..1, ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ k) *
          (x ^ k * Polynomial.aeval x (Polynomial.shiftedLegendre n))) =
        (-1 : ℝ) ^ n * (2 : ℝ) ^ n *
          ∫ x in (0 : ℝ)..1, x ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n) := by
    rw [Finset.sum_eq_single n]
    · rw [intervalIntegral.integral_const_mul, Nat.choose_self, Nat.cast_one, one_mul]
    · intro k hk hkn
      have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
      rw [intervalIntegral.integral_const_mul, integral_pow_mul_shiftedLegendre_eq_zero hlt,
        mul_zero]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  rw [hsingle] at h_one_sub_two
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hmul := congr_arg (((-1 : ℝ) ^ n / (2 : ℝ) ^ n) * ·) h_one_sub_two
  rw [show ((-1 : ℝ) ^ n / (2 : ℝ) ^ n) * ((-1 : ℝ) ^ n * (2 : ℝ) ^ n *
      ∫ x in (0 : ℝ)..1, x ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n)) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((2 : ℝ) ^ n / (2 : ℝ) ^ n) *
      ∫ x in (0 : ℝ)..1, x ^ n * Polynomial.aeval x (Polynomial.shiftedLegendre n) by ring,
    neg_one_pow_mul_self', div_self h2n, one_mul, one_mul] at hmul
  rw [hmul]; field_simp [h2n]

/-!
## Repeated Integration by Parts and Sharp Beukers Bounds
-/

/-- Repeated integration by parts against `Polynomial.shiftedLegendre n` on `[0, 1]` for any
`C^n` function on `Set.Icc 0 1`. -/
theorem integral_shiftedLegendre_mul_eq_iteratedDerivWithin {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.shiftedLegendre n) * f x =
      ((-1 : ℝ) ^ n / (n ! : ℝ)) *
        ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * iteratedDerivWithin n f (Set.Icc 0 1) x := by
  let q : ℝ[X] := Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n
  have hibp : ∀ k : ℕ, k ≤ n →
      ∫ x in (0 : ℝ)..1, (Polynomial.derivative^[n] q).eval x * f x =
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n - k] q).eval x * iteratedDerivWithin k f (Set.Icc 0 1) x := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      let u : ℝ → ℝ := iteratedDerivWithin k f (Set.Icc 0 1)
      let u' : ℝ → ℝ := iteratedDerivWithin (k + 1) f (Set.Icc 0 1)
      let v : ℝ → ℝ := fun x ↦ (Polynomial.derivative^[n - (k + 1)] q).eval x
      let v' : ℝ → ℝ := fun x ↦ (Polynomial.derivative^[n - k] q).eval x
      have hu_diff : DifferentiableOn ℝ u (Set.Icc 0 1) :=
        hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (by omega : k < n))
          uniqueDiffOn_Icc_zero_one
      have hu_hd :
          ∀ x ∈ [[(0 : ℝ), 1]], HasDerivWithinAt u (u' x) [[(0 : ℝ), 1]] x := fun x hx ↦ by
        have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hx
        rw [Set.uIcc_of_le zero_le_one]
        simpa only [u', iteratedDerivWithin_succ] using (hu_diff x hx').hasDerivWithinAt
      have hv_hd :
          ∀ x ∈ [[(0 : ℝ), 1]], HasDerivWithinAt v (v' x) [[(0 : ℝ), 1]] x := fun x _ ↦ by
        simpa only [v, v', show n - k = (n - (k + 1)) + 1 by omega,
          Function.iterate_succ_apply'] using
          (Polynomial.derivative^[n - (k + 1)] q).hasDerivWithinAt x [[(0 : ℝ), 1]]
      have hu'_int : IntervalIntegrable u' volume 0 1 := by
        apply ContinuousOn.intervalIntegrable
        simpa only [Set.uIcc_of_le zero_le_one] using
          hf.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hk) uniqueDiffOn_Icc_zero_one
      have hstep := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        hu_hd hv_hd hu'_int ((Polynomial.derivative^[n - k] q).continuous.intervalIntegrable 0 1)
      have hv_end := eval_iterate_derivative_X_mul_one_sub_X_pow_endpoints
        (by omega : n - (k + 1) < n)
      change v 0 = 0 ∧ v 1 = 0 at hv_end
      rw [hv_end.1, hv_end.2, mul_zero, mul_zero, sub_self, zero_sub] at hstep
      rw [ih', intervalIntegral.integral_congr fun x _ ↦ mul_comm _ (u x), hstep,
        intervalIntegral.integral_congr fun x _ ↦ mul_comm (u' x) _, pow_succ]
      ring
  have hfull := hibp n le_rfl
  rw [Nat.sub_self, Function.iterate_zero_apply] at hfull
  have hrod : ∀ x : ℝ,
      Polynomial.aeval x (Polynomial.shiftedLegendre n) * f x =
        (1 / (n ! : ℝ)) * ((Polynomial.derivative^[n] q).eval x * f x) := fun x ↦ by
    have hev := congr_arg (Polynomial.eval x) (shiftedLegendre_map_eq_rodrigues n)
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_mul, Polynomial.eval_C] at hev
    rw [show Polynomial.aeval x (Polynomial.shiftedLegendre n) =
        (1 / (n ! : ℝ)) * (Polynomial.derivative^[n] q).eval x from hev]
    ring
  simp_rw [hrod, intervalIntegral.integral_const_mul, hfull,
    show ∀ x : ℝ, q.eval x = x ^ n * (1 - x) ^ n from fun x ↦ (by simp [q])]
  ring

/-- Repeated integration by parts against `Polynomial.shiftedLegendre n` on `[0, 1]` for globally
`C^n` functions. -/
theorem integral_shiftedLegendre_mul_eq_iteratedDeriv {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.shiftedLegendre n) * f x =
      ((-1 : ℝ) ^ n / (n ! : ℝ)) *
        ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * iteratedDeriv n f x := by
  rw [integral_shiftedLegendre_mul_eq_iteratedDerivWithin hf.contDiffOn]
  congr 1; refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hf.contDiffAt hx]

private lemma intervalIntegrable_Icc_prod_iteratedDerivWithin {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc 0 1)) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ n * (1 - x) ^ n * iteratedDerivWithin n f (Set.Icc 0 1) x)
      volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact (((continuous_pow n).mul
      ((continuous_const.sub continuous_id).pow n)).continuousOn).fun_mul
    (hf.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr le_rfl) uniqueDiffOn_Icc_zero_one)

private lemma integral_abs_eq_abs_integral_of_nonneg {h : ℝ → ℝ}
    (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) :
    (∫ x in (0 : ℝ)..1, |h x|) = |∫ x in (0 : ℝ)..1, h x| := by
  rw [intervalIntegral.integral_congr fun x hx ↦
      abs_of_nonneg (hh_nonneg x (by rwa [Set.uIcc_of_le zero_le_one] at hx)),
    abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one hh_nonneg)]

/-- Sharp Beukers integral bound when `x ^ n * (1 - x) ^ n * f^(n)(x) = g(x) ^ n * h(x)` on
`[0, 1]` with `|g(x)| ≤ M`. -/
theorem beukers_integral_bound_abs_of_prod {n : ℕ} {f g h : ℝ → ℝ} {M : ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc 0 1)) (hh : IntervalIntegrable h volume 0 1)
    (hfac : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      x ^ n * (1 - x) ^ n * iteratedDerivWithin n f (Set.Icc 0 1) x = g x ^ n * h x)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ M) :
    |∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.shiftedLegendre n) * f x| ≤
      (M ^ n / (n ! : ℝ)) * ∫ x in (0 : ℝ)..1, |h x| := by
  rw [integral_shiftedLegendre_mul_eq_iteratedDerivWithin hf, abs_mul, abs_div,
    abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
  have hle :
      |∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * iteratedDerivWithin n f (Set.Icc 0 1) x| ≤
        M ^ n * ∫ x in (0 : ℝ)..1, |h x| := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_Icc_prod_iteratedDerivWithin hf).abs (hh.abs.const_mul (M ^ n))
      fun x hx ↦ ?_
    rw [hfac x hx, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg x hx) n) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / (n ! : ℝ))).trans_eq (by ring)

/-- Beukers integral bound when `x ^ n * (1 - x) ^ n * f^(n)(x) = g(x) ^ n * h(x)` on `[0, 1]`
with `0 ≤ g ≤ M` and `0 ≤ h`. -/
theorem beukers_integral_bound_of_prod_nonneg {n : ℕ} {f g h : ℝ → ℝ} {M : ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc 0 1)) (hh : IntervalIntegrable h volume 0 1)
    (hfac : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      x ^ n * (1 - x) ^ n * iteratedDerivWithin n f (Set.Icc 0 1) x = g x ^ n * h x)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ M)
    (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) :
    |∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.shiftedLegendre n) * f x| ≤
      (M ^ n / (n ! : ℝ)) * |∫ x in (0 : ℝ)..1, h x| := by
  have hbound := beukers_integral_bound_abs_of_prod hf hh hfac fun x hx ↦
    abs_le.mpr ⟨by linarith [(hg x hx).1, (hg x hx).2], (hg x hx).2⟩
  rwa [integral_abs_eq_abs_integral_of_nonneg hh_nonneg] at hbound

/-- Sharp quarter-factor Beukers integral bound when `f^(n)(x) = g(x) ^ n * h(x)` on `[0, 1]`
with `|g(x)| ≤ M`. -/
theorem beukers_integral_bound_quarter_abs {n : ℕ} {f g h : ℝ → ℝ} {M : ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc 0 1)) (hh : IntervalIntegrable h volume 0 1)
    (hfac : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin n f (Set.Icc 0 1) x = g x ^ n * h x)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ M) :
    |∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.shiftedLegendre n) * f x| ≤
      ((M / 4) ^ n / (n ! : ℝ)) * ∫ x in (0 : ℝ)..1, |h x| := by
  refine beukers_integral_bound_abs_of_prod (g := fun x ↦ x * (1 - x) * g x) hf hh
    (fun x hx ↦ by rw [hfac x hx, mul_pow, mul_pow]; ring) fun x hx ↦ ?_
  have h01 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h14 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hM : 0 ≤ M := (abs_nonneg (g 0)).trans (hg 0 ⟨le_rfl, zero_le_one⟩)
  rw [abs_mul, abs_of_nonneg h01]
  exact (mul_le_mul h14 (hg x hx) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Beukers integral bound when `f^(n)(x) = g(x) ^ n * h(x)` on `[0, 1]` with `|g(x)| ≤ M`. -/
theorem beukers_integral_bound_abs {n : ℕ} {f g h : ℝ → ℝ} {M : ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc 0 1)) (hh : IntervalIntegrable h volume 0 1)
    (hfac : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin n f (Set.Icc 0 1) x = g x ^ n * h x)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ M) :
    |∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.shiftedLegendre n) * f x| ≤
      (M ^ n / (n ! : ℝ)) * ∫ x in (0 : ℝ)..1, |h x| := by
  have hM : 0 ≤ M := (abs_nonneg (g 0)).trans (hg 0 ⟨le_rfl, zero_le_one⟩)
  refine (beukers_integral_bound_quarter_abs hf hh hfac hg).trans ?_
  have hpow : (M / 4) ^ n ≤ M ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, |h x| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (by positivity)) hint_nonneg

/-- Beukers integral bound when `f^(n)(x) = g(x) ^ n * h(x)` on `[0, 1]` with `0 ≤ g ≤ M` and
`0 ≤ h`. -/
theorem beukers_integral_bound_nonneg {n : ℕ} {f g h : ℝ → ℝ} {M : ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc 0 1)) (hh : IntervalIntegrable h volume 0 1)
    (hfac : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin n f (Set.Icc 0 1) x = g x ^ n * h x)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ M)
    (hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) :
    |∫ x in (0 : ℝ)..1, Polynomial.aeval x (Polynomial.shiftedLegendre n) * f x| ≤
      (M ^ n / (n ! : ℝ)) * |∫ x in (0 : ℝ)..1, h x| := by
  have hbound := beukers_integral_bound_abs hf hh hfac fun x hx ↦
    abs_le.mpr ⟨by linarith [(hg x hx).1, (hg x hx).2], (hg x hx).2⟩
  rwa [integral_abs_eq_abs_integral_of_nonneg hh_nonneg] at hbound

end Papers.arxiv_2210_10942
