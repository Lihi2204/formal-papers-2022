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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Rodrigues' Formula, Orthogonality, Moments, and Bonnet's Recurrence

This module formalizes Rodrigues' differentiation formula for classical Legendre polynomials
`Polynomial.legendre`, its parity, boundary, and origin-value consequences together with the
second explicit binomial representation in powers of `(x - 1) / 2`, Sturm–Liouville
orthogonality on `[-1, 1]`, evaluation of the normalizing integral `∫ x in 0..1, (x ^ 2 - 1) ^ n`
(from the base case `integral_sq_sub_one_pow_zero`) and the `L^2[-1, 1]` norm, orthonormality of
`hatLegendre`, polynomial moments, and the repaired three-term Bonnet recurrence.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2210_10942

open MeasureTheory
open scoped BigOperators Interval Nat Polynomial

private lemma coeff_legendre_self (n : ℕ) :
    (Polynomial.legendre n).coeff n = ((2 * n).choose n : ℝ) / (2 : ℝ) ^ n := by
  have h := leadingCoeff_legendre n
  rwa [Polynomial.leadingCoeff, Polynomial.natDegree_legendre] at h

private lemma coeff_legendre_self_ne (n : ℕ) : (Polynomial.legendre n).coeff n ≠ 0 := by
  have h := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero n)
  rwa [Polynomial.leadingCoeff, Polynomial.natDegree_legendre] at h

private lemma coeff_legendre_eq_zero {d j : ℕ} (h : d < j) :
    (Polynomial.legendre d).coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_legendre]; exact h)

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]; norm_num

private lemma choose_two_mul_mul_factorial_sq (n : ℕ) :
    ((2 * n).choose n : ℝ) * (n ! : ℝ) ^ 2 = ((2 * n)! : ℝ) := by
  have h : (2 * n).choose n * n ! * n ! = (2 * n)! := by
    simpa [two_mul, mul_assoc] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n n)
  exact_mod_cast (by linear_combination h : (2 * n).choose n * n ! ^ 2 = (2 * n)!)

private lemma iterate_derivative_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ[X]) (m : ℕ) :
    Polynomial.derivative^[m] (∑ i ∈ s, g i) = ∑ i ∈ s, Polynomial.derivative^[m] (g i) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, map_sum]

/-!
## Rodrigues' Formula and Explicit Consequences
-/

private lemma sq_sub_one_mul_deriv_pow {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X ^ 2 - 1 : ℝ[X]) *
        Polynomial.derivative ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) =
      Polynomial.C (2 * (n : ℝ)) * Polynomial.X * (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n := by
  have hpow : (Polynomial.X ^ 2 - 1 : ℝ[X]) * (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ (n - 1) =
      (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
    sub_zero, Polynomial.derivative_X_sq]
  apply Polynomial.funext; intro x
  have hx := congr_arg (Polynomial.eval x) hpow
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C] at hx ⊢
  linear_combination 2 * (n : ℝ) * x * hx

private lemma sum_range_eq_three {M : Type*} [AddCommMonoid M] {m : ℕ} (f : ℕ → M)
    (hf : ∀ k : ℕ, 3 ≤ k → f k = 0) :
    ∑ k ∈ Finset.range (m + 3), f k = f 0 + f 1 + f 2 := by
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 3 ≤ m + 3))
    (fun k _ hk ↦ hf k (Nat.not_lt.mp (by simpa [Finset.mem_range] using hk)))]
  simp [Finset.sum_range_succ]

private lemma iterate_derivative_sq_sub_one_pow_ode (n : ℕ) :
    (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2]
          (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)) -
      Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.derivative
          (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)) +
      Polynomial.C ((n : ℝ) * (n + 1)) *
        Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) = 0 := by
  rcases n with _ | m
  · simp
  · let f : ℝ[X] := (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ (m + 1)
    let y : ℝ[X] := Polynomial.derivative^[m + 1] f
    have hid : Polynomial.derivative f * (Polynomial.X ^ 2 - 1 : ℝ[X]) =
        Polynomial.C (2 * ((m + 1 : ℕ) : ℝ)) * (f * Polynomial.X) := by
      linear_combination sq_sub_one_mul_deriv_pow (n := m + 1) (by omega)
    have hdiff := congr_arg (Polynomial.derivative^[m + 2]) hid
    have hy : ∀ a b : ℕ, a + 1 = m + 1 + b →
        Polynomial.derivative^[a] (Polynomial.derivative f) = Polynomial.derivative^[b] y :=
      fun a b hab ↦ by
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
          show a + 1 = b + (m + 1) by omega, Function.iterate_add_apply]
    have hd1 : Polynomial.derivative^[1] (Polynomial.X ^ 2 - 1 : ℝ[X]) =
        Polynomial.C (2 : ℝ) * Polynomial.X := by
      rw [Function.iterate_one, Polynomial.derivative_sub, Polynomial.derivative_one,
        sub_zero, Polynomial.derivative_X_sq]
    have hd2 : Polynomial.derivative^[2] (Polynomial.X ^ 2 - 1 : ℝ[X]) =
        Polynomial.C (2 : ℝ) := by
      rw [Function.iterate_succ_apply', hd1, Polynomial.derivative_C_mul, Polynomial.derivative_X,
        mul_one]
    have hch2 : (((m + 2).choose 2 : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 := by
      have hR : (((m + 2).choose 2 : ℕ) : ℝ) * 2 = ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
        exact_mod_cast by
          rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
          exact Nat.div_mul_cancel (by simpa [Nat.add_sub_cancel] using
            (Nat.even_mul_pred_self (m + 2)).two_dvd)
      linarith
    rw [Polynomial.iterate_derivative_mul, show (m + 2).succ = m + 3 by omega,
      sum_range_eq_three _ (fun k hk ↦ by
        have hdeg : (Polynomial.X ^ 2 - 1 : ℝ[X]).natDegree < k := by
          rw [show (Polynomial.X ^ 2 - 1 : ℝ[X]) = Polynomial.X ^ 2 - Polynomial.C 1 by simp,
            Polynomial.natDegree_X_pow_sub_C]; omega
        rw [Polynomial.iterate_derivative_eq_zero hdeg, mul_zero, smul_zero]),
      Nat.sub_zero, Function.iterate_zero_apply, Nat.choose_zero_right, one_smul,
      Nat.choose_one_right, hd1, hd2, hy (m + 2) 2 (by omega), hy (m + 2 - 1) 1 (by omega),
      hy (m + 2 - 2) 0 (by omega), Function.iterate_zero_apply, Function.iterate_one,
      Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_mul_X,
      show Polynomial.derivative^[m + 2] f = Polynomial.derivative y from
        Function.iterate_succ_apply' _ (m + 1) f,
      show Polynomial.derivative^[m + 2 - 1] f = y from rfl] at hdiff
    apply Polynomial.funext; intro x
    have hx := congr_arg (Polynomial.eval x) hdiff
    simp only [nsmul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_natCast, hch2] at hx
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero]
    change (1 - x ^ 2) * (Polynomial.derivative^[2] y).eval x -
        2 * x * (Polynomial.derivative y).eval x +
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * y.eval x = 0
    push_cast at hx ⊢; linarith

private lemma coeff_iterate_derivative_sq_sub_one_pow (n : ℕ) :
    (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).coeff n =
      ((2 * n)! : ℝ) / (n ! : ℝ) := by
  rw [Polynomial.coeff_iterate_derivative, show n + n = 2 * n by omega]
  have hdeg : ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n).natDegree = 2 * n := by
    rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_pow_sub_one (by norm_num : 2 ≠ 0)),
      show (Polynomial.X ^ 2 - 1 : ℝ[X]) = Polynomial.X ^ 2 - Polynomial.C 1 by simp,
      Polynomial.natDegree_X_pow_sub_C]; ring
  rw [show ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n).coeff (2 * n) = 1 from
      hdeg ▸ ((Polynomial.monic_X_pow_sub_one (by norm_num : 2 ≠ 0)).pow n).leadingCoeff,
    nsmul_eq_mul, mul_one, eq_div_iff (by positivity)]
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n n)
  rw [← two_mul, show 2 * n - n = n by omega] at h1
  exact_mod_cast (by rw [Nat.descFactorial_eq_factorial_mul_choose]; linear_combination h1 :
    (2 * n).descFactorial n * n ! = (2 * n)!)

/-- Rodrigues' formula for the classical Legendre polynomial:
`P_n = (1 / (2 ^ n * n!)) * (d/dx)^n ((X ^ 2 - 1) ^ n)`. -/
theorem legendre_eq_rodrigues (n : ℕ) :
    Polynomial.legendre n =
      Polynomial.C (1 / ((2 : ℝ) ^ n * (n ! : ℝ))) *
        Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) := by
  let y : ℝ[X] := Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)
  have hy_eq : y = Polynomial.C (y.eval 1) * Polynomial.legendre n :=
    legendre_unique_of_ode (iterate_derivative_sq_sub_one_pow_ode n)
  have hcoeff := congr_arg (fun q : ℝ[X] ↦ q.coeff n) hy_eq
  rw [Polynomial.coeff_C_mul, coeff_legendre_self n,
    coeff_iterate_derivative_sq_sub_one_pow n] at hcoeff
  have hy1 : y.eval 1 = (2 : ℝ) ^ n * (n ! : ℝ) := by
    refine mul_left_cancel₀ (by positivity : ((2 * n)! : ℝ) ≠ 0) ?_
    calc
      ((2 * n)! : ℝ) * y.eval 1
        = y.eval 1 * (((2 * n).choose n : ℝ) * (n ! : ℝ) ^ 2) := by
            rw [choose_two_mul_mul_factorial_sq, mul_comm]
      _ = (y.eval 1 * (((2 * n).choose n : ℝ) / (2 : ℝ) ^ n)) *
            ((2 : ℝ) ^ n * (n ! : ℝ) ^ 2) := by field_simp
      _ = (((2 * n)! : ℝ) / (n ! : ℝ)) * ((2 : ℝ) ^ n * (n ! : ℝ) ^ 2) := by rw [← hcoeff]
      _ = ((2 * n)! : ℝ) * ((2 : ℝ) ^ n * (n ! : ℝ)) := by field_simp
  have hscale := congr_arg (Polynomial.C (1 / ((2 : ℝ) ^ n * (n ! : ℝ))) * ·) (hy1 ▸ hy_eq)
  rw [← mul_assoc, ← Polynomial.C_mul, one_div_mul_cancel (by positivity),
    map_one, one_mul] at hscale
  exact hscale.symm

/-- Reflection parity of `Polynomial.legendre` derived from Rodrigues' formula:
`P_n(-x) = (-1) ^ n * P_n(x)`. -/
theorem legendre_eval_neg (n : ℕ) (x : ℝ) :
    (Polynomial.legendre n).eval (-x) = (-1 : ℝ) ^ n * (Polynomial.legendre n).eval x := by
  have hcomp := Polynomial.iterate_derivative_comp_C_mul_X
    ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) (-1 : ℝ) n
  rw [show Polynomial.C (-1 : ℝ) * Polynomial.X = -Polynomial.X by simp,
    show ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n).comp (-Polynomial.X) =
        (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n from
      (by simp [Polynomial.pow_comp, Polynomial.sub_comp])] at hcomp
  have he := congr_arg (Polynomial.eval x) hcomp
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_neg,
    Polynomial.eval_X] at he
  rw [legendre_eq_rodrigues n, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, he, mul_left_comm (1 / ((2 : ℝ) ^ n * (n ! : ℝ))),
    ← mul_assoc ((-1 : ℝ) ^ n), neg_one_pow_mul_self, one_mul]

/-- Second explicit binomial representation of `Polynomial.legendre n` derived from Rodrigues'
formula in powers of `(x - 1) / 2`. -/
theorem legendre_eval_eq_sum_sub_one_div_two (n : ℕ) (x : ℝ) :
    (Polynomial.legendre n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((n + k).choose k : ℝ) * ((x - 1) / 2) ^ k := by
  have hsplit : (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) * (Polynomial.X - 1) ^ (n + k) := by
    apply Polynomial.funext; intro t
    have h := add_pow (t - 1) (2 : ℝ) n
    rw [show t - 1 + 2 = t + 1 by ring] at h
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, show (t ^ 2 - 1) ^ n = (t - 1) ^ n * (t + 1) ^ n by
        rw [← mul_pow]; ring_nf, h, Finset.mul_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [pow_add]; ring
  have hderiv :
      Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) =
        ∑ k ∈ Finset.range (n + 1), Polynomial.C ((n.choose k : ℝ) * (2 : ℝ) ^ (n - k) *
            ((n + k).descFactorial n : ℝ)) * (Polynomial.X - 1) ^ k := by
    rw [hsplit, iterate_derivative_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.iterate_derivative_C_mul, show (1 : ℝ[X]) = Polynomial.C 1 by simp,
      Polynomial.iterate_derivative_X_sub_pow (n + k) n 1, nsmul_eq_mul,
      show n + k - n = k by omega, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul]
  rw [legendre_eq_rodrigues n, hderiv, Finset.mul_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hdesc : ((n + k).descFactorial n : ℝ) = (n ! : ℝ) * ((n + k).choose k : ℝ) := by
    have hnat := Nat.descFactorial_eq_factorial_mul_choose (n + k) n
    rw [Nat.choose_symm_add] at hnat; exact_mod_cast hnat
  have h2pow : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, hdesc, div_pow, h2pow]
  field_simp

/-- Boundary evaluation `(Polynomial.legendre n).eval 1 = 1` derived from Rodrigues' formula. -/
theorem legendre_eval_one (n : ℕ) : (Polynomial.legendre n).eval 1 = 1 := by
  rw [legendre_eval_eq_sum_sub_one_div_two, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [zero_pow hk0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

/-- Boundary evaluation `(Polynomial.legendre n).eval (-1) = (-1) ^ n` derived from Rodrigues'
formula and parity. -/
theorem legendre_eval_neg_one (n : ℕ) : (Polynomial.legendre n).eval (-1) = (-1 : ℝ) ^ n := by
  rw [legendre_eval_neg, legendre_eval_one, mul_one]

/-- Odd-degree Legendre polynomials vanish at the origin: `P_{2m + 1}(0) = 0`. -/
theorem legendre_two_mul_add_one_eval_zero (m : ℕ) :
    (Polynomial.legendre (2 * m + 1)).eval 0 = 0 := by
  have h := legendre_eval_neg (2 * m + 1) 0
  rw [neg_zero, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul] at h; linarith

/-- Even-degree Legendre polynomials at the origin:
`P_{2m}(0) = (-1) ^ m * (2m choose m) / 2 ^ (2m)`. -/
theorem legendre_two_mul_eval_zero (m : ℕ) :
    (Polynomial.legendre (2 * m)).eval 0 =
      (-1 : ℝ) ^ m * ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) := by
  rw [legendre_eq_explicit_sum (2 * m), Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, show (2 * m) / 2 + 1 = m + 1 by omega, Finset.sum_eq_single m]
  · rw [show 2 * (2 * m) - 2 * m = 2 * m by omega, Nat.choose_self]; simp; ring
  · intro k hk _; simp [zero_pow (by rw [Finset.mem_range] at hk; omega : 2 * m - 2 * k ≠ 0)]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- Equivalence between central binomial coefficients divided by `2 ^ (2m)` and odd/even
double-factorial ratios: `((2m).choose m : ℝ) / 2 ^ (2m) = ((2m - 1)‼ : ℝ) / ((2m)‼ : ℝ)`. -/
theorem choose_two_mul_div_pow_eq_doubleFactorial (m : ℕ) :
    ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) = ((2 * m - 1)‼ : ℝ) / ((2 * m)‼ : ℝ) := by
  rcases m with _ | m
  · simp
  · have hfac : (2 * (m + 1))! = (2 * (m + 1))‼ * (2 * (m + 1) - 1)‼ := by
      simpa [show 2 * (m + 1) = (2 * m + 1) + 1 by omega] using
        Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    have h2m : (2 * (m + 1))‼ = 2 ^ (m + 1) * (m + 1)! := Nat.doubleFactorial_two_mul (m + 1)
    have hchoose : (2 * (m + 1)).choose (m + 1) * (m + 1)! ^ 2 = (2 * (m + 1))! := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (m + 1) (m + 1))
      rw [← two_mul, show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h; linear_combination h
    have hnat : (2 * (m + 1)).choose (m + 1) * (2 * (m + 1))‼ =
        (2 * (m + 1) - 1)‼ * 2 ^ (2 * (m + 1)) := by
      refine Nat.mul_right_cancel (Nat.factorial_pos (m + 1)) ?_
      calc
        ((2 * (m + 1)).choose (m + 1) * (2 * (m + 1))‼) * (m + 1)!
          = ((2 * (m + 1)).choose (m + 1) * (m + 1)! ^ 2) * 2 ^ (m + 1) := by rw [h2m]; ring
        _ = ((2 * (m + 1))‼ * (2 * (m + 1) - 1)‼) * 2 ^ (m + 1) := by rw [hchoose, hfac]
        _ = ((2 * (m + 1) - 1)‼ * 2 ^ (2 * (m + 1))) * (m + 1)! := by
            rw [h2m, show 2 * (m + 1) = (m + 1) + (m + 1) by omega, pow_add]; ring
    rw [div_eq_div_iff (by positivity) (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')]
    exact_mod_cast hnat

/-- Double-factorial form of the origin evaluation for even-degree Legendre polynomials:
`P_{2m}(0) = (-1) ^ m * (2m - 1)‼ / (2m)‼`. -/
theorem legendre_two_mul_eval_zero_doubleFactorial (m : ℕ) :
    (Polynomial.legendre (2 * m)).eval 0 =
      (-1 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) / ((2 * m)‼ : ℝ) := by
  rw [legendre_two_mul_eval_zero, mul_div_assoc, choose_two_mul_div_pow_eq_doubleFactorial,
    ← mul_div_assoc]

/-!
## Orthogonality of Legendre Polynomials on `[-1, 1]`
-/

private lemma sturm_liouville_sub_legendre (m n : ℕ) :
    Polynomial.derivative
        ((1 - Polynomial.X ^ 2) *
          (Polynomial.derivative (Polynomial.legendre m) * Polynomial.legendre n -
            Polynomial.legendre m * Polynomial.derivative (Polynomial.legendre n))) +
      Polynomial.C (((m : ℝ) - n) * (m + n + 1)) *
        (Polynomial.legendre m * Polynomial.legendre n) = 0 := by
  have hm := Polynomial.legendre_ode m; have hn := Polynomial.legendre_ode n
  rw [Function.iterate_succ_apply', Function.iterate_one] at hm hn
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X_sq, zero_sub]
  rw [show ((m : ℝ) - n) * (m + n + 1) = (m : ℝ) * (m + 1) - (n : ℝ) * (n + 1) by ring,
    Polynomial.C_sub]
  linear_combination Polynomial.legendre n * hm - Polynomial.legendre m * hn

/-- Orthogonality of classical Legendre polynomials of distinct degrees over `[-1, 1]`. -/
theorem integral_legendre_mul_ne {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.legendre m).eval x * (Polynomial.legendre n).eval x = 0 := by
  let F : ℝ[X] := (1 - Polynomial.X ^ 2) *
    (Polynomial.derivative (Polynomial.legendre m) * Polynomial.legendre n -
      Polynomial.legendre m * Polynomial.derivative (Polynomial.legendre n))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ F.hasDerivAt x)
    ((Polynomial.derivative F).continuous.intervalIntegrable (-1) 1)
  rw [show F.eval 1 = 0 by simp [F], show F.eval (-1) = 0 by simp [F], sub_zero] at hint
  have hev : ∀ x : ℝ, (Polynomial.derivative F).eval x =
      -(((m : ℝ) - n) * (m + n + 1)) *
        ((Polynomial.legendre m).eval x * (Polynomial.legendre n).eval x) := fun x ↦ by
    have h := congr_arg (Polynomial.eval x) (sturm_liouville_sub_legendre m n)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero] at h
    change (Polynomial.derivative F).eval x + _ = 0 at h; linarith
  simp_rw [hev, intervalIntegral.integral_const_mul] at hint
  have hsub : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
  exact (mul_eq_zero.mp hint).resolve_left (neg_ne_zero.mpr (mul_ne_zero hsub (by positivity)))

/-!
## Orthonormality, `L^2[-1, 1]` Norm, and Rodrigues Integration by Parts
-/

/-- Renormalized orthonormal Legendre polynomial `hatLegendre n := √(n + 1/2) * P_n`. -/
@[expose] noncomputable def hatLegendre (n : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt ((n : ℝ) + 1 / 2)) * Polynomial.legendre n

/-- Definitional unfolding of `hatLegendre`. -/
theorem hatLegendre_def (n : ℕ) :
    hatLegendre n = Polynomial.C (Real.sqrt ((n : ℝ) + 1 / 2)) * Polynomial.legendre n := rfl

/-- Pointwise evaluation of `hatLegendre n` at `x : ℝ`. -/
@[simp] theorem hatLegendre_eval (n : ℕ) (x : ℝ) :
    (hatLegendre n).eval x = Real.sqrt ((n : ℝ) + 1 / 2) * (Polynomial.legendre n).eval x := by
  rw [hatLegendre_def, Polynomial.eval_mul, Polynomial.eval_C]

/-- Base value `∫ x in 0..1, (x ^ 2 - 1) ^ 0 = 1`. -/
theorem integral_sq_sub_one_pow_zero : (∫ x in (0 : ℝ)..1, (x ^ 2 - 1) ^ 0) = 1 := by simp

/-- Integration-by-parts recurrence for `I_n = ∫ x in 0..1, (x ^ 2 - 1) ^ n`:
`I_{n+1} = -(2(n + 1) / (2(n + 1) + 1)) * I_n`. -/
theorem integral_sq_sub_one_pow_succ (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (x ^ 2 - 1) ^ (n + 1)) =
      -(2 * ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1) + 1)) *
        ∫ x in (0 : ℝ)..1, (x ^ 2 - 1) ^ n := by
  let v : ℝ → ℝ := fun x ↦ (x ^ 2 - 1) ^ (n + 1)
  let v' : ℝ → ℝ := fun x ↦ 2 * ((n : ℝ) + 1) * x * (x ^ 2 - 1) ^ n
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
    refine ((hasDerivAt_pow (n + 1) (x ^ 2 - 1)).comp x
      ((hasDerivAt_pow 2 x).sub_const (1 : ℝ))).congr_deriv ?_
    simp only [v', Nat.add_sub_cancel, show 2 - 1 = 1 from rfl, pow_one]; push_cast; ring
  have hcv : Continuous v := ((continuous_pow 2).sub continuous_const).pow (n + 1)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x : ℝ ↦ x) (v := v) (u' := fun _ ↦ (1 : ℝ)) (v' := v')
    continuous_id.continuousOn hcv.continuousOn
    (fun x _ ↦ hasDerivAt_id' x) (fun x _ ↦ hv x) intervalIntegrable_const
    (((continuous_const.mul continuous_id).mul
      (((continuous_pow 2).sub continuous_const).pow n)).intervalIntegrable 0 1)
  have hlhs : ∀ x : ℝ, x * v' x =
      2 * ((n : ℝ) + 1) * ((x ^ 2 - 1) ^ (n + 1) + (x ^ 2 - 1) ^ n) := fun x ↦ by
    simp only [v']; rw [pow_succ']; ring
  have hi0 : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2 - 1) ^ n) volume 0 1 :=
    (((continuous_pow 2).sub continuous_const).pow n).intervalIntegrable 0 1
  simp_rw [show (1 : ℝ) * v 1 - 0 * v 0 = 0 by simp [v], zero_sub, hlhs,
    intervalIntegral.integral_const_mul, one_mul] at hibp
  rw [intervalIntegral.integral_add (hcv.intervalIntegrable 0 1) hi0] at hibp
  change 2 * ((n : ℝ) + 1) * ((∫ x in (0 : ℝ)..1, (x ^ 2 - 1) ^ (n + 1)) +
      ∫ x in (0 : ℝ)..1, (x ^ 2 - 1) ^ n) = -(∫ x in (0 : ℝ)..1, (x ^ 2 - 1) ^ (n + 1)) at hibp
  field_simp; linarith

/-- Closed form of the Rodrigues normalization integral:
`∫ x in 0..1, (x ^ 2 - 1) ^ n = (-1) ^ n * (2 ^ (2n) * (n!) ^ 2) / (2n + 1)!`. -/
theorem integral_sq_sub_one_pow (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (x ^ 2 - 1) ^ n) =
      (-1 : ℝ) ^ n * ((2 : ℝ) ^ (2 * n) * (n ! : ℝ) ^ 2) / ((2 * n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [integral_sq_sub_one_pow_succ, ih]
    have hfac : ((2 * (n + 1) + 1)! : ℝ) =
        (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) + 1) * ((2 * n + 1)! : ℝ) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    rw [hfac, Nat.factorial_succ n, pow_succ (-1 : ℝ) n,
      show 2 * (n + 1) = 2 * n + 2 by omega, pow_add (2 : ℝ) (2 * n) 2]
    push_cast; field_simp

private lemma eval_iterate_derivative_X_sub_C_pow_mul (a : ℝ) {n k : ℕ} (hk : k < n)
    (q : ℝ[X]) :
    (Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ n * q)).eval a = 0 := by
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [Polynomial.iterate_derivative_X_sub_pow, zero_pow (by omega : n - (k - j) ≠ 0)]

private lemma eval_iterate_derivative_sq_sub_one_pow_endpoints {n k : ℕ} (hk : k < n) :
    (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval 1 = 0 ∧
      (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval (-1) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [show (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n =
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ n * (Polynomial.X + 1) ^ n by
      rw [← mul_pow]; congr 1; simp; ring]
    exact eval_iterate_derivative_X_sub_C_pow_mul 1 hk _
  · rw [show (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n =
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ n * (Polynomial.X - 1) ^ n by
      rw [← mul_pow]; congr 1; simp; ring]
    exact eval_iterate_derivative_X_sub_C_pow_mul (-1) hk _

/-- Iterated integration by parts against Rodrigues' formula on `[-1, 1]`. -/
theorem integral_poly_mul_legendre_eq_rodrigues_ibp (p : ℝ[X]) (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, p.eval x * (Polynomial.legendre n).eval x =
      (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n ! : ℝ)) *
        ∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[n] p).eval x * (x ^ 2 - 1) ^ n := by
  have hibp_step : ∀ k : ℕ, k ≤ n →
      ∫ x in (-1 : ℝ)..1,
        p.eval x * (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval x =
      (-1 : ℝ) ^ k * ∫ x in (-1 : ℝ)..1,
        (Polynomial.derivative^[k] p).eval x *
          (Polynomial.derivative^[n - k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval x := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      let u : ℝ[X] := Polynomial.derivative^[k] p
      let v : ℝ[X] := Polynomial.derivative^[n - (k + 1)] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)
      have hv_end := eval_iterate_derivative_sq_sub_one_pow_endpoints (by omega : n - (k + 1) < n)
      have ih' := ih (by omega)
      have hv_deriv : ∀ x : ℝ, (Polynomial.derivative^[n - k]
          ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval x = (Polynomial.derivative v).eval x :=
        fun x ↦ by simp only [v, show n - k = (n - (k + 1)) + 1 by omega,
          Function.iterate_succ_apply']
      simp_rw [hv_deriv] at ih'
      have hstep := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        u.continuous.continuousOn v.continuous.continuousOn
        (fun x _ ↦ u.hasDerivAt x) (fun x _ ↦ v.hasDerivAt x)
        ((Polynomial.derivative u).continuous.intervalIntegrable (-1) 1)
        ((Polynomial.derivative v).continuous.intervalIntegrable (-1) 1)
      rw [hv_end.1, hv_end.2, mul_zero, mul_zero, sub_self, zero_sub] at hstep
      have hdu : ∀ x : ℝ, (Polynomial.derivative u).eval x =
          (Polynomial.derivative^[k + 1] p).eval x := fun x ↦ by
        simp only [u, Function.iterate_succ_apply']
      rw [ih', hstep, pow_succ]; simp_rw [hdu]; ring
  have hfull := hibp_step n le_rfl
  rw [Nat.sub_self, Function.iterate_zero_apply] at hfull
  simp_rw [legendre_eq_rodrigues n, Polynomial.eval_mul, Polynomial.eval_C,
    mul_left_comm (p.eval _)]
  rw [intervalIntegral.integral_const_mul, hfull]
  simp_rw [show ∀ x : ℝ, ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n).eval x = (x ^ 2 - 1) ^ n from
    fun x ↦ by simp]
  ring

private lemma integral_even_eq_two_mul {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : ∀ x : ℝ, f (-x) = f x) :
    (∫ x in (-1 : ℝ)..1, f x) = 2 * ∫ x in (0 : ℝ)..1, f x := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.intervalIntegrable (-1) 0) (hf_cont.intervalIntegrable 0 1)).symm
  have hleft : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..1, f x := by
    simpa [hf] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f).symm
  rw [hsplit, hleft, two_mul]

private lemma integral_neg_one_one_sq_sub_one_pow (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (x ^ 2 - 1) ^ n) =
      2 * ((-1 : ℝ) ^ n * ((2 : ℝ) ^ (2 * n) * (n ! : ℝ) ^ 2) / ((2 * n + 1)! : ℝ)) := by
  rw [integral_even_eq_two_mul (f := fun x : ℝ ↦ (x ^ 2 - 1) ^ n)
    (((continuous_pow 2).sub continuous_const).pow n) (fun x ↦ by rw [neg_sq]),
    integral_sq_sub_one_pow]

private lemma iterate_derivative_eq_C_of_natDegree_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    Polynomial.derivative^[n] p = Polynomial.C ((n ! : ℝ) * p.coeff n) := by
  ext k; rw [Polynomial.coeff_iterate_derivative]
  rcases k with _ | k
  · simp [Nat.descFactorial_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 1 + n),
      smul_zero, Polynomial.coeff_C_succ]

/-- Squared `L^2[-1, 1]` norm of `Polynomial.legendre n`:
`∫ x in (-1)..1, (P_n(x)) ^ 2 = 2 / (2n + 1)`. -/
theorem integral_legendre_sq (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, ((Polynomial.legendre n).eval x) ^ 2 = 2 / (2 * (n : ℝ) + 1) := by
  simp_rw [sq]
  rw [integral_poly_mul_legendre_eq_rodrigues_ibp (Polynomial.legendre n) n,
    iterate_derivative_eq_C_of_natDegree_le (Polynomial.natDegree_legendre n).le,
    coeff_legendre_self n]
  simp_rw [Polynomial.eval_C, intervalIntegral.integral_const_mul]
  rw [integral_neg_one_one_sq_sub_one_pow,
    show ((2 * n + 1)! : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n)! : ℝ) by
      rw [Nat.factorial_succ]; push_cast; ring]
  have h2pow : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [two_mul, pow_add]
  have hpos_ch : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← choose_two_mul_mul_factorial_sq n, h2pow,
    show (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n ! : ℝ)) *
        (((n ! : ℝ) * (((2 * n).choose n : ℝ) / (2 : ℝ) ^ n)) *
          (2 * ((-1 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ n * (n ! : ℝ) ^ 2) /
            ((2 * (n : ℝ) + 1) * (((2 * n).choose n : ℝ) * (n ! : ℝ) ^ 2))))) =
        2 * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) / (2 * (n : ℝ) + 1) by field_simp,
    neg_one_pow_mul_self n, mul_one]

/-- Orthonormality of `hatLegendre` on `[-1, 1]`. -/
theorem integral_hatLegendre_mul (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (hatLegendre m).eval x * (hatLegendre n).eval x =
      if m = n then 1 else 0 := by
  simp_rw [hatLegendre_eval, show ∀ x : ℝ,
      (Real.sqrt ((m : ℝ) + 1 / 2) * (Polynomial.legendre m).eval x) *
        (Real.sqrt ((n : ℝ) + 1 / 2) * (Polynomial.legendre n).eval x) =
      (Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((n : ℝ) + 1 / 2)) *
        ((Polynomial.legendre m).eval x * (Polynomial.legendre n).eval x) from
      fun _ ↦ by ring, intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn; have hsq := integral_legendre_sq m; simp only [sq] at hsq
    simp only [↓reduceIte]; rw [Real.mul_self_sqrt (by positivity), hsq]; field_simp
  · simp only [hmn, ↓reduceIte, integral_legendre_mul_ne hmn, mul_zero]

/-- Complete orthogonality and normalization relation for `Polynomial.legendre` on `[-1, 1]`. -/
theorem integral_legendre_mul (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.legendre m).eval x * (Polynomial.legendre n).eval x =
      if m = n then 2 / (2 * (n : ℝ) + 1) else 0 := by
  by_cases hmn : m = n
  · subst hmn; simpa [sq] using integral_legendre_sq m
  · simp only [hmn, ↓reduceIte, integral_legendre_mul_ne hmn]

/-!
## Moments and Repaired Bonnet's Three-Term Recurrence
-/

/-- Integral of `P_0` over `[-1, 1]` equals `2`. -/
theorem integral_legendre_zero_interval :
    ∫ x in (-1 : ℝ)..1, (Polynomial.legendre 0).eval x = 2 := by simp; norm_num

/-- Integral of `P_n` over `[-1, 1]` vanishes for `1 ≤ n`. -/
theorem integral_legendre_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.legendre n).eval x = 0 := by
  simpa using integral_legendre_mul_ne (by omega : 0 ≠ n)

/-- Any polynomial of degree strictly less than `n` is orthogonal to `P_n` on `[-1, 1]`. -/
theorem integral_poly_mul_legendre_eq_zero {p : ℝ[X]} {n : ℕ} (hp : p.natDegree < n) :
    ∫ x in (-1 : ℝ)..1, p.eval x * (Polynomial.legendre n).eval x = 0 := by
  simpa [Polynomial.iterate_derivative_eq_zero hp] using
    integral_poly_mul_legendre_eq_rodrigues_ibp p n

/-- Monomial moments `∫ x in (-1)..1, x ^ m * P_n(x)` vanish for `m < n`. -/
theorem integral_pow_mul_legendre_eq_zero {m n : ℕ} (hmn : m < n) :
    ∫ x in (-1 : ℝ)..1, x ^ m * (Polynomial.legendre n).eval x = 0 := by
  simpa using integral_poly_mul_legendre_eq_zero (p := (Polynomial.X : ℝ[X]) ^ m) (by simpa)

/-- Leading monomial moment:
`∫ x in (-1)..1, x ^ n * P_n(x) = 2 ^ (n + 1) * (n!) ^ 2 / (2n + 1)!`. -/
theorem integral_pow_mul_legendre_self (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, x ^ n * (Polynomial.legendre n).eval x =
      (2 : ℝ) ^ (n + 1) * (n ! : ℝ) ^ 2 / ((2 * n + 1)! : ℝ) := by
  have hi := integral_poly_mul_legendre_eq_rodrigues_ibp ((Polynomial.X : ℝ[X]) ^ n) n
  rw [iterate_derivative_eq_C_of_natDegree_le (by simp)] at hi
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
    Polynomial.eval_C, intervalIntegral.integral_const_mul,
    integral_neg_one_one_sq_sub_one_pow] at hi
  have h2 : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← pow_add, two_mul]
  rw [hi]; field_simp
  rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul, h2, pow_succ]; ring

private lemma integral_poly_mul_legendre_of_natDegree_le {p : ℝ[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) :
    (∫ x in (-1 : ℝ)..1, p.eval x * (Polynomial.legendre d).eval x) =
      (p.coeff d / (Polynomial.legendre d).coeff d) * (2 / (2 * (d : ℝ) + 1)) := by
  let c : ℝ := p.coeff d / (Polynomial.legendre d).coeff d
  let r : ℝ[X] := p - Polynomial.C c * Polynomial.legendre d
  have hr_deg_le : r.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    simp [r, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
      coeff_legendre_eq_zero (by omega : d < m)]
  have hr_coeff : r.coeff d = 0 := by
    simp only [r, c, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    field_simp [coeff_legendre_self_ne d]; ring
  have hr_int : ∫ x in (-1 : ℝ)..1, r.eval x * (Polynomial.legendre d).eval x = 0 := by
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · simp [hr0]
    · exact integral_poly_mul_legendre_eq_zero (lt_of_le_of_ne hr_deg_le fun heq ↦
        Polynomial.leadingCoeff_ne_zero.mpr hr_ne
          (by rw [Polynomial.leadingCoeff, heq, hr_coeff]))
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ r.eval x * (Polynomial.legendre d).eval x)
      volume (-1) 1 :=
    (r.continuous.mul (Polynomial.legendre d).continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ c * ((Polynomial.legendre d).eval x) ^ 2)
      volume (-1) 1 :=
    (continuous_const.mul ((Polynomial.legendre d).continuous.pow 2)).intervalIntegrable _ _
  simp_rw [show ∀ x : ℝ, p.eval x * (Polynomial.legendre d).eval x =
      r.eval x * (Polynomial.legendre d).eval x + c * ((Polynomial.legendre d).eval x) ^ 2 from
    fun x ↦ by simp only [r, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring]
  rw [intervalIntegral.integral_add hi1 hi2, hr_int, zero_add,
    intervalIntegral.integral_const_mul, integral_legendre_sq]

private lemma legendre_leadingCoeff_ratio (k : ℕ) :
    (Polynomial.legendre k).coeff k / (Polynomial.legendre (k + 1)).coeff (k + 1) =
      ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
  have hchR : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    refine mul_right_cancel₀ (by positivity : ((k : ℝ) + 1) * (k ! : ℝ) ^ 2 ≠ 0) ?_
    have hfac : ((2 * (k + 1))! : ℝ) =
        2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((2 * k)! : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hk1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    calc
      ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) * (((k : ℝ) + 1) * (k ! : ℝ) ^ 2)
        = ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1)! : ℝ) ^ 2 := by rw [hk1]; ring
      _ = 2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) *
            (((k : ℝ) + 1) * (k ! : ℝ) ^ 2) := by
          rw [choose_two_mul_mul_factorial_sq (k + 1), hfac,
            ← choose_two_mul_mul_factorial_sq k]; ring
  have hpos_ch : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [coeff_legendre_self k, coeff_legendre_self (k + 1), pow_succ (2 : ℝ) k]
  field_simp [hpos_ch]; linear_combination -hchR

/-- Repaired Bonnet three-term recurrence for Legendre polynomials (`n + 2` form):
`(n + 2) * P_{n + 2} = (2n + 3) * X * P_{n + 1} - (n + 1) * P_n`. -/
theorem bonnet_recurrence (n : ℕ) :
    Polynomial.C ((n : ℝ) + 2) * Polynomial.legendre (n + 2) =
      Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.X * Polynomial.legendre (n + 1) -
        Polynomial.C ((n : ℝ) + 1) * Polynomial.legendre n := by
  let q : ℝ[X] :=
    Polynomial.C ((n : ℝ) + 2) * Polynomial.legendre (n + 2) -
      Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.X * Polynomial.legendre (n + 1) +
      Polynomial.C ((n : ℝ) + 1) * Polynomial.legendre n
  have hlead_ratio :
      (Polynomial.legendre (n + 1)).coeff (n + 1) / (Polynomial.legendre (n + 2)).coeff (n + 2) =
        ((n : ℝ) + 2) / (2 * (n : ℝ) + 3) := by
    have h := legendre_leadingCoeff_ratio (n + 1); push_cast at h; ring_nf at h ⊢; exact h
  have hq_deg : q.natDegree ≤ n + 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      mul_assoc (Polynomial.C (2 * (n : ℝ) + 3)), Polynomial.coeff_X_mul,
      coeff_legendre_eq_zero (by omega : n < m' + 1), mul_zero, add_zero]
    rcases eq_or_lt_of_le (by omega : n + 1 ≤ m') with rfl | hgt
    · field_simp [coeff_legendre_self_ne (n + 2)] at hlead_ratio
      rw [show n + 1 + 1 = n + 2 by omega]; linarith
    · simp [coeff_legendre_eq_zero (by omega : n + 2 < m' + 1),
        coeff_legendre_eq_zero (by omega : n + 1 < m')]
  have hq_orth : ∀ k : ℕ, k ≤ n + 1 →
      ∫ x in (-1 : ℝ)..1, q.eval x * (Polynomial.legendre k).eval x = 0 := by
    intro k hk
    have hi : ∀ a : ℝ, ∀ p r : ℝ[X],
        IntervalIntegrable (fun x : ℝ ↦ a * (p.eval x * r.eval x)) volume (-1) 1 :=
      fun a p r ↦ (continuous_const.mul (p.continuous.mul r.continuous)).intervalIntegrable _ _
    simp_rw [show ∀ x : ℝ, q.eval x * (Polynomial.legendre k).eval x =
        ((n : ℝ) + 2) * ((Polynomial.legendre (n + 2)).eval x * (Polynomial.legendre k).eval x) -
          (2 * (n : ℝ) + 3) * ((Polynomial.X * Polynomial.legendre k).eval x *
            (Polynomial.legendre (n + 1)).eval x) +
          ((n : ℝ) + 1) * ((Polynomial.legendre n).eval x * (Polynomial.legendre k).eval x) from
      fun x ↦ by simp only [q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]; ring]
    rw [intervalIntegral.integral_add ((hi _ _ _).sub (hi _ _ _)) (hi _ _ _),
      intervalIntegral.integral_sub (hi _ _ _) (hi _ _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hdeg_X : (Polynomial.X * Polynomial.legendre k).natDegree ≤ k + 1 :=
      (Polynomial.natDegree_mul_le (p := Polynomial.X) (q := Polynomial.legendre k)).trans
        (by rw [Polynomial.natDegree_X, Polynomial.natDegree_legendre]; omega)
    rcases (by omega : k < n ∨ k = n ∨ k = n + 1) with hlt | hkn | hkn1
    · rw [integral_legendre_mul_ne (by omega : n + 2 ≠ k),
        integral_legendre_mul_ne (by omega : n ≠ k),
        integral_poly_mul_legendre_eq_zero (by omega :
          (Polynomial.X * Polynomial.legendre k).natDegree < n + 1)]; ring
    · subst hkn
      have i0 := integral_legendre_sq k; simp only [sq] at i0
      have i1 := integral_poly_mul_legendre_of_natDegree_le hdeg_X
      simp only [Polynomial.coeff_X_mul] at i1
      rw [integral_legendre_mul_ne (by omega : k + 2 ≠ k), i1, i0,
        legendre_leadingCoeff_ratio k]; push_cast; field_simp; ring
    · subst hkn1
      let g : ℝ → ℝ := fun x ↦
        (Polynomial.X * Polynomial.legendre (n + 1)).eval x * (Polynomial.legendre (n + 1)).eval x
      have hodd : ∀ x : ℝ, g (-x) = -g x := fun x ↦ by
        simp only [g, Polynomial.eval_mul, Polynomial.eval_X, legendre_eval_neg]
        linear_combination -x * ((Polynomial.legendre (n + 1)).eval x) ^ 2 *
          neg_one_pow_mul_self (n + 1)
      have i1 : ∫ x in (-1 : ℝ)..1, g x = 0 := by
        have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) g
        simp only [neg_neg, hodd, intervalIntegral.integral_neg] at hcomp; linarith
      dsimp only [g] at i1
      rw [integral_legendre_mul_ne (by omega : n + 2 ≠ n + 1),
        integral_legendre_mul_ne (by omega : n ≠ n + 1), i1]; ring
  have hq_zero : q = 0 := by
    by_contra hq_ne
    have hval := integral_poly_mul_legendre_of_natDegree_le (p := q) le_rfl
    rw [hq_orth q.natDegree hq_deg] at hval
    have hdiv := (mul_eq_zero.mp hval.symm).resolve_right (by positivity)
    exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      ((div_eq_zero_iff.mp hdiv).resolve_right (coeff_legendre_self_ne _))
  linear_combination hq_zero

/-- Repaired Bonnet three-term recurrence for `1 ≤ n`:
`(n + 1) * P_{n + 1} = (2n + 1) * X * P_n - n * P_{n - 1}`. -/
theorem bonnet_recurrence_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.C ((n : ℝ) + 1) * Polynomial.legendre (n + 1) =
      Polynomial.C (2 * (n : ℝ) + 1) * Polynomial.X * Polynomial.legendre n -
        Polynomial.C (n : ℝ) * Polynomial.legendre (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 + 1 = m + 2 by omega, show m + 1 - 1 = m by omega, Nat.cast_add, Nat.cast_one,
    show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring,
    show 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 by ring]
  exact bonnet_recurrence m

/-- Pointwise fractional form of the repaired Bonnet three-term recurrence for `1 ≤ n`:
`P_{n + 1}(x) = (2n + 1) / (n + 1) * x * P_n(x) - n / (n + 1) * P_{n - 1}(x)`. -/
theorem bonnet_recurrence_eval {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (Polynomial.legendre (n + 1)).eval x =
      (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * x * (Polynomial.legendre n).eval x -
        (n : ℝ) / ((n : ℝ) + 1) * (Polynomial.legendre (n - 1)).eval x := by
  have h := congr_arg (Polynomial.eval x) (bonnet_recurrence_of_one_le hn)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h
  field_simp; linarith

end Papers.arxiv_2210_10942
