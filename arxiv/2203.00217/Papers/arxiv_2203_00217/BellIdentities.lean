module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some results on
   degenerate Fubini and degenerate Bell polynomials", arXiv:2203.00217 (v1),
   https://arxiv.org/abs/2203.00217. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_00217.Operators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degenerate Bell Polynomial Recurrences and Falling-Factorial Sum Exponential Generating Functions

This module formalizes under standard Lean axioms the derivative formulas and recurrence
identities for degenerate Bell polynomials $\phi_{n,\lambda}(x)$, together with the differential
equation, Stirling-number expansion, and integral representations for the exponential generating
functions $Y_\lambda(x, p)$ and $y_{p,\lambda}(x)$ of consecutive-integer degenerate falling
factorial sums $S_{n,\lambda}(p) = \sum_{k=1}^n (k)_{p,\lambda}$, as studied by Kim and Kim in
Section 2 of `arXiv:2203.00217v1`.

## Main declarations

- `Papers.arxiv_2203_00217.derivative_degenerateBell`,
  `Papers.arxiv_2203_00217.deriv_degenerateBellPoly_eq_sum_sub`,
  `Papers.arxiv_2203_00217.deriv_degenerateBellPoly_eq_sum_range`: polynomial and real derivative
  expansions of $\phi_{n,\lambda}(x)$.
- `Papers.arxiv_2203_00217.degenerateBellPoly_succ`,
  `Papers.arxiv_2203_00217.degenerateDescFactorial_one_sub`,
  `Papers.arxiv_2203_00217.degenerateBellPoly_succ_eq_sub`,
  `Papers.arxiv_2203_00217.sum_choose_degenerateBellPoly_mul_degenerateDescFactorial`,
  `Papers.arxiv_2203_00217.one_div_mul_degenerateBellPoly_succ`,
  `Papers.arxiv_2203_00217.one_div_mul_degenerateBellPoly_succ_eval_derivative`: recurrence
  relations for $\phi_{n+1,\lambda}(x)$ and divided recurrences for $\frac{1}{x}\phi_{n+1,\lambda}$.
- `Papers.arxiv_2203_00217.fallingFactorialSumEGF`,
  `Papers.arxiv_2203_00217.hasSum_fallingFactorialSumEGF_exp_sub`,
  `Papers.arxiv_2203_00217.shiftedFallingFactorialSumEGF`,
  `Papers.arxiv_2203_00217.hasSum_shiftedFallingFactorialSumEGF`: convergent exponential
  generating functions $Y_\lambda(x, p)$ and
  $y_{p,\lambda}(x) = Y_\lambda(x, p) - e^x \phi_{p,\lambda}(x)$.
- `Papers.arxiv_2203_00217.hasSum_fallingFactorialSum_div_factorial_eq_stirling`,
  `Papers.arxiv_2203_00217.shiftedFallingFactorialSumEGF_eq_exp_mul_integral`,
  `Papers.arxiv_2203_00217.deriv_exp_neg_mul_shiftedFallingFactorialSumEGF`,
  `Papers.arxiv_2203_00217.deriv_shiftedFallingFactorialSumEGF_sub`,
  `Papers.arxiv_2203_00217.hasSum_fallingFactorialSum_div_factorial_eq_bell_integral`,
  `Papers.arxiv_2203_00217.hasSum_fallingFactorialSum_div_factorial_eq_bell_div_integral`:
  Stirling closed form, linear ODE for $y_{p,\lambda}(x)$, and Bell integral representations.
- `Papers.arxiv_2203_00217.counterexample_theorem1_literal_subscript`,
  `Papers.arxiv_2203_00217.counterexample_theorem4_literal_var`,
  `Papers.arxiv_2203_00217.exists_bellIdentities_witness`: literal-reading counterexamples,
  concrete non-degenerate evaluation at $(p, n, \lambda, x) = (2, 2, 1/3, 1/2)$, and sharpness
  witnesses.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.00217v1`, Section 2):
- Eqs. (14)--(19) (lines 152--180): `derivative_degenerateBell`,
  `deriv_degenerateBellPoly_eq_sum_sub`, `deriv_degenerateBellPoly_eq_sum_range`,
  `degenerateBellPoly_succ`, `degenerateDescFactorial_one_sub`, `degenerateBellPoly_succ_eq_sub`.
- Theorems 1 & 2 (lines 182--194): `sum_choose_degenerateBellPoly_mul_degenerateDescFactorial`,
  `counterexample_theorem1_literal_subscript`, `one_div_mul_degenerateBellPoly_succ`,
  `one_div_mul_degenerateBellPoly_succ_eval_derivative`.
- Eqs. (21)--(24) (lines 196--217): `fallingFactorialSumEGF`, `fallingFactorialSumEGF_def`,
  `fallingFactorialSumEGF_zero_arg`, `summable_fallingFactorialSumEGF_term`,
  `hasSum_fallingFactorialSumEGF_exp_sub`, `fallingFactorialSumEGF_eq_tsum_exp_sub`,
  `shiftedFallingFactorialSumEGF`, `shiftedFallingFactorialSumEGF_def`,
  `hasSum_shiftedFallingFactorialSumEGF`, `shiftedFallingFactorialSumEGF_eq_tsum`.
- Proposition 3, Eqs. (27) & (29), and Theorem 4 (lines 226--246):
  `intervalIntegrable_degenerateBellPoly`, `shiftedFallingFactorialSumEGF_eq_exp_mul_integral`,
  `deriv_exp_neg_mul_shiftedFallingFactorialSumEGF`, `deriv_shiftedFallingFactorialSumEGF_sub`,
  `hasSum_fallingFactorialSum_div_factorial_eq_bell_integral`,
  `tsum_fallingFactorialSum_div_factorial_eq_bell_integral`, `counterexample_theorem4_literal_var`.
- Eqs. (32)--(34) and Theorems 6 & 7 (lines 262--297):
  `hasSum_fallingFactorialSum_div_factorial_eq_stirling`,
  `tsum_fallingFactorialSum_div_factorial_eq_stirling`, `intervalIntegrable_degenerateBellPoly_div`,
  `hasSum_fallingFactorialSum_div_factorial_eq_bell_div_integral`,
  `tsum_fallingFactorialSum_div_factorial_eq_bell_div_integral`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2203_00217

/-! ### 1. Derivative and recurrence identities for degenerate Bell polynomials -/

section BellRecurrences

private lemma degenerateStirlingSecond_one_right {A : Type*} [CommRing A] (lam : A) :
    ∀ d : ℕ, degenerateStirlingSecond lam (d + 1) 1 = degenerateDescFactorial lam 1 (d + 1)
  | 0 => by simp
  | d + 1 => by
    rw [degenerateStirlingSecond_succ_succ lam (d + 1) 0, degenerateStirlingSecond_succ_zero,
      zero_add, Nat.cast_zero, zero_add, degenerateStirlingSecond_one_right lam d,
      degenerateDescFactorial_succ lam 1 (d + 1), mul_comm]

/-- Polynomial derivative expansion of the degenerate Bell polynomial $\phi_{n,\lambda}(X)$ over a
commutative ring $A$:
$\frac{\mathrm{d}}{\mathrm{d}X} \phi_{n,\lambda}(X) =
\sum_{k=0}^{n-1} \binom{n}{k} (1)_{n-k,\lambda} \phi_{k,\lambda}(X)$. -/
theorem derivative_degenerateBell {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    Polynomial.derivative (Polynomial.degenerateBell A lam n) =
      ∑ k ∈ Finset.range n,
        Polynomial.C ((n.choose k : A) * degenerateDescFactorial lam 1 (n - k)) *
          Polynomial.degenerateBell A lam k := by
  ext m
  rw [Polynomial.coeff_derivative, Polynomial.coeff_degenerateBell, Polynomial.finsetSum_coeff]
  have hconv := choose_mul_degenerateStirlingSecond_eq_sum lam n m 1
  rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hconv
  rw [mul_comm (degenerateStirlingSecond lam n (m + 1)), hconv, Finset.sum_range_succ]
  have htop : (n.choose n : A) * degenerateStirlingSecond lam n m *
      degenerateStirlingSecond lam (n - n) 1 = 0 := by simp
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_degenerateBell, hd,
    degenerateStirlingSecond_one_right lam d]; ring

private lemma eval_derivative_degenerateBell {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    (Polynomial.derivative (Polynomial.degenerateBell A lam n)).eval x =
      ∑ k ∈ Finset.range n,
        (n.choose k : A) * degenerateDescFactorial lam 1 (n - k) * degenerateBellPoly lam x k := by
  rw [derivative_degenerateBell, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_degenerateBell]

/-- Real derivative formula for $\phi_{n,\lambda}(x)$ summed over $0 \le k < n$:
$\phi'_{n,\lambda}(x) = \sum_{k=0}^{n-1} \binom{n}{k} (1)_{n-k,\lambda} \phi_{k,\lambda}(x)$. -/
theorem deriv_degenerateBellPoly_eq_sum_range (lam x : ℝ) (n : ℕ) :
    deriv (fun y : ℝ ↦ degenerateBellPoly lam y n) x =
      ∑ k ∈ Finset.range n,
        (n.choose k : ℝ) * degenerateDescFactorial lam 1 (n - k) * degenerateBellPoly lam x k := by
  have hfun : (fun y : ℝ ↦ degenerateBellPoly lam y n) =
      fun y : ℝ ↦ (Polynomial.degenerateBell ℝ lam n).eval y :=
    funext fun y ↦ (Polynomial.eval_degenerateBell lam y n).symm
  rw [hfun, Polynomial.deriv, eval_derivative_degenerateBell]

/-- Real derivative formula for $\phi_{n,\lambda}(x)$ written as a full binomial sum minus
$\phi_{n,\lambda}(x)$:
$\phi'_{n,\lambda}(x) =
\sum_{k=0}^{n} \binom{n}{k} (1)_{n-k,\lambda} \phi_{k,\lambda}(x) - \phi_{n,\lambda}(x)$. -/
theorem deriv_degenerateBellPoly_eq_sum_sub (lam x : ℝ) (n : ℕ) :
    deriv (fun y : ℝ ↦ degenerateBellPoly lam y n) x =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateDescFactorial lam 1 (n - k) * degenerateBellPoly lam x k) -
      degenerateBellPoly lam x n := by
  rw [deriv_degenerateBellPoly_eq_sum_range, Finset.sum_range_succ]; simp

private lemma degenerateDescFactorial_one_sub_eq_succ {A : Type*} [CommRing A] (lam : A) :
    ∀ m : ℕ, degenerateDescFactorial lam (1 - lam) m = degenerateDescFactorial lam 1 (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [degenerateDescFactorial_succ lam (1 - lam) m, degenerateDescFactorial_one_sub_eq_succ lam m,
      degenerateDescFactorial_succ lam 1 (m + 1)]
    push_cast; ring

/-- Shifted unit-argument identity for the degenerate falling factorial over a commutative ring $A$:
$(1 - \lambda)_{m,\lambda} = (1)_{m,\lambda} (1 - m\lambda)$. -/
theorem degenerateDescFactorial_one_sub {A : Type*} [CommRing A] (lam : A) (m : ℕ) :
    degenerateDescFactorial lam (1 - lam) m =
      degenerateDescFactorial lam 1 m * (1 - (m : A) * lam) := by
  rw [degenerateDescFactorial_one_sub_eq_succ, degenerateDescFactorial_succ]

private lemma euler_recurrence_degenerateBellPoly_commRing {A : Type*} [CommRing A] (lam x : A)
    (n : ℕ) :
    degenerateBellPoly lam x (n + 1) =
      x * (Polynomial.derivative (Polynomial.degenerateBell A lam n)).eval x +
        x * degenerateBellPoly lam x n - (n : A) * lam * degenerateBellPoly lam x n := by
  have hx_deriv : x * (Polynomial.derivative (Polynomial.degenerateBell A lam n)).eval x =
      ∑ k ∈ Finset.range (n + 1), (k : A) * degenerateStirlingSecond lam n k * x ^ k := by
    rw [Polynomial.degenerateBell_def, map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ j =>
      rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.add_sub_cancel]; push_cast; ring
  have hshift : ∑ k ∈ Finset.range (n + 1),
        ((k : A) - (n : A) * lam) * degenerateStirlingSecond lam n k * x ^ k =
      ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : A) - (n : A) * lam) * degenerateStirlingSecond lam n (k + 1) * x ^ (k + 1) := by
    have hbot : (((0 : ℕ) : A) - (n : A) * lam) * degenerateStirlingSecond lam n 0 * x ^ 0 = 0 :=
      by cases n <;> simp
    have htop : ((n + 1 : A) - (n : A) * lam) * degenerateStirlingSecond lam n (n + 1) *
        x ^ (n + 1) = 0 := by simp [degenerateStirlingSecond_eq_zero_of_lt lam n.lt_succ_self]
    rw [Finset.sum_range_succ' _ n, hbot, add_zero, Finset.sum_range_succ _ n, htop, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
  rw [hx_deriv, degenerateBellPoly_def lam x n, Finset.mul_sum, Finset.mul_sum]
  have hcomb :
      (∑ k ∈ Finset.range (n + 1), (k : A) * degenerateStirlingSecond lam n k * x ^ k) +
        (∑ k ∈ Finset.range (n + 1), x * (degenerateStirlingSecond lam n k * x ^ k)) -
        (∑ k ∈ Finset.range (n + 1), (n : A) * lam * (degenerateStirlingSecond lam n k * x ^ k)) =
      (∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam n k * x ^ (k + 1)) +
        ∑ k ∈ Finset.range (n + 1),
          ((k : A) - (n : A) * lam) * degenerateStirlingSecond lam n k * x ^ k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcomb, hshift, ← Finset.sum_add_distrib, degenerateBellPoly_def lam x (n + 1),
    Finset.sum_range_succ' _ (n + 1), degenerateStirlingSecond_succ_zero, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [degenerateStirlingSecond_succ_succ]; ring

private lemma choose_succ_mul_sub_eq (m k : ℕ) (hk : k ≤ m) :
    (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k := by
  refine Nat.mul_right_cancel (by positivity : 0 < k.factorial * (m - k).factorial) ?_
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m + 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial hk
  have hsub : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
    rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]
  calc (m + 1).choose k * (m + 1 - k) * (k.factorial * (m - k).factorial)
      = (m + 1).choose k * k.factorial * ((m + 1 - k) * (m - k).factorial) := by ring
    _ = (m + 1).factorial := by rw [← hsub, h1]
    _ = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by rw [Nat.factorial_succ, h2]
    _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring

private lemma sum_choose_mul_sub_degenerateBellPoly {A : Type*} [CommRing A] (lam x : A) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : A) * ((m + 1 - k : ℕ) : A) *
        degenerateBellPoly lam x k * degenerateDescFactorial lam 1 (m + 1 - k) =
      ((m + 1 : ℕ) : A) * ∑ k ∈ Finset.range (m + 1), (m.choose k : A) *
        degenerateBellPoly lam x k * degenerateDescFactorial lam 1 (m + 1 - k) := by
  rw [Finset.sum_range_succ _ (m + 1), Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_mul,
    add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Nat.cast_mul, choose_succ_mul_sub_eq m k hkm, Nat.cast_mul]; ring

/-- Binomial recurrence relation for degenerate Bell polynomials over a commutative ring $A$:
$\phi_{n+1,\lambda}(x) =
x \sum_{k=0}^n \binom{n}{k} \phi_{k,\lambda}(x) (1 - \lambda)_{n-k,\lambda}$. -/
theorem degenerateBellPoly_succ {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degenerateBellPoly lam x (n + 1) =
      x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * degenerateBellPoly lam x k *
          degenerateDescFactorial lam (1 - lam) (n - k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [euler_recurrence_degenerateBellPoly_commRing, eval_derivative_degenerateBell]
    have hfirst :
        x * (∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : A) *
              degenerateDescFactorial lam 1 (m + 1 - k) * degenerateBellPoly lam x k) +
          x * degenerateBellPoly lam x (m + 1) =
        x * ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : A) * degenerateBellPoly lam x k *
          degenerateDescFactorial lam 1 (m + 1 - k) := by
      rw [Finset.sum_range_succ _ (m + 1), Nat.choose_self, Nat.sub_self,
        degenerateDescFactorial_zero, Nat.cast_one, one_mul, mul_one,
        show ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : A) *
            degenerateDescFactorial lam 1 (m + 1 - k) * degenerateBellPoly lam x k =
          ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : A) * degenerateBellPoly lam x k *
            degenerateDescFactorial lam 1 (m + 1 - k) from
          Finset.sum_congr rfl fun k _ ↦ by ring]; ring
    have hconv : ∑ k ∈ Finset.range (m + 1), (m.choose k : A) * degenerateBellPoly lam x k *
        degenerateDescFactorial lam (1 - lam) (m - k) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : A) * degenerateBellPoly lam x k *
        degenerateDescFactorial lam 1 (m + 1 - k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have := Finset.mem_range.mp hk
        rw [degenerateDescFactorial_one_sub_eq_succ, show m - k + 1 = m + 1 - k by omega]
    rw [hfirst, ih, hconv, show ((m + 1 : ℕ) : A) * lam * (x * ∑ k ∈ Finset.range (m + 1),
        (m.choose k : A) * degenerateBellPoly lam x k *
          degenerateDescFactorial lam 1 (m + 1 - k)) =
      x * lam * (((m + 1 : ℕ) : A) * ∑ k ∈ Finset.range (m + 1), (m.choose k : A) *
        degenerateBellPoly lam x k * degenerateDescFactorial lam 1 (m + 1 - k)) by ring,
      ← sum_choose_mul_sub_degenerateBellPoly, show x * ∑ k ∈ Finset.range (m + 2),
        ((m + 1).choose k : A) * degenerateBellPoly lam x k *
          degenerateDescFactorial lam 1 (m + 1 - k) -
      x * lam * ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : A) * ((m + 1 - k : ℕ) : A) *
        degenerateBellPoly lam x k * degenerateDescFactorial lam 1 (m + 1 - k) =
      x * ((∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : A) * degenerateBellPoly lam x k *
          degenerateDescFactorial lam 1 (m + 1 - k)) -
        lam * ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : A) * ((m + 1 - k : ℕ) : A) *
          degenerateBellPoly lam x k * degenerateDescFactorial lam 1 (m + 1 - k)) by ring,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [degenerateDescFactorial_one_sub]; ring

/-- Expanded recurrence relation for $\phi_{n+1,\lambda}(x)$ in terms of unit falling factorials
$(1)_{n-k,\lambda}$ over a commutative ring $A$:
$\phi_{n+1,\lambda}(x) = x \sum_{k=0}^n \binom{n}{k} \phi_{k,\lambda}(x) (1)_{n-k,\lambda}
- n x \lambda \sum_{k=0}^{n-1} \binom{n-1}{k} \phi_{k,\lambda}(x) (1)_{n-k,\lambda}$. -/
theorem degenerateBellPoly_succ_eq_sub {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degenerateBellPoly lam x (n + 1) =
      x * (∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * degenerateBellPoly lam x k * degenerateDescFactorial lam 1 (n - k)) -
      (n : A) * x * lam * ∑ k ∈ Finset.range n,
        ((n - 1).choose k : A) * degenerateBellPoly lam x k *
          degenerateDescFactorial lam 1 (n - k) := by
  rw [degenerateBellPoly_succ]
  cases n with
  | zero => simp
  | succ m =>
    have hsplit : ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : A) * degenerateBellPoly lam x k *
          degenerateDescFactorial lam (1 - lam) (m + 1 - k) =
        (∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : A) * degenerateBellPoly lam x k *
            degenerateDescFactorial lam 1 (m + 1 - k)) -
          lam * ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : A) * ((m + 1 - k : ℕ) : A) *
            degenerateBellPoly lam x k * degenerateDescFactorial lam 1 (m + 1 - k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [degenerateDescFactorial_one_sub]; ring
    rw [hsplit, sum_choose_mul_sub_degenerateBellPoly, Nat.add_sub_cancel]; ring

/-! ### 2. Divided recurrence identities and subscript-typo counterexample -/

/-- Divided binomial sum identity for degenerate Bell polynomials over a field $F$ for $x \ne 0$:
$\sum_{k=0}^n \binom{n}{k} \phi_{k,\lambda}(x) (1)_{n-k,\lambda} =
\frac{1}{x} \phi_{n+1,\lambda}(x) +
n\lambda \sum_{k=0}^{n-1} \binom{n-1}{k} \phi_{k,\lambda}(x) (1)_{n-k,\lambda}$. -/
theorem sum_choose_degenerateBellPoly_mul_degenerateDescFactorial {F : Type*} [Field F]
    (n : ℕ) (lam : F) {x : F} (hx : x ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : F) * degenerateBellPoly lam x k * degenerateDescFactorial lam 1 (n - k) =
      1 / x * degenerateBellPoly lam x (n + 1) +
        (n : F) * lam * ∑ k ∈ Finset.range n,
          ((n - 1).choose k : F) * degenerateBellPoly lam x k *
            degenerateDescFactorial lam 1 (n - k) := by
  rw [degenerateBellPoly_succ_eq_sub lam x n]; field_simp [hx]; ring

/-- Counterexample to the literal subscript $\phi_{n,k}(x)$ in the divided binomial Bell sum at
$(n, \lambda, x) = (1, 0, 2)$: the left-hand side with $\phi_{1,k}(2) = 2$ evaluates to $4$,
whereas the right-hand side evaluates to $\frac{1}{2} \phi_{2,0}(2) = 3$. -/
theorem counterexample_theorem1_literal_subscript :
    (2 : ℝ) ≠ 0 ∧
      (∑ k ∈ Finset.range (1 + 1), ((1 : ℕ).choose k : ℝ) * degenerateBellPoly (k : ℝ) 2 1 *
          degenerateDescFactorial (0 : ℝ) 1 (1 - k)) ≠
        1 / (2 : ℝ) * degenerateBellPoly 0 2 (1 + 1) + (1 : ℝ) * 0 * ∑ k ∈ Finset.range 1,
          ((1 - 1).choose k : ℝ) * degenerateBellPoly 0 2 k *
            degenerateDescFactorial 0 1 (1 - k) := by
  refine ⟨by norm_num, ?_⟩
  rw [show (1 + 1 : ℕ) = 2 from rfl, degenerateBellPoly_def 0 2 2]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond]

/-- Algebraic derivative form of the divided recurrence for $\frac{1}{x} \phi_{n+1,\lambda}(x)$
over any field $F$ when $x \ne 0$. -/
theorem one_div_mul_degenerateBellPoly_succ_eval_derivative {F : Type*} [Field F]
    (n : ℕ) (lam : F) {x : F} (hx : x ≠ 0) :
    1 / x * degenerateBellPoly lam x (n + 1) =
      (Polynomial.derivative (Polynomial.degenerateBell F lam n)).eval x +
        degenerateBellPoly lam x n - (n : F) * lam * ∑ k ∈ Finset.range n,
          ((n - 1).choose k : F) * degenerateBellPoly lam x k *
            degenerateDescFactorial lam 1 (n - k) := by
  have h1 := sum_choose_degenerateBellPoly_mul_degenerateDescFactorial n lam hx
  have h2 : (Polynomial.derivative (Polynomial.degenerateBell F lam n)).eval x +
        degenerateBellPoly lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : F) * degenerateBellPoly lam x k * degenerateDescFactorial lam 1 (n - k) := by
    rw [eval_derivative_degenerateBell, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
      degenerateDescFactorial_zero, Nat.cast_one, one_mul, mul_one]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← h2] at h1; linear_combination -h1

/-- Real-analytic derivative recurrence for $\frac{1}{x} \phi_{n+1,\lambda}(x)$ when $x \ne 0$:
$\frac{1}{x} \phi_{n+1,\lambda}(x) = \phi'_{n,\lambda}(x) + \phi_{n,\lambda}(x) -
n\lambda \sum_{k=0}^{n-1} \binom{n-1}{k} \phi_{k,\lambda}(x) (1)_{n-k,\lambda}$. -/
theorem one_div_mul_degenerateBellPoly_succ (n : ℕ) (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    1 / x * degenerateBellPoly lam x (n + 1) =
      deriv (fun y : ℝ ↦ degenerateBellPoly lam y n) x + degenerateBellPoly lam x n -
        (n : ℝ) * lam * ∑ k ∈ Finset.range n,
          ((n - 1).choose k : ℝ) * degenerateBellPoly lam x k *
            degenerateDescFactorial lam 1 (n - k) := by
  have h1 := sum_choose_degenerateBellPoly_mul_degenerateDescFactorial n lam hx
  have h2 := deriv_degenerateBellPoly_eq_sum_sub lam x n
  have hcomm : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateDescFactorial lam 1 (n - k) * degenerateBellPoly lam x k =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateBellPoly lam x k * degenerateDescFactorial lam 1 (n - k) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcomm] at h2; linarith

end BellRecurrences

/-! ### 3. Exponential generating functions of falling-factorial sums -/

section FallingFactorialSumEGF

/-- Exponential generating function
$Y_\lambda(x, p) = \sum_{n=1}^\infty S_{n,\lambda}(p) \frac{x^n}{n!} =
\sum_{n=0}^\infty S_{n+1,\lambda}(p) \frac{x^{n+1}}{(n+1)!}$ of the consecutive-integer degenerate
falling-factorial sums. -/
noncomputable def fallingFactorialSumEGF (lam x : ℝ) (p : ℕ) : ℝ :=
  ∑' n : ℕ, fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))

/-- Unfolding identity for `fallingFactorialSumEGF`. -/
theorem fallingFactorialSumEGF_def (lam x : ℝ) (p : ℕ) :
    fallingFactorialSumEGF lam x p =
      ∑' n : ℕ, fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) := rfl

/-- Vanishing at $x = 0$: $Y_\lambda(0, p) = 0$. -/
@[simp, grind =]
theorem fallingFactorialSumEGF_zero_arg (lam : ℝ) (p : ℕ) :
    fallingFactorialSumEGF lam 0 p = 0 := by simp [fallingFactorialSumEGF_def]

private lemma hasSum_fallingFactorialSum_zero_deg (lam x : ℝ) :
    HasSum
      (fun n : ℕ ↦ fallingFactorialSum lam 0 (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (x * Real.exp x) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at hexp
  refine (hexp.mul_left x).congr_fun fun n ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [fallingFactorialSum_zero_deg, Nat.factorial_succ, pow_succ']
  push_cast; field_simp [hn1, hfac]

private lemma hasSum_factorial_choose_div_factorial (j : ℕ) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ ((j + 1).factorial : ℝ) * ((n + 2).choose (j + 2) : ℝ) *
        (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.exp x * (x ^ (j + 1) + x ^ (j + 2) / ((j + 2 : ℕ) : ℝ))) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have h1 := hexp.mul_left (x ^ (j + 1))
  have h2_shift : HasSum (fun m : ℕ ↦ (m : ℝ) * (x ^ (m + j + 1) / (m.factorial : ℝ)))
      (x ^ (j + 2) * Real.exp x) := by
    have hbase : HasSum
        (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) * (x ^ (r + 1 + j + 1) / ((r + 1).factorial : ℝ)))
        (x ^ (j + 2) * Real.exp x -
          ∑ m ∈ Finset.range 1, (m : ℝ) * (x ^ (m + j + 1) / (m.factorial : ℝ))) := by
      rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
      refine (hexp.mul_left (x ^ (j + 2))).congr_fun fun r ↦ ?_
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      rw [Nat.factorial_succ, show r + 1 + j + 1 = (j + 2) + r by omega, pow_add]
      push_cast; field_simp [hr1, hrf]
    exact (hasSum_nat_add_iff' 1).mp hbase
  have hcomb : HasSum
      (fun m : ℕ ↦ ((j + 1).factorial : ℝ) * ((m + j + 2).choose (j + 2) : ℝ) *
        (x ^ (m + j + 1) / ((m + j + 1).factorial : ℝ)))
      (Real.exp x * (x ^ (j + 1) + x ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) -
        ∑ n ∈ Finset.range j, ((j + 1).factorial : ℝ) * ((n + 2).choose (j + 2) : ℝ) *
          (x ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
    have hlow : ∑ n ∈ Finset.range j, ((j + 1).factorial : ℝ) * ((n + 2).choose (j + 2) : ℝ) *
        (x ^ (n + 1) / ((n + 1).factorial : ℝ)) = 0 := Finset.sum_eq_zero fun n hn ↦ by
      have := Finset.mem_range.mp hn; simp [Nat.choose_eq_zero_of_lt (by omega : n + 2 < j + 2)]
    rw [hlow, sub_zero, show Real.exp x * (x ^ (j + 1) + x ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) =
      x ^ (j + 1) * Real.exp x + (x ^ (j + 2) * Real.exp x) / ((j + 2 : ℕ) : ℝ) by ring]
    refine (h1.add (h2_shift.div_const ((j + 2 : ℕ) : ℝ))).congr_fun fun m ↦ ?_
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : j + 2 ≤ m + j + 2)
    rw [show m + j + 2 - (j + 2) = m by omega, Nat.factorial_succ (j + 1),
      Nat.factorial_succ (m + j + 1)] at hch
    have hfac_eq : ((m + j + 2).choose (j + 2) : ℝ) * (((j + 2 : ℕ) : ℝ) *
        ((j + 1).factorial : ℝ)) * (m.factorial : ℝ) =
      ((m + j + 2 : ℕ) : ℝ) * ((m + j + 1).factorial : ℝ) := by exact_mod_cast hch
    have hj2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmjf : ((m + j + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + j + 1))
    field_simp [hj2, hmf, hmjf]; rw [← pow_add, show j + 1 + m = m + j + 1 by omega]
    push_cast at hfac_eq ⊢; linear_combination x ^ (m + j + 1) * hfac_eq
  exact (hasSum_nat_add_iff' j).mp hcomb

/-- Convergent exponential generating series for $S_{n,\lambda}(p)$ in terms of degenerate Stirling
numbers of the second kind when $p \ge 1$:
$\sum_{n=0}^\infty S_{n+1,\lambda}(p) \frac{x^{n+1}}{(n+1)!} =
e^x \sum_{k=0}^p \left(x^k + \frac{x^{k+1}}{k+1}\right) S_{2,\lambda}(p, k)$. -/
theorem hasSum_fallingFactorialSum_div_factorial_eq_stirling {p : ℕ} (hp : 1 ≤ p) (lam x : ℝ) :
    HasSum
      (fun n : ℕ ↦ fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.exp x * ∑ k ∈ Finset.range (p + 1),
        (x ^ k + x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * degenerateStirlingSecond lam p k) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hsum := hasSum_sum (s := Finset.range (q + 1)) fun j _ ↦
    (hasSum_factorial_choose_div_factorial j x).mul_left
      (degenerateStirlingSecond lam (q + 1) (j + 1))
  have htarget : (∑ j ∈ Finset.range (q + 1), degenerateStirlingSecond lam (q + 1) (j + 1) *
        (Real.exp x * (x ^ (j + 1) + x ^ (j + 2) / ((j + 2 : ℕ) : ℝ)))) =
      Real.exp x * ∑ k ∈ Finset.range (q + 2),
        (x ^ k + x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * degenerateStirlingSecond lam (q + 1) k := by
    rw [Finset.sum_range_succ' _ (q + 1), degenerateStirlingSecond_succ_zero, mul_zero, add_zero,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htarget] at hsum; refine hsum.congr_fun fun n ↦ ?_
  rw [fallingFactorialSum_eq_sum_stirlingSecond lam hp (n + 1), Finset.sum_mul]
  refine (Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ?_) fun j _ ↦ by ring).symm
  · rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- `tsum` form of `hasSum_fallingFactorialSum_div_factorial_eq_stirling` for $p \ge 1$. -/
theorem tsum_fallingFactorialSum_div_factorial_eq_stirling {p : ℕ} (hp : 1 ≤ p) (lam x : ℝ) :
    (∑' n : ℕ, fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      Real.exp x * ∑ k ∈ Finset.range (p + 1),
        (x ^ k + x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * degenerateStirlingSecond lam p k :=
  (hasSum_fallingFactorialSum_div_factorial_eq_stirling hp lam x).tsum_eq

/-- Summability of the exponential generating series of $S_{n,\lambda}(p)$ for all
$\lambda, x \in \mathbb{R}$ and $p \in \mathbb{N}$. -/
theorem summable_fallingFactorialSumEGF_term (lam x : ℝ) (p : ℕ) :
    Summable (fun n : ℕ ↦
      fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact (hasSum_fallingFactorialSum_zero_deg lam x).summable
  · exact (hasSum_fallingFactorialSum_div_factorial_eq_stirling hp lam x).summable

private lemma sum_range_degenerateDescFactorial_succ {A : Type*} [CommRing A] (lam : A) (p n : ℕ) :
    ∑ k ∈ Finset.range n, degenerateDescFactorial lam ((k + 1 : ℕ) : A) p =
      fallingFactorialSum lam p n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, fallingFactorialSum_succ]

private lemma degenerateDescFactorial_nonneg_of_nonpos {lam y : ℝ} (hlam : lam ≤ 0) (hy : 0 ≤ y) :
    ∀ p : ℕ, 0 ≤ degenerateDescFactorial lam y p
  | 0 => by simp
  | p + 1 => by
    rw [degenerateDescFactorial_succ]
    refine mul_nonneg (degenerateDescFactorial_nonneg_of_nonpos hlam hy p) ?_
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (neg_nonneg.mpr hlam)]

private lemma abs_degenerateDescFactorial_le_neg_abs (lam : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ∀ p : ℕ, |degenerateDescFactorial lam y p| ≤ degenerateDescFactorial (-|lam|) y p
  | 0 => by simp
  | p + 1 => by
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    have hfac : |y - (p : ℝ) * lam| ≤ y - (p : ℝ) * (-|lam|) :=
      calc |y - (p : ℝ) * lam| ≤ |y| + |(p : ℝ) * lam| := abs_sub _ _
        _ = y + (p : ℝ) * |lam| := by
            rw [abs_of_nonneg hy, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
        _ = y - (p : ℝ) * (-|lam|) := by ring
    exact mul_le_mul (abs_degenerateDescFactorial_le_neg_abs lam hy p) hfac (abs_nonneg _)
      (degenerateDescFactorial_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) hy p)

private lemma hasSum_fallingFactorial_cutoff_row (lam x : ℝ) (p n : ℕ) :
    HasSum (fun k : ℕ ↦ if k ≤ n then degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
        (x ^ (n + 1) / ((n + 1).factorial : ℝ)) else 0)
      (fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (if k ≤ n then degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
        (x ^ (n + 1) / ((n + 1).factorial : ℝ)) else 0) =
      fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    rw [← sum_range_degenerateDescFactorial_succ lam p (n + 1), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
  rw [← hsum]; refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; simp [show ¬ k ≤ n by omega]

/-- Truncated-exponential series expansion of $Y_\lambda(x, p)$ for all $\lambda, x \in \mathbb{R}$
and $p \in \mathbb{N}$:
$\sum_{k=0}^\infty (k + 1)_{p,\lambda} \left(e^x - \sum_{l=0}^k \frac{x^l}{l!}\right) =
Y_\lambda(x, p)$. -/
theorem hasSum_fallingFactorialSumEGF_exp_sub (lam x : ℝ) (p : ℕ) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
        (Real.exp x - ∑ l ∈ Finset.range (k + 1), x ^ l / (l.factorial : ℝ)))
      (fallingFactorialSumEGF lam x p) := by
  let f : ℕ × ℕ → ℝ := fun q ↦ if q.1 ≤ q.2 then
    degenerateDescFactorial lam ((q.1 + 1 : ℕ) : ℝ) p *
      (x ^ (q.2 + 1) / ((q.2 + 1).factorial : ℝ)) else 0
  let g : ℕ × ℕ → ℝ := fun q ↦ if q.2 ≤ q.1 then
    degenerateDescFactorial (-|lam|) ((q.2 + 1 : ℕ) : ℝ) p *
      (|x| ^ (q.1 + 1) / ((q.1 + 1).factorial : ℝ)) else 0
  have hg_nonneg : ∀ q : ℕ × ℕ, 0 ≤ g q := fun q ↦ by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (degenerateDescFactorial_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam))
        (Nat.cast_nonneg _) p) (div_nonneg (pow_nonneg (abs_nonneg x) _) (Nat.cast_nonneg _))
    · exact le_rfl
  have hg_row := hasSum_fallingFactorial_cutoff_row (-|lam|) |x| p
  have hg_outer : Summable (fun n : ℕ ↦ ∑' k : ℕ, g (n, k)) :=
    (summable_fallingFactorialSumEGF_term (-|lam|) |x| p).congr fun n ↦ (hg_row n).tsum_eq.symm
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun n ↦ (hg_row n).summable, hg_outer⟩
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded hg_sum.prod_symm fun q ↦ ?_
    dsimp only [f, g, Prod.swap]; split_ifs with hq
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (q.2 + 1).factorial)]
      exact mul_le_mul_of_nonneg_right
        (abs_degenerateDescFactorial_le_neg_abs lam (Nat.cast_nonneg _) p)
        (div_nonneg (pow_nonneg (abs_nonneg x) _) (Nat.cast_nonneg _))
    · simp
  have hf_col : ∀ k : ℕ, HasSum (fun n ↦ f (k, n))
      (degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
        (Real.exp x - ∑ l ∈ Finset.range (k + 1), x ^ l / (l.factorial : ℝ))) := fun k ↦ by
    have hexp := NormedSpace.expSeries_div_hasSum_exp x
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have htail := ((hasSum_nat_add_iff' (k + 1)).mpr hexp).mul_left
      (degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p)
    have hshift : HasSum (fun m : ℕ ↦ f (k, m + k))
        (degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
          (Real.exp x - ∑ l ∈ Finset.range (k + 1), x ^ l / (l.factorial : ℝ)) -
          ∑ n ∈ Finset.range k, f (k, n)) := by
      have hlow : ∑ n ∈ Finset.range k, f (k, n) = 0 := Finset.sum_eq_zero fun n hn ↦ by
        have := Finset.mem_range.mp hn; simp [f, show ¬ k ≤ n by omega]
      rw [hlow, sub_zero]; refine htail.congr_fun fun m ↦ ?_
      have hle : k ≤ m + k := Nat.le_add_left k m
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, show m + k + 1 = m + (k + 1) by omega]
    exact (hasSum_nat_add_iff' k).mp hshift
  have hf_row := hasSum_fallingFactorial_cutoff_row lam x p
  have hcomm : ∑' n : ℕ, ∑' k : ℕ, f (k, n) = ∑' k : ℕ, ∑' n : ℕ, f (k, n) :=
    Summable.tsum_comm (f := fun k n ↦ f (k, n)) hf_sum
  have htsum_eq : ∑' k : ℕ, ∑' n : ℕ, f (k, n) = fallingFactorialSumEGF lam x p := by
    rw [← hcomm, fallingFactorialSumEGF_def]; exact tsum_congr fun n ↦ (hf_row n).tsum_eq
  have hcol_sum : HasSum (fun k : ℕ ↦ ∑' n : ℕ, f (k, n)) (fallingFactorialSumEGF lam x p) := by
    rw [← htsum_eq]; exact hf_sum.prod.hasSum
  exact hcol_sum.congr_fun fun k ↦ (hf_col k).tsum_eq.symm

/-- `tsum` form of `hasSum_fallingFactorialSumEGF_exp_sub`. -/
theorem fallingFactorialSumEGF_eq_tsum_exp_sub (lam x : ℝ) (p : ℕ) :
    fallingFactorialSumEGF lam x p = ∑' k : ℕ, degenerateDescFactorial lam ((k + 1 : ℕ) : ℝ) p *
      (Real.exp x - ∑ l ∈ Finset.range (k + 1), x ^ l / (l.factorial : ℝ)) :=
  (hasSum_fallingFactorialSumEGF_exp_sub lam x p).tsum_eq.symm

/-- Shifted exponential generating function
$y_{p,\lambda}(x) = Y_\lambda(x, p) - e^x \phi_{p,\lambda}(x)$. -/
noncomputable def shiftedFallingFactorialSumEGF (p : ℕ) (lam x : ℝ) : ℝ :=
  fallingFactorialSumEGF lam x p - Real.exp x * degenerateBellPoly lam x p

/-- Unfolding identity for `shiftedFallingFactorialSumEGF`. -/
theorem shiftedFallingFactorialSumEGF_def (p : ℕ) (lam x : ℝ) :
    shiftedFallingFactorialSumEGF p lam x =
      fallingFactorialSumEGF lam x p - Real.exp x * degenerateBellPoly lam x p := rfl

/-- Convergent power-series expansion of $y_{p,\lambda}(x)$ for $p \ge 1$:
$y_{p,\lambda}(x) = \sum_{n=0}^\infty S_{n+1,\lambda}(p) \frac{x^{n+2}}{(n+2)!}$. -/
theorem hasSum_shiftedFallingFactorialSumEGF {p : ℕ} (hp : 1 ≤ p) (lam x : ℝ) :
    HasSum
      (fun n : ℕ ↦ fallingFactorialSum lam p (n + 1) * (x ^ (n + 2) / ((n + 2).factorial : ℝ)))
      (shiftedFallingFactorialSumEGF p lam x) := by
  have ha : HasSum
      (fun n : ℕ ↦ fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (fallingFactorialSumEGF lam x p) := by
    rw [fallingFactorialSumEGF_def]; exact (summable_fallingFactorialSumEGF_term lam x p).hasSum
  have hdiff : HasSum
      (fun n : ℕ ↦ fallingFactorialSum lam p n * (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (shiftedFallingFactorialSumEGF p lam x) := by
    rw [shiftedFallingFactorialSumEGF_def]
    refine (ha.sub (hasSum_dobinski_degenerateBellPoly_pos lam x hp)).congr_fun fun n ↦ ?_
    rw [fallingFactorialSum_succ]; ring
  simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hdiff

/-- `tsum` form of `hasSum_shiftedFallingFactorialSumEGF` for $p \ge 1$. -/
theorem shiftedFallingFactorialSumEGF_eq_tsum {p : ℕ} (hp : 1 ≤ p) (lam x : ℝ) :
    shiftedFallingFactorialSumEGF p lam x =
      ∑' n : ℕ, fallingFactorialSum lam p (n + 1) * (x ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
  (hasSum_shiftedFallingFactorialSumEGF hp lam x).tsum_eq.symm

/-! ### 4. Differential equation and Bell integral representations -/

/-- Degenerate Bell polynomials are interval-integrable on every interval
$[a, b] \subseteq \mathbb{R}$. -/
theorem intervalIntegrable_degenerateBellPoly (lam a b : ℝ) (p : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ degenerateBellPoly lam t p) MeasureTheory.volume a b := by
  have hcont : Continuous (fun t : ℝ ↦ degenerateBellPoly lam t p) := by
    rw [funext fun t ↦ degenerateBellPoly_def lam t p]; fun_prop
  exact hcont.intervalIntegrable a b

private lemma hasDerivAt_stirling_antideriv (lam x : ℝ) (p : ℕ) :
    HasDerivAt
      (fun y : ℝ ↦ ∑ k ∈ Finset.range (p + 1),
        degenerateStirlingSecond lam p k * (y ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
      (degenerateBellPoly lam x p) x := by
  rw [degenerateBellPoly_def]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  refine (((hasDerivAt_pow (k + 1) x).div_const ((k + 1 : ℕ) : ℝ)).const_mul
    (degenerateStirlingSecond lam p k)).congr_deriv ?_
  rw [Nat.add_sub_cancel]; field_simp [hk1]

private lemma integral_degenerateBellPoly_eq_sum (lam x : ℝ) (p : ℕ) :
    (∫ t in (0 : ℝ)..x, degenerateBellPoly lam t p) =
      ∑ k ∈ Finset.range (p + 1),
        degenerateStirlingSecond lam p k * (x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_stirling_antideriv lam t p)
    (intervalIntegrable_degenerateBellPoly lam 0 x p)]
  simp

/-- Integral representation of $y_{p,\lambda}(x)$ for $p \ge 1$:
$y_{p,\lambda}(x) = e^x \int_0^x \phi_{p,\lambda}(t)\, \mathrm{d}t$. -/
theorem shiftedFallingFactorialSumEGF_eq_exp_mul_integral {p : ℕ} (hp : 1 ≤ p) (lam x : ℝ) :
    shiftedFallingFactorialSumEGF p lam x =
      Real.exp x * ∫ t in (0 : ℝ)..x, degenerateBellPoly lam t p := by
  rw [shiftedFallingFactorialSumEGF_def, fallingFactorialSumEGF_def,
    tsum_fallingFactorialSum_div_factorial_eq_stirling hp lam x,
    integral_degenerateBellPoly_eq_sum, degenerateBellPoly_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exp_neg_mul_shiftedFallingFactorialSumEGF_eq {p : ℕ} (hp : 1 ≤ p) (lam y : ℝ) :
    Real.exp (-y) * shiftedFallingFactorialSumEGF p lam y =
      ∑ k ∈ Finset.range (p + 1),
        degenerateStirlingSecond lam p k * (y ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
  rw [shiftedFallingFactorialSumEGF_eq_exp_mul_integral hp lam y,
    integral_degenerateBellPoly_eq_sum, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul]

/-- Integrating-factor derivative identity for $y_{p,\lambda}(x)$ when $p \ge 1$:
$\frac{\mathrm{d}}{\mathrm{d}x} \bigl(e^{-x} y_{p,\lambda}(x)\bigr) = \phi_{p,\lambda}(x)$. -/
theorem deriv_exp_neg_mul_shiftedFallingFactorialSumEGF {p : ℕ} (hp : 1 ≤ p) (lam x : ℝ) :
    deriv (fun y : ℝ ↦ Real.exp (-y) * shiftedFallingFactorialSumEGF p lam y) x =
      degenerateBellPoly lam x p := by
  have hfun : (fun y : ℝ ↦ Real.exp (-y) * shiftedFallingFactorialSumEGF p lam y) =
      fun y : ℝ ↦ ∑ k ∈ Finset.range (p + 1),
        degenerateStirlingSecond lam p k * (y ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) :=
    funext fun y ↦ exp_neg_mul_shiftedFallingFactorialSumEGF_eq hp lam y
  rw [hfun, (hasDerivAt_stirling_antideriv lam x p).deriv]

/-- First-order linear differential equation satisfied by $y_{p,\lambda}(x)$ for $p \ge 1$:
$y'_{p,\lambda}(x) - y_{p,\lambda}(x) = e^x \phi_{p,\lambda}(x)$. -/
theorem deriv_shiftedFallingFactorialSumEGF_sub {p : ℕ} (hp : 1 ≤ p) (lam x : ℝ) :
    deriv (shiftedFallingFactorialSumEGF p lam) x - shiftedFallingFactorialSumEGF p lam x =
      Real.exp x * degenerateBellPoly lam x p := by
  let G : ℝ → ℝ := fun y ↦ ∑ k ∈ Finset.range (p + 1),
    degenerateStirlingSecond lam p k * (y ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
  have hfun : shiftedFallingFactorialSumEGF p lam = fun y : ℝ ↦ Real.exp y * G y := by
    ext y; rw [shiftedFallingFactorialSumEGF_eq_exp_mul_integral hp lam y,
      integral_degenerateBellPoly_eq_sum]
  have hd : HasDerivAt (fun y : ℝ ↦ Real.exp y * G y)
      (Real.exp x * G x + Real.exp x * degenerateBellPoly lam x p) x :=
    (Real.hasDerivAt_exp x).fun_mul (hasDerivAt_stirling_antideriv lam x p)
  rw [hfun, hd.deriv]; ring

/-- Exponential generating series representation of $S_{n,\lambda}(p)$ in terms of
$\phi_{p,\lambda}(x)$ and its definite integral for $p \ge 1$:
$\sum_{n=0}^\infty S_{n+1,\lambda}(p) \frac{x^{n+1}}{(n+1)!} =
e^x \phi_{p,\lambda}(x) + e^x \int_0^x \phi_{p,\lambda}(t)\, \mathrm{d}t$. -/
theorem hasSum_fallingFactorialSum_div_factorial_eq_bell_integral {p : ℕ} (hp : 1 ≤ p)
    (lam x : ℝ) :
    HasSum
      (fun n : ℕ ↦ fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.exp x * degenerateBellPoly lam x p +
        Real.exp x * ∫ t in (0 : ℝ)..x, degenerateBellPoly lam t p) := by
  have hval : Real.exp x * degenerateBellPoly lam x p +
        Real.exp x * (∫ t in (0 : ℝ)..x, degenerateBellPoly lam t p) =
      fallingFactorialSumEGF lam x p := by
    rw [← shiftedFallingFactorialSumEGF_eq_exp_mul_integral hp lam x,
      shiftedFallingFactorialSumEGF_def]; ring
  rw [hval, fallingFactorialSumEGF_def]
  exact (summable_fallingFactorialSumEGF_term lam x p).hasSum

/-- `tsum` form of `hasSum_fallingFactorialSum_div_factorial_eq_bell_integral` for $p \ge 1$. -/
theorem tsum_fallingFactorialSum_div_factorial_eq_bell_integral {p : ℕ} (hp : 1 ≤ p)
    (lam x : ℝ) :
    (∑' n : ℕ, fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      Real.exp x * degenerateBellPoly lam x p +
        Real.exp x * ∫ t in (0 : ℝ)..x, degenerateBellPoly lam t p :=
  (hasSum_fallingFactorialSum_div_factorial_eq_bell_integral hp lam x).tsum_eq

/-- Counterexample to the literal left-hand variable $t^n / n!$ in the Bell integral identity at
$(p, \lambda, t, x) = (1, 0, 0, 1)$: the left-hand side at $t = 0$ vanishes, while the right-hand
side at $x = 1$ equals $\frac{3}{2} e > 0$. -/
theorem counterexample_theorem4_literal_var :
    1 ≤ (1 : ℕ) ∧
      (∑' n : ℕ, fallingFactorialSum (0 : ℝ) 1 (n + 1) *
          ((0 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))) ≠
        Real.exp 1 * degenerateBellPoly 0 1 1 +
          Real.exp 1 * ∫ t in (0 : ℝ)..1, degenerateBellPoly 0 t 1 := by
  refine ⟨le_rfl, ?_⟩
  rw [integral_degenerateBellPoly_eq_sum 0 1 1]
  simp only [zero_pow (Nat.succ_ne_zero _), zero_div, mul_zero, tsum_zero, degenerateBellPoly_one,
    mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    degenerateStirlingSecond_succ_zero, zero_mul, zero_add, degenerateStirlingSecond_self, one_mul]
  linarith [Real.exp_pos 1]

/-! ### 5. Divided-Bell integral representation for all nonnegative orders -/

private def dividedBellQuotientPoly (p : ℕ) (lam t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p + 1),
    (degenerateStirlingSecond lam p k +
      ((k + 1 : ℕ) : ℝ) * degenerateStirlingSecond lam p (k + 1)) * t ^ k

private lemma continuous_dividedBellQuotientPoly (p : ℕ) (lam : ℝ) :
    Continuous (dividedBellQuotientPoly p lam) := by
  change Continuous fun t : ℝ ↦ ∑ k ∈ Finset.range (p + 1),
    (degenerateStirlingSecond lam p k +
      ((k + 1 : ℕ) : ℝ) * degenerateStirlingSecond lam p (k + 1)) * t ^ k
  fun_prop

private lemma degenerateBellPoly_div_eq_quotientPoly (p : ℕ) (lam : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (degenerateBellPoly lam t (p + 1) + (p : ℝ) * lam * degenerateBellPoly lam t p) / t =
      dividedBellQuotientPoly p lam t := by
  have hmul : degenerateBellPoly lam t (p + 1) + (p : ℝ) * lam * degenerateBellPoly lam t p =
      dividedBellQuotientPoly p lam t * t := by
    have hp1 : degenerateBellPoly lam t (p + 1) =
        ∑ k ∈ Finset.range (p + 1), degenerateStirlingSecond lam (p + 1) (k + 1) * t ^ (k + 1) := by
      rw [degenerateBellPoly_def, Finset.sum_range_succ' _ (p + 1),
        degenerateStirlingSecond_succ_zero, zero_mul, add_zero]
    have hp0 : (p : ℝ) * lam * degenerateBellPoly lam t p =
        ∑ k ∈ Finset.range (p + 1),
          (p : ℝ) * lam * degenerateStirlingSecond lam p (k + 1) * t ^ (k + 1) := by
      cases p with
      | zero => simp
      | succ q =>
        have htop : degenerateStirlingSecond lam (q + 1) (q + 1 + 1) = 0 :=
          degenerateStirlingSecond_eq_zero_of_lt lam (q + 1).lt_succ_self
        rw [degenerateBellPoly_def, Finset.sum_range_succ' _ (q + 1),
          degenerateStirlingSecond_succ_zero, zero_mul, add_zero, Finset.sum_range_succ _ (q + 1),
          Finset.mul_sum, htop, mul_zero, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hp1, hp0, ← Finset.sum_add_distrib, dividedBellQuotientPoly, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [degenerateStirlingSecond_succ_succ]; push_cast; ring
  rw [hmul, mul_div_cancel_right₀ _ ht]

private lemma ae_eq_dividedBellQuotientPoly (p : ℕ) (lam : ℝ) :
    (fun t : ℝ ↦ (degenerateBellPoly lam t (p + 1) + (p : ℝ) * lam * degenerateBellPoly lam t p) /
        t) =ᵐ[MeasureTheory.volume]
      dividedBellQuotientPoly p lam :=
  (MeasureTheory.volume.ae_ne (0 : ℝ)).mono fun _ ht ↦
    degenerateBellPoly_div_eq_quotientPoly p lam ht

/-- Interval integrability of the removable-singularity quotient
$\frac{\phi_{p+1,\lambda}(t) + p\lambda \phi_{p,\lambda}(t)}{t}$ on every interval
$[a, b] \subseteq \mathbb{R}$ for all $p \in \mathbb{N}$. -/
theorem intervalIntegrable_degenerateBellPoly_div (p : ℕ) (lam a b : ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦
        (degenerateBellPoly lam t (p + 1) + (p : ℝ) * lam * degenerateBellPoly lam t p) / t)
      MeasureTheory.volume a b :=
  ((continuous_dividedBellQuotientPoly p lam).intervalIntegrable a b).congr_ae
    (MeasureTheory.ae_restrict_of_ae (ae_eq_dividedBellQuotientPoly p lam).symm)

private lemma integral_dividedBellQuotientPoly (p : ℕ) (lam x : ℝ) :
    (∫ t in (0 : ℝ)..x, dividedBellQuotientPoly p lam t) = ∑ k ∈ Finset.range (p + 1),
      (degenerateStirlingSecond lam p k * (x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        degenerateStirlingSecond lam p (k + 1) * x ^ (k + 1)) := by
  let F : ℝ → ℝ := fun y ↦ ∑ k ∈ Finset.range (p + 1),
    (degenerateStirlingSecond lam p k * (y ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
      degenerateStirlingSecond lam p (k + 1) * y ^ (k + 1))
  have hderiv : ∀ t : ℝ, HasDerivAt F (dividedBellQuotientPoly p lam t) t := fun t ↦ by
    rw [dividedBellQuotientPoly]; refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hd1 := (((hasDerivAt_pow (k + 1) t).div_const ((k + 1 : ℕ) : ℝ)).const_mul
      (degenerateStirlingSecond lam p k)).congr_deriv
      (by rw [Nat.add_sub_cancel]; field_simp [hk1] :
        degenerateStirlingSecond lam p k * (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1) /
          ((k + 1 : ℕ) : ℝ)) = degenerateStirlingSecond lam p k * t ^ k)
    have hd2 := ((hasDerivAt_pow (k + 1) t).const_mul
      (degenerateStirlingSecond lam p (k + 1))).congr_deriv
      (by rw [Nat.add_sub_cancel]; ring :
        degenerateStirlingSecond lam p (k + 1) * (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1)) =
          ((k + 1 : ℕ) : ℝ) * degenerateStirlingSecond lam p (k + 1) * t ^ k)
    exact (hd1.add hd2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((continuous_dividedBellQuotientPoly p lam).intervalIntegrable 0 x)]; simp [F]

/-- Divided-Bell integral representation of the exponential generating series of $S_{n,\lambda}(p)$
for all $p \in \mathbb{N}$ and $\lambda, x \in \mathbb{R}$:
$\sum_{n=0}^\infty S_{n+1,\lambda}(p) \frac{x^{n+1}}{(n+1)!} =
e^x \int_0^x \frac{\phi_{p+1,\lambda}(t) + p\lambda \phi_{p,\lambda}(t)}{t}\, \mathrm{d}t$. -/
theorem hasSum_fallingFactorialSum_div_factorial_eq_bell_div_integral (p : ℕ) (lam x : ℝ) :
    HasSum
      (fun n : ℕ ↦ fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.exp x * ∫ t in (0 : ℝ)..x,
        (degenerateBellPoly lam t (p + 1) + (p : ℝ) * lam * degenerateBellPoly lam t p) / t) := by
  have hcongr : (∫ t in (0 : ℝ)..x,
        (degenerateBellPoly lam t (p + 1) + (p : ℝ) * lam * degenerateBellPoly lam t p) / t) =
      ∫ t in (0 : ℝ)..x, dividedBellQuotientPoly p lam t :=
    intervalIntegral.integral_congr_ae ((ae_eq_dividedBellQuotientPoly p lam).mono fun _ ht _ ↦ ht)
  rw [hcongr, integral_dividedBellQuotientPoly]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Finset.range_one, Finset.sum_singleton, degenerateStirlingSecond_zero_zero,
      one_mul, pow_one, zero_add, Nat.cast_one, div_one, degenerateStirlingSecond_zero_succ,
      zero_mul, add_zero, mul_comm (Real.exp x) x]
    exact hasSum_fallingFactorialSum_zero_deg lam x
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hshift :
        ∑ k ∈ Finset.range (q + 2), degenerateStirlingSecond lam (q + 1) (k + 1) * x ^ (k + 1) =
          ∑ k ∈ Finset.range (q + 2), degenerateStirlingSecond lam (q + 1) k * x ^ k := by
      have htop : degenerateStirlingSecond lam (q + 1) (q + 2) * x ^ (q + 2) = 0 := by
        simp [degenerateStirlingSecond_eq_zero_of_lt lam (q + 1).lt_succ_self]
      rw [Finset.sum_range_succ _ (q + 1), htop, add_zero,
        Finset.sum_range_succ' (fun k ↦ degenerateStirlingSecond lam (q + 1) k * x ^ k) (q + 1),
        degenerateStirlingSecond_succ_zero, zero_mul, add_zero]
    have hsum_eq : ∑ k ∈ Finset.range (q + 2),
          (degenerateStirlingSecond lam (q + 1) k * (x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
            degenerateStirlingSecond lam (q + 1) (k + 1) * x ^ (k + 1)) =
        ∑ k ∈ Finset.range (q + 2), (x ^ k + x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          degenerateStirlingSecond lam (q + 1) k := by
      rw [Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]; exact hasSum_fallingFactorialSum_div_factorial_eq_stirling hp lam x

/-- `tsum` form of `hasSum_fallingFactorialSum_div_factorial_eq_bell_div_integral` for all
$p \in \mathbb{N}$. -/
theorem tsum_fallingFactorialSum_div_factorial_eq_bell_div_integral (p : ℕ) (lam x : ℝ) :
    (∑' n : ℕ, fallingFactorialSum lam p (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      Real.exp x * ∫ t in (0 : ℝ)..x,
        (degenerateBellPoly lam t (p + 1) + (p : ℝ) * lam * degenerateBellPoly lam t p) / t :=
  (hasSum_fallingFactorialSum_div_factorial_eq_bell_div_integral p lam x).tsum_eq

end FallingFactorialSumEGF

/-! ### 6. Intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-degenerate evaluation at $(p, n, \lambda, x) = (2, 2, 1/3, 1/2)$ verifying joint
hypothesis satisfiability and nonzero values across all main identities of this module, together
with sharpness of $1 \le p$ at $p = 0, x = 1$ in the Stirling and Bell-integral formulas and
sharpness of $x \ne 0$ at $x = 0, n = 0$ in the divided Bell recurrences. -/
theorem exists_bellIdentities_witness :
    (∑ k ∈ Finset.range (2 + 1), ((2 : ℕ).choose k : ℝ) * degenerateBellPoly (1 / 3) (1 / 2) k *
        degenerateDescFactorial (1 / 3 : ℝ) 1 (2 - k) = 9 / 4) ∧
    (1 / (1 / 2 : ℝ) * degenerateBellPoly (1 / 3) (1 / 2) (2 + 1) = 53 / 36) ∧
    (deriv (fun y : ℝ ↦ degenerateBellPoly (1 / 3) y 2) (1 / 2) +
        degenerateBellPoly (1 / 3) (1 / 2) 2 - ((2 : ℕ) : ℝ) * (1 / 3) * ∑ k ∈ Finset.range 2,
          ((2 - 1).choose k : ℝ) * degenerateBellPoly (1 / 3) (1 / 2) k *
            degenerateDescFactorial (1 / 3 : ℝ) 1 (2 - k) = 53 / 36) ∧
    (deriv (shiftedFallingFactorialSumEGF 2 (1 / 3)) (1 / 2) -
        shiftedFallingFactorialSumEGF 2 (1 / 3) (1 / 2) = (7 / 12 : ℝ) * Real.exp (1 / 2) ∧
      (7 / 12 : ℝ) * Real.exp (1 / 2) ≠ 0) ∧
    (fallingFactorialSumEGF (1 / 3) (1 / 2) 2 = (17 / 24 : ℝ) * Real.exp (1 / 2) ∧
      (17 / 24 : ℝ) * Real.exp (1 / 2) ≠ 0) ∧
    (Real.exp (1 / 2) * degenerateBellPoly (1 / 3) (1 / 2) 2 +
        Real.exp (1 / 2) * (∫ t in (0 : ℝ)..(1 / 2), degenerateBellPoly (1 / 3) t 2) =
      (17 / 24 : ℝ) * Real.exp (1 / 2)) ∧
    (Real.exp (1 / 2) * (∫ t in (0 : ℝ)..(1 / 2), (degenerateBellPoly (1 / 3) t (2 + 1) +
        ((2 : ℕ) : ℝ) * (1 / 3) * degenerateBellPoly (1 / 3) t 2) / t) =
      (17 / 24 : ℝ) * Real.exp (1 / 2)) ∧
    ((∑' n : ℕ, fallingFactorialSum (0 : ℝ) 0 (n + 1) *
        ((1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))) ≠ Real.exp 1 * degenerateBellPoly 0 1 0 +
      Real.exp 1 * ∫ t in (0 : ℝ)..1, degenerateBellPoly 0 t 0) ∧
    ((∑' n : ℕ, fallingFactorialSum (0 : ℝ) 0 (n + 1) *
        ((1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))) ≠ Real.exp 1 * ∑ k ∈ Finset.range (0 + 1),
      ((1 : ℝ) ^ k + (1 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * degenerateStirlingSecond 0 0 k) ∧
    ((∑ k ∈ Finset.range (0 + 1), ((0 : ℕ).choose k : ℝ) * degenerateBellPoly 0 0 k *
        degenerateDescFactorial (0 : ℝ) 1 (0 - k)) ≠
      1 / (0 : ℝ) * degenerateBellPoly 0 0 (0 + 1) + (0 : ℝ) * 0 * ∑ k ∈ Finset.range 0,
        ((0 - 1).choose k : ℝ) * degenerateBellPoly 0 0 k *
          degenerateDescFactorial 0 1 (0 - k)) ∧
    (1 / (0 : ℝ) * degenerateBellPoly 0 0 (0 + 1) ≠
      deriv (fun y : ℝ ↦ degenerateBellPoly 0 y 0) 0 + degenerateBellPoly 0 0 0 -
        (0 : ℝ) * 0 * ∑ k ∈ Finset.range 0, ((0 - 1).choose k : ℝ) *
          degenerateBellPoly 0 0 k * degenerateDescFactorial 0 1 (0 - k)) := by
  have hs21 : degenerateStirlingSecond (1 / 3 : ℝ) 2 1 = 2 / 3 := by
    have h := degenerateStirlingSecond_succ_succ (1 / 3 : ℝ) 1 0
    simp only [degenerateStirlingSecond_succ_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      degenerateStirlingSecond_self] at h; linarith
  have hs31 : degenerateStirlingSecond (1 / 3 : ℝ) 3 1 = 2 / 9 := by
    have h := degenerateStirlingSecond_succ_succ (1 / 3 : ℝ) 2 0
    simp only [degenerateStirlingSecond_succ_zero, zero_add, Nat.cast_zero, hs21] at h
    norm_num at h; exact h
  have hs32 : degenerateStirlingSecond (1 / 3 : ℝ) 3 2 = 2 := by
    have h := degenerateStirlingSecond_succ_succ (1 / 3 : ℝ) 2 1
    simp only [hs21, degenerateStirlingSecond_self] at h; norm_num at h; exact h
  have hb2 : degenerateBellPoly (1 / 3 : ℝ) (1 / 2) 2 = 7 / 12 := by
    rw [degenerateBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateStirlingSecond_succ_zero, zero_mul, zero_add, hs21,
      degenerateStirlingSecond_self]; norm_num
  have hb3 : degenerateBellPoly (1 / 3 : ℝ) (1 / 2) 3 = 53 / 72 := by
    rw [degenerateBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateStirlingSecond_succ_zero, zero_mul, zero_add, hs31, hs32,
      degenerateStirlingSecond_self]; norm_num
  have hint2 : (∫ t in (0 : ℝ)..(1 / 2), degenerateBellPoly (1 / 3) t 2) = 1 / 8 := by
    rw [integral_degenerateBellPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [degenerateStirlingSecond_succ_zero, zero_mul, zero_add, hs21,
      degenerateStirlingSecond_self]; norm_num
  have hegf2 : fallingFactorialSumEGF (1 / 3) (1 / 2) 2 = (17 / 24 : ℝ) * Real.exp (1 / 2) := by
    rw [fallingFactorialSumEGF_def,
      tsum_fallingFactorialSum_div_factorial_eq_bell_integral (by omega : 1 ≤ 2), hb2, hint2]; ring
  have hexp_half_ne : Real.exp (1 / 2) ≠ 0 := (Real.exp_pos (1 / 2)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hb2,
      degenerateDescFactorial_two]; norm_num
  · rw [show 2 + 1 = 3 from rfl, hb3]; norm_num
  · rw [← one_div_mul_degenerateBellPoly_succ 2 (1 / 3) (by norm_num : (1 / 2 : ℝ) ≠ 0),
      show 2 + 1 = 3 from rfl, hb3]; norm_num
  · refine ⟨?_, mul_ne_zero (by norm_num) hexp_half_ne⟩
    rw [deriv_shiftedFallingFactorialSumEGF_sub (by omega : 1 ≤ 2), hb2]; ring
  · exact ⟨hegf2, mul_ne_zero (by norm_num) hexp_half_ne⟩
  · rw [hb2, hint2]; ring
  · rw [← tsum_fallingFactorialSum_div_factorial_eq_bell_div_integral 2 (1 / 3) (1 / 2),
      ← fallingFactorialSumEGF_def, hegf2]
  · rw [(hasSum_fallingFactorialSum_zero_deg 0 1).tsum_eq, integral_degenerateBellPoly_eq_sum 0 1 0]
    simp only [one_mul, degenerateBellPoly_zero, Finset.range_one, Finset.sum_singleton,
      degenerateStirlingSecond_zero_zero, pow_one, zero_add, Nat.cast_one, div_one]
    linarith [Real.exp_pos 1]
  · rw [(hasSum_fallingFactorialSum_zero_deg 0 1).tsum_eq]
    simp only [one_mul, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, zero_add,
      Nat.cast_one, div_one, degenerateStirlingSecond_zero_zero, mul_one]; linarith [Real.exp_pos 1]
  · norm_num
  · have hd0 : deriv (fun y : ℝ ↦ degenerateBellPoly 0 y 0) 0 = 0 := by simp
    rw [hd0]; norm_num

end Witnesses

end Papers.arxiv_2203_00217
