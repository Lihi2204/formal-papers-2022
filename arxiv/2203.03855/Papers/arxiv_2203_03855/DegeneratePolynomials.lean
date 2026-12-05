module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "A new Approach
   to fully degenerate Bernoulli numbers and polynomials", arXiv:2203.03855,
   https://arxiv.org/abs/2203.03855. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.RStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating

import Mathlib.Algebra.Algebra.Rat
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Degenerate Stirling, r-Stirling, Degenerate Euler, and Fully Degenerate Bernoulli Polynomials

This module formalizes under standard Lean axioms Section 1 of Taekyun Kim and Dae San Kim,
*A new Approach to fully degenerate Bernoulli numbers and polynomials* (`arXiv:2203.03855v1`).

## Main declarations

- `Papers.arxiv_2203_03855.degStirlingFirst`,
  `Papers.arxiv_2203_03855.descPochhammer_eq_sum_degStirlingFirst`,
  `Papers.arxiv_2203_03855.sum_degStirlingFirst_mul_degenerateStirlingSecond`,
  `Papers.arxiv_2203_03855.sum_degenerateStirlingSecond_mul_degStirlingFirst`,
  `Papers.arxiv_2203_03855.tendsto_degStirlingFirst_zero`: Kim--Kim degenerate Stirling numbers
  of the first kind $S_{1, \lambda}(n, k)$, basis expansion, orthogonality, and $\lambda \to 0$
  limits.
- `Papers.arxiv_2203_03855.degRStirlingSecond`,
  `Papers.arxiv_2203_03855.degenerateDescPochhammer_comp_X_add_natCast`,
  `Papers.arxiv_2203_03855.degRStirlingSecond_add_add_eq_sum_choose`,
  `Papers.arxiv_2203_03855.degRStirlingSecondSeries_eq`,
  `Papers.arxiv_2203_03855.hasSum_degRStirlingSecond_div_factorial`,
  `Papers.arxiv_2203_03855.hasSum_degRStirlingSecond_shift_div_factorial`: degenerate
  $r$-Stirling numbers of the second kind, falling Pochhammer expansion, binomial convolution,
  classical specializations, exponential generating functions, and majorant bounds.
- `Papers.arxiv_2203_03855.degEulerSeries`, `Papers.arxiv_2203_03855.degEulerPoly`,
  `Papers.arxiv_2203_03855.degEulerNum`, `Papers.arxiv_2203_03855.degEulerGenFun`,
  `Papers.arxiv_2203_03855.eventually_hasSum_degEulerPoly`: degenerate Euler polynomials and
  numbers, formal functional equation, classical Euler specialization, and real Taylor expansion.
- `Papers.arxiv_2203_03855.fullyDegBernoulliSeries`,
  `Papers.arxiv_2203_03855.fullyDegBernoulliPoly`,
  `Papers.arxiv_2203_03855.fullyDegBernoulliNum`,
  `Papers.arxiv_2203_03855.eventually_hasSum_fullyDegBernoulliPoly_ne_zero`,
  `Papers.arxiv_2203_03855.fullyDegBernoulliPoly_natCast_eq_sum_degRStirlingSecond`,
  `Papers.arxiv_2203_03855.fullyDegBernoulliNum_eq_sum_degenerateStirlingSecond`: fully
  degenerate Bernoulli polynomials and numbers, formal and punctured-neighborhood real generating
  identities, and degenerate $r$-Stirling expansion at non-negative integer arguments.
- `Papers.arxiv_2203_03855.exists_degeneratePolynomials_benchmark`: explicit rational and real
  evaluations and $\lambda$-separation benchmark at non-degenerate parameters.

## Source correspondence

Source file: `main.tex`, Section 1 (lines 70--145):
- Equations `(1)`, `(8)`: reused from `PaperLib` (`degenerateDescFactorial`,
  `PowerSeries.degExp`, `Real.degenerateExp`, `Bernoulli.degenerateBernoulli`).
- Equations `(2)`--`(4)` and line 106: `degStirlingFirst`, `descPochhammer_eq_sum_degStirlingFirst`,
  `eval_descPochhammer_eq_sum_degStirlingFirst`,
  `sum_degStirlingFirst_mul_degenerateStirlingSecond`,
  `sum_degenerateStirlingSecond_mul_degStirlingFirst`, `tendsto_degStirlingFirst_zero`,
  `tendsto_degenerateStirlingSecond_zero`, `tendsto_degStirlingFirst_one_atTop`,
  `not_tendsto_degStirlingFirst_one_atTop_signedStirlingFirst`.
- Equations `(5)`--`(7)`: `degRStirlingSecond`, `degenerateDescPochhammer_comp_X_add_natCast`,
  `degenerateDescFactorial_add_natCast_eq_sum_degRStirlingSecond`,
  `degRStirlingSecond_add_add_eq_sum_choose`, `degRStirlingSecond_zero_shift`,
  `degRStirlingSecond_zero_lam`, `tendsto_degRStirlingSecond_zero`, `degRStirlingSecondSeries_eq`,
  `hasSum_degRStirlingSecond_div_factorial`, `hasSum_degRStirlingSecond_shift_div_factorial`.
- Equation `(9)`: `degEulerSeries`, `degEulerPoly`, `degEulerNum`, `eventually_hasSum_degEulerPoly`.
- Equations `(10)`--`(11)`: `fullyDegBernoulliSeries`, `fullyDegBernoulliPoly`,
  `fullyDegBernoulliNum`, `eventually_hasSum_fullyDegBernoulliPoly_ne_zero`,
  `fullyDegBernoulliPoly_natCast_eq_sum_degRStirlingSecond`,
  `fullyDegBernoulliNum_eq_sum_degenerateStirlingSecond`.

## Formalization Notes

- On line 106 of `main.tex` (`arXiv:2203.03855v1`), the classical
  limit of $S_{1, \lambda}(n, k)$ is printed as $\lim_{n \to \infty} S_{1, \lambda}(n, k) =
  S_1(n, k)$ alongside $\lim_{\lambda \to 0} S_{2, \lambda}(n, k) = S_2(n, k)$. At $\lambda = 1$
  and $k = 1$, $S_{1, 1}(n, 1) = 0$ for all $n \ge 2$ (`tendsto_degStirlingFirst_one_atTop`),
  whereas $S_1(m, 1) \neq 0$ for every $m \ge 1$
  (`not_tendsto_degStirlingFirst_one_atTop_signedStirlingFirst`). The intended classical limit
  $\lim_{\lambda \to 0} S_{1, \lambda}(n, k) = S_1(n, k)$ is `tendsto_degStirlingFirst_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2203_03855

open Finset Polynomial
open scoped Topology PowerSeries NNReal ENNReal

/-! ### 1. Kim--Kim Degenerate Stirling Numbers of the First Kind -/

section DegStirlingFirst
variable {R : Type*} [CommRing R]

/-- The Kim--Kim degenerate Stirling number of the first kind
$S_{1, \lambda}(n, k) = \sum_{m=0}^{n} s(n, m) \genfrac{\{}{\}}{0pt}{}{m}{k} \lambda^{m - k}$,
giving the transition coefficients of $(x)_n$ in the basis $\{(x)_{k, \lambda}\}_{k \ge 0}$. -/
def degStirlingFirst (lam : R) (n k : ℕ) : R :=
  ∑ m ∈ Finset.range (n + 1),
    (Nat.signedStirlingFirst n m : R) * (m.stirlingSecond k : R) * lam ^ (m - k)

/-- Unfolding identity for `degStirlingFirst`. -/
theorem degStirlingFirst_def (lam : R) (n k : ℕ) :
    degStirlingFirst lam n k = ∑ m ∈ Finset.range (n + 1),
      (Nat.signedStirlingFirst n m : R) * (m.stirlingSecond k : R) * lam ^ (m - k) := rfl

/-- Kim--Kim degenerate Stirling numbers of the first kind vanish above the diagonal ($n < k$). -/
theorem degStirlingFirst_eq_zero_of_lt {lam : R} {n k : ℕ} (h : n < k) :
    degStirlingFirst lam n k = 0 := by
  rw [degStirlingFirst_def]; exact Finset.sum_eq_zero fun m hm ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) h)]

/-- Main-diagonal evaluation $S_{1, \lambda}(n, n) = 1$. -/
@[simp, grind =]
theorem degStirlingFirst_self (lam : R) (n : ℕ) : degStirlingFirst lam n n = 1 := by
  rw [degStirlingFirst_def, Finset.sum_range_succ]
  have hzero : ∑ m ∈ Finset.range n,
      (Nat.signedStirlingFirst n m : R) * (m.stirlingSecond n : R) * lam ^ (m - n) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hm)]
  simp [hzero, Nat.stirlingSecond_self]

/-- At $\lambda = 0$, `degStirlingFirst` specializes to `Nat.signedStirlingFirst`. -/
@[simp, grind =] theorem degStirlingFirst_zero_left (n k : ℕ) :
    degStirlingFirst (0 : R) n k = (Nat.signedStirlingFirst n k : R) := by
  rw [degStirlingFirst_def]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [Nat.stirlingSecond_self]
    · intro m _ hmk; rcases lt_or_gt_of_ne hmk with hlt | hgt
      · simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
      · simp [zero_pow (by omega : m - k ≠ 0)]
    · exact fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
  · have hlt : n < k := by omega
    rw [Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) hlt)]]
    simp [Nat.signedStirlingFirst_eq_zero_of_lt hlt]

/-- At $\lambda = 1$, `degStirlingFirst` collapses to the Kronecker delta $\delta_{n, k}$. -/
@[simp, grind =] theorem degStirlingFirst_one_left (n k : ℕ) :
    degStirlingFirst (1 : R) n k = if n = k then 1 else 0 := by
  rw [degStirlingFirst_def]; simpa [Int.cast_sum] using
    congrArg (Int.cast (R := R)) (Nat.sum_signedStirlingFirst_mul_stirlingSecond n k)

/-- Ring homomorphisms preserve `degStirlingFirst`. -/
theorem map_degStirlingFirst {S : Type*} [CommRing S] (f : R →+* S) (lam : R) (n k : ℕ) :
    f (degStirlingFirst lam n k) = degStirlingFirst (f lam) n k := by simp [degStirlingFirst_def]

private lemma X_pow_eq_sum_degenerateDescPochhammer (lam : R) (m : ℕ) :
    (Polynomial.X : R[X]) ^ m = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C ((m.stirlingSecond k : R) * lam ^ (m - k)) *
        degenerateDescPochhammer R lam k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep (k : ℕ) : degenerateDescPochhammer R lam k * Polynomial.X =
        degenerateDescPochhammer R lam (k + 1) +
          Polynomial.C ((k : R) * lam) * degenerateDescPochhammer R lam k := by
      rw [degenerateDescPochhammer_succ]; ring
    have hshift : ∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((m.stirlingSecond k : R) * lam ^ (m - k) * ((k : R) * lam)) *
            degenerateDescPochhammer R lam k =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((((k + 1 : ℕ) : R) * (m.stirlingSecond (k + 1) : R)) * lam ^ (m - k)) *
            degenerateDescPochhammer R lam (k + 1) := by
      have htop : Polynomial.C ((m.stirlingSecond (m + 1) : R) * lam ^ (m - (m + 1)) *
            (((m + 1 : ℕ) : R) * lam)) * degenerateDescPochhammer R lam (m + 1) = 0 := by
        simp [Nat.stirlingSecond_eq_zero_of_lt m.lt_succ_self]
      rw [← add_zero (∑ k ∈ Finset.range (m + 1), _), ← htop,
        ← Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkm : k < m
      · have hpow : lam ^ (m - (k + 1)) * lam = lam ^ (m - k) := by
          rw [← pow_succ, show m - (k + 1) + 1 = m - k by omega]
        congr 2; linear_combination ((k + 1 : ℕ) : R) * (m.stirlingSecond (k + 1) : R) * hpow
      · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : m < k + 1)]
    have hexp : ∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((m.stirlingSecond k : R) * lam ^ (m - k)) *
            degenerateDescPochhammer R lam k * Polynomial.X =
        (∑ k ∈ Finset.range (m + 1),
            Polynomial.C ((m.stirlingSecond k : R) * lam ^ (m - k)) *
              degenerateDescPochhammer R lam (k + 1)) +
          ∑ k ∈ Finset.range (m + 1),
            Polynomial.C ((m.stirlingSecond k : R) * lam ^ (m - k) * ((k : R) * lam)) *
              degenerateDescPochhammer R lam k := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_assoc, hstep k, mul_add, ← mul_assoc, ← map_mul]
    rw [pow_succ, ih, Finset.sum_mul, hexp, hshift, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, map_zero, add_zero,
      Nat.succ_sub_succ_eq_sub, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_mul, ← map_add]; congr 2; push_cast; ring

/-- Polynomial basis expansion $(X)_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) (X)_{k, \lambda}$ of
the falling Pochhammer polynomial in the degenerate falling Pochhammer basis over $R$. -/
theorem descPochhammer_eq_sum_degStirlingFirst (lam : R) (n : ℕ) :
    descPochhammer R n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (degStirlingFirst lam n k) * degenerateDescPochhammer R lam k := by
  rw [descPochhammer_eq_sum_C_signedStirlingFirst]
  calc
    ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (Nat.signedStirlingFirst n m : R) * (Polynomial.X : R[X]) ^ m
        = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((Nat.signedStirlingFirst n m : R) * (m.stirlingSecond k : R) *
              lam ^ (m - k)) * degenerateDescPochhammer R lam k := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hsub : ∑ k ∈ Finset.range (m + 1),
                Polynomial.C ((m.stirlingSecond k : R) * lam ^ (m - k)) *
                  degenerateDescPochhammer R lam k =
              ∑ k ∈ Finset.range (n + 1),
                Polynomial.C ((m.stirlingSecond k : R) * lam ^ (m - k)) *
                  degenerateDescPochhammer R lam k :=
            Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hm; omega))
              fun k _ hk ↦ by simp [Nat.stirlingSecond_eq_zero_of_lt (by simp at hk; omega)]
          rw [X_pow_eq_sum_degenerateDescPochhammer lam m, hsub, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_mul]; ring
    _ = ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (degStirlingFirst lam n k) * degenerateDescPochhammer R lam k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [degStirlingFirst_def, map_sum, Finset.sum_mul]

/-- Evaluation expansion $(x)_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) (x)_{k, \lambda}$ over $R$. -/
theorem eval_descPochhammer_eq_sum_degStirlingFirst (lam x : R) (n : ℕ) :
    (descPochhammer R n).eval x =
      ∑ k ∈ Finset.range (n + 1), degStirlingFirst lam n k * degenerateDescFactorial lam x k := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (descPochhammer_eq_sum_degStirlingFirst lam n)

private lemma sum_stirlingSecond_mul_signedStirlingFirst_range {N j : ℕ} (hj : j ≤ N) (l : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (j.stirlingSecond m : R) * (Nat.signedStirlingFirst m l : R) =
      if j = l then 1 else 0 := by
  have hcut : ∑ m ∈ Finset.range (N + 1),
        (j.stirlingSecond m : R) * (Nat.signedStirlingFirst m l : R) =
      ∑ m ∈ Finset.range (j + 1),
        (j.stirlingSecond m : R) * (Nat.signedStirlingFirst m l : R) := by
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
    simp [Nat.stirlingSecond_eq_zero_of_lt (by simp at hm; omega : j < m)]
  rw [hcut]; simpa [Int.cast_sum] using
    congrArg (Int.cast (R := R)) (Nat.sum_stirlingSecond_mul_signedStirlingFirst j l)

/-- First matrix orthogonality identity
$\sum_{m=0}^{n} S_{1, \lambda}(n, m) S_{2, \lambda}(m, k) = \delta_{n, k}$ over $R$. -/
theorem sum_degStirlingFirst_mul_degenerateStirlingSecond (lam : R) (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 1), degStirlingFirst lam n m * degenerateStirlingSecond lam m k =
      if n = k then 1 else 0 := by
  have hexp (m : ℕ) (hm : m ∈ Finset.range (n + 1)) :
      degStirlingFirst lam n m * degenerateStirlingSecond lam m k =
        ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n j : R) * (l.stirlingSecond k : R) * lam ^ (j - l) *
            ((j.stirlingSecond m : R) * (Nat.signedStirlingFirst m l : R)) := by
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hd2 : degenerateStirlingSecond lam m k =
        ∑ l ∈ Finset.range (n + 1), degenerateStirlingFirst lam m l * (l.stirlingSecond k : R) := by
      rw [degenerateStirlingSecond_def]; exact Finset.sum_subset (Finset.range_mono (by omega))
        fun l _ hl ↦ by simp [degenerateStirlingFirst_eq_zero_of_lt lam (by simp at hl; omega)]
    rw [degStirlingFirst_def, hd2, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [degenerateStirlingFirst_def]
    by_cases hlj : l ≤ m ∧ m ≤ j
    · have hpow : lam ^ (j - m) * lam ^ (m - l) = lam ^ (j - l) := by
        rw [← pow_add, show j - m + (m - l) = j - l by omega]
      linear_combination (Nat.signedStirlingFirst n j : R) * (l.stirlingSecond k : R) *
        (j.stirlingSecond m : R) * (Nat.signedStirlingFirst m l : R) * hpow
    · rcases not_and_or.mp hlj with hml | hjm
      · simp [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : m < l)]
      · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : j < m)]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hrow (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n j : R) * (l.stirlingSecond k : R) * lam ^ (j - l) *
            ((j.stirlingSecond m : R) * (Nat.signedStirlingFirst m l : R)) =
        (Nat.signedStirlingFirst n j : R) * (j.stirlingSecond k : R) := by
    rw [Finset.sum_comm]; have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hinner (l : ℕ) (_ : l ∈ Finset.range (n + 1)) :
        ∑ m ∈ Finset.range (n + 1),
            (Nat.signedStirlingFirst n j : R) * (l.stirlingSecond k : R) * lam ^ (j - l) *
              ((j.stirlingSecond m : R) * (Nat.signedStirlingFirst m l : R)) =
          if j = l then (Nat.signedStirlingFirst n j : R) * (j.stirlingSecond k : R) else 0 := by
      rw [← Finset.mul_sum, sum_stirlingSecond_mul_signedStirlingFirst_range hjn l]
      split_ifs with hjl <;> simp [hjl]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq, ite_eq_left hj]
  rw [Finset.sum_congr rfl hrow]; simpa [Int.cast_sum] using
    congrArg (Int.cast (R := R)) (Nat.sum_signedStirlingFirst_mul_stirlingSecond n k)

/-- Second matrix orthogonality identity
$\sum_{m=0}^{n} S_{2, \lambda}(n, m) S_{1, \lambda}(m, k) = \delta_{n, k}$ over $R$. -/
theorem sum_degenerateStirlingSecond_mul_degStirlingFirst (lam : R) (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 1), degenerateStirlingSecond lam n m * degStirlingFirst lam m k =
      if n = k then 1 else 0 := by
  have hexp (m : ℕ) (hm : m ∈ Finset.range (n + 1)) :
      degenerateStirlingSecond lam n m * degStirlingFirst lam m k =
        ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n j : R) * lam ^ (n - j) *
            ((l.stirlingSecond k : R) * lam ^ (l - k)) *
            ((j.stirlingSecond m : R) * (Nat.signedStirlingFirst m l : R)) := by
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hd1 : degStirlingFirst lam m k = ∑ l ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst m l : R) * (l.stirlingSecond k : R) * lam ^ (l - k) := by
      rw [degStirlingFirst_def]; exact Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl ↦
        by simp [Nat.signedStirlingFirst_eq_zero_of_lt (by simp at hl; omega)]
    rw [degenerateStirlingSecond_def, hd1, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, degenerateStirlingFirst_def]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hrow (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n j : R) * lam ^ (n - j) *
            ((l.stirlingSecond k : R) * lam ^ (l - k)) *
            ((j.stirlingSecond m : R) * (Nat.signedStirlingFirst m l : R)) =
        lam ^ (n - k) * ((Nat.signedStirlingFirst n j : R) * (j.stirlingSecond k : R)) := by
    rw [Finset.sum_comm]; have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hinner (l : ℕ) (_ : l ∈ Finset.range (n + 1)) :
        ∑ m ∈ Finset.range (n + 1),
            (Nat.signedStirlingFirst n j : R) * lam ^ (n - j) *
              ((l.stirlingSecond k : R) * lam ^ (l - k)) *
              ((j.stirlingSecond m : R) * (Nat.signedStirlingFirst m l : R)) =
          if j = l then (Nat.signedStirlingFirst n j : R) * lam ^ (n - j) *
            ((j.stirlingSecond k : R) * lam ^ (j - k)) else 0 := by
      rw [← Finset.mul_sum, sum_stirlingSecond_mul_signedStirlingFirst_range hjn l]
      split_ifs with hjl
      · subst hjl; ring
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq, ite_eq_left hj]
    by_cases hkj : k ≤ j
    · have hpow : lam ^ (n - j) * lam ^ (j - k) = lam ^ (n - k) := by
        rw [← pow_add, show n - j + (j - k) = n - k by omega]
      linear_combination (Nat.signedStirlingFirst n j : R) * (j.stirlingSecond k : R) * hpow
    · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : j < k)]
  rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
  have horth := congrArg (Int.cast (R := R)) (Nat.sum_signedStirlingFirst_mul_stirlingSecond n k)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
    Int.cast_zero] at horth
  rw [horth]; split_ifs with hnk <;> simp [hnk]
end DegStirlingFirst

section DegStirlingLimits
/-- Classical degenerate limit $\lim_{\lambda \to 0} S_{1, \lambda}(n, k) = s(n, k)$. -/
theorem tendsto_degStirlingFirst_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degStirlingFirst lam n k) (nhds 0)
      (nhds (Nat.signedStirlingFirst n k : ℝ)) := by
  have hcont : Continuous (fun lam : ℝ ↦ degStirlingFirst lam n k) := by
    unfold degStirlingFirst; fun_prop
  simpa [degStirlingFirst_zero_left] using hcont.tendsto 0
/-- Classical degenerate limit
$\lim_{\lambda \to 0} S_{2, \lambda}(n, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem tendsto_degenerateStirlingSecond_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateStirlingSecond lam n k) (nhds 0)
      (nhds (n.stirlingSecond k : ℝ)) := by
  have hcont : Continuous (fun lam : ℝ ↦ degenerateStirlingSecond lam n k) := by
    simp only [degenerateStirlingSecond_def, degenerateStirlingFirst_def]; fun_prop
  simpa [degenerateStirlingSecond_zero_left] using hcont.tendsto 0
/-- At $\lambda = 1$ and $k = 1$, $\lim_{n \to \infty} S_{1, 1}(n, 1) = 0$. -/
theorem tendsto_degStirlingFirst_one_atTop :
    Filter.Tendsto (fun n : ℕ ↦ degStirlingFirst (1 : ℝ) n 1) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simp [degStirlingFirst_one_left, show n ≠ 1 by omega]
/-- At $\lambda = 1$ and $k = 1$, $n \mapsto S_{1, 1}(n, 1)$ does not converge as $n \to \infty$
to $s(m, 1)$ for any $m \ge 1$. -/
theorem not_tendsto_degStirlingFirst_one_atTop_signedStirlingFirst {m : ℕ} (hm : 1 ≤ m) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ degStirlingFirst (1 : ℝ) n 1) Filter.atTop
      (nhds (Nat.signedStirlingFirst m 1 : ℝ)) := by
  intro h
  have heq := tendsto_nhds_unique h tendsto_degStirlingFirst_one_atTop
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.signedStirlingFirst_one_right] at heq; push_cast at heq
  exact mul_ne_zero (pow_ne_zero d (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)) heq
end DegStirlingLimits

/-! ### 2. Degenerate $r$-Stirling Numbers of the Second Kind -/

section DegRStirlingSecond
/-- Shifted auxiliary array for degenerate $r$-Stirling numbers of the second kind, defined as the
$k$-th falling Pochhammer coordinate of $(X + r)_{n, \lambda} \in R[X]$. -/
noncomputable def degRStirlingSecondAux {R : Type*} [CommRing R] (lam : R) (r n k : ℕ) : R :=
  ∑ m ∈ Finset.range (n + 1),
    ((degenerateDescPochhammer R lam n).comp
      (Polynomial.X + Polynomial.C (r : R))).coeff m * (m.stirlingSecond k : R)
/-- Unfolding identity for `degRStirlingSecondAux`. -/
theorem degRStirlingSecondAux_def {R : Type*} [CommRing R] (lam : R) (r n k : ℕ) :
    degRStirlingSecondAux lam r n k = ∑ m ∈ Finset.range (n + 1),
      ((degenerateDescPochhammer R lam n).comp
        (Polynomial.X + Polynomial.C (r : R))).coeff m * (m.stirlingSecond k : R) := rfl

/-- The degenerate $r$-Stirling number of the second kind
$\genfrac{\{}{\}}{0pt}{}{n}{k}_{r, \lambda}$ over a commutative ring $R$, defined from the falling
Pochhammer expansion of $(X + r)_{n - r, \lambda}$ for $r \le n$ and $r \le k$ and equal to $0$
when $n < r$ or $k < r$. -/
noncomputable def degRStirlingSecond {R : Type*} [CommRing R] (lam : R) (r n k : ℕ) : R :=
  if r ≤ n ∧ r ≤ k then degRStirlingSecondAux lam r (n - r) (k - r) else 0

variable {R : Type*} [CommRing R]
/-- Unfolding identity for `degRStirlingSecond`. -/
theorem degRStirlingSecond_def (lam : R) (r n k : ℕ) :
    degRStirlingSecond lam r n k =
      if r ≤ n ∧ r ≤ k then degRStirlingSecondAux lam r (n - r) (k - r) else 0 := rfl
/-- Shift reduction $\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} =
\mathrm{degRStirlingSecondAux}(\lambda, r, n, k)$. -/
@[simp, grind =] theorem degRStirlingSecond_add_add (lam : R) (r n k : ℕ) :
    degRStirlingSecond lam r (n + r) (k + r) = degRStirlingSecondAux lam r n k := by
  rw [degRStirlingSecond_def]; split_ifs with h
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  · exact absurd ⟨Nat.le_add_left r n, Nat.le_add_left r k⟩ h
/-- Vanishing of `degRStirlingSecond lam r n k` when `n < r`. -/
theorem degRStirlingSecond_eq_zero_of_lt_left {lam : R} {r n k : ℕ} (h : n < r) :
    degRStirlingSecond lam r n k = 0 := by
  rw [degRStirlingSecond_def]; split_ifs with hle; exacts [absurd hle.1 (by omega), rfl]
/-- Vanishing of `degRStirlingSecond lam r n k` when `k < r`. -/
theorem degRStirlingSecond_eq_zero_of_lt_right {lam : R} {r n k : ℕ} (h : k < r) :
    degRStirlingSecond lam r n k = 0 := by
  rw [degRStirlingSecond_def]; split_ifs with hle; exacts [absurd hle.2 (by omega), rfl]
private lemma degRStirlingSecondAux_eq_zero_of_lt (lam : R) (r : ℕ) {n k : ℕ} (h : n < k) :
    degRStirlingSecondAux lam r n k = 0 := by
  rw [degRStirlingSecondAux_def]; exact Finset.sum_eq_zero fun m hm ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) h)]
/-- Vanishing of `degRStirlingSecond lam r n k` above the diagonal ($n < k$). -/
theorem degRStirlingSecond_eq_zero_of_lt {lam : R} {r n k : ℕ} (h : n < k) :
    degRStirlingSecond lam r n k = 0 := by
  rw [degRStirlingSecond_def]; split_ifs with hle
  · exact degRStirlingSecondAux_eq_zero_of_lt lam r (by omega)
  · rfl
private lemma map_degRStirlingSecondAux {S : Type*} [CommRing S] (f : R →+* S) (lam : R)
    (r n k : ℕ) : f (degRStirlingSecondAux lam r n k) = degRStirlingSecondAux (f lam) r n k := by
  rw [degRStirlingSecondAux_def, degRStirlingSecondAux_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [map_mul, ← Polynomial.coeff_map, Polynomial.map_comp, map_degenerateDescPochhammer,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_natCast, map_natCast]
/-- Ring homomorphisms preserve `degRStirlingSecond`. -/
theorem map_degRStirlingSecond {S : Type*} [CommRing S] (f : R →+* S) (lam : R) (r n k : ℕ) :
    f (degRStirlingSecond lam r n k) = degRStirlingSecond (f lam) r n k := by
  rw [degRStirlingSecond_def, degRStirlingSecond_def]; split_ifs with h
  · exact map_degRStirlingSecondAux f lam r (n - r) (k - r)
  · exact map_zero f

private lemma degenerateDescPochhammer_comp_eq_sum_choose (lam : R) (r n : ℕ) :
    (degenerateDescPochhammer R lam n).comp (Polynomial.X + Polynomial.C (r : R)) =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose m : R) * degenerateDescFactorial lam (r : R) (n - m)) *
          degenerateDescPochhammer R lam m := by
  have hpoch_eq (d : ℕ) :
      degenerateDescFactorial (Polynomial.C lam) (Polynomial.X : R[X]) d =
        degenerateDescPochhammer R lam d := by
    rw [degenerateDescFactorial_def, degenerateDescPochhammer_def]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hchu := degenerateDescFactorial_add (Polynomial.C lam) (Polynomial.X : R[X])
    (Polynomial.C (r : R)) n
  have hlhs : degenerateDescFactorial (Polynomial.C lam)
        ((Polynomial.X : R[X]) + Polynomial.C (r : R)) n =
      (degenerateDescPochhammer R lam n).comp (Polynomial.X + Polynomial.C (r : R)) := by
    rw [degenerateDescFactorial_def, degenerateDescPochhammer_def, Polynomial.prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  rw [← hlhs, hchu]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hpoch_eq m, ← RingHom.map_degenerateDescFactorial Polynomial.C]
  simp only [map_mul, map_natCast]; ring

private lemma sum_coeff_descPochhammer_mul_stirlingSecond (N k : ℕ) {j : ℕ} (hj : j ≤ N) :
    ∑ m ∈ Finset.range (N + 1), (descPochhammer R j).coeff m * (m.stirlingSecond k : R) =
      if j = k then 1 else 0 := by
  have hcut : ∑ m ∈ Finset.range (N + 1),
        (descPochhammer R j).coeff m * (m.stirlingSecond k : R) =
      ∑ m ∈ Finset.range (j + 1),
        (Nat.signedStirlingFirst j m : R) * (m.stirlingSecond k : R) := by
    simp_rw [coeff_descPochhammer]; symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
    simp [Nat.signedStirlingFirst_eq_zero_of_lt (by simp at hm; omega : j < m)]
  rw [hcut]; simpa [Int.cast_sum] using
    congrArg (Int.cast (R := R)) (Nat.sum_signedStirlingFirst_mul_stirlingSecond j k)

/-- Binomial convolution identity
$\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} =
\sum_{m=0}^{n} \binom{n}{m} S_{2, \lambda}(m, k) (r)_{n - m, \lambda}$ over $R$. -/
theorem degRStirlingSecond_add_add_eq_sum_choose (lam : R) (r n k : ℕ) :
    degRStirlingSecond lam r (n + r) (k + r) = ∑ m ∈ Finset.range (n + 1),
      (n.choose m : R) * degenerateStirlingSecond lam m k *
        degenerateDescFactorial lam (r : R) (n - m) := by
  rw [degRStirlingSecond_add_add, degRStirlingSecondAux_def,
    degenerateDescPochhammer_comp_eq_sum_choose]
  simp_rw [Polynomial.finsetSum_coeff, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp_rw [Polynomial.coeff_C_mul, mul_assoc, ← Finset.mul_sum]
  have hinner : ∑ j ∈ Finset.range (n + 1),
        (degenerateDescPochhammer R lam m).coeff j * (j.stirlingSecond k : R) =
      degenerateStirlingSecond lam m k := by
    rw [degenerateDescPochhammer_eq_sum_degenerateStirlingSecond]
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
        ∑ j ∈ Finset.range (n + 1), degenerateStirlingSecond lam m i *
            (descPochhammer R i).coeff j * (j.stirlingSecond k : R) =
          if i = k then degenerateStirlingSecond lam m k else 0 := by
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [sum_coeff_descPochhammer_mul_stirlingSecond n k (him.trans hmn)]
      split_ifs with hik <;> simp [hik]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hkm
    · rfl
    · exact (degenerateStirlingSecond_eq_zero_of_lt lam (by simp at hkm; omega)).symm
  rw [hinner]; ring
/-- Diagonal evaluation $\mathrm{degRStirlingSecondAux}(\lambda, r, n, n) = 1$. -/
@[simp, grind =] theorem degRStirlingSecondAux_self (lam : R) (r n : ℕ) :
    degRStirlingSecondAux lam r n n = 1 := by
  rw [← degRStirlingSecond_add_add, degRStirlingSecond_add_add_eq_sum_choose, Finset.sum_range_succ]
  have hlow : ∑ m ∈ Finset.range n, (n.choose m : R) * degenerateStirlingSecond lam m n *
      degenerateDescFactorial lam (r : R) (n - m) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [degenerateStirlingSecond_eq_zero_of_lt lam (Finset.mem_range.mp hm)]
  simp [hlow]
/-- Base diagonal evaluation $\genfrac{\{}{\}}{0pt}{}{r}{r}_{r, \lambda} = 1$. -/
@[simp, grind =] theorem degRStirlingSecond_self_self (lam : R) (r : ℕ) :
    degRStirlingSecond lam r r r = 1 := by simpa using degRStirlingSecond_add_add lam r 0 0
/-- Diagonal evaluation $\genfrac{\{}{\}}{0pt}{}{n}{n}_{r, \lambda} = 1$ for $r \le n$. -/
theorem degRStirlingSecond_self_of_le {lam : R} {r n : ℕ} (hrn : r ≤ n) :
    degRStirlingSecond lam r n n = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hrn
  rw [degRStirlingSecond_add_add, degRStirlingSecondAux_self]
/-- Falling Pochhammer polynomial expansion
$(X + r)_{n, \lambda} = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} (X)_k$
in $R[X]$ over any commutative ring $R$. -/
theorem degenerateDescPochhammer_comp_X_add_natCast (lam : R) (r n : ℕ) :
    (degenerateDescPochhammer R lam n).comp (Polynomial.X + Polynomial.C (r : R)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degRStirlingSecond lam r (n + r) (k + r)) * descPochhammer R k := by
  rw [degenerateDescPochhammer_comp_eq_sum_choose]
  calc
    ∑ m ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose m : R) * degenerateDescFactorial lam (r : R) (n - m)) *
          degenerateDescPochhammer R lam m
        = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((n.choose m : R) * degenerateStirlingSecond lam m k *
              degenerateDescFactorial lam (r : R) (n - m)) * descPochhammer R k := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hsub : ∑ k ∈ Finset.range (m + 1),
                Polynomial.C (degenerateStirlingSecond lam m k) * descPochhammer R k =
              ∑ k ∈ Finset.range (n + 1),
                Polynomial.C (degenerateStirlingSecond lam m k) * descPochhammer R k :=
            Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hm; omega))
              fun k _ hk ↦ by
                simp [degenerateStirlingSecond_eq_zero_of_lt lam (by simp at hk; omega)]
          rw [degenerateDescPochhammer_eq_sum_degenerateStirlingSecond, hsub, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_mul]; ring
    _ = ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (degRStirlingSecond lam r (n + r) (k + r)) * descPochhammer R k := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [degRStirlingSecond_add_add_eq_sum_choose, map_sum, Finset.sum_mul]
/-- Evaluation expansion
$(x + r)_{n, \lambda} = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} (x)_k$
over any commutative ring $R$. -/
theorem degenerateDescFactorial_add_natCast_eq_sum_degRStirlingSecond (lam x : R) (r n : ℕ) :
    degenerateDescFactorial lam (x + (r : R)) n = ∑ k ∈ Finset.range (n + 1),
      degRStirlingSecond lam r (n + r) (k + r) * (descPochhammer R k).eval x := by
  simpa [Polynomial.eval_comp, Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (degenerateDescPochhammer_comp_X_add_natCast lam r n)
private lemma factorial_mul_degRStirlingSecond_add_add_eq_sum (lam : R) (r n k : ℕ) :
    (k.factorial : R) * degRStirlingSecond lam r (n + r) (k + r) = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : R) * (-1 : R) ^ (k - j) * degenerateDescFactorial lam ((j + r : ℕ) : R) n := by
  symm; calc
    ∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) * (-1 : R) ^ (k - j) * degenerateDescFactorial lam ((j + r : ℕ) : R) n
        = ∑ m ∈ Finset.range (n + 1), (n.choose m : R) *
            (∑ j ∈ Finset.range (k + 1), (k.choose j : R) * (-1 : R) ^ (k - j) *
              degenerateDescFactorial lam (j : R) m) *
            degenerateDescFactorial lam (r : R) (n - m) := by
          simp_rw [Nat.cast_add, degenerateDescFactorial_add, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (k.factorial : R) * degRStirlingSecond lam r (n + r) (k + r) := by
          simp_rw [← factorial_mul_degenerateStirlingSecond_eq_sum]
          rw [degRStirlingSecond_add_add_eq_sum_choose, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
/-- At $r = 0$, `degRStirlingSecondAux` coincides with `degenerateStirlingSecond`. -/
@[simp, grind =] theorem degRStirlingSecondAux_zero_shift (lam : R) (n k : ℕ) :
    degRStirlingSecondAux lam 0 n k = degenerateStirlingSecond lam n k := by
  rw [degRStirlingSecondAux_def, degenerateStirlingSecond_def]
  exact Finset.sum_congr rfl fun m _ ↦ by simp
/-- At $r = 0$, `degRStirlingSecond` specializes to `degenerateStirlingSecond`. -/
@[simp, grind =] theorem degRStirlingSecond_zero_shift (lam : R) (n k : ℕ) :
    degRStirlingSecond lam 0 n k = degenerateStirlingSecond lam n k := by
  simp [degRStirlingSecond_def]
/-- At $\lambda = 0$, `degRStirlingSecondAux` specializes to `Nat.rStirlingSecondAux`. -/
@[simp, grind =] theorem degRStirlingSecondAux_zero_lam (r n k : ℕ) :
    degRStirlingSecondAux (0 : R) r n k = (Nat.rStirlingSecondAux r n k : R) := by
  have hint : degRStirlingSecondAux (0 : ℤ) r n k = (Nat.rStirlingSecondAux r n k : ℤ) := by
    have h1 := factorial_mul_degRStirlingSecond_add_add_eq_sum (0 : ℤ) r n k
    have h2 := Nat.factorial_mul_rStirlingSecond_eq_alternating_sum r n k
    rw [degRStirlingSecond_add_add] at h1; rw [Nat.rStirlingSecond_add_add, Nat.cast_mul] at h2
    have heq : (k.factorial : ℤ) * degRStirlingSecondAux (0 : ℤ) r n k =
        (k.factorial : ℤ) * (Nat.rStirlingSecondAux r n k : ℤ) := by
      rw [h1, h2]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [degenerateDescFactorial_zero_left]; ring
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) heq
  have hmap := map_degRStirlingSecondAux (Int.castRingHom R) 0 r n k
  rw [map_zero] at hmap; rw [← hmap, hint]; simp
/-- At $\lambda = 0$, `degRStirlingSecond` specializes to `Nat.rStirlingSecond`. -/
@[simp, grind =] theorem degRStirlingSecond_zero_lam (r n k : ℕ) :
    degRStirlingSecond (0 : R) r n k = (Nat.rStirlingSecond r n k : R) := by
  rw [degRStirlingSecond_def, Nat.rStirlingSecond_def]; split_ifs with h
  · exact degRStirlingSecondAux_zero_lam r (n - r) (k - r)
  · simp
/-- Combinatorial partition bridge at $\lambda = 0$: `degRStirlingSecond (0 : R) r (n + r) k`
equals the cast of the number of $k$-block partitions of `Fin (n + r)` separating the first $r$
elements. -/
theorem degRStirlingSecond_zero_lam_add_eq_card_finpartition (r n k : ℕ) :
    degRStirlingSecond (0 : R) r (n + r) k =
      (#{P : Finpartition (Finset.univ : Finset (Fin (n + r))) |
          #P.parts = k ∧ Function.Injective (fun i : Fin r ↦ P.part ⟨i.1, by omega⟩)} : R) := by
  rw [degRStirlingSecond_zero_lam, Finpartition.card_filter_card_parts_eq_inj_fin]
/-- Classical degenerate limit
$\lim_{\lambda \to 0} \genfrac{\{}{\}}{0pt}{}{n}{k}_{r, \lambda} =
\genfrac{\{}{\}}{0pt}{}{n}{k}_r$ for all $r, n, k \in \mathbb{N}$. -/
theorem tendsto_degRStirlingSecond_zero (r n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degRStirlingSecond lam r n k) (nhds 0)
      (nhds (Nat.rStirlingSecond r n k : ℝ)) := by
  by_cases h : r ≤ n ∧ r ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h.2
    have hcont : Continuous (fun lam : ℝ ↦ degRStirlingSecond lam r (m + r) (j + r)) := by
      simp_rw [degRStirlingSecond_add_add_eq_sum_choose, degenerateStirlingSecond_def,
        degenerateStirlingFirst_def, degenerateDescFactorial_def]; fun_prop
    simpa [degRStirlingSecond_zero_lam] using hcont.tendsto 0
  · have hzero : (fun lam : ℝ ↦ degRStirlingSecond lam r n k) = fun _ ↦ 0 := by
      ext lam; simp [degRStirlingSecond_def, h]
    rw [hzero, show (Nat.rStirlingSecond r n k : ℝ) = 0 by simp [Nat.rStirlingSecond_def, h]]
    exact tendsto_const_nhds
end DegRStirlingSecond

section DegRStirlingSecondSeries
/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} \frac{X^n}{n!}
\in R\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degRStirlingSecondSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (lam : R) (r k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRStirlingSecond lam r (n + r) (k + r)
/-- Unfolding identity for `degRStirlingSecondSeries`. -/
theorem degRStirlingSecondSeries_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (r k : ℕ) : degRStirlingSecondSeries R lam r k = PowerSeries.mk fun n ↦
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRStirlingSecond lam r (n + r) (k + r) := rfl
/-- Coefficient extraction for `degRStirlingSecondSeries`. -/
@[simp, grind =] theorem coeff_degRStirlingSecondSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (r k n : ℕ) : PowerSeries.coeff n (degRStirlingSecondSeries R lam r k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRStirlingSecond lam r (n + r) (k + r) :=
  PowerSeries.coeff_mk _ _
/-- Formal exponential generating identity
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} \frac{X^n}{n!} =
\frac{1}{k!} e_\lambda^r(X) (e_\lambda(X) - 1)^k$ in $R\llbracket X \rrbracket$. -/
theorem degRStirlingSecondSeries_eq {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (r k : ℕ) :
    degRStirlingSecondSeries R lam r k = algebraMap ℚ R (1 / (k.factorial : ℚ)) •
      (PowerSeries.degExp lam (r : R) * (PowerSeries.degExp lam 1 - 1) ^ k) := by
  have hrhs : algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        (PowerSeries.degExp lam (r : R) * (PowerSeries.degExp lam 1 - 1) ^ k) =
      PowerSeries.degStirlingSecondPow R lam k * PowerSeries.degExp lam (r : R) := by
    rw [PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul]; ring
  rw [hrhs]; ext n
  rw [coeff_degRStirlingSecondSeries, degRStirlingSecond_add_add_eq_sum_choose,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [PowerSeries.coeff_degStirlingSecondPow, PowerSeries.coeff_degExp, Algebra.smul_def]
  have hch : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) = (n.factorial : ℚ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm0 : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose m : R) =
      algebraMap ℚ R (1 / (m.factorial : ℚ)) * algebraMap ℚ R (((n - m).factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
    congr 1; field_simp [hm0, hnm0, hn0]; linarith
  linear_combination
    degenerateStirlingSecond lam m k * degenerateDescFactorial lam (r : R) (n - m) * hq

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} \frac{t^n}{n!} =
\frac{1}{k!} e_\lambda^r(t) (e_\lambda(t) - 1)^k$ for $|\lambda t| < 1$. -/
theorem hasSum_degRStirlingSecond_div_factorial {lam t : ℝ} (r k : ℕ) (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degRStirlingSecond lam r (n + r) (k + r) * (t ^ n / (n.factorial : ℝ)))
      ((1 / (k.factorial : ℝ)) * Real.degenerateExp lam (r : ℝ) t *
        (Real.degenerateExp lam 1 t - 1) ^ k) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hdegpow (j : ℕ) : (Real.degenerateExp lam 1 t) ^ j = Real.degenerateExp lam (j : ℝ) t := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hbin : Real.degenerateExp lam (r : ℝ) t * (Real.degenerateExp lam 1 t - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * Real.degenerateExp lam ((j + r : ℕ) : ℝ) t := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdegpow, Nat.cast_add, Real.degenerateExp_add _ _ _ hpos]; ring
  have hsum : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam ((j + r : ℕ) : ℝ) n * (t ^ n / (n.factorial : ℝ))))
      (Real.degenerateExp lam (r : ℝ) t * (Real.degenerateExp lam 1 t - 1) ^ k) := by
    rw [hbin]; exact hasSum_sum fun j _ ↦ (Real.hasSum_degenerateExp ht).mul_left _
  have hterm : (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam ((j + r : ℕ) : ℝ) n * (t ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ ↦ (k.factorial : ℝ) *
        (degRStirlingSecond lam r (n + r) (k + r) * (t ^ n / (n.factorial : ℝ))) := by
    funext n; simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← factorial_mul_degRStirlingSecond_add_add_eq_sum lam r n k, mul_assoc]
  rw [hterm] at hsum
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hs := (hsum.mul_left (1 / (k.factorial : ℝ))).congr_fun fun n ↦ by
    rw [← mul_assoc, one_div_mul_cancel hk0, one_mul]
  simpa only [mul_assoc] using hs
/-- Shifted $n \ge k$ convergent real exponential generating series
$\sum_{m=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{m + k + r}{k + r}_{r, \lambda}
\frac{t^{m + k}}{(m + k)!} = \frac{1}{k!} e_\lambda^r(t) (e_\lambda(t) - 1)^k$ for
$|\lambda t| < 1$. -/
theorem hasSum_degRStirlingSecond_shift_div_factorial {lam t : ℝ} (r k : ℕ) (ht : |lam * t| < 1) :
    HasSum (fun m : ℕ ↦
      degRStirlingSecond lam r (m + k + r) (k + r) * (t ^ (m + k) / ((m + k).factorial : ℝ)))
      ((1 / (k.factorial : ℝ)) * Real.degenerateExp lam (r : ℝ) t *
        (Real.degenerateExp lam 1 t - 1) ^ k) := by
  have hshift := (hasSum_nat_add_iff' k).mpr (hasSum_degRStirlingSecond_div_factorial r k ht)
  have hlow : ∑ i ∈ Finset.range k,
      degRStirlingSecond lam r (i + r) (k + r) * (t ^ i / (i.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [degRStirlingSecond_eq_zero_of_lt
        (by have := Finset.mem_range.mp hi; omega : i + r < k + r), zero_mul]
  rw [hlow, sub_zero] at hshift; exact hshift

private lemma degenerateStirlingSecond_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (n k : ℕ) :
    0 ≤ degenerateStirlingSecond lam n k := by
  rw [degenerateStirlingSecond_def]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (Nat.cast_nonneg _)
  rw [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]; push_cast
  have hpow : (-1 : ℝ) ^ (n - m) * lam ^ (n - m) = (-lam) ^ (n - m) := by
    rw [← mul_pow]; congr 1; ring
  rw [mul_assoc, mul_comm (n.stirlingFirst m : ℝ), ← mul_assoc, hpow]
  exact mul_nonneg (pow_nonneg (neg_nonneg.mpr hlam) _) (Nat.cast_nonneg _)
private lemma abs_degenerateStirlingSecond_le (lam : ℝ) (n k : ℕ) :
    |degenerateStirlingSecond lam n k| ≤ degenerateStirlingSecond (-|lam|) n k := by
  rw [degenerateStirlingSecond_def, degenerateStirlingSecond_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hm0 : |(m.stirlingSecond k : ℝ)| = (m.stirlingSecond k : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_mul, hm0]; refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  have hneg : ((-1 : ℝ) ^ (n - m) * (n.stirlingFirst m : ℝ)) * (-|lam|) ^ (n - m) =
      (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) := by
    rw [neg_pow |lam|, mul_comm ((-1 : ℝ) ^ (n - m)) (|lam| ^ (n - m))]
    have hsq : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - m) = 1 := by rw [← mul_pow]; simp
    linear_combination (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) * hsq
  have hf0 : |(n.stirlingFirst m : ℝ)| = (n.stirlingFirst m : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [hneg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hf0, abs_pow]
/-- Nonnegativity of `degRStirlingSecond lam r n k` for $\lambda \le 0$. -/
theorem degRStirlingSecond_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (r n k : ℕ) :
    0 ≤ degRStirlingSecond lam r n k := by
  by_cases h : r ≤ n ∧ r ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h.2
    rw [degRStirlingSecond_add_add_eq_sum_choose]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (degenerateStirlingSecond_nonneg_of_nonpos hlam i j)) ?_
    rw [degenerateDescFactorial_def]
    exact Finset.prod_nonneg fun l _ ↦ by
      nlinarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) r]
  · simp [degRStirlingSecond_def, h]
/-- Triangle-inequality majorant $|\genfrac{\{}{\}}{0pt}{}{n}{k}_{r, \lambda}| \le
\genfrac{\{}{\}}{0pt}{}{n}{k}_{r, -|\lambda|}$ for all $\lambda \in \mathbb{R}$. -/
theorem abs_degRStirlingSecond_le (lam : ℝ) (r n k : ℕ) :
    |degRStirlingSecond lam r n k| ≤ degRStirlingSecond (-|lam|) r n k := by
  have hfac_le (d : ℕ) : |degenerateDescFactorial lam (r : ℝ) d| ≤
      degenerateDescFactorial (-|lam|) (r : ℝ) d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
      have hterm : |(r : ℝ) - (d : ℝ) * lam| ≤ (r : ℝ) - (d : ℝ) * (-|lam|) := by
        rw [show (r : ℝ) - (d : ℝ) * lam = (r : ℝ) + (-(d : ℝ) * lam) by ring]
        refine (abs_add_le _ _).trans ?_
        have hr0 : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (Nat.cast_nonneg r)
        have hd0 : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
        rw [hr0, abs_mul, abs_neg, hd0]; linarith
      have hpos : 0 ≤ degenerateDescFactorial (-|lam|) (r : ℝ) d := by
        rw [degenerateDescFactorial_def]
        exact Finset.prod_nonneg fun l _ ↦ by
          nlinarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) r, abs_nonneg lam]
      exact mul_le_mul ih hterm (abs_nonneg _) hpos
  by_cases h : r ≤ n ∧ r ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h.2
    rw [degRStirlingSecond_add_add_eq_sum_choose, degRStirlingSecond_add_add_eq_sum_choose]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hc0 : |(m.choose i : ℝ)| = (m.choose i : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, abs_mul, hc0]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (abs_degenerateStirlingSecond_le lam i j) (Nat.cast_nonneg _))
      (hfac_le (m - i)) (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _)
        (degenerateStirlingSecond_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) i j))
  · simp [degRStirlingSecond_def, h]
end DegRStirlingSecondSeries

/-! ### 3. Degenerate Euler Polynomials and Numbers -/

section DegEuler
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating power series $\frac{2}{e_\lambda(X) + 1} e_\lambda^x(X)$ of the
degenerate Euler polynomials over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degEulerSeries (lam x : R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1)
      (Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero)) *
    ((2 : R) • PowerSeries.degExp lam x)
/-- Unfolding identity for `degEulerSeries`. -/
theorem degEulerSeries_def (lam x : R) : degEulerSeries lam x =
    PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1)
        (Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero)) *
      ((2 : R) • PowerSeries.degExp lam x) := rfl
private lemma constantCoeff_degExp_add_one (lam : R) :
    PowerSeries.constantCoeff (PowerSeries.degExp lam 1 + (1 : R⟦X⟧)) =
      ((Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero) : Rˣ) : R) := by
  rw [map_add, PowerSeries.constantCoeff_degExp, map_one, one_add_one_eq_two]
  simpa using (map_ofNat (algebraMap ℚ R) 2).symm
/-- Formal functional equation $(e_\lambda(X) + 1)\, \mathcal{E}_\lambda(x, X) = 2\, e_\lambda^x(X)$
in $R\llbracket X \rrbracket$. -/
theorem degExp_add_one_mul_degEulerSeries (lam x : R) :
    (PowerSeries.degExp lam 1 + 1) * degEulerSeries lam x = (2 : R) • PowerSeries.degExp lam x := by
  rw [degEulerSeries_def, ← mul_assoc,
    PowerSeries.mul_invOfUnit _ _ (constantCoeff_degExp_add_one lam), one_mul]
/-- Constant term of `degEulerSeries lam x` equals $1$. -/
@[simp] theorem constantCoeff_degEulerSeries (lam x : R) :
    PowerSeries.constantCoeff (degEulerSeries lam x) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (degExp_add_one_mul_degEulerSeries lam x)
  rw [map_mul, map_add, PowerSeries.constantCoeff_degExp, map_one, one_add_one_eq_two,
    PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_degExp, smul_eq_mul, mul_one] at h
  have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hmul := congrArg (algebraMap ℚ R (1 / 2) * ·) h
  rw [← mul_assoc, hhalf, one_mul] at hmul; exact hmul
/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degEulerSeries`. -/
@[simp] theorem map_degEulerSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam x : R) : PowerSeries.map f (degEulerSeries lam x) = degEulerSeries (f lam) (f x) := by
  have hu : IsUnit (PowerSeries.degExp (f lam) 1 + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_degExp, map_one,
      one_add_one_eq_two]
    simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ S)
  apply hu.mul_right_injective; dsimp only
  have hlhs : (PowerSeries.degExp (f lam) 1 + 1) * PowerSeries.map f (degEulerSeries lam x) =
      PowerSeries.map f ((PowerSeries.degExp lam 1 + 1) * degEulerSeries lam x) := by
    symm; rw [map_mul, map_add, PowerSeries.map_degExp, map_one, map_one]
  rw [hlhs, degExp_add_one_mul_degEulerSeries, degExp_add_one_mul_degEulerSeries,
    PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, map_ofNat,
    PowerSeries.map_degExp]

/-- The $n$-th degenerate Euler polynomial $\mathcal{E}_{n, \lambda}(x)$ over $R$. -/
noncomputable def degEulerPoly (lam x : R) (n : ℕ) : R :=
  algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n (degEulerSeries lam x)
/-- Unfolding identity for `degEulerPoly`. -/
theorem degEulerPoly_def (lam x : R) (n : ℕ) : degEulerPoly lam x n =
    algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n (degEulerSeries lam x) := rfl
/-- The $n$-th degenerate Euler number $\mathcal{E}_{n, \lambda} = \mathcal{E}_{n, \lambda}(0)$. -/
noncomputable def degEulerNum (lam : R) (n : ℕ) : R := degEulerPoly lam 0 n
/-- Unfolding identity for `degEulerNum`. -/
theorem degEulerNum_def (lam : R) (n : ℕ) : degEulerNum lam n = degEulerPoly lam 0 n := rfl
/-- Coefficient extraction for `degEulerSeries`. -/
@[simp, grind =] theorem coeff_degEulerSeries (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (degEulerSeries lam x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degEulerPoly lam x n := by
  rw [degEulerPoly_def, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]
/-- Zeroth degenerate Euler polynomial $\mathcal{E}_{0, \lambda}(x) = 1$. -/
@[simp, grind =] theorem degEulerPoly_zero (lam x : R) : degEulerPoly lam x 0 = 1 := by
  rw [degEulerPoly_def, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_degEulerSeries]; simp
/-- At $\lambda = 0$, `degEulerSeries` specializes to `PowerSeries.eulerPoly x`. -/
theorem degEulerSeries_zero_left (x : R) : degEulerSeries (0 : R) x = PowerSeries.eulerPoly x := by
  have hu : IsUnit (PowerSeries.exp R + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one,
      one_add_one_eq_two]
    simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ R)
  apply hu.mul_right_injective; dsimp only
  have h1 : (PowerSeries.exp R + 1) * degEulerSeries (0 : R) x =
      (2 : R⟦X⟧) * PowerSeries.rescale x (PowerSeries.exp R) := by
    simpa [PowerSeries.degExp_zero_left, PowerSeries.rescale_one, PowerSeries.smul_eq_C_mul,
      map_ofNat] using degExp_add_one_mul_degEulerSeries (0 : R) x
  rw [h1, PowerSeries.exp_add_one_mul_eulerPoly]
/-- At $\lambda = 0$, `degEulerPoly` specializes to the classical Euler polynomial $E_n(x)$. -/
theorem degEulerPoly_zero_left (x : R) (n : ℕ) :
    degEulerPoly (0 : R) x n = Polynomial.aeval x (Polynomial.euler n) := by
  rw [degEulerPoly_def, degEulerSeries_zero_left, PowerSeries.coeff_eulerPoly, Algebra.smul_def,
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    map_one, one_mul]
/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degEulerPoly`. -/
theorem map_degEulerPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam x : R)
    (n : ℕ) : f (degEulerPoly lam x n) = degEulerPoly (f lam) (f x) n := by
  rw [degEulerPoly_def, degEulerPoly_def, map_mul, RingHom.map_rat_algebraMap,
    ← PowerSeries.coeff_map, map_degEulerSeries]
private lemma degEulerPoly_one (lam x : R) :
    degEulerPoly lam x 1 = x - algebraMap ℚ R (1 / 2) := by
  suffices h2 : (2 : R) * degEulerPoly lam x 1 + 1 = (2 : R) * x by
    have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    linear_combination algebraMap ℚ R (1 / 2) * h2 - (degEulerPoly lam x 1 - x) * hhalf
  have hc := congrArg (PowerSeries.coeff 1) (degExp_add_one_mul_degEulerSeries lam x)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.smul_eq_C_mul,
    PowerSeries.coeff_C_mul] at hc
  simpa [Nat.factorial, one_add_one_eq_two] using hc
private lemma degEulerPoly_two (lam x : R) :
    degEulerPoly lam x 2 = x ^ 2 - (1 + lam) * x + algebraMap ℚ R (1 / 2) * lam := by
  have hhalf : (2 : R) * algebraMap ℚ R (2 : ℚ)⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  suffices h2 : (2 : R) * (algebraMap ℚ R (2 : ℚ)⁻¹ * degEulerPoly lam x 2) +
      (x - algebraMap ℚ R (2 : ℚ)⁻¹) + algebraMap ℚ R (2 : ℚ)⁻¹ * (1 - lam) =
      (2 : R) * (algebraMap ℚ R (2 : ℚ)⁻¹ * (x * (x - lam))) by
    rw [← mul_assoc, hhalf, one_mul, ← mul_assoc, hhalf, one_mul] at h2
    rw [show algebraMap ℚ R (1 / 2) = algebraMap ℚ R (2 : ℚ)⁻¹ by congr 1; norm_num]
    linear_combination h2
  have hc := congrArg (PowerSeries.coeff 2) (degExp_add_one_mul_degEulerSeries lam x)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul] at hc
  simpa [Nat.factorial, Algebra.smul_def, degenerateDescFactorial_two, degEulerPoly_one,
    one_add_one_eq_two] using hc
end DegEuler

section RealAnalyticHelpers
private lemma analyticAt_and_taylorSeries_of_hasSum {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ t : ℝ, |t| < r → HasSum (fun n : ℕ ↦ c n * t ^ n) (f t)) :
    AnalyticAt ℝ f 0 ∧ TauCeti.taylorSeries f 0 = PowerSeries.mk c := by
  let r0 : ℝ≥0 := ⟨r / 2, by positivity⟩
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hr0_pos : (0 : ℝ≥0) < r0 := Subtype.mk_lt_mk.mpr (by linarith)
  have hrad : (r0 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    have hs_lt : (s : ℝ) < r / 2 := by exact_mod_cast hs
    have habs : |(s : ℝ)| < r := by rw [abs_of_nonneg s.coe_nonneg]; linarith
    have hnorm := (hsum (s : ℝ) habs).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    exact p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ by simp [p])
  have hball : HasFPowerSeriesOnBall f p 0 r0 := by
    refine ⟨hrad, ENNReal.coe_pos.mpr hr0_pos, fun {y} hy ↦ ?_⟩
    rw [zero_add]
    have hy_lt : |y| < r / 2 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr0_pos)]
        at hy; exact hy
    exact (hsum y (by linarith)).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  refine ⟨hball.analyticAt, ?_⟩
  ext n; rw [hball.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_mk]
private lemma abs_mul_lt_one_of_lt_inv_abs_add_one {lam t : ℝ} (ht : |t| < (|lam| + 1)⁻¹) :
    |lam * t| < 1 := by
  have hpos : 0 < |lam| + 1 := by positivity
  have hmul : (|lam| + 1) * |t| < 1 := calc
    (|lam| + 1) * |t| < (|lam| + 1) * (|lam| + 1)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hpos.ne'
  rw [abs_mul]; nlinarith [abs_nonneg t]
private lemma analyticAt_and_taylorSeries_degenerateExp (lam x : ℝ) :
    AnalyticAt ℝ (Real.degenerateExp lam x) 0 ∧
      TauCeti.taylorSeries (Real.degenerateExp lam x) 0 = PowerSeries.degExp lam x := by
  have h := analyticAt_and_taylorSeries_of_hasSum (f := Real.degenerateExp lam x)
    (c := fun k ↦ degenerateDescFactorial lam x k / (k.factorial : ℝ))
    (r := (|lam| + 1)⁻¹) (by positivity) fun t ht ↦
      (Real.hasSum_degenerateExp (abs_mul_lt_one_of_lt_inv_abs_add_one ht)).congr_fun
        fun k ↦ by ring
  refine ⟨h.1, h.2.trans ?_⟩
  ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]
  push_cast; ring
end RealAnalyticHelpers

section DegEulerReal
/-- The real exponential generating function $\frac{2}{e_\lambda(t) + 1} e_\lambda^x(t)$ of the
degenerate Euler polynomials. -/
noncomputable def degEulerGenFun (lam x t : ℝ) : ℝ :=
  2 / (Real.degenerateExp lam 1 t + 1) * Real.degenerateExp lam x t
/-- Unfolding identity for `degEulerGenFun`. -/
theorem degEulerGenFun_def (lam x t : ℝ) :
    degEulerGenFun lam x t = 2 / (Real.degenerateExp lam 1 t + 1) * Real.degenerateExp lam x t :=
  rfl
/-- At $t = 0$, `degEulerGenFun lam x 0 = 1`. -/
@[simp, grind =] theorem degEulerGenFun_zero (lam x : ℝ) : degEulerGenFun lam x 0 = 1 := by
  rw [degEulerGenFun_def, Real.degenerateExp_zero_arg, Real.degenerateExp_zero_arg]; norm_num
/-- Convergent real Taylor expansion of `degEulerGenFun lam x` around $t = 0$: there exists
$\delta > 0$ such that for all $|t| < \delta$,
$\sum_{n=0}^{\infty} \mathcal{E}_{n, \lambda}(x) \frac{t^n}{n!} =
\frac{2}{e_\lambda(t) + 1} e_\lambda^x(t)$. -/
theorem eventually_hasSum_degEulerPoly (lam x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ degEulerPoly lam x n * (t ^ n / (n.factorial : ℝ)))
        (degEulerGenFun lam x t) := by
  obtain ⟨ha1, hts1⟩ := analyticAt_and_taylorSeries_degenerateExp lam 1
  obtain ⟨hax, htsx⟩ := analyticAt_and_taylorSeries_degenerateExp lam x
  let g : ℝ → ℝ := fun t ↦ Real.degenerateExp lam 1 t + 1
  have hag : AnalyticAt ℝ g 0 := ha1.add analyticAt_const
  have hg0 : g 0 ≠ 0 := by simp [g]
  have ha_gen : AnalyticAt ℝ (degEulerGenFun lam x) 0 := by
    have heq : degEulerGenFun lam x = (fun _ ↦ (2 : ℝ)) * g⁻¹ * Real.degenerateExp lam x := by
      ext t; simp [degEulerGenFun_def, g, div_eq_mul_inv]
    rw [heq]; exact (analyticAt_const.mul (hag.inv hg0)).mul hax
  have hev : (g * degEulerGenFun lam x) =ᶠ[nhds 0] (fun t ↦ 2 * Real.degenerateExp lam x t) := by
    filter_upwards [hag.continuousAt.eventually_ne hg0] with t ht
    dsimp only [Pi.mul_apply, degEulerGenFun_def, g] at ht ⊢; field_simp [ht]
  have htsg : TauCeti.taylorSeries g 0 = PowerSeries.degExp lam 1 + 1 := by
    change TauCeti.taylorSeries (Real.degenerateExp lam 1 + fun _ ↦ (1 : ℝ)) 0 = _
    rw [TauCeti.taylorSeries_add ha1 analyticAt_const, hts1, TauCeti.taylorSeries_const, map_one]
  have hts_eq : TauCeti.taylorSeries (degEulerGenFun lam x) 0 = degEulerSeries lam x := by
    have hu : IsUnit (PowerSeries.degExp lam 1 + (1 : ℝ⟦X⟧)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_degExp, map_one]
      norm_num
    apply hu.mul_right_injective; dsimp only
    rw [← htsg, ← TauCeti.taylorSeries_mul hag ha_gen, TauCeti.taylorSeries_congr hev]
    change TauCeti.taylorSeries ((fun _ ↦ (2 : ℝ)) * Real.degenerateExp lam x) 0 = _
    rw [TauCeti.taylorSeries_mul analyticAt_const hax, TauCeti.taylorSeries_const, htsx, htsg,
      degExp_add_one_mul_degEulerSeries, PowerSeries.smul_eq_C_mul]
  obtain ⟨p, r, hp⟩ := ha_gen
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Metric.eball (0 : ℝ) r :=
    hball (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  have hs := hp.hasSum ht_mem; rw [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
    hts_eq, coeff_degEulerSeries, eq_ratCast]
  push_cast; ring
end DegEulerReal

/-! ### 4. Fully Degenerate Bernoulli Polynomials and Numbers -/

section FullyDegBernoulli
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating power series $D(\lambda X)\, \mathcal{B}_\lambda(x, X)$ of the
fully degenerate Bernoulli polynomials over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def fullyDegBernoulliSeries (lam x : R) : R⟦X⟧ :=
  PowerSeries.rescale lam (PowerSeries.daehee R) * PowerSeries.degenerateBernoulliSeries lam x
/-- Unfolding identity for `fullyDegBernoulliSeries`. -/
theorem fullyDegBernoulliSeries_def (lam x : R) : fullyDegBernoulliSeries lam x =
    PowerSeries.rescale lam (PowerSeries.daehee R) *
      PowerSeries.degenerateBernoulliSeries lam x := rfl
/-- The $n$-th fully degenerate Bernoulli polynomial $\beta_{n, \lambda}(x)$ over $R$. -/
noncomputable def fullyDegBernoulliPoly (lam x : R) (n : ℕ) : R :=
  algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n (fullyDegBernoulliSeries lam x)
/-- Unfolding identity for `fullyDegBernoulliPoly`. -/
theorem fullyDegBernoulliPoly_def (lam x : R) (n : ℕ) : fullyDegBernoulliPoly lam x n =
    algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n (fullyDegBernoulliSeries lam x) := rfl
/-- The $n$-th fully degenerate Bernoulli number $\beta_{n, \lambda} = \beta_{n, \lambda}(0)$. -/
noncomputable def fullyDegBernoulliNum (lam : R) (n : ℕ) : R := fullyDegBernoulliPoly lam 0 n
/-- Unfolding identity for `fullyDegBernoulliNum`. -/
theorem fullyDegBernoulliNum_def (lam : R) (n : ℕ) :
    fullyDegBernoulliNum lam n = fullyDegBernoulliPoly lam 0 n := rfl
/-- Coefficient extraction for `fullyDegBernoulliSeries`. -/
@[simp, grind =] theorem coeff_fullyDegBernoulliSeries (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (fullyDegBernoulliSeries lam x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * fullyDegBernoulliPoly lam x n := by
  rw [fullyDegBernoulliPoly_def, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]
/-- Formal functional equation
$\mathrm{fullyDegBernoulliSeries}(\lambda, x) \cdot (e_\lambda(X) - 1) =
L_\lambda(X)\, e_\lambda^x(X)$ in $R\llbracket X \rrbracket$. -/
theorem fullyDegBernoulliSeries_mul_degExp_sub_one (lam x : R) :
    fullyDegBernoulliSeries lam x * (PowerSeries.degExp lam 1 - 1) =
      PowerSeries.degLog lam * PowerSeries.degExp lam x := by
  rw [fullyDegBernoulliSeries_def, mul_assoc,
    PowerSeries.degenerateBernoulliSeries_mul_degExp_sub_one, ← mul_assoc,
    mul_comm (PowerSeries.rescale lam (PowerSeries.daehee R)), ← PowerSeries.degLog_def]
/-- Formal functional equation multiplied by $\lambda$:
$\lambda \cdot \bigl(\mathrm{fullyDegBernoulliSeries}(\lambda, x) \cdot (e_\lambda(X) - 1)\bigr) =
\log(1 + \lambda X)\, e_\lambda^x(X)$ in $R\llbracket X \rrbracket$. -/
theorem C_mul_fullyDegBernoulliSeries_mul_degExp_sub_one (lam x : R) :
    PowerSeries.C lam * (fullyDegBernoulliSeries lam x * (PowerSeries.degExp lam 1 - 1)) =
      PowerSeries.rescale lam (PowerSeries.log R) * PowerSeries.degExp lam x := by
  rw [fullyDegBernoulliSeries_mul_degExp_sub_one, ← mul_assoc, PowerSeries.C_mul_degLog]
/-- Constant term of `fullyDegBernoulliSeries lam x` equals $1$. -/
@[simp] theorem constantCoeff_fullyDegBernoulliSeries (lam x : R) :
    PowerSeries.constantCoeff (fullyDegBernoulliSeries lam x) = 1 := by
  rw [fullyDegBernoulliSeries_def, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_daehee, PowerSeries.constantCoeff_degenerateBernoulliSeries, mul_one]
/-- Zeroth fully degenerate Bernoulli polynomial $\beta_{0, \lambda}(x) = 1$. -/
@[simp, grind =] theorem fullyDegBernoulliPoly_zero (lam x : R) :
    fullyDegBernoulliPoly lam x 0 = 1 := by
  rw [fullyDegBernoulliPoly_def, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_fullyDegBernoulliSeries]; simp
/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`fullyDegBernoulliSeries`. -/
@[simp] theorem map_fullyDegBernoulliSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam x : R) : PowerSeries.map f (fullyDegBernoulliSeries lam x) =
      fullyDegBernoulliSeries (f lam) (f x) := by
  rw [fullyDegBernoulliSeries_def, fullyDegBernoulliSeries_def, map_mul,
    PowerSeries.map_degenerateBernoulliSeries]
  congr 1; ext n; simp [RingHom.map_rat_algebraMap]
/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`fullyDegBernoulliPoly`. -/
theorem map_fullyDegBernoulliPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam x : R) (n : ℕ) :
    f (fullyDegBernoulliPoly lam x n) = fullyDegBernoulliPoly (f lam) (f x) n := by
  rw [fullyDegBernoulliPoly_def, fullyDegBernoulliPoly_def, map_mul, RingHom.map_rat_algebraMap,
    ← PowerSeries.coeff_map, map_fullyDegBernoulliSeries]
/-- At $\lambda = 0$, `fullyDegBernoulliPoly` specializes to $B_n(x)$. -/
theorem fullyDegBernoulliPoly_zero_left (x : R) (n : ℕ) :
    fullyDegBernoulliPoly (0 : R) x n = Polynomial.aeval x (Polynomial.bernoulli n) := by
  have hres : PowerSeries.rescale (0 : R) (PowerSeries.daehee R) = 1 := by ext k; cases k <;> simp
  rw [fullyDegBernoulliPoly_def, fullyDegBernoulliSeries_def, hres, one_mul,
    ← Bernoulli.degenerateBernoulli_def, Bernoulli.degenerateBernoulli_zero_left]

private lemma degenerateDescFactorial_one_succ {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    degenerateDescFactorial lam (1 : A) (n + 1) = degenerateDescFactorial lam (1 - lam) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ lam 1 (n + 1), ih, degenerateDescFactorial_succ]
    push_cast; ring
private lemma derivative_degExp_one (lam : R) :
    d⁄dX (PowerSeries.degExp lam 1) = PowerSeries.degExp lam (1 - lam) := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
    degenerateDescFactorial_one_succ, Algebra.smul_def, Algebra.smul_def]
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by rw [map_add, map_natCast, map_one]
  have hrat : (((n + 1).factorial : ℚ)⁻¹) * ((n : ℚ) + 1) = (n.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [show (n.factorial : ℚ) ≠ 0 from mod_cast Nat.factorial_ne_zero n]
  rw [mul_right_comm, hcast, ← map_mul, hrat]
private lemma degenerateDescFactorial_neg_self {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    degenerateDescFactorial lam (-lam) n = (-lam) ^ n * (n.factorial : A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring
private lemma degExp_neg_self_eq_derivative_degLog (lam : R) :
    PowerSeries.degExp lam (-lam) = d⁄dX (PowerSeries.degLog lam) := by
  ext n; rw [PowerSeries.coeff_degExp, degenerateDescFactorial_neg_self, Algebra.smul_def,
    PowerSeries.coeff_derivative, PowerSeries.coeff_degLog_succ]
  have hfac : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) := by simp
  have hn1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  rw [hfac, hn1, mul_left_comm (algebraMap ℚ R (n.factorial : ℚ)⁻¹), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, mul_one,
    mul_assoc, ← map_mul, one_div_mul_cancel (by positivity : (n : ℚ) + 1 ≠ 0), map_one, mul_one]
private lemma subst_log_degExp_sub_one (lam : R) :
    (PowerSeries.log R).subst (PowerSeries.degExp lam 1 - 1) = PowerSeries.degLog lam := by
  have : HasUniqueDiv R := .of_module_rat R
  let u : R⟦X⟧ := PowerSeries.degExp lam 1 - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u, PowerSeries.constantCoeff_degExp]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  refine PowerSeries.derivative.ext ?_ ?_
  · have hinv_log : ((d⁄dX (PowerSeries.log R)).subst u) * PowerSeries.degExp lam 1 = 1 := by
      have h1 := congrArg (PowerSeries.substAlgHom hu)
        (PowerSeries.derivative_log_mul_one_add_X (A := R))
      rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at h1
      simpa [u] using h1
    have hsubst_deriv : (d⁄dX (PowerSeries.log R)).subst u = PowerSeries.degExp lam (-1) := by
      simpa [mul_assoc, PowerSeries.degExp_mul_neg] using
        congrArg (· * PowerSeries.degExp lam (-1)) hinv_log
    have hdu : d⁄dX u = PowerSeries.degExp lam (1 - lam) := by
      dsimp only [u]; rw [map_sub, PowerSeries.derivative_one, sub_zero, derivative_degExp_one]
    rw [PowerSeries.derivative_subst hu, hsubst_deriv, hdu, ← PowerSeries.degExp_add,
      show (-1 : R) + (1 - lam) = -lam by ring, degExp_neg_self_eq_derivative_degLog]
  · simpa [PowerSeries.logOf_eq, u] using
      PowerSeries.constantCoeff_logOf (PowerSeries.constantCoeff_degExp lam 1)
private lemma fullyDegBernoulliSeries_eq_degExp_mul_subst_daehee (lam x : R) :
    fullyDegBernoulliSeries lam x =
      PowerSeries.degExp lam x * (PowerSeries.daehee R).subst (PowerSeries.degExp lam 1 - 1) := by
  let u : R⟦X⟧ := PowerSeries.degExp lam 1 - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u, PowerSeries.constantCoeff_degExp]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hX : PowerSeries.X * (PowerSeries.degExpShift lam * (PowerSeries.daehee R).subst u) =
      PowerSeries.X * PowerSeries.rescale lam (PowerSeries.daehee R) := by
    have hsub := congrArg (PowerSeries.substAlgHom hu) (PowerSeries.X_mul_daehee_eq_log (R := R))
    rw [map_mul, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom,
      subst_log_degExp_sub_one, PowerSeries.degLog_def] at hsub
    rw [← mul_assoc, PowerSeries.X_mul_degExpShift]; exact hsub
  have hdaehee : (PowerSeries.daehee R).subst u =
      PowerSeries.rescale lam (PowerSeries.daehee R) *
        PowerSeries.degenerateBernoulliNumberSeries lam := by
    have hmul := congrArg (PowerSeries.degenerateBernoulliNumberSeries lam * ·)
      (PowerSeries.X_mul_inj.mp hX)
    rw [← mul_assoc, PowerSeries.degenerateBernoulliNumberSeries_mul_degExpShift, one_mul,
      mul_comm] at hmul; exact hmul
  rw [hdaehee, fullyDegBernoulliSeries_def, PowerSeries.degenerateBernoulliSeries_def]; ring

/-- Explicit degenerate $r$-Stirling expansion of the fully degenerate Bernoulli polynomials at
non-negative integer arguments:
$\beta_{n, \lambda}(r) =
\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} (-1)^k \frac{k!}{k + 1}$. -/
theorem fullyDegBernoulliPoly_natCast_eq_sum_degRStirlingSecond (lam : R) (r n : ℕ) :
    fullyDegBernoulliPoly lam (r : R) n = ∑ k ∈ Finset.range (n + 1),
      degRStirlingSecond lam r (n + r) (k + r) * (-1 : R) ^ k *
        algebraMap ℚ R ((k.factorial : ℚ) / (k + 1 : ℚ)) := by
  let u : R⟦X⟧ := PowerSeries.degExp lam 1 - 1
  have hu : PowerSeries.HasSubst u :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u, PowerSeries.constantCoeff_degExp])
  let B : R⟦X⟧ := ∑ k ∈ Finset.range (n + 1),
    PowerSeries.C (PowerSeries.coeff k (PowerSeries.daehee R)) * u ^ k
  have htrunc (j : ℕ) (hjn : j ≤ n) : PowerSeries.coeff j ((PowerSeries.daehee R).subst u) =
      PowerSeries.coeff j B := by
    rw [PowerSeries.coeff_subst' hu]
    have hsup : (fun d : ℕ ↦
          PowerSeries.coeff d (PowerSeries.daehee R) • PowerSeries.coeff j (u ^ d)).support ⊆
        (Finset.range (n + 1) : Set ℕ) := by
      intro d hd; rw [Function.mem_support] at hd; rw [Finset.mem_coe, Finset.mem_range]
      by_contra hdn
      have hpow : PowerSeries.coeff j (u ^ d) = 0 := by
        rw [show u ^ d = (d.factorial : R) • PowerSeries.degStirlingSecondPow R lam d from
          PowerSeries.degExp_one_sub_one_pow lam d]
        simp [degenerateStirlingSecond_eq_zero_of_lt lam (by omega : j < d)]
      exact hd (by simp [hpow])
    rw [finsum_eq_sum_of_support_subset _ hsup, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.coeff_C_mul, smul_eq_mul]
  have hprod : PowerSeries.coeff n
        (PowerSeries.degExp lam (r : R) * (PowerSeries.daehee R).subst u) =
      PowerSeries.coeff n (PowerSeries.degExp lam (r : R) * B) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [htrunc p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)]
  have hexpB : PowerSeries.degExp lam (r : R) * B = ∑ k ∈ Finset.range (n + 1),
      PowerSeries.C (PowerSeries.coeff k (PowerSeries.daehee R) * (k.factorial : R)) *
        degRStirlingSecondSeries R lam r k := by
    dsimp only [B]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : PowerSeries.degExp lam (r : R) * u ^ k =
        PowerSeries.C (k.factorial : R) * degRStirlingSecondSeries R lam r k := by
      have hfac : PowerSeries.C (k.factorial : R) *
          PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) = 1 := by
        rw [← map_mul, ← map_natCast (algebraMap ℚ R), ← (algebraMap ℚ R).map_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, map_one]
      rw [degRStirlingSecondSeries_eq, PowerSeries.smul_eq_C_mul, ← mul_assoc, hfac, one_mul]
    calc
      PowerSeries.degExp lam (r : R) *
          (PowerSeries.C (PowerSeries.coeff k (PowerSeries.daehee R)) * u ^ k)
          = PowerSeries.C (PowerSeries.coeff k (PowerSeries.daehee R)) *
              (PowerSeries.degExp lam (r : R) * u ^ k) := by ring
      _ = PowerSeries.C (PowerSeries.coeff k (PowerSeries.daehee R) * (k.factorial : R)) *
            degRStirlingSecondSeries R lam r k := by rw [hk, map_mul, mul_assoc]
  rw [fullyDegBernoulliPoly_def, fullyDegBernoulliSeries_eq_degExp_mul_subst_daehee, hprod,
    hexpB, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, coeff_degRStirlingSecondSeries, PowerSeries.coeff_daehee,
    daeheeNumber_div_factorial]
  have hfac_n : algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
    rw [← map_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  have hdae : algebraMap ℚ R ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * (k.factorial : R) =
      (-1 : R) ^ k * algebraMap ℚ R ((k.factorial : ℚ) / (k + 1 : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul,
      show ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * (k.factorial : ℚ) =
        (-1 : ℚ) ^ k * ((k.factorial : ℚ) / (k + 1 : ℚ)) by ring, map_mul, map_pow, map_neg,
      map_one]
  linear_combination
    degRStirlingSecond lam r (n + r) (k + r) *
      (algebraMap ℚ R ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * (k.factorial : R)) * hfac_n +
      degRStirlingSecond lam r (n + r) (k + r) * hdae
/-- Explicit degenerate Stirling expansion of the fully degenerate Bernoulli numbers:
$\beta_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}(n, k) (-1)^k \frac{k!}{k + 1}$. -/
theorem fullyDegBernoulliNum_eq_sum_degenerateStirlingSecond (lam : R) (n : ℕ) :
    fullyDegBernoulliNum lam n = ∑ k ∈ Finset.range (n + 1),
      degenerateStirlingSecond lam n k * (-1 : R) ^ k *
        algebraMap ℚ R ((k.factorial : ℚ) / (k + 1 : ℚ)) := by
  simpa [fullyDegBernoulliNum_def] using
    fullyDegBernoulliPoly_natCast_eq_sum_degRStirlingSecond lam 0 n
end FullyDegBernoulli

section FullyDegBernoulliReal
/-- Punctured-neighborhood real exponential generating series of the fully degenerate Bernoulli
polynomials for $\lambda \neq 0$: there exists $\delta > 0$ such that for all $t \neq 0$ with
$|t| < \delta$,
$\sum_{n=0}^{\infty} \beta_{n, \lambda}(x) \frac{t^n}{n!} =
\frac{\log(1 + \lambda t)}{\lambda (e_\lambda(t) - 1)} e_\lambda^x(t)$. -/
theorem eventually_hasSum_fullyDegBernoulliPoly_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ →
      HasSum (fun n : ℕ ↦ fullyDegBernoulliPoly lam x n * (t ^ n / (n.factorial : ℝ)))
        (Real.log (1 + lam * t) / (lam * (Real.degenerateExp lam 1 t - 1)) *
          Real.degenerateExp lam x t) := by
  let h : ℝ → ℝ := fun t ↦ if lam * t = 0 then 1 else Real.log (1 + lam * t) / (lam * t)
  have hh_sum (t : ℝ) (ht : |t| < (|lam| + 1)⁻¹) :
      HasSum (fun n : ℕ ↦ ((daeheeNumber n : ℝ) / (n.factorial : ℝ) * lam ^ n) * t ^ n) (h t) := by
    by_cases hlt0 : lam * t = 0
    · dsimp only [h]; rw [ite_eq_left hlt0]
      refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ ?_
      cases n with
      | zero => simp
      | succ n =>
        have hpow : lam ^ (n + 1) * t ^ (n + 1) = 0 := by
          rw [← mul_pow, hlt0, zero_pow (Nat.succ_ne_zero n)]
        rw [ite_eq_right (Nat.succ_ne_zero n), mul_assoc, hpow, mul_zero]
    · dsimp only [h]; rw [ite_eq_right hlt0]
      exact (Real.hasSum_daeheeNumber_div_factorial
        (abs_mul_lt_one_of_lt_inv_abs_add_one ht) hlt0).congr_fun fun n ↦ by rw [mul_pow]; ring
  obtain ⟨hah, htsh_raw⟩ := analyticAt_and_taylorSeries_of_hasSum (by positivity) hh_sum
  have htsh : TauCeti.taylorSeries h 0 = PowerSeries.rescale lam (PowerSeries.daehee ℝ) := by
    refine htsh_raw.trans ?_
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_daehee,
      eq_ratCast]; push_cast; ring
  obtain ⟨rB, hrB, hB_sum⟩ := Real.eventually_hasSum_degenerateBernoulli lam x
  obtain ⟨haB, htsB_raw⟩ := analyticAt_and_taylorSeries_of_hasSum
    (f := Real.degenerateBernoulliGenFun lam x)
    (c := fun n ↦ Bernoulli.degenerateBernoulli lam x n / (n.factorial : ℝ)) hrB fun t ht ↦
      (hB_sum t ht).congr_fun fun n ↦ by ring
  have htsB : TauCeti.taylorSeries (Real.degenerateBernoulliGenFun lam x) 0 =
      PowerSeries.degenerateBernoulliSeries lam x := by
    refine htsB_raw.trans ?_
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_degenerateBernoulliSeries, eq_ratCast]
    push_cast; ring
  let G : ℝ → ℝ := h * Real.degenerateBernoulliGenFun lam x
  have haG : AnalyticAt ℝ G 0 := hah.mul haB
  have htsG : TauCeti.taylorSeries G 0 = fullyDegBernoulliSeries lam x := by
    rw [TauCeti.taylorSeries_mul hah haB, htsh, htsB, fullyDegBernoulliSeries_def]
  obtain ⟨p, r, hp⟩ := haG
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
  refine ⟨δ, hδ, fun t ht0 ht ↦ ?_⟩
  have ht_mem : t ∈ Metric.eball (0 : ℝ) r :=
    hball (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  have hs := hp.hasSum ht_mem; rw [zero_add] at hs
  have hG_eq : G t = Real.log (1 + lam * t) / (lam * (Real.degenerateExp lam 1 t - 1)) *
      Real.degenerateExp lam x t := by
    have hlt0 : lam * t ≠ 0 := mul_ne_zero hlam ht0
    dsimp only [G, Pi.mul_apply, h]
    rw [ite_eq_right hlt0, Real.degenerateBernoulliGenFun_of_ne_zero lam x ht0]
    by_cases hden : Real.degenerateExp lam 1 t - 1 = 0
    · simp [hden]
    · field_simp [hlam, ht0, hden]
  rw [hG_eq] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
    htsG, coeff_fullyDegBernoulliSeries, eq_ratCast]
  push_cast; ring
end FullyDegBernoulliReal

/-! ### 5. Non-Vacuity Benchmark -/

/-- Concrete benchmark on $\mathbb{Q}$ and $\mathbb{R}$ at non-degenerate parameters
$(\lambda = 1 / 3, r = 2, n = 2)$, verifying explicit values and strict separation from the
classical $\lambda = 0$ limit for `degStirlingFirst`, `degRStirlingSecond`, `degEulerPoly`,
`fullyDegBernoulliNum`, and `fullyDegBernoulliPoly`. -/
theorem exists_degeneratePolynomials_benchmark :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degStirlingFirst (1 / 3 : ℚ) 2 1 = -2 / 3 ∧ degStirlingFirst (0 : ℚ) 2 1 = -1 ∧
      degStirlingFirst (1 / 3 : ℚ) 2 1 ≠ degStirlingFirst (0 : ℚ) 2 1 ∧
      degRStirlingSecond (1 / 3 : ℚ) 2 4 3 = 14 / 3 ∧ degRStirlingSecond (0 : ℚ) 2 4 3 = 5 ∧
      degRStirlingSecond (1 / 3 : ℚ) 2 4 3 ≠ degRStirlingSecond (0 : ℚ) 2 4 3 ∧
      degEulerPoly (1 / 3 : ℚ) 2 2 = 3 / 2 ∧ degEulerPoly (0 : ℚ) 2 2 = 2 ∧
      degEulerPoly (1 / 3 : ℚ) 2 2 ≠ degEulerPoly (0 : ℚ) 2 2 ∧
      fullyDegBernoulliNum (1 / 3 : ℚ) 1 = -1 / 2 ∧ fullyDegBernoulliNum (1 / 3 : ℚ) 2 = 1 / 3 ∧
      fullyDegBernoulliNum (0 : ℚ) 2 = 1 / 6 ∧
      fullyDegBernoulliPoly (1 / 3 : ℚ) 2 2 = 5 / 3 ∧
      fullyDegBernoulliPoly (0 : ℚ) 2 2 = 13 / 6 ∧
      fullyDegBernoulliPoly (1 / 3 : ℚ) 2 2 ≠ fullyDegBernoulliPoly (0 : ℚ) 2 2 ∧
      fullyDegBernoulliPoly (1 / 3 : ℝ) 2 2 = 5 / 3 := by
  have hs1 : degStirlingFirst (1 / 3 : ℚ) 2 1 = -2 / 3 := by
    simp [degStirlingFirst_def, Finset.sum_range_succ, Nat.signedStirlingFirst_def,
      Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
  have hs1_0 : degStirlingFirst (0 : ℚ) 2 1 = -1 := by
    simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  have hrs2 : degRStirlingSecond (1 / 3 : ℚ) 2 4 2 = 10 / 3 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, show (2 : ℕ) = 0 + 2 from rfl,
      degRStirlingSecond_add_add_eq_sum_choose (1 / 3 : ℚ) 2 2 0]
    simp [Finset.sum_range_succ, degenerateDescFactorial_two]; norm_num
  have hrs : degRStirlingSecond (1 / 3 : ℚ) 2 4 3 = 14 / 3 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, show (3 : ℕ) = 1 + 2 from rfl,
      degRStirlingSecond_add_add_eq_sum_choose]
    simp [Finset.sum_range_succ, degenerateStirlingSecond_def, degenerateStirlingFirst_def,
      degenerateDescFactorial_def, Nat.signedStirlingFirst_def, Nat.stirlingFirst,
      Nat.stirlingSecond]; norm_num
  have hrs_0 : degRStirlingSecond (0 : ℚ) 2 4 3 = 5 := by
    rw [degRStirlingSecond_zero_lam, Nat.rStirlingSecond_two_four_three]; norm_num
  have he : degEulerPoly (1 / 3 : ℚ) 2 2 = 3 / 2 := by rw [degEulerPoly_two]; norm_num
  have he_0 : degEulerPoly (0 : ℚ) 2 2 = 2 := by rw [degEulerPoly_two]; norm_num
  have hbn1 : fullyDegBernoulliNum (1 / 3 : ℚ) 1 = -1 / 2 := by
    rw [fullyDegBernoulliNum_eq_sum_degenerateStirlingSecond]; norm_num [Finset.sum_range_succ]
  have hbn2 : fullyDegBernoulliNum (1 / 3 : ℚ) 2 = 1 / 3 := by
    rw [fullyDegBernoulliNum_eq_sum_degenerateStirlingSecond]
    simp [Finset.sum_range_succ, degenerateStirlingSecond_def, degenerateStirlingFirst_def,
      Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
  have hbn2_0 : fullyDegBernoulliNum (0 : ℚ) 2 = 1 / 6 := by
    rw [fullyDegBernoulliNum_eq_sum_degenerateStirlingSecond]
    simp [Finset.sum_range_succ, Nat.stirlingSecond]; norm_num
  have hbp : fullyDegBernoulliPoly (1 / 3 : ℚ) 2 2 = 5 / 3 := by
    have h := fullyDegBernoulliPoly_natCast_eq_sum_degRStirlingSecond (1 / 3 : ℚ) 2 2
    norm_num [Finset.sum_range_succ] at h
    rw [hrs2, hrs, degRStirlingSecond_self_of_le (by omega : 2 ≤ 4)] at h; linarith
  have hbp_0 : fullyDegBernoulliPoly (0 : ℚ) 2 2 = 13 / 6 := by
    have h := fullyDegBernoulliPoly_natCast_eq_sum_degRStirlingSecond (0 : ℚ) 2 2
    norm_num [Finset.sum_range_succ] at h
    rw [Nat.rStirlingSecond_self_left_eq_pow (by omega : 2 ≤ 4), Nat.rStirlingSecond_two_four_three,
      Nat.rStirlingSecond_self_of_le (by omega : 2 ≤ 4)] at h; norm_num at h; exact h
  have hbp_real : fullyDegBernoulliPoly (1 / 3 : ℝ) 2 2 = 5 / 3 := by
    have hm := map_fullyDegBernoulliPoly (algebraMap ℚ ℝ) (1 / 3 : ℚ) 2 2
    rw [hbp] at hm; simpa using hm.symm
  exact ⟨inferInstance, inferInstance, hs1, hs1_0, by rw [hs1, hs1_0]; norm_num,
    hrs, hrs_0, by rw [hrs, hrs_0]; norm_num, he, he_0, by rw [he, he_0]; norm_num,
    hbn1, hbn2, hbn2_0, hbp, hbp_0, by rw [hbp, hbp_0]; norm_num, hbp_real⟩

end Papers.arxiv_2203_03855
