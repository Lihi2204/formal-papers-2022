module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some formulas for
   fully degenerate Bernoulli numbers and polynomials", arXiv:2202.04819,
   https://arxiv.org/abs/2202.04819. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_04819.DegenerateStirlingSecond

import Papers.arxiv_2202_04819.DegenerateBernoulliSeries
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Degenerate Two-Variable Fubini Polynomials and Integral Identities

Formalization of the two-variable and single-variable Fubini and degenerate Fubini polynomials,
their explicit expansions in terms of degenerate Stirling numbers and polynomials of the second
kind, their formal generating functions, and their unit-interval integral relations to
$\log(1 + z(e_\lambda(t) - 1))$ from Kim–Kim (`arXiv:2202.04819`).

## Main declarations

- **Fubini and degenerate Fubini polynomials (`Eqs. (8)–(10)`, line 147)**:
  `degFubiniPoly`, `degFubini`, `fubiniPoly`, `fubini`, `fubiniPoly_nat_eq_sum_rStirlingSecond`.
- **Negative-argument expansions (`Eqs. (16), (26), (36)`)**:
  `degFubini_neg_eq_sum`, `degFubiniPoly_neg_nat_eq_sum_degRStirlingSecond`,
  `degFubiniPoly_neg_eq_sum_degStirlingPoly`.
- **Formal generating series (`Eqs. (8), (9), (15), (25)`)**:
  `degFubiniSeries`, `degFubiniSeries_mul_one_sub_mul_degExp_sub_one`,
  `fubiniSeries_mul_one_sub_mul_exp_sub_one`, `degFubiniSeries_neg_zero_mul`,
  `degFubiniSeries_neg_nat_mul`.
- **Unit-interval integrals and logarithmic generating identities
  (`Eqs. (17), (18), (24), (27), (37)`)**:
  `integral_degFubini_neg`, `integral_degFubiniPoly_neg_nat`, `integral_degFubiniPoly_neg`,
  `degExp_mul_subst_log_degExp_sub_one`.
- **Non-vacuity and separation witness**: `exists_degFubini_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.04819v1`):
- Section 1, Eq. `(8)` and line 147 (lines 140–149): `fubiniPoly`, `fubini`,
  `fubiniPoly_nat_eq_sum_rStirlingSecond`, `fubiniSeries_mul_one_sub_mul_exp_sub_one`.
- Section 1, Eqs. `(9)–(10)` (lines 150–159): `degFubiniPoly`, `degFubini`,
  `degFubiniSeries_mul_one_sub_mul_degExp_sub_one`.
- Section 2, Eqs. `(15)–(18)` (lines 180–196): `degFubiniSeries_neg_zero_mul`,
  `degFubini_neg_eq_sum`, `integral_degFubini_neg`, `degExp_zero_mul_subst_log_degExp_sub_one`.
- Section 2, Eqs. `(24)–(27)` (lines 227–246): `degFubiniSeries_neg_nat_mul`,
  `degFubiniPoly_neg_nat_eq_sum_degRStirlingSecond`, `integral_degFubiniPoly_neg_nat`,
  `degExp_nat_mul_subst_log_degExp_sub_one`.
- Section 2, Eqs. `(36)–(37)` (lines 313–321):
  `degFubiniPoly_neg_eq_sum_degStirlingPoly`, `integral_degFubiniPoly_neg`,
  `degExp_mul_subst_log_degExp_sub_one`.

## Formalization Notes

- In `Section 1, line 147`, `main.tex` omits the superscript `^{(r)}` on $S_2^{(r)}(n+r, k+r)$
  in the displayed formula for $F_n(x \mid r)$; `fubiniPoly_nat_eq_sum_rStirlingSecond` uses
  `rStirlingSecond`.
- In `Section 2, Eq. (27)` (`line 244`), the first line of the display writes $t^n / n$ before
  writing $t^n / n!$ on `line 245`; `degExp_nat_mul_subst_log_degExp_sub_one` uses $t^n / n!$.
-/

public section

namespace Papers.arxiv_2202_04819

open Finset Polynomial
open scoped PowerSeries Interval

section Polynomials

variable {A : Type*} [CommRing A]

/-- Degenerate two-variable Fubini polynomials $F_{n, \lambda}(x \mid y)$ (`Eq. (10)`):
$$F_{n, \lambda}(x \mid y) = \sum_{m=0}^{n} \sum_{k=0}^{m} \binom{n}{m} S_{2, \lambda}(m, k)\, k!\,
x^k (y)_{n-m, \lambda}.$$ -/
def degFubiniPoly (lam x y : A) (n : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
    (n.choose m : A) * degStirlingSecond lam m k * (k.factorial : A) * x ^ k *
      degenerateDescFactorial lam y (n - m)

/-- Unfolding identity for `degFubiniPoly` (`Eq. (10)`). -/
theorem degFubiniPoly_def (lam x y : A) (n : ℕ) :
    degFubiniPoly lam x y n =
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (n.choose m : A) * degStirlingSecond lam m k * (k.factorial : A) * x ^ k *
          degenerateDescFactorial lam y (n - m) := by
  rfl

/-- Single-variable degenerate Fubini polynomials $F_{n, \lambda}(x) = F_{n, \lambda}(x \mid 0)$. -/
def degFubini (lam x : A) (n : ℕ) : A :=
  degFubiniPoly lam x 0 n

/-- Unfolding identity for `degFubini`. -/
theorem degFubini_def (lam x : A) (n : ℕ) :
    degFubini lam x n = degFubiniPoly lam x 0 n := by
  rfl

/-- Classical two-variable Fubini polynomials $F_n(x \mid y) = F_{n, 0}(x \mid y)$. -/
def fubiniPoly (x y : A) (n : ℕ) : A :=
  degFubiniPoly 0 x y n

/-- Unfolding identity for `fubiniPoly`. -/
theorem fubiniPoly_def (x y : A) (n : ℕ) :
    fubiniPoly x y n = degFubiniPoly 0 x y n := by
  rfl

/-- Classical single-variable Fubini polynomials $F_n(x) = F_n(x \mid 0)$. -/
def fubini (x : A) (n : ℕ) : A :=
  fubiniPoly x 0 n

/-- Unfolding identity for `fubini`. -/
theorem fubini_def (x : A) (n : ℕ) :
    fubini x n = fubiniPoly x 0 n := by
  rfl

/-- Explicit single-sum formula
$F_{n, \lambda}(x) = \sum_{k=0}^{n} S_{2, \lambda}(n, k)\, k!\, x^k$. -/
theorem degFubini_eq_sum (lam x : A) (n : ℕ) :
    degFubini lam x n =
      ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * (k.factorial : A) * x ^ k := by
  rw [degFubini_def, degFubiniPoly_def, Finset.sum_range_succ]
  have hzero :
      ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
        (n.choose m : A) * degStirlingSecond lam m k * (k.factorial : A) * x ^ k *
          degenerateDescFactorial lam 0 (n - m) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hnm : n - m ≠ 0 := by
      have := Finset.mem_range.mp hm
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hnm
    simp [hd, degenerateDescFactorial_zero_arg_succ]
  rw [hzero, zero_add]
  simp

/-- Classical specialization $F_n(x) = \sum_{k=0}^{n} S_2(n, k)\, k!\, x^k$. -/
theorem fubini_eq_sum (x : A) (n : ℕ) :
    fubini x n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : A) * (k.factorial : A) * x ^ k := by
  rw [fubini_def, fubiniPoly_def, ← degFubini_def, degFubini_eq_sum]
  simp [degStirlingSecond_zero_left]

/-- Classical specialization $F_n(x \mid y) = \sum_{m=0}^{n} \sum_{k=0}^{m} \binom{n}{m} S_2(m, k)
k!\, x^k y^{n-m}$. -/
theorem fubiniPoly_eq_sum (x y : A) (n : ℕ) :
    fubiniPoly x y n =
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (n.choose m : A) * (Nat.stirlingSecond m k : A) * (k.factorial : A) * x ^ k *
          y ^ (n - m) := by
  simp [fubiniPoly_def, degFubiniPoly_def, degStirlingSecond_zero_left,
    degenerateDescFactorial_zero_left]

/-- Zero-order evaluation $F_{0, \lambda}(x \mid y) = 1$. -/
@[simp, grind =]
theorem degFubiniPoly_zero (lam x y : A) :
    degFubiniPoly lam x y 0 = 1 := by
  simp [degFubiniPoly_def]

/-- Zero-order evaluation $F_{0, \lambda}(x) = 1$. -/
@[simp, grind =]
theorem degFubini_zero (lam x : A) :
    degFubini lam x 0 = 1 := by
  simp [degFubini_def]

/-- Ring-homomorphism equivariance of `degFubiniPoly`. -/
theorem RingHom.map_degFubiniPoly {B : Type*} [CommRing B] (f : A →+* B)
    (lam x y : A) (n : ℕ) :
    f (degFubiniPoly lam x y n) = degFubiniPoly (f lam) (f x) (f y) n := by
  simp [degFubiniPoly_def, RingHom.map_degStirlingSecond, RingHom.map_degenerateDescFactorial]

/-- Ring-homomorphism equivariance of `degFubini`. -/
theorem RingHom.map_degFubini {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (degFubini lam x n) = degFubini (f lam) (f x) n := by
  simpa [degFubini_def] using RingHom.map_degFubiniPoly f lam x 0 n

/-- Expansion of $F_{n, \lambda}(x \mid y)$ in terms of degenerate Stirling polynomials
$S_{2, \lambda}(n, k \mid y)$:
$$F_{n, \lambda}(x \mid y) = \sum_{k=0}^{n} x^k k!\, S_{2, \lambda}(n, k \mid y).$$ -/
theorem degFubiniPoly_eq_sum_degStirlingPoly (lam x y : A) (n : ℕ) :
    degFubiniPoly lam x y n =
      ∑ k ∈ Finset.range (n + 1), x ^ k * (k.factorial : A) * degStirlingPoly lam y n k := by
  rw [degFubiniPoly_def]
  have hexpand :
      (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (n.choose m : A) * degStirlingSecond lam m k * (k.factorial : A) * x ^ k *
          degenerateDescFactorial lam y (n - m)) =
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (n.choose m : A) * degStirlingSecond lam m k * (k.factorial : A) * x ^ k *
          degenerateDescFactorial lam y (n - m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun k _ hknot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hknot
    simp [degStirlingSecond_eq_zero_of_lt lam hknot]
  rw [hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degStirlingPoly_eq_sum_choose, Finset.mul_sum]
  have hshift :
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : A) * degStirlingSecond lam m k * (k.factorial : A) * x ^ k *
          degenerateDescFactorial lam y (n - m) =
      ∑ m ∈ Finset.Ico k (n + 1),
        (n.choose m : A) * degStirlingSecond lam m k * (k.factorial : A) * x ^ k *
          degenerateDescFactorial lam y (n - m) := by
    symm
    refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
      fun m hm hknot ↦ ?_
    have hmk : m < k := by
      have hmn1 := Finset.mem_range.mp hm
      have : ¬(k ≤ m ∧ m < n + 1) := by simpa [Finset.mem_Ico] using hknot
      omega
    simp [degStirlingSecond_eq_zero_of_lt lam hmk]
  rw [hshift]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Expansion of $F_{n, \lambda}(x \mid r)$ at a natural number $r$ in terms of degenerate
$r$-Stirling numbers of the second kind:
$$F_{n, \lambda}(x \mid r) = \sum_{k=0}^{n} x^k k!\, S_{2, \lambda}^{(r)}(n + r, k + r).$$ -/
theorem degFubiniPoly_nat_eq_sum_degRStirlingSecond (lam x : A) (r n : ℕ) :
    degFubiniPoly lam x (r : A) n =
      ∑ k ∈ Finset.range (n + 1),
        x ^ k * (k.factorial : A) * degRStirlingSecond lam r (n + r) (k + r) := by
  rw [degFubiniPoly_eq_sum_degStirlingPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degRStirlingSecond_add_add]

/-- Classical $r$-Stirling expansion for two-variable Fubini polynomials (`Section 1, line 147`):
$$F_n(x \mid r) = \sum_{k=0}^{n} x^k k!\, S_2^{(r)}(n + r, k + r).$$ -/
theorem fubiniPoly_nat_eq_sum_rStirlingSecond (x : A) (r n : ℕ) :
    fubiniPoly x (r : A) n =
      ∑ k ∈ Finset.range (n + 1),
        x ^ k * (k.factorial : A) * (rStirlingSecond r (n + r) (k + r) : A) := by
  simp [fubiniPoly_def, degFubiniPoly_nat_eq_sum_degRStirlingSecond, degRStirlingSecond_zero_left r]

/-- Negative-argument expansion of single-variable degenerate Fubini polynomials (`Eq. (16)`):
$$F_{n, \lambda}(-y) = \sum_{k=0}^{n} S_{2, \lambda}(n, k) (-1)^k k!\, y^k.$$ -/
theorem degFubini_neg_eq_sum (lam y : A) (n : ℕ) :
    degFubini lam (-y) n =
      ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * (-1 : A) ^ k * (k.factorial : A) * y ^ k := by
  rw [degFubini_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_eq_neg_one_mul y, mul_pow]
  ring

/-- Negative-argument expansion of $F_{n, \lambda}(-y \mid r)$ in terms of degenerate
$r$-Stirling numbers (`Eq. (26)`):
$$F_{n, \lambda}(-y \mid r) =
\sum_{k=0}^{n} (-1)^k y^k k!\, S_{2, \lambda}^{(r)}(n + r, k + r).$$ -/
theorem degFubiniPoly_neg_nat_eq_sum_degRStirlingSecond (lam y : A) (r n : ℕ) :
    degFubiniPoly lam (-y) (r : A) n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ k * y ^ k * (k.factorial : A) * degRStirlingSecond lam r (n + r) (k + r) := by
  rw [degFubiniPoly_nat_eq_sum_degRStirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_eq_neg_one_mul y, mul_pow]

/-- Negative-argument expansion of $F_{n, \lambda}(-y \mid x)$ in terms of degenerate
Stirling polynomials (`Eq. (36)`):
$$F_{n, \lambda}(-y \mid x) = \sum_{k=0}^{n} (-1)^k y^k k!\, S_{2, \lambda}(n, k \mid x).$$ -/
theorem degFubiniPoly_neg_eq_sum_degStirlingPoly (lam x y : A) (n : ℕ) :
    degFubiniPoly lam (-y) x n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ k * y ^ k * (k.factorial : A) * degStirlingPoly lam x n k := by
  rw [degFubiniPoly_eq_sum_degStirlingPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_eq_neg_one_mul y, mul_pow]

end Polynomials

/-! ### Formal generating series (`Eqs. (8), (9), (15), (25)`) -/

section GeneratingSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma algebraMap_inv_factorial_mul_factorial (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

/-- Exponential generating power series
$\sum_{n=0}^{\infty} F_{n, \lambda}(x \mid y) \frac{t^n}{n!} \in R\llbracket X \rrbracket$. -/
noncomputable def degFubiniSeries (lam x y : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degFubiniPoly lam x y n

/-- Unfolding identity for `degFubiniSeries`. -/
theorem degFubiniSeries_def (lam x y : R) :
    degFubiniSeries lam x y =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degFubiniPoly lam x y n := by
  rfl

/-- Coefficient extraction for `degFubiniSeries`. -/
@[simp, grind =]
theorem coeff_degFubiniSeries (lam x y : R) (n : ℕ) :
    PowerSeries.coeff n (degFubiniSeries lam x y) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degFubiniPoly lam x y n := by
  simp [degFubiniSeries_def]

/-- Factorization `degFubiniSeries lam x y = degFubiniSeries lam x 0 * PowerSeries.degExp lam y`. -/
theorem degFubiniSeries_eq_zero_mul (lam x y : R) :
    degFubiniSeries lam x y = degFubiniSeries lam x 0 * PowerSeries.degExp lam y := by
  ext n
  rw [coeff_degFubiniSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, degFubiniPoly_def]
  simp only [coeff_degFubiniSeries, ← degFubini_def, degFubini_eq_sum,
    PowerSeries.coeff_degExp, Algebra.smul_def, one_div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hch : (n.choose m : ℚ) * ((m.factorial : ℚ) * ((n - m).factorial : ℚ)) =
      (n.factorial : ℚ) := by
    have hnat : n.choose m * (m.factorial * (n - m).factorial) = n.factorial := by
      simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hmn
    exact_mod_cast hnat
  have hinv_eq :
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose m : R) =
        algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
          algebraMap ℚ R ((n - m).factorial : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
    congr 1
    have hch_ne : (n.choose m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmn).ne'
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnm_ne : ((n - m).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    rw [← hch]
    field_simp [hch_ne, hm_ne, hnm_ne]
  rw [← Finset.sum_mul]
  have hfac_out :
      (∑ k ∈ Finset.range (m + 1),
        (n.choose m : R) * degStirlingSecond lam m k * (k.factorial : R) * x ^ k) =
      (n.choose m : R) *
        ∑ k ∈ Finset.range (m + 1),
          degStirlingSecond lam m k * (k.factorial : R) * x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfac_out]
  calc
    algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
        (((n.choose m : R) *
          ∑ k ∈ Finset.range (m + 1), degStirlingSecond lam m k * (k.factorial : R) * x ^ k) *
          degenerateDescFactorial lam y (n - m))
      = (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose m : R)) *
          ((∑ k ∈ Finset.range (m + 1),
            degStirlingSecond lam m k * (k.factorial : R) * x ^ k) *
            degenerateDescFactorial lam y (n - m)) := by ring
    _ = (algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
          algebraMap ℚ R ((n - m).factorial : ℚ)⁻¹) *
          ((∑ k ∈ Finset.range (m + 1),
            degStirlingSecond lam m k * (k.factorial : R) * x ^ k) *
            degenerateDescFactorial lam y (n - m)) := by rw [hinv_eq]
    _ = (algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
          ∑ k ∈ Finset.range (m + 1), degStirlingSecond lam m k * (k.factorial : R) * x ^ k) *
          (algebraMap ℚ R ((n - m).factorial : ℚ)⁻¹ *
            degenerateDescFactorial lam y (n - m)) := by ring

private lemma coeff_degFubiniSeries_zero_eq_sum_pow (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (degFubiniSeries lam x 0) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff n ((PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) ^ k) := by
  rw [coeff_degFubiniSeries, ← degFubini_def, degFubini_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← map_pow PowerSeries.C x k, PowerSeries.coeff_C_mul]
  have hpow := coeff_inv_factorial_mul_degExp_sub_one_pow lam n k
  rw [PowerSeries.coeff_smul, smul_eq_mul] at hpow
  have hfac := algebraMap_inv_factorial_mul_factorial (R := R) k
  calc
    algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        (degStirlingSecond lam n k * (k.factorial : R) * x ^ k)
      = x ^ k * ((k.factorial : R) *
          (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingSecond lam n k)) := by ring
    _ = x ^ k * ((k.factorial : R) *
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k))) := by rw [← hpow]
    _ = x ^ k * ((algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R)) *
          PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k)) := by ring
    _ = x ^ k * PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k) := by rw [hfac, one_mul]

/-- Single-variable degenerate Fubini generating identity:
$$\left(\sum_{n=0}^{\infty} F_{n, \lambda}(x) \frac{t^n}{n!}\right)
\bigl(1 - x(e_\lambda(t) - 1)\bigr) = 1.$$ -/
theorem degFubiniSeries_zero_mul_one_sub (lam x : R) :
    degFubiniSeries lam x 0 * (1 - PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) = 1 := by
  set u : R⟦X⟧ := PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hpow_gt : ∀ k m : ℕ, m < k → PowerSeries.coeff m (u ^ k) = 0 := by
    intro k m hmk
    induction k generalizing m with
    | zero => omega
    | succ k ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_sum := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 0
      · simp [hp2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]
      · rw [ih p.1 (by omega), zero_mul]
  rw [mul_sub, mul_one, sub_eq_iff_eq_add]
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_add, map_mul, hu0, mul_zero, add_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_degFubiniSeries]
    simp
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      coeff_degFubiniSeries_zero_eq_sum_pow, Finset.sum_range_succ', pow_zero,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), add_zero, PowerSeries.coeff_mul]
    have hexpand :
        ∑ p ∈ Finset.antidiagonal (n + 1),
          PowerSeries.coeff p.1 (degFubiniSeries lam x 0) * PowerSeries.coeff p.2 u =
        ∑ p ∈ Finset.antidiagonal (n + 1),
          ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff p.1 (u ^ k) * PowerSeries.coeff p.2 u := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_sum := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 0
      · simp [hp2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]
      · have hp1 : p.1 ≤ n := by omega
        rw [coeff_degFubiniSeries_zero_eq_sum_pow, Finset.sum_mul]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp1))
          fun k _ hknot ↦ ?_
        simp only [Finset.mem_range, not_lt] at hknot
        rw [hpow_gt k p.1 hknot, zero_mul]
    rw [hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, PowerSeries.coeff_mul]

/-- Generating function identity for the two-variable degenerate Fubini polynomials (`Eq. (9)`):
$$\left(\sum_{n=0}^{\infty} F_{n, \lambda}(x \mid y) \frac{t^n}{n!}\right)
\bigl(1 - x(e_\lambda(t) - 1)\bigr) = e_\lambda^y(t).$$ -/
theorem degFubiniSeries_mul_one_sub_mul_degExp_sub_one (lam x y : R) :
    degFubiniSeries lam x y * (1 - PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) =
      PowerSeries.degExp lam y := by
  rw [degFubiniSeries_eq_zero_mul, mul_right_comm, degFubiniSeries_zero_mul_one_sub, one_mul]

/-- Classical two-variable Fubini generating function identity (`Eq. (8)`):
$$\left(\sum_{n=0}^{\infty} F_n(x \mid y) \frac{t^n}{n!}\right)
\bigl(1 - x(e^t - 1)\bigr) = e^{yt}.$$ -/
theorem fubiniSeries_mul_one_sub_mul_exp_sub_one (x y : R) :
    degFubiniSeries (0 : R) x y * (1 - PowerSeries.C x * (PowerSeries.exp R - 1)) =
      PowerSeries.rescale y (PowerSeries.exp R) := by
  have h := degFubiniSeries_mul_one_sub_mul_degExp_sub_one (0 : R) x y
  simpa [PowerSeries.degExp_zero_left] using h

/-- Generating function identity for $F_{n, \lambda}(-y)$ (`Eq. (15)`):
$$\left(\sum_{n=0}^{\infty} F_{n, \lambda}(-y) \frac{t^n}{n!}\right)
\bigl(1 + y(e_\lambda(t) - 1)\bigr) = 1.$$ -/
theorem degFubiniSeries_neg_zero_mul (lam y : R) :
    degFubiniSeries lam (-y) 0 * (1 + PowerSeries.C y * (PowerSeries.degExp lam 1 - 1)) = 1 := by
  have h := degFubiniSeries_zero_mul_one_sub lam (-y)
  simpa [sub_eq_add_neg] using h

/-- Generating function identity for $F_{n, \lambda}(-y \mid r)$ (`Eq. (25)`):
$$\left(\sum_{n=0}^{\infty} F_{n, \lambda}(-y \mid r) \frac{t^n}{n!}\right)
\bigl(1 + y(e_\lambda(t) - 1)\bigr) = e_\lambda^r(t).$$ -/
theorem degFubiniSeries_neg_nat_mul (lam y : R) (r : ℕ) :
    degFubiniSeries lam (-y) (r : R) * (1 + PowerSeries.C y * (PowerSeries.degExp lam 1 - 1)) =
      PowerSeries.degExp lam (r : R) := by
  have h := degFubiniSeries_mul_one_sub_mul_degExp_sub_one lam (-y) (r : R)
  simpa [sub_eq_add_neg] using h

/-- Formal power series logarithmic identity (`Eqs. (18), (24), (27), (37)`):
$$e_\lambda^x(t) \log\bigl(1 + z(e_\lambda(t) - 1)\bigr) = (e_\lambda(t) - 1)
\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} (-1)^k \frac{z^{k+1}}{k+1} k!\,
S_{2, \lambda}(n, k \mid x)\right) \frac{t^n}{n!}.$$ -/
theorem degExp_mul_subst_log_degExp_sub_one (lam x z : R) :
    PowerSeries.degExp lam x *
        PowerSeries.subst (PowerSeries.C z * (PowerSeries.degExp lam 1 - 1)) (PowerSeries.log R) =
      (PowerSeries.degExp lam 1 - 1) *
        PowerSeries.mk fun n ↦
          algebraMap ℚ R (1 / (n.factorial : ℚ)) *
            ∑ k ∈ Finset.range (n + 1),
              (-1 : R) ^ k * (z ^ (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) *
                (k.factorial : R) * degStirlingPoly lam x n k := by
  set u : R⟦X⟧ := PowerSeries.C z * (PowerSeries.degExp lam 1 - 1)
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hu : PowerSeries.HasSubst u :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  let G : R⟦X⟧ := PowerSeries.mk fun k : ℕ ↦ algebraMap ℚ R ((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))
  have hlog_eq : PowerSeries.log R = PowerSeries.X * G := by
    ext (_ | k)
    · simp
    · simp only [PowerSeries.coeff_log, Nat.succ_ne_zero, ↓reduceIte,
        PowerSeries.coeff_succ_X_mul, G, PowerSeries.coeff_mk]
      congr 1
      rw [add_assoc, pow_add]
      norm_num
  have hpow_gt : ∀ k m : ℕ, m < k → PowerSeries.coeff m (u ^ k) = 0 := by
    intro k m hmk
    induction k generalizing m with
    | zero => omega
    | succ k ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_sum := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 0
      · simp [hp2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]
      · rw [ih p.1 (by omega), zero_mul]
  have hsubst_log :
      PowerSeries.subst u (PowerSeries.log R) =
        (PowerSeries.degExp lam 1 - 1) *
          PowerSeries.mk fun n ↦
            algebraMap ℚ R (1 / (n.factorial : ℚ)) *
              ∑ k ∈ Finset.range (n + 1),
                (-1 : R) ^ k * (z ^ (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) *
                  (k.factorial : R) * degStirlingSecond lam n k := by
    rw [hlog_eq, PowerSeries.subst_mul hu, PowerSeries.subst_X hu]
    have hcomm : u * PowerSeries.subst u G =
        (PowerSeries.degExp lam 1 - 1) * (PowerSeries.C z * PowerSeries.subst u G) := by
      dsimp only [u]
      rw [mul_comm (PowerSeries.C z), mul_assoc]
    rw [hcomm]
    congr 1
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_subst' hu, PowerSeries.coeff_mk]
    have hfin :
        (∑ᶠ k : ℕ, PowerSeries.coeff k G • PowerSeries.coeff n (u ^ k)) =
          ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k G * PowerSeries.coeff n (u ^ k) := by
      simp_rw [smul_eq_mul]
      refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
      rw [Function.mem_support] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push Not at hge
      exact hk (by simp [hpow_gt k n (by omega)])
    rw [hfin, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff_G :
        PowerSeries.coeff k G = (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) := by
      simp [G, div_eq_mul_inv]
    simp only [hcoeff_G, u, mul_pow, ← map_pow PowerSeries.C z k, PowerSeries.coeff_C_mul]
    have hpow := coeff_inv_factorial_mul_degExp_sub_one_pow lam n k
    rw [PowerSeries.coeff_smul, smul_eq_mul] at hpow
    have hfac := algebraMap_inv_factorial_mul_factorial (R := R) k
    have hcoeff_pow :
        PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k) =
          (k.factorial : R) *
            (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingSecond lam n k) := by
      calc
        PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k)
            = (algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R)) *
                PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k) := by rw [hfac, one_mul]
        _ = (k.factorial : R) * (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
              PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k)) := by ring
        _ = (k.factorial : R) *
              (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingSecond lam n k) := by
              rw [← hpow]
    rw [hcoeff_pow]
    ring
  rw [hsubst_log, mul_left_comm]
  congr 1
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk,
    Finset.mul_sum]
  have hswap :
      (∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff m (PowerSeries.degExp lam x) *
          PowerSeries.coeff (n - m)
            (PowerSeries.mk fun r ↦
              algebraMap ℚ R (1 / (r.factorial : ℚ)) *
                ∑ k ∈ Finset.range (r + 1),
                  (-1 : R) ^ k * (z ^ (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) *
                    (k.factorial : R) * degStirlingSecond lam r k)) =
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff m (PowerSeries.degExp lam x) *
          (algebraMap ℚ R (1 / ((n - m).factorial : ℚ)) *
            ((-1 : R) ^ k * (z ^ (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) *
              (k.factorial : R) * degStirlingSecond lam (n - m) k)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hnm : n - m ≤ n := Nat.sub_le n m
    rw [PowerSeries.coeff_mk, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnm))
      fun k _ hknot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hknot
    simp [degStirlingSecond_eq_zero_of_lt lam hknot]
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hst := coeff_inv_factorial_mul_degExp_sub_one_pow_mul_degExp lam x n k
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hst
  have hst_sum :
      (∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff m (PowerSeries.degExp lam x) *
          (algebraMap ℚ R (1 / ((n - m).factorial : ℚ)) * degStirlingSecond lam (n - m) k)) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingPoly lam x n k := by
    have hrew :
        (∑ m ∈ Finset.range (n + 1),
          PowerSeries.coeff m (PowerSeries.degExp lam x) *
            (algebraMap ℚ R (1 / ((n - m).factorial : ℚ)) * degStirlingSecond lam (n - m) k)) =
        ∑ m ∈ Finset.range (n + 1),
          PowerSeries.coeff m (PowerSeries.degExp lam x) *
            PowerSeries.coeff (n - m)
              (algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := coeff_inv_factorial_mul_degExp_sub_one_pow lam (n - m) k
      rw [PowerSeries.coeff_smul, smul_eq_mul] at hm ⊢
      rw [hm]
    rw [hrew]
    simpa [Nat.succ_eq_add_one] using hst
  calc
    ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff m (PowerSeries.degExp lam x) *
          (algebraMap ℚ R (1 / ((n - m).factorial : ℚ)) *
            ((-1 : R) ^ k * (z ^ (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) *
              (k.factorial : R) * degStirlingSecond lam (n - m) k))
      = ((-1 : R) ^ k * (z ^ (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) *
          (k.factorial : R)) *
          ∑ m ∈ Finset.range (n + 1),
            PowerSeries.coeff m (PowerSeries.degExp lam x) *
              (algebraMap ℚ R (1 / ((n - m).factorial : ℚ)) * degStirlingSecond lam (n - m) k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    _ = _ := by
        rw [hst_sum]
        ring

/-- Formal power series logarithmic identity at $x = 0$ (`Eq. (18)`):
$$\log\bigl(1 + z(e_\lambda(t) - 1)\bigr) = (e_\lambda(t) - 1)
\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} S_{2, \lambda}(n, k) \frac{k!}{k+1} z^{k+1} (-1)^k\right)
\frac{t^n}{n!}.$$ -/
theorem degExp_zero_mul_subst_log_degExp_sub_one (lam z : R) :
    PowerSeries.subst (PowerSeries.C z * (PowerSeries.degExp lam 1 - 1)) (PowerSeries.log R) =
      (PowerSeries.degExp lam 1 - 1) *
        PowerSeries.mk fun n ↦
          algebraMap ℚ R (1 / (n.factorial : ℚ)) *
            ∑ k ∈ Finset.range (n + 1),
              (-1 : R) ^ k * (z ^ (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) *
                (k.factorial : R) * degStirlingSecond lam n k := by
  have h := degExp_mul_subst_log_degExp_sub_one lam (0 : R) z
  simp_rw [PowerSeries.degExp_zero_right, one_mul, ← degStirlingSecond_def] at h
  exact h

/-- Formal power series logarithmic identity at $x = r \in \mathbb{N}$ (`Eqs. (24), (27)`):
$$e_\lambda^r(t) \log\bigl(1 + z(e_\lambda(t) - 1)\bigr) = (e_\lambda(t) - 1)
\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} (-1)^k \frac{z^{k+1}}{k+1} k!\,
S_{2, \lambda}^{(r)}(n + r, k + r)\right) \frac{t^n}{n!}.$$ -/
theorem degExp_nat_mul_subst_log_degExp_sub_one (lam z : R) (r : ℕ) :
    PowerSeries.degExp lam (r : R) *
        PowerSeries.subst (PowerSeries.C z * (PowerSeries.degExp lam 1 - 1)) (PowerSeries.log R) =
      (PowerSeries.degExp lam 1 - 1) *
        PowerSeries.mk fun n ↦
          algebraMap ℚ R (1 / (n.factorial : ℚ)) *
            ∑ k ∈ Finset.range (n + 1),
              (-1 : R) ^ k * (z ^ (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) *
                (k.factorial : R) * degRStirlingSecond lam r (n + r) (k + r) := by
  have h := degExp_mul_subst_log_degExp_sub_one lam (r : R) z
  simp_rw [← degRStirlingSecond_add_add] at h
  exact h

end GeneratingSeries

/-! ### Real unit-interval integrals (`Eqs. (17), (27), (37)`) -/

section RealIntegrals

private lemma integral_range_poly (z : ℝ) (c : ℕ → ℝ) (m : ℕ) :
    (∫ y in (0 : ℝ)..z, ∑ k ∈ Finset.range m, c k * y ^ k) =
      ∑ k ∈ Finset.range m, c k * (z ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun y : ℝ ↦ ∑ k ∈ Finset.range m, c k * y ^ k).intervalIntegrable
          0 z)
        ((by fun_prop : Continuous fun y : ℝ ↦ c m * y ^ m).intervalIntegrable 0 z),
      ih, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
      sub_zero]
    push_cast
    ring

/-- Integral of $F_{n, \lambda}(-y \mid x)$ over $[0, z]$ (`Eq. (37)`):
$$\int_{0}^{z} F_{n, \lambda}(-y \mid x)\, dy =
\sum_{k=0}^{n} (-1)^k \frac{z^{k+1}}{k+1} k!\, S_{2, \lambda}(n, k \mid x).$$ -/
theorem integral_degFubiniPoly_neg (lam x z : ℝ) (n : ℕ) :
    (∫ y in (0 : ℝ)..z, degFubiniPoly lam (-y) x n) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (z ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (k.factorial : ℝ) *
          degStirlingPoly lam x n k := by
  have hrew :
      (fun y : ℝ ↦ degFubiniPoly lam (-y) x n) =
      fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * (k.factorial : ℝ) * degStirlingPoly lam x n k) * y ^ k := by
    ext y
    rw [degFubiniPoly_neg_eq_sum_degStirlingPoly]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hrew, integral_range_poly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Integral of $F_{n, \lambda}(-y \mid r)$ over $[0, x]$ (`Eq. (27)`):
$$\int_{0}^{x} F_{n, \lambda}(-y \mid r)\, dy =
\sum_{k=0}^{n} (-1)^k \frac{x^{k+1}}{k+1} k!\, S_{2, \lambda}^{(r)}(n + r, k + r).$$ -/
theorem integral_degFubiniPoly_neg_nat (lam x : ℝ) (r n : ℕ) :
    (∫ y in (0 : ℝ)..x, degFubiniPoly lam (-y) (r : ℝ) n) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (k.factorial : ℝ) *
          degRStirlingSecond lam r (n + r) (k + r) := by
  have h := integral_degFubiniPoly_neg lam (r : ℝ) x n
  simpa [degRStirlingSecond_add_add] using h

/-- Integral of $F_{n, \lambda}(-y)$ over $[0, x]$ (`Eq. (17)`):
$$\int_{0}^{x} F_{n, \lambda}(-y)\, dy =
\sum_{k=0}^{n} S_{2, \lambda}(n, k) (-1)^k \frac{k!}{k+1} x^{k+1}.$$ -/
theorem integral_degFubini_neg (lam x : ℝ) (n : ℕ) :
    (∫ y in (0 : ℝ)..x, degFubini lam (-y) n) =
      ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * (-1 : ℝ) ^ k *
          ((k.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)) * x ^ (k + 1) := by
  simp_rw [degFubini_def]
  rw [integral_degFubiniPoly_neg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← degStirlingSecond_def]
  ring

end RealIntegrals

/-- Concrete non-vacuity and separation witness on $\mathbb{Q}$ and $\mathbb{R}$ verifying explicit
values of `degFubiniPoly`, `degFubini`, and `integral_degFubiniPoly_neg`. -/
theorem exists_degFubini_witness :
    Nontrivial ℚ ∧ degFubini (2 : ℚ) 3 1 = 3 ∧ degFubini (2 : ℚ) 3 2 = 15 ∧
      degFubiniPoly (2 : ℚ) 3 5 1 = 8 ∧
      degFubiniPoly (2 : ℚ) 3 5 1 ≠ degFubini (2 : ℚ) 3 1 ∧
      (∫ y in (0 : ℝ)..(1 : ℝ), degFubiniPoly (2 : ℝ) (-y) 5 1) = 9 / 2 := by
  have hf1 : degFubini (2 : ℚ) 3 1 = 3 := by
    simp [degFubini_eq_sum, degStirlingSecond_eq_inv_factorial_mul_sum, Finset.sum_range_succ,
      degenerateDescFactorial_def]
  have hf2 : degFubini (2 : ℚ) 3 2 = 15 := by
    simp [degFubini_eq_sum, degStirlingSecond_eq_inv_factorial_mul_sum, Finset.sum_range_succ,
      degenerateDescFactorial_def]
    norm_num
  have hfp1 : degFubiniPoly (2 : ℚ) 3 5 1 = 8 := by
    simp [degFubiniPoly_eq_sum_degStirlingPoly, degStirlingPoly_eq_inv_factorial_mul_sum,
      Finset.sum_range_succ, degenerateDescFactorial_def]
    norm_num
  refine ⟨inferInstance, hf1, hf2, hfp1, ?_, ?_⟩
  · norm_num [hfp1, hf1]
  · rw [integral_degFubiniPoly_neg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      degStirlingPoly_eq_inv_factorial_mul_sum, degenerateDescFactorial_def]
    norm_num

end Papers.arxiv_2202_04819
