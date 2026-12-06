module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luchen Shi, Will McCance, Hongjie Zeng,
   "Enumeration of Random Walk Positions in $L_1$-norm ball in $\mathbb{Z}^d$",
   arXiv:2210.00408, https://arxiv.org/abs/2210.00408v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Function and Polynomial Representation for Lattice Walk Positions

This module formalizes Sections 3 and 5 (generating-function and polynomial coefficient parts) of
Shi, McCance, and Zeng, "Enumeration of Random Walk Positions in $L_1$-norm ball in $\mathbb{Z}^d$"
(`arXiv:2210.00408`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_00408.seqGenFun`: the rational formal power series generating a sequence
  `a d n` in `n`.
* `Papers.arxiv_2210_00408.seqGenFun_eq`: closed-form rational generating function
  $(1 + x)^{d-1} (1 - x)^{-(d+1)}$ for sequences satisfying the walk-ball recurrence.
* `Papers.arxiv_2210_00408.coeff_inv_one_sub_X_pow`: negative binomial expansion
  $[x^n] (1 - x)^{-(d+1)} = \binom{d + n}{d}$.
* `Papers.arxiv_2210_00408.seq_eq_sum_choose`: closed-form binomial sum
  $a(d, n) = \sum_{k=0}^{d-1} \binom{d-1}{k} \binom{d+n-k}{d}$.
* `Papers.arxiv_2210_00408.walkPosPoly`: the degree-$d$ rational polynomial evaluating to
  $a(d, n)$ at nonnegative integers $n$.
* `Papers.arxiv_2210_00408.sum_mul_choose`, `Papers.arxiv_2210_00408.sum_sq_mul_choose`,
  `Papers.arxiv_2210_00408.sum_strictPairs_add`,
  `Papers.arxiv_2210_00408.sum_strictPairs_mul`: the combinatorial identities used to extract
  the top three coefficients of `walkPosPoly`.
* `Papers.arxiv_2210_00408.coeff_top_walkPosPoly`,
  `Papers.arxiv_2210_00408.coeff_sub_one_walkPosPoly`,
  `Papers.arxiv_2210_00408.coeff_sub_two_walkPosPoly`,
  `Papers.arxiv_2210_00408.coeff_sub_walkPosPoly`: explicit formulas for the leading and
  subleading coefficients of `walkPosPoly d`, along with the index-shift and recursive elementary
  symmetric sum identities.
* `Papers.arxiv_2210_00408.walkCoeffClosedForm`,
  `Papers.arxiv_2210_00408.coeff_sub_walkPosPoly_eq_walkCoeffClosedForm`: explicit
  $\min(j + 1, d)$-term closed-form formula for $c(d, d - j)$ in terms of unsigned Stirling
  numbers of the first kind `Nat.stirlingFirst`.

## Source correspondence

* Section 3 (generating functions and binomial expansion): `seqGenFun`, `seqGenFun_one_eq_inv`,
  `one_sub_X_mul_seqGenFun_succ`, `one_sub_X_pow_mul_seqGenFun`, `seqGenFun_eq`,
  `coeff_inv_one_sub_X_pow`, `seq_eq_sum_choose`.
* Section 5 (polynomial representation, top coefficients, and symmetric sums): `walkPosPoly`,
  `eval_natCast_walkPosPoly`, `coeff_top_walkPosPoly`, `natDegree_walkPosPoly`,
  `coeff_sub_one_walkPosPoly`, `sum_mul_choose`, `sum_sq_mul_choose`, `sum_strictPairs_add`,
  `sum_strictPairs_mul`, `coeff_sub_two_walkPosPoly`, `coeff_sub_walkPosPoly`,
  `sum_powersetCard_Icc_sub`, `sum_powersetCard_Icc_succ`, `walkPosPoly_eq_sum_ascProd`,
  `walkCoeffClosedForm`, `coeff_sub_walkPosPoly_eq_walkCoeffClosedForm`.

## Formalization Notes

None for the results formalized in this file.
-/

public section

namespace Papers.arxiv_2210_00408

open Finset Nat

private theorem coeff_one_sub_X_mul (φ : PowerSeries ℚ) :
    (PowerSeries.coeff 0 ((1 - PowerSeries.X) * φ) = PowerSeries.coeff 0 φ) ∧
      (∀ n : ℕ, PowerSeries.coeff (n + 1) ((1 - PowerSeries.X) * φ) =
        PowerSeries.coeff (n + 1) φ - PowerSeries.coeff n φ) := by
  constructor
  · simp [sub_mul]
  · intro n
    simp [sub_mul]

private theorem coeff_one_add_X_mul (φ : PowerSeries ℚ) :
    (PowerSeries.coeff 0 ((1 + PowerSeries.X) * φ) = PowerSeries.coeff 0 φ) ∧
      (∀ n : ℕ, PowerSeries.coeff (n + 1) ((1 + PowerSeries.X) * φ) =
        PowerSeries.coeff (n + 1) φ + PowerSeries.coeff n φ) := by
  constructor
  · simp [add_mul]
  · intro n
    simp [add_mul]

private theorem constantCoeff_one_sub_X_pow (m : ℕ) :
    PowerSeries.constantCoeff ((1 - PowerSeries.X : PowerSeries ℚ) ^ m) = 1 := by
  simp

private def negBinomSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ((d + n).choose d : ℚ)

private theorem one_sub_X_mul_negBinomSeries_zero :
    (1 - PowerSeries.X) * negBinomSeries 0 = 1 := by
  ext n
  cases n with
  | zero =>
    simp [negBinomSeries, (coeff_one_sub_X_mul _).1]
  | succ n =>
    simp [negBinomSeries, (coeff_one_sub_X_mul _).2]

private theorem one_sub_X_mul_negBinomSeries_succ (d : ℕ) :
    (1 - PowerSeries.X) * negBinomSeries (d + 1) = negBinomSeries d := by
  ext n
  cases n with
  | zero =>
    simp [negBinomSeries, (coeff_one_sub_X_mul _).1]
  | succ n =>
    rw [(coeff_one_sub_X_mul _).2]
    simp only [negBinomSeries, PowerSeries.coeff_mk]
    have hchoose : (d + 1 + (n + 1)).choose (d + 1) =
        (d + (n + 1)).choose d + (d + 1 + n).choose (d + 1) := by
      have h := Nat.choose_succ_succ (d + n + 1) d
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at h
      have h1 : d + n + 1 + 1 = d + 1 + (n + 1) := by omega
      have h2 : d + n + 1 = d + (n + 1) := by omega
      have h3 : d + (n + 1) = d + 1 + n := by omega
      rw [h1, h2] at h
      rw [h, h3]
    have hcast : ((d + 1 + (n + 1)).choose (d + 1) : ℚ) =
        ((d + (n + 1)).choose d : ℚ) + ((d + 1 + n).choose (d + 1) : ℚ) := by
      exact_mod_cast hchoose
    linarith

private theorem one_sub_X_pow_mul_negBinomSeries (d : ℕ) :
    (1 - PowerSeries.X) ^ (d + 1) * negBinomSeries d = 1 := by
  induction d with
  | zero =>
    simpa using one_sub_X_mul_negBinomSeries_zero
  | succ d ih =>
    calc
      (1 - PowerSeries.X) ^ (d + 2) * negBinomSeries (d + 1)
        = (1 - PowerSeries.X) ^ (d + 1) * ((1 - PowerSeries.X) * negBinomSeries (d + 1)) := by
          ring
      _ = (1 - PowerSeries.X) ^ (d + 1) * negBinomSeries d := by
          rw [one_sub_X_mul_negBinomSeries_succ]
      _ = 1 := ih

/-- The generating function $\sum_{n=0}^{\infty} a(d, n) x^n$ as a formal power series over
$\mathbb{Q}$. -/
def seqGenFun (a : ℕ → ℕ → ℕ) (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (a d n : ℚ)

/-- Definitional equation for `seqGenFun`. -/
theorem seqGenFun_def (a : ℕ → ℕ → ℕ) (d : ℕ) :
    seqGenFun a d = PowerSeries.mk fun n ↦ (a d n : ℚ) :=
  (rfl)

/-- The $n$th coefficient of `seqGenFun a d` is `a d n`. -/
@[simp]
theorem coeff_seqGenFun (a : ℕ → ℕ → ℕ) (d n : ℕ) :
    PowerSeries.coeff n (seqGenFun a d) = (a d n : ℚ) :=
  PowerSeries.coeff_mk n _

/-- Base generating-function identity $(1 - x)^2 g^1(x) = 1$ when $a(1, n) = n + 1$. -/
theorem one_sub_X_sq_mul_seqGenFun_one {a : ℕ → ℕ → ℕ} (h1 : ∀ n, a 1 n = n + 1) :
    (1 - PowerSeries.X) ^ 2 * seqGenFun a 1 = 1 := by
  have hstep : (1 - PowerSeries.X) * seqGenFun a 1 = negBinomSeries 0 := by
    ext n
    cases n with
    | zero =>
      simp [negBinomSeries, (coeff_one_sub_X_mul _).1, h1 0]
    | succ n =>
      rw [(coeff_one_sub_X_mul _).2]
      simp [negBinomSeries, h1 n, h1 (n + 1)]
  calc
    (1 - PowerSeries.X) ^ 2 * seqGenFun a 1
      = (1 - PowerSeries.X) * ((1 - PowerSeries.X) * seqGenFun a 1) := by ring
    _ = (1 - PowerSeries.X) * negBinomSeries 0 := by rw [hstep]
    _ = 1 := one_sub_X_mul_negBinomSeries_zero

/-- Explicit inverse form $g^1(x) = ((1 - x)^2)^{-1}$ when $a(1, n) = n + 1$. -/
theorem seqGenFun_one_eq_inv {a : ℕ → ℕ → ℕ} (h1 : ∀ n, a 1 n = n + 1) :
    seqGenFun a 1 = ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [constantCoeff_one_sub_X_pow])]
  rw [mul_comm]
  exact one_sub_X_sq_mul_seqGenFun_one h1

/-- Recurrence step $(1 - x) g^{d+1}(x) = (1 + x) g^d(x)$ for generating functions. -/
theorem one_sub_X_mul_seqGenFun_succ {a : ℕ → ℕ → ℕ} {d : ℕ}
    (hrec : ∀ n, a (d + 1) n = a d n + 2 * ∑ k ∈ Finset.range n, a d k) :
    (1 - PowerSeries.X) * seqGenFun a (d + 1) = (1 + PowerSeries.X) * seqGenFun a d := by
  ext n
  cases n with
  | zero =>
    rw [(coeff_one_sub_X_mul _).1, (coeff_one_add_X_mul _).1]
    simp [hrec 0]
  | succ n =>
    rw [(coeff_one_sub_X_mul _).2, (coeff_one_add_X_mul _).2]
    simp only [coeff_seqGenFun]
    have hn1 : a (d + 1) (n + 1) = a d (n + 1) + 2 * (∑ k ∈ Finset.range n, a d k + a d n) := by
      rw [hrec (n + 1), Finset.sum_range_succ]
    have hn : a (d + 1) n = a d n + 2 * ∑ k ∈ Finset.range n, a d k := hrec n
    push_cast [hn1, hn]
    ring

/-- Polynomial-factor identity $(1 - x)^{d+1} g^d(x) = (1 + x)^{d-1}$ for all $d \ge 1$. -/
theorem one_sub_X_pow_mul_seqGenFun {a : ℕ → ℕ → ℕ} (h1 : ∀ n, a 1 n = n + 1)
    (hrec : ∀ d ≥ 1, ∀ n, a (d + 1) n = a d n + 2 * ∑ k ∈ Finset.range n, a d k)
    {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X) ^ (d + 1) * seqGenFun a d = (1 + PowerSeries.X) ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base =>
    simpa using one_sub_X_sq_mul_seqGenFun_one h1
  | succ d hd ih =>
    calc
      (1 - PowerSeries.X) ^ (d + 2) * seqGenFun a (d + 1)
        = (1 - PowerSeries.X) ^ (d + 1) * ((1 - PowerSeries.X) * seqGenFun a (d + 1)) := by ring
      _ = (1 - PowerSeries.X) ^ (d + 1) * ((1 + PowerSeries.X) * seqGenFun a d) := by
          rw [one_sub_X_mul_seqGenFun_succ (hrec d hd)]
      _ = (1 + PowerSeries.X) * ((1 - PowerSeries.X) ^ (d + 1) * seqGenFun a d) := by ring
      _ = (1 + PowerSeries.X) * (1 + PowerSeries.X) ^ (d - 1) := by rw [ih]
      _ = (1 + PowerSeries.X) ^ d := by
          have hd' : d - 1 + 1 = d := Nat.sub_add_cancel hd
          conv_rhs => rw [← hd']
          ring

/-- Rational generating function formula $g^d(x) = (1 + x)^{d-1} (1 - x)^{-(d+1)}$ for
$d \ge 1$. -/
theorem seqGenFun_eq {a : ℕ → ℕ → ℕ} (h1 : ∀ n, a 1 n = n + 1)
    (hrec : ∀ d ≥ 1, ∀ n, a (d + 1) n = a d n + 2 * ∑ k ∈ Finset.range n, a d k)
    {d : ℕ} (hd : 1 ≤ d) :
    seqGenFun a d =
      (1 + PowerSeries.X) ^ (d - 1) * ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [constantCoeff_one_sub_X_pow])]
  rw [mul_comm]
  exact one_sub_X_pow_mul_seqGenFun h1 hrec hd

/-- Negative binomial power series expansion: the $x^n$ coefficient of $(1 - x)^{-(d+1)}$ is
$\binom{d + n}{d}$. -/
theorem coeff_inv_one_sub_X_pow (d n : ℕ) :
    PowerSeries.coeff n (((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹) =
      ((d + n).choose d : ℚ) := by
  have hinv : negBinomSeries d = ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [constantCoeff_one_sub_X_pow])]
    rw [mul_comm]
    exact one_sub_X_pow_mul_negBinomSeries d
  rw [← hinv, negBinomSeries, PowerSeries.coeff_mk]

private theorem coeff_one_add_X_pow (m k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries ℚ) ^ m) = (m.choose k : ℚ) := by
  rw [add_comm 1 PowerSeries.X, add_pow]
  simp only [one_pow, map_sum]
  have hterm : ∀ i : ℕ,
      PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℚ) ^ i * 1 * (m.choose i : PowerSeries ℚ)) =
        if i = k then (m.choose k : ℚ) else 0 := by
    intro i
    rw [mul_one, PowerSeries.coeff_mul_natCast, PowerSeries.coeff_X_pow]
    split_ifs with h1 h2 h2
    · subst h2; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  by_cases hk : k < m + 1
  · rw [Finset.sum_eq_single k]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    · intro i _ hik
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hik
    · intro hk'
      exact absurd (Finset.mem_range.mpr hk) hk'
  · rw [Finset.sum_eq_zero]
    · have hgt : m < k := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    · intro i hi
      have him : i < m + 1 := Finset.mem_range.mp hi
      have hne : i ≠ k := by omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Closed-form binomial sum $a(d, n) = \sum_{k=0}^{d-1} \binom{d-1}{k} \binom{d+n-k}{d}$
for $d \ge 1$. -/
theorem seq_eq_sum_choose {a : ℕ → ℕ → ℕ} (h1 : ∀ n, a 1 n = n + 1)
    (hrec : ∀ d ≥ 1, ∀ n, a (d + 1) n = a d n + 2 * ∑ k ∈ Finset.range n, a d k)
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    a d n = ∑ k ∈ Finset.range d, (d - 1).choose k * (d + n - k).choose d := by
  apply Nat.cast_injective (R := ℚ)
  rw [← coeff_seqGenFun a d n, seqGenFun_eq h1 hrec hd, PowerSeries.coeff_mul]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i ((1 + PowerSeries.X : PowerSeries ℚ) ^ (d - 1)) *
      PowerSeries.coeff j (((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹))]
  simp_rw [coeff_one_add_X_pow, coeff_inv_one_sub_X_pow]
  push_cast
  have hsub1 : Finset.range (n + 1) ⊆ Finset.range (max (n + 1) d) :=
    Finset.range_mono (le_max_left _ _)
  have hsub2 : Finset.range d ⊆ Finset.range (max (n + 1) d) :=
    Finset.range_mono (le_max_right _ _)
  have h1' : ∑ k ∈ Finset.range (n + 1),
      ((d - 1).choose k : ℚ) * ((d + (n - k)).choose d : ℚ) =
      ∑ k ∈ Finset.range (max (n + 1) d),
        ((d - 1).choose k : ℚ) * ((d + n - k).choose d : ℚ) := by
    refine Finset.sum_subset_zero_on_sdiff hsub1 ?_ ?_
    · intro k hk
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      have hkgt : n < k := by omega
      have hlt : d + n - k < d := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show d + (n - k) = d + n - k by omega]
  have h2' : ∑ k ∈ Finset.range d,
      ((d - 1).choose k : ℚ) * ((d + n - k).choose d : ℚ) =
      ∑ k ∈ Finset.range (max (n + 1) d),
        ((d - 1).choose k : ℚ) * ((d + n - k).choose d : ℚ) := by
    rw [Finset.sum_subset hsub2]
    intro k _ hkd
    have hkge : d ≤ k := by
      rw [Finset.mem_range] at hkd
      omega
    have hlt : d - 1 < k := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  exact h1'.trans h2'.symm

/-- The degree-$d$ rational polynomial evaluating to $\sum_{k=0}^{d-1} \binom{d-1}{k}
\binom{d+n-k}{d}$ at every nonnegative integer $n$. -/
noncomputable def walkPosPoly (d : ℕ) : Polynomial ℚ :=
  ((1 : ℚ) / (d ! : ℚ)) • ∑ k ∈ Finset.range d,
    ((d - 1).choose k : ℚ) • ∏ i ∈ Finset.Icc 1 d, (Polynomial.X - Polynomial.C ((k : ℚ) - i))

/-- Definitional equation for `walkPosPoly`. -/
theorem walkPosPoly_def (d : ℕ) :
    walkPosPoly d = ((1 : ℚ) / (d ! : ℚ)) • ∑ k ∈ Finset.range d,
      ((d - 1).choose k : ℚ) •
        ∏ i ∈ Finset.Icc 1 d, (Polynomial.X - Polynomial.C ((k : ℚ) - i)) :=
  (rfl)

/-- Evaluating `walkPosPoly d` at a natural number $n$ recovers the binomial sum formula. -/
theorem eval_natCast_walkPosPoly {d : ℕ} (n : ℕ) :
    (walkPosPoly d).eval (n : ℚ) =
      (∑ k ∈ Finset.range d, (d - 1).choose k * (d + n - k).choose d : ℚ) := by
  rw [walkPosPoly_def]
  simp only [Polynomial.eval_smul, Polynomial.eval_finsetSum, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k < d := Finset.mem_range.mp hk
  have hprod : ∏ i ∈ Finset.Icc 1 d, ((n : ℚ) - ((k : ℚ) - i)) =
      (d ! : ℚ) * ((d + n - k).choose d : ℚ) := by
    by_cases hnk : n < k
    · have hmem : k - n ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hzero : ∏ i ∈ Finset.Icc 1 d, ((n : ℚ) - ((k : ℚ) - i)) = 0 := by
        refine Finset.prod_eq_zero hmem ?_
        have hle : n ≤ k := le_of_lt hnk
        rw [Nat.cast_sub hle]
        ring
      have hlt : d + n - k < d := by omega
      rw [hzero, Nat.choose_eq_zero_of_lt hlt]
      simp
    · have hkn : k ≤ n := not_lt.mp hnk
      have hcast : ∏ i ∈ Finset.Icc 1 d, ((n : ℚ) - ((k : ℚ) - i)) =
          ((∏ i ∈ Finset.Icc 1 d, (n - k + i) : ℕ) : ℚ) := by
        push_cast
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_sub hkn]
        ring
      rw [hcast]
      have hbij : ∏ i ∈ Finset.Icc 1 d, (n - k + i) = ∏ j ∈ Finset.range d, (d + n - k - j) := by
        refine Finset.prod_bij (fun i _ ↦ d - i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_Icc] at hi₁ hi₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨d - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          rw [Finset.mem_Icc] at hi
          omega
      rw [hbij, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul]
  rw [hprod]
  have hfac : (d ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  field_simp [hfac]

/-- For $d \ge 1$, `a d n` equals the evaluation of `walkPosPoly d` at $n$. -/
theorem seq_eq_eval_walkPosPoly {a : ℕ → ℕ → ℕ} (h1 : ∀ n, a 1 n = n + 1)
    (hrec : ∀ d ≥ 1, ∀ n, a (d + 1) n = a d n + 2 * ∑ k ∈ Finset.range n, a d k)
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (a d n : ℚ) = (walkPosPoly d).eval (n : ℚ) := by
  rw [eval_natCast_walkPosPoly n, seq_eq_sum_choose h1 hrec hd n]
  push_cast
  rfl

/-- The leading coefficient $c(d, d)$ of `walkPosPoly d` is $2^{d-1} / d!$. -/
theorem coeff_top_walkPosPoly {d : ℕ} (hd : 1 ≤ d) :
    (walkPosPoly d).coeff d = (2 : ℚ) ^ (d - 1) / (d ! : ℚ) := by
  rw [walkPosPoly_def]
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff, smul_eq_mul]
  have hmonic : ∀ k : ℕ,
      Polynomial.Monic (∏ i ∈ Finset.Icc 1 d, (Polynomial.X - Polynomial.C ((k : ℚ) - i))) :=
    fun k ↦ Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : ∀ k : ℕ,
      (∏ i ∈ Finset.Icc 1 d, (Polynomial.X - Polynomial.C ((k : ℚ) - i))).natDegree = d := by
    intro k
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      smul_eq_mul, mul_one]
  have hcoeff : ∀ k : ℕ,
      (∏ i ∈ Finset.Icc 1 d, (Polynomial.X - Polynomial.C ((k : ℚ) - i))).coeff d = 1 := by
    intro k
    have hm := hmonic k
    have hlc := hm.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg k] at hlc
  simp_rw [hcoeff, mul_one]
  have hsum : (∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ)) = (2 : ℚ) ^ (d - 1) := by
    have hnat : ∑ k ∈ Finset.range (d - 1 + 1), (d - 1).choose k = 2 ^ (d - 1) :=
      Nat.sum_range_choose (d - 1)
    rw [Nat.sub_add_cancel hd] at hnat
    exact_mod_cast hnat
  rw [hsum]
  ring

/-- For $d \ge 1$, the polynomial `walkPosPoly d` has degree $d$. -/
theorem natDegree_walkPosPoly {d : ℕ} (hd : 1 ≤ d) : (walkPosPoly d).natDegree = d := by
  apply le_antisymm
  · rw [walkPosPoly_def]
    refine (Polynomial.natDegree_smul_le ((1 : ℚ) / (d ! : ℚ)) _).trans ?_
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k _ ↦ ?_
    refine (Polynomial.natDegree_smul_le (((d - 1).choose k : ℚ)) _).trans ?_
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      smul_eq_mul, mul_one, le_refl]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_top_walkPosPoly hd]
    exact div_ne_zero (pow_ne_zero _ two_ne_zero)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))

/-- Weighted binomial sum $\sum_{k=1}^n k \binom{n}{k} = n 2^{n-1}$. -/
theorem sum_mul_choose (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * (n.choose k : ℚ) = (n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    simp
  | succ m =>
    have hnat : ∑ k ∈ Finset.Icc 1 (m + 1), k * (m + 1).choose k = (m + 1) * 2 ^ m := by
      have h0 := Nat.sum_range_mul_choose (m + 1)
      rw [Finset.sum_range_succ', Nat.zero_mul, add_zero] at h0
      have hbij : ∑ k ∈ Finset.Icc 1 (m + 1), k * (m + 1).choose k =
          ∑ x ∈ Finset.range (m + 1), (x + 1) * (m + 1).choose (x + 1) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro x hx
          rw [Finset.mem_range] at hx
          refine ⟨x + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Nat.sub_add_cancel hk.1]
      rw [hbij, h0]
      simp
    have hq : ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ) * ((m + 1).choose k : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ m := by
      exact_mod_cast hnat
    rw [hq, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast]

/-- Second-moment binomial sum $\sum_{k=1}^n k^2 \binom{n}{k} = n(n+1) 2^{n-2}$. -/
theorem sum_sq_mul_choose (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ 2 * (n.choose k : ℚ) =
      (n : ℚ) * (n + 1) * (2 : ℚ) ^ ((n : ℤ) - 2) := by
  rcases n with _ | _ | m
  · simp
  · simp
    norm_num
  · have hnat : ∑ k ∈ Finset.Icc 1 (m + 2), k ^ 2 * (m + 2).choose k =
        (m + 2) * (m + 3) * 2 ^ m := by
      have hterm : ∀ k ∈ Finset.Icc 1 (m + 2),
          k ^ 2 * (m + 2).choose k =
            (m + 2) * ((k - 1) * (m + 1).choose (k - 1) + (m + 1).choose (k - 1)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk.1).symm⟩
        have hch : (k' + 1) * (m + 2).choose (k' + 1) = (m + 2) * (m + 1).choose k' := by
          have h := Nat.add_one_mul_choose_eq (m + 1) k'
          linarith
        calc
          (k' + 1) ^ 2 * (m + 2).choose (k' + 1)
            = (k' + 1) * ((k' + 1) * (m + 2).choose (k' + 1)) := by ring
          _ = (k' + 1) * ((m + 2) * (m + 1).choose k') := by rw [hch]
          _ = (m + 2) * (k' * (m + 1).choose k' + (m + 1).choose k') := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hshift1 : ∑ k ∈ Finset.Icc 1 (m + 2), (k - 1) * (m + 1).choose (k - 1) =
          ∑ j ∈ Finset.range (m + 2), j * (m + 1).choose j := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      have hshift2 : ∑ k ∈ Finset.Icc 1 (m + 2), (m + 1).choose (k - 1) =
          ∑ j ∈ Finset.range (m + 2), (m + 1).choose j := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift1, hshift2, Nat.sum_range_mul_choose (m + 1), Nat.sum_range_choose (m + 1)]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      ring
    have hq : ∑ k ∈ Finset.Icc 1 (m + 2), (k : ℚ) ^ 2 * ((m + 2).choose k : ℚ) =
        ((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) + 1) * (2 : ℚ) ^ m := by
      have hq0 : (∑ k ∈ Finset.Icc 1 (m + 2), (k : ℚ) ^ 2 * ((m + 2).choose k : ℚ)) =
          (((m + 2) * (m + 3) * 2 ^ m : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [hq0]
      push_cast
      ring
    rw [hq, show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, zpow_natCast]

private theorem sum_Icc_one_nat (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℚ) = (n : ℚ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Finset.insert_right_Ico (by omega : 1 ≤ n + 1),
      Finset.sum_insert Finset.right_notMem_Ico, Finset.Ico_add_one_right_eq_Icc, ih]
    push_cast
    ring

private theorem sum_strictPairs_insert {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ × ℕ → R) :
    ∑ p ∈ (Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1)).filter (fun p ↦ p.1 < p.2), f p =
      (∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2), f p) +
        ∑ i ∈ Finset.Icc 1 n, f (i, n + 1) := by
  let S (m : ℕ) := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p ↦ p.1 < p.2)
  let E := (Finset.Icc 1 n).image (fun i ↦ (i, n + 1))
  have hdisj : Disjoint (S n) E := by
    rw [Finset.disjoint_left]
    intro p hpS hpE
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpS
    rw [Finset.mem_image] at hpE
    rcases hpE with ⟨i, _, rfl⟩
    omega
  have hunion : S (n + 1) = S n ∪ E := by
    ext ⟨a, b⟩
    simp only [S, E, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hab⟩
      rcases Nat.lt_or_eq_of_le hb2 with hlt | rfl
      · left; exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, hab⟩
      · right; exact ⟨a, ⟨ha1, by omega⟩, rfl⟩
    · rintro (⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hab⟩ | ⟨i, ⟨hi1, hi2⟩, heq⟩)
      · exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, hab⟩
      · cases heq
        exact ⟨⟨⟨hi1, by omega⟩, ⟨by omega, le_rfl⟩⟩, by omega⟩
  change ∑ p ∈ S (n + 1), f p = (∑ p ∈ S n, f p) + ∑ i ∈ Finset.Icc 1 n, f (i, n + 1)
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image]
  intro i₁ _ i₂ _ heq
  exact (Prod.mk.inj heq).1

/-- Sum of $i + j$ over strict pairs $1 \le i < j \le n$. -/
theorem sum_strictPairs_add (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2),
      ((p.1 : ℚ) + p.2) = (n : ℚ) * (n + 1) * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_strictPairs_insert, ih]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, sum_Icc_one_nat]
    push_cast
    ring

/-- Sum of $ij$ over strict pairs $1 \le i < j \le n$. -/
theorem sum_strictPairs_mul (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2),
      ((p.1 : ℚ) * p.2) = (n : ℚ) * (n + 1) * (3 * n + 2) * (n - 1) / 24 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_strictPairs_insert, ih]
    have hmul : ∑ i ∈ Finset.Icc 1 n, ((i : ℚ) * ((n + 1 : ℕ) : ℚ)) =
        (∑ i ∈ Finset.Icc 1 n, (i : ℚ)) * ((n + 1 : ℕ) : ℚ) :=
      (Finset.sum_mul (Finset.Icc 1 n) (fun i ↦ (i : ℚ)) ((n + 1 : ℕ) : ℚ)).symm
    dsimp only
    rw [hmul, sum_Icc_one_nat]
    push_cast
    ring

/-- General formula for the coefficient of $x^{d-j}$ in `walkPosPoly d` in terms of elementary
symmetric sums of $(k - i)$. -/
theorem coeff_sub_walkPosPoly {d j : ℕ} (hj : j ≤ d) :
    (walkPosPoly d).coeff (d - j) =
      ((1 : ℚ) / (d ! : ℚ)) * ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) * (-1) ^ j *
        ∑ s ∈ Finset.powersetCard j (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i) := by
  rw [walkPosPoly_def]
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : ∏ i ∈ Finset.Icc 1 d, (Polynomial.X - Polynomial.C ((k : ℚ) - i)) =
      ∏ i ∈ Finset.Icc 1 d, (Polynomial.X + Polynomial.C (-((k : ℚ) - i))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sub_eq_add_neg, map_neg]
  rw [hprod]
  have hcard : d - j ≤ #(Finset.Icc 1 d) := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    omega
  rw [Finset.prod_X_add_C_coeff (Finset.Icc 1 d) (fun i ↦ -((k : ℚ) - i)) hcard]
  have hdiff : #(Finset.Icc 1 d) - (d - j) = j := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    omega
  rw [hdiff]
  have hneg : ∑ s ∈ Finset.powersetCard j (Finset.Icc 1 d), ∏ i ∈ s, (-((k : ℚ) - i)) =
      (-1) ^ j * ∑ s ∈ Finset.powersetCard j (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_powersetCard] at hs
    rw [Finset.prod_neg, hs.2]
  rw [hneg]
  ring

/-- The subleading coefficient $c(d, d-1)$ of `walkPosPoly d` is $2^{d-1} / (d-1)!$. -/
theorem coeff_sub_one_walkPosPoly {d : ℕ} (hd : 1 ≤ d) :
    (walkPosPoly d).coeff (d - 1) = (2 : ℚ) ^ (d - 1) / ((d - 1)! : ℚ) := by
  rw [coeff_sub_walkPosPoly hd]
  have hpow1 : ∀ k : ℕ, ∑ s ∈ Finset.powersetCard 1 (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i) =
      ∑ i ∈ Finset.Icc 1 d, ((k : ℚ) - i) := by
    intro k
    rw [Finset.powersetCard_one, Finset.sum_map]
    simp
  simp_rw [hpow1, pow_one, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, sum_Icc_one_nat]
  have hsum0 : ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) = (2 : ℚ) ^ (d - 1) := by
    have hnat : ∑ k ∈ Finset.range (d - 1 + 1), (d - 1).choose k = 2 ^ (d - 1) :=
      Nat.sum_range_choose (d - 1)
    rw [Nat.sub_add_cancel hd] at hnat
    exact_mod_cast hnat
  have hsum1 : ∑ k ∈ Finset.range d, (k : ℚ) * ((d - 1).choose k : ℚ) =
      ((d - 1 : ℕ) : ℚ) * (2 : ℚ) ^ ((d - 1 : ℕ) - (1 : ℤ)) := by
    have hmul := sum_mul_choose (d - 1)
    have hsplit : ∑ k ∈ Finset.range d, (k : ℚ) * ((d - 1).choose k : ℚ) =
        ∑ k ∈ Finset.Icc 1 (d - 1), (k : ℚ) * ((d - 1).choose k : ℚ) := by
      have hd1 : d = d - 1 + 1 := (Nat.sub_add_cancel hd).symm
      conv_lhs => rw [hd1, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_bij (fun x _ ↦ x + 1) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_range] at hx
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro x₁ _ x₂ _ heq; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hsplit, hmul]
  have hmain : ∑ k ∈ Finset.range d,
      ((d - 1).choose k : ℚ) * (-1) * ((d : ℚ) * (k : ℚ) - (d : ℚ) * (d + 1) / 2) =
      (d : ℚ) * (2 : ℚ) ^ (d - 1) := by
    have hre : ∑ k ∈ Finset.range d,
        ((d - 1).choose k : ℚ) * (-1) * ((d : ℚ) * (k : ℚ) - (d : ℚ) * (d + 1) / 2) =
        ((d : ℚ) * (d + 1) / 2) * ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) -
          (d : ℚ) * ∑ k ∈ Finset.range d, (k : ℚ) * ((d - 1).choose k : ℚ) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hre, hsum0, hsum1]
    rcases d with _ | _ | m
    · omega
    · simp
    · rw [show ((m + 2 - 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast]
      have hpow : (2 : ℚ) ^ (m + 2 - 1) = 2 * (2 : ℚ) ^ m := by
        rw [show m + 2 - 1 = m + 1 by omega, pow_succ]
        ring
      rw [hpow]
      push_cast [show 1 ≤ m + 2 - 1 by omega]
      ring
  rw [hmain]
  have hfac : (d ! : ℚ) = (d : ℚ) * ((d - 1)! : ℚ) := by
    have hnat : d ! = d * (d - 1)! := (Nat.mul_factorial_pred (Nat.ne_of_gt hd)).symm
    exact_mod_cast hnat
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hfac0 : ((d - 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]
  field_simp [hd0, hfac0]

private theorem sum_powersetCard_two_Icc {R : Type*} [CommMonoid R] {M : Type*} [AddCommMonoid M]
    (d : ℕ) (f : ℕ → R) (g : R → M) :
    ∑ s ∈ Finset.powersetCard 2 (Finset.Icc 1 d), g (∏ i ∈ s, f i) =
      ∑ p ∈ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p ↦ p.1 < p.2),
        g (f p.1 * f p.2) := by
  let minPair : Finset ℕ → ℕ × ℕ := fun s ↦
    if h1 : s.Nonempty then
      let i := s.min' h1
      if h2 : (s.erase i).Nonempty then (i, (s.erase i).min' h2) else (0, 0)
    else (0, 0)
  refine Finset.sum_nbij' minPair (fun p ↦ {p.1, p.2}) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let i := s.min' hne
    have hi_mem : i ∈ s := Finset.min'_mem s hne
    have hne2 : (s.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi_mem, hcard]; decide)
    let j := (s.erase i).min' hne2
    have hmp : minPair s = (i, j) := by
      simp [minPair, hne, i, hne2, j]
    rw [hmp]
    have hj_mem_er : j ∈ s.erase i := Finset.min'_mem (s.erase i) hne2
    have hj_mem : j ∈ s := (Finset.mem_erase.mp hj_mem_er).2
    have hij_ne : i ≠ j := (Finset.mem_erase.mp hj_mem_er).1.symm
    have hij_le : i ≤ j := Finset.min'_le s j hj_mem
    have hij_lt : i < j := lt_of_le_of_ne hij_le hij_ne
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub hi_mem, hsub hj_mem⟩, hij_lt⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> tauto
    · exact Finset.card_pair (Nat.ne_of_lt hp.2)
  · intro s hs
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let i := s.min' hne
    have hi_mem : i ∈ s := Finset.min'_mem s hne
    have hne2 : (s.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi_mem, hcard]; decide)
    let j := (s.erase i).min' hne2
    have hmp : minPair s = (i, j) := by
      simp [minPair, hne, i, hne2, j]
    rw [hmp]
    have hj_mem_er : j ∈ s.erase i := Finset.min'_mem (s.erase i) hne2
    have hj_mem : j ∈ s := (Finset.mem_erase.mp hj_mem_er).2
    have hij_ne : i ≠ j := (Finset.mem_erase.mp hj_mem_er).1.symm
    dsimp only
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hij_ne, hcard]
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hne : ({p.1, p.2} : Finset ℕ).Nonempty := ⟨p.1, by simp⟩
    have hmin1 : ({p.1, p.2} : Finset ℕ).min' hne = p.1 := by
      refine le_antisymm (Finset.min'_le _ _ (by simp)) ?_
      refine Finset.le_min' _ hne _ fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact le_rfl
      · exact le_of_lt hp.2
    have her : ({p.1, p.2} : Finset ℕ).erase p.1 = {p.2} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx1, rfl | rfl⟩
        · exact absurd rfl hx1
        · rfl
      · rintro rfl
        exact ⟨Nat.ne_of_gt hp.2, Or.inr rfl⟩
    have hne2 : (({p.1, p.2} : Finset ℕ).erase p.1).Nonempty := by
      rw [her]; exact ⟨p.2, by simp⟩
    have hmin2 : (({p.1, p.2} : Finset ℕ).erase p.1).min' hne2 = p.2 := by
      simp only [her, Finset.min'_singleton]
    have hminPair : ∀ (s : Finset ℕ) (h1 : s.Nonempty) (h2 : (s.erase (s.min' h1)).Nonempty),
        minPair s = (s.min' h1, (s.erase (s.min' h1)).min' h2) := by
      intro s h1 h2
      dsimp only [minPair]
      split_ifs
      rfl
    have hne2' : (({p.1, p.2} : Finset ℕ).erase (({p.1, p.2} : Finset ℕ).min' hne)).Nonempty := by
      rw [hmin1]; exact hne2
    rw [hminPair _ hne hne2']
    refine Prod.ext hmin1 ?_
    simp_rw [hmin1]
    exact hmin2
  · intro s hs
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let i := s.min' hne
    have hi_mem : i ∈ s := Finset.min'_mem s hne
    have hne2 : (s.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi_mem, hcard]; decide)
    let j := (s.erase i).min' hne2
    have hmp : minPair s = (i, j) := by
      simp [minPair, hne, i, hne2, j]
    rw [hmp]
    have hj_mem_er : j ∈ s.erase i := Finset.min'_mem (s.erase i) hne2
    have hj_mem : j ∈ s := (Finset.mem_erase.mp hj_mem_er).2
    have hij_ne : i ≠ j := (Finset.mem_erase.mp hj_mem_er).1.symm
    have hs_eq : s = {i, j} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hij_ne, hcard]
    dsimp only
    conv_lhs => rw [hs_eq]
    rw [Finset.prod_pair hij_ne]

/-- The coefficient $c(d, d-2)$ of `walkPosPoly d` is $2^{d-2}(d+4) / (6 (d-2)!)$ for
$d \ge 2$. -/
theorem coeff_sub_two_walkPosPoly {d : ℕ} (hd : 2 ≤ d) :
    (walkPosPoly d).coeff (d - 2) =
      (2 : ℚ) ^ (d - 2) * (d + 4) / (6 * ((d - 2)! : ℚ)) := by
  rw [coeff_sub_walkPosPoly hd]
  have hinner : ∀ k : ℕ,
      ∑ s ∈ Finset.powersetCard 2 (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i) =
        (d.choose 2 : ℚ) * (k : ℚ) ^ 2 -
          (d : ℚ) * (d + 1) * (d - 1) / 2 * (k : ℚ) +
          (d : ℚ) * (d + 1) * (3 * d + 2) * (d - 1) / 24 := by
    intro k
    have hid := sum_powersetCard_two_Icc d (fun i ↦ (k : ℚ) - i) id
    simp only [id_eq] at hid
    rw [hid]
    have hexp : ∀ p : ℕ × ℕ, ((k : ℚ) - p.1) * ((k : ℚ) - p.2) =
        (k : ℚ) ^ 2 - ((p.1 : ℚ) + p.2) * (k : ℚ) + (p.1 : ℚ) * p.2 := fun p ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.sum_mul, sum_strictPairs_add, sum_strictPairs_mul, nsmul_eq_mul]
    have hcard : #((Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p ↦ p.1 < p.2)) = d.choose 2 := by
      have h2 := sum_powersetCard_two_Icc d (fun _ ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel,
        smul_eq_mul, mul_one] at h2
      exact h2.symm
    rw [hcard]
  simp_rw [hinner, neg_one_pow_two, mul_one]
  have hsum0 : ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) = (2 : ℚ) ^ (d - 1) := by
    have hnat : ∑ k ∈ Finset.range (d - 1 + 1), (d - 1).choose k = 2 ^ (d - 1) :=
      Nat.sum_range_choose (d - 1)
    rw [Nat.sub_add_cancel (by omega)] at hnat
    exact_mod_cast hnat
  have hsplit_range : ∀ f : ℕ → ℚ, f 0 = 0 →
      ∑ k ∈ Finset.range d, f k = ∑ k ∈ Finset.Icc 1 (d - 1), f k := by
    intro f hf0
    have hd1 : d = d - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hd1, Finset.sum_range_succ', hf0, add_zero]
    refine Finset.sum_bij (fun x _ ↦ x + 1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_range] at hx
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x₁ _ x₂ _ heq; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hsum1 : ∑ k ∈ Finset.range d, (k : ℚ) * ((d - 1).choose k : ℚ) =
      ((d - 1 : ℕ) : ℚ) * (2 : ℚ) ^ (d - 2) := by
    rw [hsplit_range _ (by simp), sum_mul_choose (d - 1)]
    rw [show ((d - 1 : ℕ) : ℤ) - 1 = ((d - 2 : ℕ) : ℤ) by omega, zpow_natCast]
  have hsum2 : ∑ k ∈ Finset.range d, (k : ℚ) ^ 2 * ((d - 1).choose k : ℚ) =
      ((d - 1 : ℕ) : ℚ) * (d : ℚ) * (2 : ℚ) ^ ((d : ℤ) - 3) := by
    rw [hsplit_range _ (by simp), sum_sq_mul_choose (d - 1)]
    have hcast : ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) := by
      have h : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
      exact_mod_cast h
    rw [hcast, show ((d - 1 : ℕ) : ℤ) - 2 = (d : ℤ) - 3 by omega]
  have hsplit_sum :
      ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) *
        ((d.choose 2 : ℚ) * (k : ℚ) ^ 2 - (d : ℚ) * (d + 1) * (d - 1) / 2 * (k : ℚ) +
          (d : ℚ) * (d + 1) * (3 * d + 2) * (d - 1) / 24) =
      (d.choose 2 : ℚ) * ∑ k ∈ Finset.range d, (k : ℚ) ^ 2 * ((d - 1).choose k : ℚ) -
        ((d : ℚ) * (d + 1) * (d - 1) / 2) *
          ∑ k ∈ Finset.range d, (k : ℚ) * ((d - 1).choose k : ℚ) +
        ((d : ℚ) * (d + 1) * (3 * d + 2) * (d - 1) / 24) *
          ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit_sum, hsum0, hsum1, hsum2]
  have hch2 : (d.choose 2 : ℚ) = (d : ℚ) * (d - 1) / 2 := by
    have hnat : 2 * d.choose 2 = d * (d - 1) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose d 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at hdesc
      linarith
    have hq : 2 * (d.choose 2 : ℚ) = (d : ℚ) * ((d - 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hq
    linarith
  have hfac : (d ! : ℚ) = (d : ℚ) * (d - 1) * ((d - 2)! : ℚ) := by
    have hd_ne : d ≠ 0 := by omega
    have hdm1_ne : d - 1 ≠ 0 := by omega
    have hnat : d ! = d * (d - 1) * (d - 2)! := by
      calc
        d ! = d * (d - 1)! := (Nat.mul_factorial_pred hd_ne).symm
        _ = d * ((d - 1) * (d - 2)!) := by
          congr 1
          exact (Nat.mul_factorial_pred hdm1_ne).symm
        _ = d * (d - 1) * (d - 2)! := by ring
    have hq : (d ! : ℚ) = (d : ℚ) * ((d - 1 : ℕ) : ℚ) * ((d - 2)! : ℚ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hq
  rw [hch2, hfac]
  rcases d with _ | _ | m
  · omega
  · omega
  · have hpow3 : (2 : ℚ) ^ ((m + 2 : ℤ) - 3) = (2 : ℚ) ^ m / 2 := by
      rw [show (m + 2 : ℤ) - 3 = (m : ℤ) - 1 by omega, zpow_sub₀ two_ne_zero, zpow_natCast,
        zpow_one]
    have hm_rw : ((m + 1 + 1 : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) := by push_cast; ring
    have hm_sub : ((m + 1 + 1 - 1 : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) - 1 := by
      push_cast [show 1 ≤ m + 1 + 1 by omega]
      ring
    have hm_sub2 : ((m + 1 + 1 - 2 : ℕ)!) = (m + 2 - 2)! := rfl
    have hpow_z3 : (2 : ℚ) ^ (((m + 1 + 1 : ℕ) : ℤ) - 3) = (2 : ℚ) ^ m / 2 := by
      rw [show (((m + 1 + 1 : ℕ) : ℤ) - 3) = (m + 2 : ℤ) - 3 by omega, hpow3]
    have hpow_m1 : (2 : ℚ) ^ (m + 1 + 1 - 1) = 2 * (2 : ℚ) ^ m := by
      rw [show m + 1 + 1 - 1 = m + 1 by omega, pow_succ]
      ring
    have hpow_m2 : (2 : ℚ) ^ (m + 1 + 1 - 2) = (2 : ℚ) ^ m := by
      rw [show m + 1 + 1 - 2 = m by omega]
    rw [hm_rw, hm_sub, hm_sub2, hpow_z3, hpow_m1, hpow_m2]
    have hfac0 : ((m + 2 - 2)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hm1 : ((m + 2 : ℕ) : ℚ) - 1 ≠ 0 := by
      push_cast
      linarith
    field_simp [hfac0, hm2, hm1]
    ring

/-- Index-shift identity for elementary symmetric sums over $\{1, \dots, d\}$. -/
theorem sum_powersetCard_Icc_sub (d j : ℕ) (k : ℤ) :
    ∑ s ∈ Finset.powersetCard j (Finset.Icc (1 : ℕ) d), ∏ i ∈ s, ((k : ℚ) - (i : ℚ)) =
      ∑ t ∈ Finset.powersetCard j (Finset.Icc (k - d) (k - 1)), ∏ m ∈ t, (m : ℚ) := by
  let f : ℕ ↪ ℤ := ⟨fun i ↦ k - (i : ℤ), fun i₁ i₂ h ↦ by
    dsimp only at h
    have : (i₁ : ℤ) = (i₂ : ℤ) := by omega
    exact Int.ofNat.inj this⟩
  have hf_apply : ∀ i : ℕ, f i = k - (i : ℤ) := fun _ ↦ rfl
  have himg : (Finset.Icc (1 : ℕ) d).map f = Finset.Icc (k - d) (k - 1) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_Icc, hf_apply]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      omega
    · intro hm
      refine ⟨(k - m).toNat, ⟨by omega, by omega⟩, by omega⟩
  rw [← himg, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change ∏ i ∈ s, ((k : ℚ) - (i : ℚ)) = ∏ m ∈ s.map f, (m : ℚ)
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hf_apply]
  push_cast
  ring

/-- Recursive elementary symmetric sum identity over an integer interval $[a, b]$ for $j \ge 1$. -/
theorem sum_powersetCard_Icc_succ (a b : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ t ∈ Finset.powersetCard j (Finset.Icc a b), ∏ i ∈ t, (i : ℚ) =
      ∑ s ∈ Finset.Icc a (b - (j : ℤ) + 1), (s : ℚ) *
        ∑ u ∈ Finset.powersetCard (j - 1) (Finset.Icc (s + 1) b), ∏ i ∈ u, (i : ℚ) := by
  classical
  let P : Finset (Finset ℤ) := Finset.powersetCard j (Finset.Icc a b)
  let minElt : Finset ℤ → ℤ := fun t ↦ if h : t.Nonempty then t.min' h else a
  have hmaps : ∀ t ∈ P, minElt t ∈ Finset.Icc a (b - (j : ℤ) + 1) := by
    intro t ht
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
    have hne : t.Nonempty := Finset.card_pos.mp (by omega)
    have hm_eq : minElt t = t.min' hne := by simp [minElt, hne]
    rw [hm_eq]
    have hm_mem : t.min' hne ∈ t := Finset.min'_mem t hne
    have hlo : a ≤ t.min' hne := (Finset.mem_Icc.mp (hsub hm_mem)).1
    have htsub : t ⊆ Finset.Icc (t.min' hne) b := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le t x hx, (Finset.mem_Icc.mp (hsub hx)).2⟩
    have hle : j ≤ #(Finset.Icc (t.min' hne) b) := by
      rw [← hcard]
      exact Finset.card_le_card htsub
    rw [Int.card_Icc] at hle
    have hle' : (j : ℤ) ≤ b + 1 - t.min' hne := by omega
    exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  have hfib : ∑ t ∈ P, ∏ i ∈ t, (i : ℚ) =
      ∑ s ∈ Finset.Icc a (b - (j : ℤ) + 1),
        ∑ t ∈ P with minElt t = s, ∏ i ∈ t, (i : ℚ) :=
    (Finset.sum_fiberwise_of_maps_to (s := P) (t := Finset.Icc a (b - (j : ℤ) + 1))
      (g := minElt) (f := fun t ↦ ∏ i ∈ t, (i : ℚ)) hmaps).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun t ↦ t.erase s) (fun u ↦ insert s u) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htP, hmin⟩ := ht
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp htP
    have hne : t.Nonempty := Finset.card_pos.mp (by omega)
    have hs_eq : s = t.min' hne := by
      rw [← hmin]
      simp [minElt, hne]
    have hs_mem : s ∈ t := hs_eq ▸ Finset.min'_mem t hne
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_erase] at hx
      have hminx : s ≤ x := hs_eq ▸ Finset.min'_le t x hx.2
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp (hsub hx.2)).2⟩
    · rw [Finset.card_erase_of_mem hs_mem, hcard]
  · intro u hu
    obtain ⟨husub, hucard⟩ := Finset.mem_powersetCard.mp hu
    have hs_not : s ∉ u := fun hmem ↦ by
      have h := (Finset.mem_Icc.mp (husub hmem)).1
      omega
    have hne : (insert s u).Nonempty := Finset.insert_nonempty s u
    have hmin_eq : (insert s u).min' hne = s := by
      refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self s u)) ?_
      refine Finset.le_min' _ hne _ fun x hx ↦ ?_
      have hx' : x = s ∨ x ∈ u := Finset.mem_insert.mp hx
      rcases hx' with rfl | hxu
      · exact le_rfl
      · have h := (Finset.mem_Icc.mp (husub hxu)).1
        omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      have hx' : x = s ∨ x ∈ u := Finset.mem_insert.mp hx
      rcases hx' with rfl | hxu
      · rw [Finset.mem_Icc] at hs ⊢
        omega
      · have hxIcc := Finset.mem_Icc.mp (husub hxu)
        have hsIcc := Finset.mem_Icc.mp hs
        exact Finset.mem_Icc.mpr ⟨by omega, hxIcc.2⟩
    · rw [Finset.card_insert_of_notMem hs_not, hucard]
      omega
    · simp [minElt, hne, hmin_eq]
  · intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htP, hmin⟩ := ht
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp htP
    have hne : t.Nonempty := Finset.card_pos.mp (by omega)
    have hs_eq : s = t.min' hne := by
      rw [← hmin]
      simp [minElt, hne]
    exact Finset.insert_erase (hs_eq ▸ Finset.min'_mem t hne)
  · intro u hu
    obtain ⟨husub, _⟩ := Finset.mem_powersetCard.mp hu
    have hs_not : s ∉ u := fun hmem ↦ by
      have h := (Finset.mem_Icc.mp (husub hmem)).1
      omega
    exact Finset.erase_insert hs_not
  · intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htP, hmin⟩ := ht
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp htP
    have hne : t.Nonempty := Finset.card_pos.mp (by omega)
    have hs_eq : s = t.min' hne := by
      rw [← hmin]
      simp [minElt, hne]
    have hs_mem : s ∈ t := hs_eq ▸ Finset.min'_mem t hne
    rw [← Finset.mul_prod_erase t (fun i ↦ (i : ℚ)) hs_mem]

/-! ### Explicit Stirling-Number Closed Form for $c(d, d - j)$ -/

private theorem powerSeries_walkGenFun_eq_sum {d : ℕ} (hd : 1 ≤ d) :
    (1 + PowerSeries.X : PowerSeries ℚ) ^ (d - 1) *
        ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹ =
      ∑ m ∈ Finset.range d,
        PowerSeries.C ((-1 : ℚ) ^ m * (2 : ℚ) ^ (d - 1 - m) * ((d - 1).choose m : ℚ)) *
          ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d - m + 1))⁻¹ := by
  have h1x : (1 + PowerSeries.X : PowerSeries ℚ) =
      -(1 - PowerSeries.X : PowerSeries ℚ) + PowerSeries.C (2 : ℚ) := by
    rw [map_ofNat]
    ring
  rw [h1x, add_pow, Nat.sub_add_cancel hd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : m < d := Finset.mem_range.mp hm
  have hneg : (-(1 - PowerSeries.X : PowerSeries ℚ)) ^ m =
      PowerSeries.C ((-1 : ℚ) ^ m) * (1 - PowerSeries.X : PowerSeries ℚ) ^ m := by
    rw [neg_eq_neg_one_mul, mul_pow, ← map_one PowerSeries.C, ← map_neg PowerSeries.C,
      ← map_pow PowerSeries.C]
  have hpow2 : (PowerSeries.C (2 : ℚ)) ^ (d - 1 - m) * ((d - 1).choose m : PowerSeries ℚ) =
      PowerSeries.C ((2 : ℚ) ^ (d - 1 - m) * ((d - 1).choose m : ℚ)) := by
    rw [← map_pow, ← map_natCast PowerSeries.C, ← map_mul]
  have hinv : (1 - PowerSeries.X : PowerSeries ℚ) ^ m *
      ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹ =
      ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d - m + 1))⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [constantCoeff_one_sub_X_pow])]
    calc
      (1 - PowerSeries.X : PowerSeries ℚ) ^ m *
          ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹ *
          (1 - PowerSeries.X : PowerSeries ℚ) ^ (d - m + 1)
        = ((1 - PowerSeries.X : PowerSeries ℚ) ^ m *
            (1 - PowerSeries.X : PowerSeries ℚ) ^ (d - m + 1)) *
            ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹ := by ring
      _ = (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) *
            ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹ := by
          rw [← pow_add, show m + (d - m + 1) = d + 1 by omega]
      _ = 1 := PowerSeries.mul_inv_cancel _ (by simp [constantCoeff_one_sub_X_pow])
  calc
    (-(1 - PowerSeries.X : PowerSeries ℚ)) ^ m * (PowerSeries.C (2 : ℚ)) ^ (d - 1 - m) *
        ((d - 1).choose m : PowerSeries ℚ) *
        ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹
      = (PowerSeries.C ((-1 : ℚ) ^ m) *
          (PowerSeries.C ((2 : ℚ) ^ (d - 1 - m) * ((d - 1).choose m : ℚ)))) *
          ((1 - PowerSeries.X : PowerSeries ℚ) ^ m *
            ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹) := by
        rw [hneg, mul_assoc _ ((PowerSeries.C (2 : ℚ)) ^ (d - 1 - m)), hpow2]
        ring
    _ = PowerSeries.C ((-1 : ℚ) ^ m * (2 : ℚ) ^ (d - 1 - m) * ((d - 1).choose m : ℚ)) *
          ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d - m + 1))⁻¹ := by
        rw [← map_mul, hinv]
        ring_nf

private theorem eval_walkPosPoly_eq_alt_sum {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (walkPosPoly d).eval (n : ℚ) =
      ∑ m ∈ Finset.range d,
        (-1 : ℚ) ^ m * (2 : ℚ) ^ (d - 1 - m) * ((d - 1).choose m : ℚ) *
          ((d - m + n).choose (d - m) : ℚ) := by
  have hcoeff_lhs :
      PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries ℚ) ^ (d - 1) *
        ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹) =
      (walkPosPoly d).eval (n : ℚ) := by
    rw [eval_natCast_walkPosPoly n, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i ((1 + PowerSeries.X : PowerSeries ℚ) ^ (d - 1)) *
          PowerSeries.coeff j (((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹))]
    simp_rw [coeff_one_add_X_pow, coeff_inv_one_sub_X_pow]
    have hsub1 : Finset.range (n + 1) ⊆ Finset.range (max (n + 1) d) :=
      Finset.range_mono (le_max_left _ _)
    have hsub2 : Finset.range d ⊆ Finset.range (max (n + 1) d) :=
      Finset.range_mono (le_max_right _ _)
    have h1' : ∑ k ∈ Finset.range (n + 1),
        ((d - 1).choose k : ℚ) * ((d + (n - k)).choose d : ℚ) =
        ∑ k ∈ Finset.range (max (n + 1) d),
          ((d - 1).choose k : ℚ) * ((d + n - k).choose d : ℚ) := by
      refine Finset.sum_subset_zero_on_sdiff hsub1 ?_ ?_
      · intro k hk
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
        have hkgt : n < k := by omega
        have hlt : d + n - k < d := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
      · intro k hk
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show d + (n - k) = d + n - k by omega]
    have h2' : ∑ k ∈ Finset.range d,
        ((d - 1).choose k : ℚ) * ((d + n - k).choose d : ℚ) =
        ∑ k ∈ Finset.range (max (n + 1) d),
          ((d - 1).choose k : ℚ) * ((d + n - k).choose d : ℚ) := by
      rw [Finset.sum_subset hsub2]
      intro k _ hkd
      have hkge : d ≤ k := by
        rw [Finset.mem_range] at hkd
        omega
      have hlt : d - 1 < k := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    exact h1'.trans h2'.symm
  rw [← hcoeff_lhs, powerSeries_walkGenFun_eq_sum hd, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, coeff_inv_one_sub_X_pow]

private theorem choose_add_eq_prod_Icc (N n : ℕ) :
    ((N + n).choose N : ℚ) =
      ((1 : ℚ) / (N ! : ℚ)) * ∏ r ∈ Finset.Icc 1 N, ((n : ℚ) + r) := by
  have hbij : ∏ r ∈ Finset.Icc 1 N, (n + r) = ∏ j ∈ Finset.range N, (N + n - j) := by
    refine Finset.prod_bij (fun r _ ↦ N - r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_range]
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨N - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      rw [Finset.mem_Icc] at hr
      omega
  have hnat : ∏ r ∈ Finset.Icc 1 N, (n + r) = N ! * (N + n).choose N := by
    rw [hbij, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  have hq : ∏ r ∈ Finset.Icc 1 N, ((n : ℚ) + r) = (N ! : ℚ) * ((N + n).choose N : ℚ) := by
    exact_mod_cast hnat
  have hfac : (N ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [hq]
  field_simp [hfac]

/-- Expansion of `walkPosPoly d` in the rising-factorial polynomial basis $\prod_{r=1}^{d-m}
(X + r)$, valid for all $d \ge 1$. -/
theorem walkPosPoly_eq_sum_ascProd {d : ℕ} (hd : 1 ≤ d) :
    walkPosPoly d = ∑ m ∈ Finset.range d,
      ((-1 : ℚ) ^ m * (2 : ℚ) ^ (d - 1 - m) * ((d - 1).choose m : ℚ) / ((d - m)! : ℚ)) •
        ∏ r ∈ Finset.Icc 1 (d - m), (Polynomial.X + Polynomial.C (r : ℚ)) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro x ⟨n, rfl⟩
  rw [Set.mem_ofPred_eq, eval_walkPosPoly_eq_alt_sum hd n]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [choose_add_eq_prod_Icc (d - m) n]
  ring

/-- Coefficient extraction from the rising-factorial polynomial $\prod_{r=1}^{N} (X + r)$ in terms
of unsigned Stirling numbers of the first kind: $[X^k] \prod_{r=1}^N (X + r) =
\mathrm{stirlingFirst}(N + 1, k + 1)$. -/
theorem coeff_prod_Icc_X_add_nat (N k : ℕ) :
    (∏ r ∈ Finset.Icc 1 N, (Polynomial.X + Polynomial.C (r : ℚ))).coeff k =
      (Nat.stirlingFirst (N + 1) (k + 1) : ℚ) := by
  induction N generalizing k with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.prod_empty, zero_add]
    cases k with
    | zero => simp [Nat.stirlingFirst_self]
    | succ k' =>
      rw [Polynomial.coeff_one]
      simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < k' + 2)]
  | succ N ih =>
    have hprod : ∏ r ∈ Finset.Icc 1 (N + 1), (Polynomial.X + Polynomial.C (r : ℚ)) =
        (∏ r ∈ Finset.Icc 1 N, (Polynomial.X + Polynomial.C (r : ℚ))) *
          (Polynomial.X + Polynomial.C ((N + 1 : ℕ) : ℚ)) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1)]
    rw [hprod, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
    cases k with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero, zero_add, ih 0]
      conv_rhs => rw [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero, add_zero]
      push_cast
      ring
    | succ k' =>
      rw [Polynomial.coeff_mul_X, ih k', ih (k' + 1)]
      conv_rhs => rw [Nat.stirlingFirst_succ_succ]
      push_cast
      ring

/-- Explicit $\min(j + 1, d)$-term closed-form expression for the $n^{d - j}$ coefficient
$c(d, d - j)$ of $|P_n^d|$, expressed via unsigned Stirling numbers of the first kind
`Nat.stirlingFirst`:
$$c(d, d - j) = \sum_{m=0}^{\min(j, d - 1)} (-1)^m 2^{d - 1 - m} \binom{d - 1}{m}
  \frac{\mathrm{stirlingFirst}(d - m + 1, d - j + 1)}{(d - m)!}.$$ -/
def walkCoeffClosedForm (d j : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (min (j + 1) d),
    (-1 : ℚ) ^ m * (2 : ℚ) ^ (d - 1 - m) * ((d - 1).choose m : ℚ) *
      ((Nat.stirlingFirst (d - m + 1) (d - j + 1) : ℚ) / ((d - m)! : ℚ))

/-- Definitional unfolding of `walkCoeffClosedForm`. -/
theorem walkCoeffClosedForm_def (d j : ℕ) :
    walkCoeffClosedForm d j =
      ∑ m ∈ Finset.range (min (j + 1) d),
        (-1 : ℚ) ^ m * (2 : ℚ) ^ (d - 1 - m) * ((d - 1).choose m : ℚ) *
          ((Nat.stirlingFirst (d - m + 1) (d - j + 1) : ℚ) / ((d - m)! : ℚ)) :=
  (rfl)

/-- Explicit closed-form formula for the $(d - j)$-th coefficient of `walkPosPoly d` for all
$d \ge 1$ and $0 \le j \le d$: `(walkPosPoly d).coeff (d - j) = walkCoeffClosedForm d j`. -/
theorem coeff_sub_walkPosPoly_eq_walkCoeffClosedForm {d j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d) :
    (walkPosPoly d).coeff (d - j) = walkCoeffClosedForm d j := by
  rw [walkPosPoly_eq_sum_ascProd hd, Polynomial.finsetSum_coeff]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_prod_Icc_X_add_nat]
  rw [walkCoeffClosedForm_def]
  have hsub : Finset.range (min (j + 1) d) ⊆ Finset.range d :=
    Finset.range_mono (min_le_right _ _)
  symm
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  · intro m hm hnot
    rw [Finset.mem_range] at hm hnot
    have hlt : d - m + 1 < d - j + 1 := by omega
    rw [Nat.stirlingFirst_eq_zero_of_lt hlt]
    simp

end Papers.arxiv_2210_00408
