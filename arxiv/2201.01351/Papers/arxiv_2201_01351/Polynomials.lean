module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Młotkowski, "Quadratic embedding
   constants of path graphs", arXiv:2201.01351, https://arxiv.org/abs/2201.01351, DOI:
   https://doi.org/10.1016/j.laa.2022.02.037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Positivity

/-!
# Auxiliary Family of Polynomials for Path-Graph Quadratic Embedding Constants

Complete formalization using standard Lean axioms of Section 2 ("A family of polynomials") of
Wojciech Młotkowski, *Quadratic embedding constants of path graphs* (`arXiv:2201.01351`,
`qecforpathscorrectedtry.tex`, lines 136–341).

## Main declarations

* `mlotkowskiS`, `mlotkowskiS_zero`, `mlotkowskiS_one`, `mlotkowskiS_add_two`, `mlotkowskiS_rec`,
  `eval_mlotkowskiS_zero`, `eval_mlotkowskiS_one`, `eval_mlotkowskiS_add_two`,
  `eval_mlotkowskiS_rec`: two-parameter recurrence family $S_n(a, b; X) \in \mathbb{R}[X]$ and its
  polynomial/evaluation recurrences.
* `mlotkowskiW`, `mlotkowskiW_def`, `eval_mlotkowskiW`, `mlotkowskiThreshold`,
  `mlotkowskiThreshold_def`, `mlotkowskiThreshold_zero`, `mlotkowskiThreshold_one`,
  `mlotkowskiThreshold_of_two_le`, `mlotkowskiThreshold_strictMono`,
  `mlotkowskiThreshold_lt_neg_quarter`: binomial polynomial $W_n(X)$ and extended-real root
  thresholds $t_n$.
* `degree_mlotkowskiS_le`, `natDegree_mlotkowskiS_le`, `coeff_mlotkowskiS_self`,
  `natDegree_mlotkowskiS_eq`, `degree_mlotkowskiS_eq`, `leadingCoeff_mlotkowskiS_eq`,
  `mlotkowskiS_eq_sum`, `eval_mlotkowskiS_eq_sum`, `coe_eval_mlotkowskiS_eq`,
  `eval_mlotkowskiS_eq_sqrt_of_gt`, `eval_mlotkowskiS_neg_quarter`: degree bounds,
  $X^n$-coefficient, binomial sums, complex/real Binet radical formulas, and $t = -1/4$ evaluation.
* `mlotkowskiW_eq_mlotkowskiS`, `eval_mlotkowskiW_eq_eval_mlotkowskiS_two_one`,
  `eval_mlotkowskiS_two_one_eq_one_add_one`, `eval_mlotkowskiW_eq_eval_mlotkowskiS`,
  `coe_eval_mlotkowskiW_eq`, `eval_mlotkowskiW_eq_sqrt_of_gt`: equivalences and Binet formulas for
  $W_n(t)$.
* `mlotkowskiS_two_one_eq_prod`, `mlotkowskiS_one_half_eq_prod`, `mlotkowskiS_one_one_eq_prod`,
  `mlotkowskiS_three_one_eq_prod`, `eval_mlotkowskiS_two_one_eq_prod`,
  `eval_mlotkowskiS_one_half_eq_prod`, `eval_mlotkowskiS_one_one_eq_prod`,
  `eval_mlotkowskiS_three_one_eq_prod`, `eval_mlotkowskiS_one_two_mul_add_one`: trigonometric
  product factorizations.
* `mlotkowskiS_two_one_mul_sub`, `eval_mlotkowskiS_two_one_mul_sub`,
  `eval_mlotkowskiS_two_one_pos_of_threshold_lt`,
  `eval_mlotkowskiS_two_one_signs_of_between_thresholds`,
  `eval_mlotkowskiS_two_one_signs_of_threshold_lt`,
  `eval_mlotkowskiS_two_one_nonpos_of_le_threshold`: Cassini identity and sign regimes.
* `mlotkowskiS_one_add_one`, `eval_mlotkowskiS_one_add_one`, `mlotkowskiS_one_one_eq_sum`,
  `mlotkowskiS_one_add_one_eq_sum`, `eval_mlotkowskiS_one_add_one_eq_sum`,
  `coe_eval_mlotkowskiS_one_add_one_eq`, `eval_mlotkowskiS_one_add_one_eq_sqrt_of_gt`,
  `eval_mlotkowskiS_one_add_one_neg_quarter`: affine decomposition, binomial expansion, and radical
  formulas for $S_n(1, s + 1; t)$.

## Source correspondence

All items correspond to Section 2 of `qecforpathscorrectedtry.tex`
(declarations in `Papers.arxiv_2201_01351`):
*  (lines 139–143): `mlotkowskiS`, `mlotkowskiS_rec`, `eval_mlotkowskiS_rec`.
* , ,  (lines 146–159):
  `degree_mlotkowskiS_le`, `coeff_mlotkowskiS_self`, `mlotkowskiS_eq_sum`,
  `eval_mlotkowskiS_eq_sum`, `coe_eval_mlotkowskiS_eq`, `eval_mlotkowskiS_eq_sqrt_of_gt`,
  `eval_mlotkowskiS_neg_quarter`.
*  (lines 164–166): `mlotkowskiW`, `mlotkowskiW_def`, `eval_mlotkowskiW`.
* ,  (lines 201–211): `mlotkowskiW_eq_mlotkowskiS`,
  `eval_mlotkowskiW_eq_eval_mlotkowskiS`, `coe_eval_mlotkowskiW_eq`,
  `eval_mlotkowskiW_eq_sqrt_of_gt`.
* ,  (lines 221–229):
  `mlotkowskiS_two_one_eq_prod`, `mlotkowskiS_one_half_eq_prod`, `mlotkowskiS_one_one_eq_prod`,
  `mlotkowskiS_three_one_eq_prod`, `eval_mlotkowskiS_two_one_eq_prod`,
  `eval_mlotkowskiS_one_half_eq_prod`, `eval_mlotkowskiS_one_one_eq_prod`,
  `eval_mlotkowskiS_three_one_eq_prod`.
*  (lines 269–274): `mlotkowskiS_two_one_mul_sub`,
  `eval_mlotkowskiS_two_one_mul_sub`.
*  (lines 293–300): `mlotkowskiThreshold`, `mlotkowskiThreshold_def`,
  `mlotkowskiThreshold_one`, `mlotkowskiThreshold_of_two_le`.
*  (lines 302–305): `eval_mlotkowskiS_two_one_signs_of_between_thresholds`,
  `eval_mlotkowskiS_two_one_signs_of_threshold_lt`.
* ,  (lines 317–332): `mlotkowskiS_one_add_one`,
  `eval_mlotkowskiS_one_add_one`, `mlotkowskiS_one_add_one_eq_sum`,
  `eval_mlotkowskiS_one_add_one_eq_sum`, `coe_eval_mlotkowskiS_one_add_one_eq`,
  `eval_mlotkowskiS_one_add_one_eq_sqrt_of_gt`, `eval_mlotkowskiS_one_add_one_neg_quarter`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial
open Polynomial

namespace Papers.arxiv_2201_01351

/-! ### Core definitions and basic evaluation API -/

/-- Two-parameter auxiliary polynomial family $S_n(a, b; X) \in \mathbb{R}[X]$ defined by
$S_0(a, b; X) = 1$, $S_1(a, b; X) = a X + b$, and
$S_{n+2}(a, b; X) = (1 + 2 X) S_{n+1}(a, b; X) - X^2 S_n(a, b; X)$. -/
noncomputable def mlotkowskiS : ℕ → ℝ → ℝ → ℝ[X]
  | 0, _, _ => 1
  | 1, a, b => C a * X + C b
  | n + 2, a, b => (1 + 2 * X) * mlotkowskiS (n + 1) a b - X ^ 2 * mlotkowskiS n a b

/-- Base value $S_0(a, b; X) = 1$. -/
@[simp, grind =]
theorem mlotkowskiS_zero (a b : ℝ) : mlotkowskiS 0 a b = 1 := rfl

/-- Initial linear polynomial $S_1(a, b; X) = a X + b$. -/
@[simp, grind =]
theorem mlotkowskiS_one (a b : ℝ) : mlotkowskiS 1 a b = C a * X + C b := rfl

/-- Step recurrence $S_{n+2}(a, b; X) = (1 + 2 X) S_{n+1}(a, b; X) - X^2 S_n(a, b; X)$. -/
@[simp, grind =]
theorem mlotkowskiS_add_two (n : ℕ) (a b : ℝ) :
    mlotkowskiS (n + 2) a b =
      (1 + 2 * X) * mlotkowskiS (n + 1) a b - X ^ 2 * mlotkowskiS n a b := rfl

/-- Three-term polynomial recurrence for `mlotkowskiS n a b` when `2 ≤ n`. -/
theorem mlotkowskiS_rec {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    mlotkowskiS n a b =
      (1 + 2 * X) * mlotkowskiS (n - 1) a b - X ^ 2 * mlotkowskiS (n - 2) a b := by
  match n, hn with | k + 2, _ => rfl

/-- Pointwise evaluation $S_0(a, b; t) = 1$. -/
@[grind =]
theorem eval_mlotkowskiS_zero (a b t : ℝ) : (mlotkowskiS 0 a b).eval t = 1 := by simp

/-- Pointwise evaluation $S_1(a, b; t) = a t + b$. -/
@[grind =]
theorem eval_mlotkowskiS_one (a b t : ℝ) : (mlotkowskiS 1 a b).eval t = a * t + b := by simp

/-- Pointwise step recurrence $S_{n+2}(a, b; t) = (1 + 2 t) S_{n+1}(a, b; t) - t^2 S_n(a, b; t)$. -/
@[grind =]
theorem eval_mlotkowskiS_add_two (n : ℕ) (a b t : ℝ) :
    (mlotkowskiS (n + 2) a b).eval t =
      (1 + 2 * t) * (mlotkowskiS (n + 1) a b).eval t - t ^ 2 * (mlotkowskiS n a b).eval t := by
  simp

/-- Pointwise evaluation recurrence for `mlotkowskiS n a b` when `2 ≤ n`. -/
theorem eval_mlotkowskiS_rec {n : ℕ} (hn : 2 ≤ n) (a b t : ℝ) :
    (mlotkowskiS n a b).eval t =
      (1 + 2 * t) * (mlotkowskiS (n - 1) a b).eval t -
        t ^ 2 * (mlotkowskiS (n - 2) a b).eval t := by
  rw [mlotkowskiS_rec hn]; simp

/-- Binomial polynomial family $W_n(X) = \sum_{k=0}^n \binom{2n-k+1}{k} X^k \in \mathbb{R}[X]$. -/
noncomputable def mlotkowskiW (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (Nat.choose (2 * n - k + 1) k : ℝ) * X ^ k

/-- Explicit sum definition of `mlotkowskiW`. -/
theorem mlotkowskiW_def (n : ℕ) :
    mlotkowskiW n = ∑ k ∈ Finset.range (n + 1), C (Nat.choose (2 * n - k + 1) k : ℝ) * X ^ k :=
  rfl

/-- Pointwise evaluation of `mlotkowskiW n` at `t : ℝ`. -/
@[simp, grind =]
theorem eval_mlotkowskiW (n : ℕ) (t : ℝ) :
    (mlotkowskiW n).eval t =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n - k + 1) k : ℝ) * t ^ k := by
  simp [mlotkowskiW_def, eval_finsetSum]

/-- Extended-real root threshold sequence $t_n$, equal to $-\infty$ (`⊥`) for $n \le 1$ and
$-1 / (2 + 2 \cos(\pi / n))$ for $n \ge 2$. -/
noncomputable def mlotkowskiThreshold (n : ℕ) : EReal :=
  if n ≤ 1 then ⊥ else ((-1 / (2 + 2 * Real.cos (Real.pi / n)) : ℝ) : EReal)

/-- Defining conditional expression for `mlotkowskiThreshold`. -/
theorem mlotkowskiThreshold_def (n : ℕ) :
    mlotkowskiThreshold n =
      if n ≤ 1 then ⊥ else ((-1 / (2 + 2 * Real.cos (Real.pi / n)) : ℝ) : EReal) := rfl

/-- At `n = 0`, `mlotkowskiThreshold 0` equals `⊥`. -/
@[simp, grind =]
theorem mlotkowskiThreshold_zero : mlotkowskiThreshold 0 = ⊥ := rfl

/-- At `n = 1`, the threshold `mlotkowskiThreshold 1` equals `⊥` ($-\infty$). -/
@[simp, grind =]
theorem mlotkowskiThreshold_one : mlotkowskiThreshold 1 = ⊥ := rfl

/-- For `2 ≤ n`, `mlotkowskiThreshold n` is $-1 / (2 + 2 \cos(\pi / n))$ coerced to `EReal`. -/
theorem mlotkowskiThreshold_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    mlotkowskiThreshold n = ((-1 / (2 + 2 * Real.cos (Real.pi / n)) : ℝ) : EReal) := by
  have hle : ¬n ≤ 1 := by omega
  simp [mlotkowskiThreshold_def, hle]

/-! ### Degree, leading coefficient, binomial expansion, and Binet radical formulas -/

private lemma two_step_nat_ind {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ n, P n → P (n + 1) → P (n + 2)) : ∀ n, P n := by
  suffices ∀ n, P n ∧ P (n + 1) from fun n ↦ (this n).1
  intro n; induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih => exact ⟨ih.2, hstep n ih.1 ih.2⟩

/-- For every `n : ℕ` and `a b : ℝ`, the polynomial degree of `mlotkowskiS n a b` is at most `n`. -/
theorem degree_mlotkowskiS_le (n : ℕ) (a b : ℝ) : (mlotkowskiS n a b).degree ≤ n := by
  induction n using two_step_nat_ind with
  | h0 => simp
  | h1 =>
    rw [mlotkowskiS_one]
    exact (degree_add_le _ _).trans (max_le (degree_C_mul_X_le a) (degree_C_le.trans (by simp)))
  | hstep n hn hn1 =>
    rw [mlotkowskiS_add_two]
    refine (degree_sub_le _ _).trans (max_le ?_ ?_)
    · have h12 : (1 + 2 * X : ℝ[X]).degree ≤ 1 := by
        have hrew : (1 + 2 * X : ℝ[X]) = C 2 * X + C 1 := by simp [map_ofNat, add_comm]
        rw [hrew]
        exact (degree_add_le _ _).trans (max_le (degree_C_mul_X_le 2) (degree_C_le.trans (by simp)))
      exact (degree_mul_le _ _).trans ((add_le_add h12 hn1).trans_eq (by push_cast; ring))
    · have hx2 : (X ^ 2 : ℝ[X]).degree ≤ (2 : ℕ) := by simp
      exact (degree_mul_le _ _).trans ((add_le_add hx2 hn).trans_eq (by push_cast; ring))

/-- For every `n : ℕ` and `a b : ℝ`, the natural degree of `mlotkowskiS n a b` is at most `n`. -/
theorem natDegree_mlotkowskiS_le (n : ℕ) (a b : ℝ) : (mlotkowskiS n a b).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_mlotkowskiS_le n a b)

/-- The coefficient of $X^n$ in `mlotkowskiS n a b` equals $a n - n + 1$. -/
@[simp, grind =]
theorem coeff_mlotkowskiS_self (n : ℕ) (a b : ℝ) :
    (mlotkowskiS n a b).coeff n = a * n - n + 1 := by
  induction n using two_step_nat_ind with
  | h0 => simp
  | h1 => simp
  | hstep n hn hn1 =>
    have hzero : (mlotkowskiS (n + 1) a b).coeff (n + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by have := natDegree_mlotkowskiS_le (n + 1) a b; omega)
    have hexpand :
        (1 + 2 * X) * mlotkowskiS (n + 1) a b - X ^ 2 * mlotkowskiS n a b =
          mlotkowskiS (n + 1) a b + C 2 * (X * mlotkowskiS (n + 1) a b) -
            X ^ 2 * mlotkowskiS n a b := by simp only [map_ofNat]; ring
    rw [mlotkowskiS_add_two, hexpand, coeff_sub, coeff_add, hzero, zero_add, coeff_C_mul,
      coeff_X_mul, coeff_X_pow_mul, hn1, hn]
    push_cast; ring

/-- When $a n - n + 1 \ne 0$, `mlotkowskiS n a b` has exact `natDegree` equal to `n`. -/
theorem natDegree_mlotkowskiS_eq {n : ℕ} {a b : ℝ} (h : a * n - n + 1 ≠ 0) :
    (mlotkowskiS n a b).natDegree = n :=
  le_antisymm (natDegree_mlotkowskiS_le n a b)
    (le_natDegree_of_ne_zero (by rwa [coeff_mlotkowskiS_self]))

/-- When $a n - n + 1 \ne 0$, `mlotkowskiS n a b` has exact polynomial `degree` equal to `n`. -/
theorem degree_mlotkowskiS_eq {n : ℕ} {a b : ℝ} (h : a * n - n + 1 ≠ 0) :
    (mlotkowskiS n a b).degree = n := by
  have hne : mlotkowskiS n a b ≠ 0 := fun h0 ↦
    h (by simpa [h0] using (coeff_mlotkowskiS_self n a b).symm)
  rw [degree_eq_natDegree hne, natDegree_mlotkowskiS_eq h]

/-- When $a n - n + 1 \ne 0$, the leading coefficient of `mlotkowskiS n a b` is $a n - n + 1$. -/
theorem leadingCoeff_mlotkowskiS_eq {n : ℕ} {a b : ℝ} (h : a * n - n + 1 ≠ 0) :
    (mlotkowskiS n a b).leadingCoeff = a * n - n + 1 := by
  rw [leadingCoeff, natDegree_mlotkowskiS_eq h, coeff_mlotkowskiS_self]

private lemma choose_two_step_identity (m k : ℕ) :
    (Nat.choose (m + 2) (k + 2) : ℝ) =
      (Nat.choose m (k + 2) : ℝ) + 2 * (Nat.choose (m + 1) (k + 1) : ℝ) -
        (Nat.choose m k : ℝ) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, Nat.choose_succ_succ (m + 1) (k + 1),
    Nat.choose_succ_succ m (k + 1), Nat.choose_succ_succ m k]
  push_cast; ring

private noncomputable def chooseSumPoly (d n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (Nat.choose (2 * n + d - k) k : ℝ) * X ^ k

private lemma coeff_chooseSumPoly {d : ℕ} (hd : d ≤ 1) (n k : ℕ) :
    (chooseSumPoly d n).coeff k = (Nat.choose (2 * n + d - k) k : ℝ) := by
  rw [chooseSumPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · symm
    rw [Finset.mem_range] at hk; push Not at hk
    exact Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))

private lemma chooseSumPoly_eq_mlotkowskiS {d : ℕ} (hd : d ≤ 1) (n : ℕ) :
    chooseSumPoly d n = mlotkowskiS n ((d : ℝ) + 1) 1 := by
  induction n using two_step_nat_ind with
  | h0 => simp [chooseSumPoly]
  | h1 =>
    rw [chooseSumPoly, Finset.sum_range_succ, Finset.sum_range_one, mlotkowskiS_one]
    have hd1 : Nat.choose (1 + d) 1 = 1 + d := Nat.choose_one_right (1 + d)
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, map_one, pow_zero, mul_one,
      show 2 * 1 + d - 1 = 1 + d by omega, hd1, Nat.cast_add, pow_one, C_add]
    ring
  | hstep n hn hn1 =>
    rw [mlotkowskiS_add_two, ← hn, ← hn1]
    ext k
    have hexpand :
        (1 + 2 * X) * chooseSumPoly d (n + 1) - X ^ 2 * chooseSumPoly d n =
          chooseSumPoly d (n + 1) + C 2 * (X * chooseSumPoly d (n + 1)) -
            X ^ 2 * chooseSumPoly d n := by simp only [map_ofNat]; ring
    rw [hexpand, coeff_sub, coeff_add, coeff_C_mul]
    rcases k with _ | _ | k
    · simp [coeff_chooseSumPoly hd]
    · simp only [coeff_X_mul, coeff_X_pow_mul', show ¬2 ≤ 1 by omega, ↓reduceIte, sub_zero,
        coeff_chooseSumPoly hd]
      rw [show 2 * (n + 2) + d - 1 = 2 * n + d + 3 by omega,
        show 2 * (n + 1) + d - 1 = 2 * n + d + 1 by omega, Nat.sub_zero, Nat.choose_one_right,
        Nat.choose_one_right, Nat.choose_zero_right]
      push_cast; ring
    · simp only [coeff_X_mul, coeff_X_pow_mul, coeff_chooseSumPoly hd]
      by_cases hkn : k ≤ 2 * n + d
      · rw [show 2 * (n + 2) + d - (k + 2) = (2 * n + d - k) + 2 by omega,
          show 2 * (n + 1) + d - (k + 2) = 2 * n + d - k by omega,
          show 2 * (n + 1) + d - (k + 1) = (2 * n + d - k) + 1 by omega]
        exact choose_two_step_identity (2 * n + d - k) k
      · simp [Nat.choose_eq_zero_of_lt (by omega : 2 * (n + 2) + d - (k + 2) < k + 2),
          Nat.choose_eq_zero_of_lt (by omega : 2 * (n + 1) + d - (k + 2) < k + 2),
          Nat.choose_eq_zero_of_lt (by omega : 2 * (n + 1) + d - (k + 1) < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : 2 * n + d - k < k)]

/-- The binomial polynomial `mlotkowskiW n` coincides with `mlotkowskiS n 2 1` for all `n : ℕ`. -/
theorem mlotkowskiW_eq_mlotkowskiS (n : ℕ) : mlotkowskiW n = mlotkowskiS n 2 1 := by
  have hEq : mlotkowskiW n = chooseSumPoly 1 n := by
    rw [mlotkowskiW_def, chooseSumPoly]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [show 2 * n - k + 1 = 2 * n + 1 - k by omega]
  rw [hEq, chooseSumPoly_eq_mlotkowskiS le_rfl]; norm_num

private lemma mlotkowskiS_add_two_eq_linear_comb (m : ℕ) (a b : ℝ) :
    mlotkowskiS (m + 2) a b =
      (C a * X + C b) * mlotkowskiS (m + 1) 2 1 - X ^ 2 * mlotkowskiS m 2 1 := by
  induction m using two_step_nat_ind with
  | h0 =>
    simp only [Nat.zero_add, mlotkowskiS_add_two, mlotkowskiS_one, mlotkowskiS_zero, map_one,
      map_ofNat]; ring
  | h1 =>
    simp only [Nat.reduceAdd, mlotkowskiS_add_two, mlotkowskiS_one, mlotkowskiS_zero, map_one,
      map_ofNat]; ring
  | hstep m hm hm1 =>
    rw [mlotkowskiS_add_two (m + 2) a b, hm1, hm, show m + 2 + 1 = m + 1 + 2 by omega,
      mlotkowskiS_add_two (m + 1) 2 1, mlotkowskiS_add_two m 2 1]; ring

/-- Explicit binomial polynomial formula for `mlotkowskiS n a b` when `1 ≤ n`. -/
theorem mlotkowskiS_eq_sum {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    mlotkowskiS n a b =
      (C a * X + C b) *
          (∑ k ∈ Finset.range n, C (Nat.choose (2 * n - k - 1) k : ℝ) * X ^ k) -
        ∑ k ∈ Finset.range (n - 1), C (Nat.choose (2 * n - k - 3) k : ℝ) * X ^ (k + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | m
  · simp
  · rw [mlotkowskiS_add_two_eq_linear_comb m a b, ← mlotkowskiW_eq_mlotkowskiS (m + 1),
      ← mlotkowskiW_eq_mlotkowskiS m, mlotkowskiW_def, mlotkowskiW_def]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show 2 * (m + 1) - k + 1 = 2 * (m + 2) - k - 1 by omega]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show 2 * m - k + 1 = 2 * (m + 2) - k - 3 by omega]; ring

/-- Pointwise binomial sum formula for `(mlotkowskiS n a b).eval t` when `1 ≤ n`. -/
theorem eval_mlotkowskiS_eq_sum {n : ℕ} (hn : 1 ≤ n) (a b t : ℝ) :
    (mlotkowskiS n a b).eval t =
      (a * t + b) * (∑ k ∈ Finset.range n, (Nat.choose (2 * n - k - 1) k : ℝ) * t ^ k) -
        ∑ k ∈ Finset.range (n - 1), (Nat.choose (2 * n - k - 3) k : ℝ) * t ^ (k + 2) := by
  rw [mlotkowskiS_eq_sum hn a b]; simp [eval_finsetSum]

private lemma binet_cleared_identity {R : Type*} [CommRing R] (f : ℝ →+* R) (n : ℕ) (a b t : ℝ)
    (s : R) (hs : s ^ 2 = f (1 + 4 * t)) :
    f ((mlotkowskiS n a b).eval t) * (2 ^ (n + 1) * s) =
      (f (2 * b - 1 + 2 * (a - 1) * t) + s) * (f (1 + 2 * t) + s) ^ n -
        (f (2 * b - 1 + 2 * (a - 1) * t) - s) * (f (1 + 2 * t) - s) ^ n := by
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat] at hs ⊢
  induction n using two_step_nat_ind with
  | h0 =>
    simp only [eval_mlotkowskiS_zero, map_one, one_mul, zero_add, pow_one, pow_zero, mul_one]; ring
  | h1 =>
    simp only [eval_mlotkowskiS_one, map_add, map_mul, pow_one]; ring
  | hstep n hn hn1 =>
    rw [eval_mlotkowskiS_add_two]
    simp only [map_sub, map_mul, map_add, map_one, map_ofNat, map_pow]
    have hvp : (1 + 2 * f t + s) ^ 2 = 2 * (1 + 2 * f t) * (1 + 2 * f t + s) - 4 * f t ^ 2 := by
      linear_combination hs
    have hvm : (1 + 2 * f t - s) ^ 2 = 2 * (1 + 2 * f t) * (1 + 2 * f t - s) - 4 * f t ^ 2 := by
      linear_combination hs
    rw [pow_add _ n 2, pow_add _ n 2, hvp, hvm]
    linear_combination 2 * (1 + 2 * f t) * hn1 - 4 * f t ^ 2 * hn

/-- Binet-type radical formula over `ℂ` for `(mlotkowskiS n a b).eval t` for all `n : ℕ` and
`t ≠ -1 / 4`. -/
theorem coe_eval_mlotkowskiS_eq (n : ℕ) (a b : ℝ) {t : ℝ} (ht : t ≠ -1 / 4) :
    (↑((mlotkowskiS n a b).eval t) : ℂ) =
      (1 / (2 ^ (n + 1) * (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ))) *
        (((2 * b - 1 + 2 * (a - 1) * t + (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)) *
            (1 + 2 * t + (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)) ^ n) -
          ((2 * b - 1 + 2 * (a - 1) * t - (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)) *
            (1 + 2 * t - (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)) ^ n)) := by
  set s : ℂ := (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)
  have hs_sq : s ^ 2 = Complex.ofRealHom (1 + 4 * t) := by simp [s]
  have hz_ne : Complex.ofRealHom (1 + 4 * t) ≠ 0 := fun h0 ↦
    ht (by have h := Complex.ofReal_eq_zero.mp h0; linarith)
  have hs_ne : s ≠ 0 := fun hs0 ↦ hz_ne (by rw [← hs_sq, hs0, zero_pow two_ne_zero])
  have hden_ne : (2 : ℂ) ^ (n + 1) * s ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hs_ne
  have hclear := binet_cleared_identity Complex.ofRealHom n a b t s hs_sq
  simp only [Complex.ofRealHom_eq_coe] at hclear
  push_cast at hclear
  rw [one_div_mul_eq_div, eq_div_iff hden_ne]
  exact hclear

/-- Pure-real Binet radical formula for `(mlotkowskiS n a b).eval t` in terms of
`Real.sqrt (1 + 4 * t)` when `-1 / 4 < t`. -/
theorem eval_mlotkowskiS_eq_sqrt_of_gt (n : ℕ) (a b : ℝ) {t : ℝ} (ht : -1 / 4 < t) :
    (mlotkowskiS n a b).eval t =
      (1 / (2 ^ (n + 1) * Real.sqrt (1 + 4 * t))) *
        (((2 * b - 1 + 2 * (a - 1) * t + Real.sqrt (1 + 4 * t)) *
            (1 + 2 * t + Real.sqrt (1 + 4 * t)) ^ n) -
          ((2 * b - 1 + 2 * (a - 1) * t - Real.sqrt (1 + 4 * t)) *
            (1 + 2 * t - Real.sqrt (1 + 4 * t)) ^ n)) := by
  have hpos : 0 < 1 + 4 * t := by linarith
  set s : ℝ := Real.sqrt (1 + 4 * t)
  have hs_sq : s ^ 2 = RingHom.id ℝ (1 + 4 * t) := Real.sq_sqrt hpos.le
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hden_ne : (2 : ℝ) ^ (n + 1) * s ≠ 0 := mul_ne_zero (by positivity) hs_ne
  have hclear := binet_cleared_identity (RingHom.id ℝ) n a b t s hs_sq
  simp only [RingHom.id_apply] at hclear
  rwa [one_div_mul_eq_div, eq_div_iff hden_ne]

/-- Special value $S_n(a, b; -1/4) = 4^{-n} (4 n b - n a - n + 1)$. -/
theorem eval_mlotkowskiS_neg_quarter (n : ℕ) (a b : ℝ) :
    (mlotkowskiS n a b).eval (-1 / 4) = (1 / 4 ^ n) * (4 * n * b - n * a - n + 1) := by
  induction n using two_step_nat_ind with
  | h0 => simp
  | h1 => rw [eval_mlotkowskiS_one]; push_cast; ring
  | hstep n hn hn1 => rw [eval_mlotkowskiS_add_two, hn1, hn]; push_cast; ring

/-! ### Specializations and Binet formulas for `mlotkowskiW` -/

/-- Pointwise equality `(mlotkowskiW n).eval t = (mlotkowskiS n 2 1).eval t`. -/
theorem eval_mlotkowskiW_eq_eval_mlotkowskiS_two_one (n : ℕ) (t : ℝ) :
    (mlotkowskiW n).eval t = (mlotkowskiS n 2 1).eval t := by rw [mlotkowskiW_eq_mlotkowskiS]

private lemma eval_mlotkowskiS_eq_of_eval_one_eq (n : ℕ) {a₁ b₁ a₂ b₂ t : ℝ}
    (h1 : a₁ * t + b₁ = a₂ * t + b₂) :
    (mlotkowskiS n a₁ b₁).eval t = (mlotkowskiS n a₂ b₂).eval t := by
  induction n using two_step_nat_ind with
  | h0 => simp
  | h1 => simpa using h1
  | hstep n hn hn1 => rw [eval_mlotkowskiS_add_two, eval_mlotkowskiS_add_two, hn, hn1]

/-- Pointwise identity $S_n(2, 1; t) = S_n(1, t + 1; t)$ for all `n : ℕ` and `t : ℝ`. -/
theorem eval_mlotkowskiS_two_one_eq_one_add_one (n : ℕ) (t : ℝ) :
    (mlotkowskiS n 2 1).eval t = (mlotkowskiS n 1 (t + 1)).eval t :=
  eval_mlotkowskiS_eq_of_eval_one_eq n (by ring)

/-- Combined pointwise equivalences $W_n(t) = S_n(2, 1; t) = S_n(1, t + 1; t)$. -/
theorem eval_mlotkowskiW_eq_eval_mlotkowskiS (n : ℕ) (t : ℝ) :
    (mlotkowskiW n).eval t = (mlotkowskiS n 2 1).eval t ∧
      (mlotkowskiS n 2 1).eval t = (mlotkowskiS n 1 (t + 1)).eval t :=
  ⟨eval_mlotkowskiW_eq_eval_mlotkowskiS_two_one n t, eval_mlotkowskiS_two_one_eq_one_add_one n t⟩

/-- Complex Binet radical formula for `(mlotkowskiW n).eval t` when `t ≠ -1 / 4`. -/
theorem coe_eval_mlotkowskiW_eq (n : ℕ) {t : ℝ} (ht : t ≠ -1 / 4) :
    (↑((mlotkowskiW n).eval t) : ℂ) =
      (1 / (2 ^ (n + 1) * (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ))) *
        ((1 + 2 * t + (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)) ^ (n + 1) -
          (1 + 2 * t - (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)) ^ (n + 1)) := by
  rw [eval_mlotkowskiW_eq_eval_mlotkowskiS_two_one, coe_eval_mlotkowskiS_eq n 2 1 ht]
  push_cast; ring

/-- Pure-real Binet radical formula for `(mlotkowskiW n).eval t` when `-1 / 4 < t`. -/
theorem eval_mlotkowskiW_eq_sqrt_of_gt (n : ℕ) {t : ℝ} (ht : -1 / 4 < t) :
    (mlotkowskiW n).eval t =
      (1 / (2 ^ (n + 1) * Real.sqrt (1 + 4 * t))) *
        ((1 + 2 * t + Real.sqrt (1 + 4 * t)) ^ (n + 1) -
          (1 + 2 * t - Real.sqrt (1 + 4 * t)) ^ (n + 1)) := by
  rw [eval_mlotkowskiW_eq_eval_mlotkowskiS_two_one, eval_mlotkowskiS_eq_sqrt_of_gt n 2 1 ht]
  ring

/-- Pointwise parameter-shift identity $S_n(1, 2 t + 1; t) = S_n(3, 1; t)$ for all `n : ℕ` and
`t : ℝ`. -/
theorem eval_mlotkowskiS_one_two_mul_add_one (n : ℕ) (t : ℝ) :
    (mlotkowskiS n 1 (2 * t + 1)).eval t = (mlotkowskiS n 3 1).eval t :=
  eval_mlotkowskiS_eq_of_eval_one_eq n (by ring)

/-! ### Trigonometric root factorizations -/

private noncomputable def trigRoot (β : ℝ) : ℝ := -1 / (2 + 2 * Real.cos β)

private lemma two_add_two_cos_pos {β : ℝ} (h0 : 0 ≤ β) (hpi : β < Real.pi) :
    0 < 2 + 2 * Real.cos β := by
  have hcos : -1 < Real.cos β := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨h0, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
  linarith

private lemma trigRoot_strictAntiOn : StrictAntiOn trigRoot (Set.Ioo 0 Real.pi) := by
  intro α hα β hβ hlt
  have hdα : 0 < 2 + 2 * Real.cos α := two_add_two_cos_pos hα.1.le hα.2
  have hdβ : 0 < 2 + 2 * Real.cos β := two_add_two_cos_pos hβ.1.le hβ.2
  have hcos : Real.cos β < Real.cos α :=
    Real.strictAntiOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩ hlt
  rw [trigRoot, trigRoot, div_lt_div_iff₀ hdβ hdα]
  linarith

private lemma one_add_two_trigRoot {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi) :
    1 + 2 * trigRoot β = (-trigRoot β) * (2 * Real.cos β) := by
  have hpos := two_add_two_cos_pos h0.le hpi
  have hd : 2 + 2 * Real.cos β ≠ 0 := hpos.ne'
  have hc1 : 1 + Real.cos β ≠ 0 := by linarith
  rw [trigRoot]; field_simp [hd, hc1]; ring

private lemma chebyshev_sin_step {β t : ℝ} (ht : 1 + 2 * t = (-t) * (2 * Real.cos β)) (θ₀ : ℝ)
    (m : ℕ) :
    (-t) ^ (m + 2) * Real.sin (θ₀ + (m + 2 : ℕ) * β) =
      (1 + 2 * t) * ((-t) ^ (m + 1) * Real.sin (θ₀ + (m + 1 : ℕ) * β)) -
        t ^ 2 * ((-t) ^ m * Real.sin (θ₀ + (m : ℕ) * β)) := by
  have htrig : Real.sin (θ₀ + (m + 2 : ℕ) * β) + Real.sin (θ₀ + (m : ℕ) * β) =
      2 * Real.cos β * Real.sin (θ₀ + (m + 1 : ℕ) * β) := by
    rw [show θ₀ + (m + 2 : ℕ) * β = (θ₀ + (m + 1 : ℕ) * β) + β by push_cast; ring,
      show θ₀ + (m : ℕ) * β = (θ₀ + (m + 1 : ℕ) * β) - β by push_cast; ring,
      Real.sin_add, Real.sin_sub]
    ring
  rw [ht]; linear_combination (-t) ^ (m + 2) * htrig

private lemma chebyshev_cos_step {β t : ℝ} (ht : 1 + 2 * t = (-t) * (2 * Real.cos β)) (θ₀ : ℝ)
    (m : ℕ) :
    (-t) ^ (m + 2) * Real.cos (θ₀ + (m + 2 : ℕ) * β) =
      (1 + 2 * t) * ((-t) ^ (m + 1) * Real.cos (θ₀ + (m + 1 : ℕ) * β)) -
        t ^ 2 * ((-t) ^ m * Real.cos (θ₀ + (m : ℕ) * β)) := by
  have htrig : Real.cos (θ₀ + (m + 2 : ℕ) * β) + Real.cos (θ₀ + (m : ℕ) * β) =
      2 * Real.cos β * Real.cos (θ₀ + (m + 1 : ℕ) * β) := by
    rw [show θ₀ + (m + 2 : ℕ) * β = (θ₀ + (m + 1 : ℕ) * β) + β by push_cast; ring,
      show θ₀ + (m : ℕ) * β = (θ₀ + (m + 1 : ℕ) * β) - β by push_cast; ring,
      Real.cos_add, Real.cos_sub]
    ring
  rw [ht]; linear_combination (-t) ^ (m + 2) * htrig

private lemma eval_mlotkowskiS_mul_eq_rec (a b t c : ℝ) (u : ℕ → ℝ)
    (hu0 : c * 1 = u 0) (hu1 : c * (a * t + b) = u 1)
    (hustep : ∀ m, u (m + 2) = (1 + 2 * t) * u (m + 1) - t ^ 2 * u m) (m : ℕ) :
    c * (mlotkowskiS m a b).eval t = u m := by
  induction m using two_step_nat_ind with
  | h0 => simpa using hu0
  | h1 => simpa using hu1
  | hstep m hm hm1 => rw [eval_mlotkowskiS_add_two, hustep m, ← hm, ← hm1]; ring

private lemma eval_mlotkowskiS_two_one_trigRoot {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi) (m : ℕ) :
    Real.sin β * (mlotkowskiS m 2 1).eval (trigRoot β) =
      (-trigRoot β) ^ m * Real.sin ((m + 1 : ℝ) * β) := by
  have ht := one_add_two_trigRoot h0 hpi
  have hEq := eval_mlotkowskiS_mul_eq_rec 2 1 (trigRoot β) (Real.sin β)
    (fun k ↦ (-trigRoot β) ^ k * Real.sin (β + (k : ℕ) * β)) (by simp)
    (by
      rw [show 2 * trigRoot β + 1 = (-trigRoot β) * (2 * Real.cos β) by linarith,
        show β + (1 : ℕ) * β = 2 * β by push_cast; ring, Real.sin_two_mul]
      ring)
    (chebyshev_sin_step ht β) m
  rw [hEq]; congr 2; ring

private lemma eval_mlotkowskiS_one_half_trigRoot {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi) (m : ℕ) :
    (mlotkowskiS m 1 (1 / 2)).eval (trigRoot β) =
      (-trigRoot β) ^ m * Real.cos ((m : ℝ) * β) := by
  have ht := one_add_two_trigRoot h0 hpi
  simpa using eval_mlotkowskiS_mul_eq_rec 1 (1 / 2) (trigRoot β) 1
    (fun k ↦ (-trigRoot β) ^ k * Real.cos (0 + (k : ℕ) * β)) (by simp)
    (by simp only [one_mul, pow_one, Nat.cast_one, zero_add]; linarith)
    (chebyshev_cos_step ht 0) m

private lemma eval_mlotkowskiS_one_one_trigRoot {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi) (m : ℕ) :
    Real.sin (β / 2) * (mlotkowskiS m 1 1).eval (trigRoot β) =
      (-trigRoot β) ^ m * Real.sin ((2 * (m : ℝ) + 1) * β / 2) := by
  have ht := one_add_two_trigRoot h0 hpi
  have hEq := eval_mlotkowskiS_mul_eq_rec 1 1 (trigRoot β) (Real.sin (β / 2))
    (fun k ↦ (-trigRoot β) ^ k * Real.sin (β / 2 + (k : ℕ) * β)) (by simp)
    (by
      simp only [one_mul, pow_one, Nat.cast_one]
      have hcos2 : Real.cos β = 2 * Real.cos (β / 2) ^ 2 - 1 := by
        simpa [mul_div_cancel₀ β two_ne_zero] using Real.cos_two_mul (β / 2)
      have hsin3 : Real.sin (β / 2 + β) = Real.sin (β / 2) * (1 + 2 * Real.cos β) := by
        rw [show β / 2 + β = β / 2 + 2 * (β / 2) by ring, Real.sin_add, Real.cos_two_mul,
          Real.sin_two_mul, hcos2]
        ring
      rw [hsin3]; linear_combination Real.sin (β / 2) * ht)
    (chebyshev_sin_step ht (β / 2)) m
  rw [hEq]; congr 2; ring

private lemma eval_mlotkowskiS_three_one_trigRoot {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi)
    (m : ℕ) :
    Real.cos (β / 2) * (mlotkowskiS m 3 1).eval (trigRoot β) =
      (-trigRoot β) ^ m * Real.cos ((2 * (m : ℝ) + 1) * β / 2) := by
  have ht := one_add_two_trigRoot h0 hpi
  have hEq := eval_mlotkowskiS_mul_eq_rec 3 1 (trigRoot β) (Real.cos (β / 2))
    (fun k ↦ (-trigRoot β) ^ k * Real.cos (β / 2 + (k : ℕ) * β)) (by simp)
    (by
      simp only [one_mul, pow_one, Nat.cast_one]
      have hsq := Real.sin_sq_add_cos_sq (β / 2)
      have hcos2 : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
        have hc2 : Real.cos β = 2 * Real.cos (β / 2) ^ 2 - 1 := by
          simpa [mul_div_cancel₀ β two_ne_zero] using Real.cos_two_mul (β / 2)
        linarith
      have hcos3 : Real.cos (β / 2 + β) = Real.cos (β / 2) * (2 * Real.cos β - 1) := by
        rw [show β / 2 + β = β / 2 + 2 * (β / 2) by ring, Real.cos_add, Real.cos_two_mul,
          Real.sin_two_mul, hcos2]
        linear_combination 2 * Real.cos (β / 2) * hsq
      rw [hcos3]; linear_combination Real.cos (β / 2) * ht)
    (chebyshev_cos_step ht (β / 2)) m
  rw [hEq]; congr 2; ring

private lemma eq_C_inv_leadingCoeff_mul_prod_trigRoot (n : ℕ) (a b c : ℝ)
    (hc : a * n - n + 1 = c) (hc_ne : c ≠ 0) (β : ℕ → ℝ)
    (hβ_mem : ∀ k ∈ Finset.Icc 1 n, β k ∈ Set.Ioo 0 Real.pi)
    (hβ_inj : Set.InjOn β ↑(Finset.Icc 1 n))
    (hroot : ∀ k ∈ Finset.Icc 1 n, (mlotkowskiS n a b).eval (trigRoot (β k)) = 0) :
    C (1 / c) * mlotkowskiS n a b =
      ∏ k ∈ Finset.Icc 1 n, (X + C (1 / (2 + 2 * Real.cos (β k)))) := by
  have hlead : a * n - n + 1 ≠ 0 := by rwa [hc]
  let r : ℕ → ℝ := fun k ↦ trigRoot (β k)
  have hr_inj : Set.InjOn r ↑(Finset.Icc 1 n) :=
    trigRoot_strictAntiOn.injOn.comp hβ_inj fun k hk ↦ hβ_mem k hk
  have hdvd : (∏ k ∈ Finset.Icc 1 n, (X - C (r k))) ∣ mlotkowskiS n a b :=
    Finset.prod_dvd_of_coprime
      (fun _ hi _ hj hij ↦ pairwise_coprime_X_sub_C Function.injective_id (hr_inj.ne hi hj hij))
      fun k hk ↦ dvd_iff_isRoot.mpr (hroot k hk)
  have hdeg_eq :
      (mlotkowskiS n a b).natDegree ≤ (∏ k ∈ Finset.Icc 1 n, (X - C (r k))).natDegree := by
    rw [natDegree_mlotkowskiS_eq hlead, natDegree_finsetProd_X_sub_C_eq_card, Nat.card_Icc]; omega
  have hfac := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (monic_prod_X_sub_C r (Finset.Icc 1 n)) hdvd hdeg_eq
  rw [leadingCoeff_mlotkowskiS_eq hlead, hc] at hfac
  rw [hfac, ← mul_assoc, ← C_mul, one_div_mul_cancel hc_ne, C_1, one_mul]
  exact Finset.prod_congr rfl fun k _ ↦ by simp only [r, trigRoot, neg_div, map_neg, sub_neg_eq_add]

private lemma affine_angle_mem_and_injOn (n : ℕ) {u v d : ℝ} (hu : 0 < u) (hv : v < u)
    (hd : 0 < d) (hub : u * n - v < d) :
    (∀ k ∈ Finset.Icc 1 n, (u * (k : ℝ) - v) * Real.pi / d ∈ Set.Ioo 0 Real.pi) ∧
      Set.InjOn (fun k : ℕ ↦ (u * (k : ℝ) - v) * Real.pi / d) ↑(Finset.Icc 1 n) := by
  refine ⟨fun k hk ↦ ?_, fun i _ j _ hij ↦ ?_⟩
  · rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.2
    have hlow : 0 < u * (k : ℝ) - v := by nlinarith
    have hhigh : u * (k : ℝ) - v < d := by nlinarith
    exact ⟨div_pos (mul_pos hlow Real.pi_pos) hd, (div_lt_iff₀ hd).mpr
      (by rw [mul_comm Real.pi d]; exact mul_lt_mul_of_pos_right hhigh Real.pi_pos)⟩
  · have hpi_d : Real.pi / d ≠ 0 := (div_pos Real.pi_pos hd).ne'
    have hmul : (u * (i : ℝ) - v) * (Real.pi / d) = (u * (j : ℝ) - v) * (Real.pi / d) := by
      simpa [mul_div_assoc] using hij
    have hlin := mul_right_cancel₀ hpi_d hmul
    exact_mod_cast (show (i : ℝ) = j by nlinarith)

/-- Trigonometric root factorization of $\frac{1}{n+1} S_n(2, 1; X)$ in $\mathbb{R}[X]$ for
`1 ≤ n`. -/
theorem mlotkowskiS_two_one_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    C (1 / (n + 1 : ℝ)) * mlotkowskiS n 2 1 =
      ∏ k ∈ Finset.Icc 1 n, (X + C (1 / (2 + 2 * Real.cos (k * Real.pi / (n + 1))))) := by
  have ⟨hmem, hinj⟩ := affine_angle_mem_and_injOn n (u := 1) (v := 0) (d := n + 1)
    one_pos one_pos (by positivity) (by linarith)
  refine eq_C_inv_leadingCoeff_mul_prod_trigRoot n 2 1 (n + 1) (by ring) (by positivity)
    (fun k ↦ (k : ℝ) * Real.pi / (n + 1)) (by simpa using hmem) (by simpa using hinj) fun k hk ↦ ?_
  have ⟨h0, hpi⟩ : (k : ℝ) * Real.pi / (n + 1) ∈ Set.Ioo 0 Real.pi := by simpa using hmem k hk
  have hid := eval_mlotkowskiS_two_one_trigRoot h0 hpi n
  have hden : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [show (n + 1 : ℝ) * ((k : ℝ) * Real.pi / (n + 1)) = (k : ℝ) * Real.pi by field_simp [hden],
    Real.sin_nat_mul_pi, mul_zero] at hid
  exact (mul_eq_zero.mp hid).resolve_left (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'

/-- Pointwise trigonometric product formula for $\frac{1}{n+1} S_n(2, 1; t)$ for `1 ≤ n`. -/
theorem eval_mlotkowskiS_two_one_eq_prod {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (1 / (n + 1 : ℝ)) * (mlotkowskiS n 2 1).eval t =
      ∏ k ∈ Finset.Icc 1 n, (t + 1 / (2 + 2 * Real.cos (k * Real.pi / (n + 1)))) := by
  simpa [eval_prod] using congrArg (eval t) (mlotkowskiS_two_one_eq_prod hn)

/-- Trigonometric root factorization of $S_n(1, 1/2; X)$ in $\mathbb{R}[X]$ for `1 ≤ n`. -/
theorem mlotkowskiS_one_half_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    mlotkowskiS n 1 (1 / 2) =
      ∏ k ∈ Finset.Icc 1 n, (X + C (1 / (2 + 2 * Real.cos ((2 * k - 1) * Real.pi / (2 * n))))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have ⟨hmem, hinj⟩ := affine_angle_mem_and_injOn n (u := 2) (v := 1) (d := 2 * n)
    two_pos one_lt_two (by positivity) (by linarith)
  have hfac := eq_C_inv_leadingCoeff_mul_prod_trigRoot n 1 (1 / 2) 1 (by ring) one_ne_zero
    (fun k ↦ (2 * (k : ℝ) - 1) * Real.pi / (2 * n)) hmem hinj fun k hk ↦ ?_
  · simpa using hfac
  · have ⟨h0, hpi⟩ := hmem k hk
    rw [eval_mlotkowskiS_one_half_trigRoot h0 hpi n]
    rw [Finset.mem_Icc] at hk
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hangle : (n : ℝ) * ((2 * (k : ℝ) - 1) * Real.pi / (2 * n)) =
        ((k - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      rw [Nat.cast_sub hk.1]; field_simp [hn_ne]; ring
    rw [hangle, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]

/-- Pointwise trigonometric product formula for $S_n(1, 1/2; t)$ for `1 ≤ n`. -/
theorem eval_mlotkowskiS_one_half_eq_prod {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (mlotkowskiS n 1 (1 / 2)).eval t =
      ∏ k ∈ Finset.Icc 1 n, (t + 1 / (2 + 2 * Real.cos ((2 * k - 1) * Real.pi / (2 * n)))) := by
  simpa [eval_prod] using congrArg (eval t) (mlotkowskiS_one_half_eq_prod hn)

/-- Trigonometric root factorization of $S_n(1, 1; X)$ in $\mathbb{R}[X]$ for `1 ≤ n`. -/
theorem mlotkowskiS_one_one_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    mlotkowskiS n 1 1 =
      ∏ k ∈ Finset.Icc 1 n, (X + C (1 / (2 + 2 * Real.cos (2 * k * Real.pi / (2 * n + 1))))) := by
  have ⟨hmem, hinj⟩ := affine_angle_mem_and_injOn n (u := 2) (v := 0) (d := 2 * n + 1)
    two_pos two_pos (by positivity) (by linarith)
  have hfac := eq_C_inv_leadingCoeff_mul_prod_trigRoot n 1 1 1 (by ring) one_ne_zero
    (fun k ↦ 2 * (k : ℝ) * Real.pi / (2 * n + 1)) (by simpa using hmem) (by simpa using hinj)
    fun k hk ↦ ?_
  · simpa using hfac
  · have ⟨h0, hpi⟩ : 2 * (k : ℝ) * Real.pi / (2 * n + 1) ∈ Set.Ioo 0 Real.pi := by
      simpa using hmem k hk
    have hid := eval_mlotkowskiS_one_one_trigRoot h0 hpi n
    have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    rw [show (2 * (n : ℝ) + 1) * (2 * (k : ℝ) * Real.pi / (2 * n + 1)) / 2 = (k : ℝ) * Real.pi by
        field_simp [hden], Real.sin_nat_mul_pi, mul_zero] at hid
    have hsin_pos : 0 < Real.sin (2 * (k : ℝ) * Real.pi / (2 * n + 1) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact (mul_eq_zero.mp hid).resolve_left hsin_pos.ne'

/-- Pointwise trigonometric product formula for $S_n(1, 1; t)$ for `1 ≤ n`. -/
theorem eval_mlotkowskiS_one_one_eq_prod {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (mlotkowskiS n 1 1).eval t =
      ∏ k ∈ Finset.Icc 1 n, (t + 1 / (2 + 2 * Real.cos (2 * k * Real.pi / (2 * n + 1)))) := by
  simpa [eval_prod] using congrArg (eval t) (mlotkowskiS_one_one_eq_prod hn)

/-- Trigonometric root factorization of $\frac{1}{2n+1} S_n(3, 1; X)$ in $\mathbb{R}[X]$ for
`1 ≤ n`. -/
theorem mlotkowskiS_three_one_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    C (1 / (2 * n + 1 : ℝ)) * mlotkowskiS n 3 1 =
      ∏ k ∈ Finset.Icc 1 n,
        (X + C (1 / (2 + 2 * Real.cos ((2 * k - 1) * Real.pi / (2 * n + 1))))) := by
  have ⟨hmem, hinj⟩ := affine_angle_mem_and_injOn n (u := 2) (v := 1) (d := 2 * n + 1)
    two_pos one_lt_two (by positivity) (by linarith)
  refine eq_C_inv_leadingCoeff_mul_prod_trigRoot n 3 1 (2 * n + 1) (by ring) (by positivity)
    (fun k ↦ (2 * (k : ℝ) - 1) * Real.pi / (2 * n + 1)) hmem hinj fun k hk ↦ ?_
  have ⟨h0, hpi⟩ := hmem k hk
  have hid := eval_mlotkowskiS_three_one_trigRoot h0 hpi n
  rw [Finset.mem_Icc] at hk
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hangle : (2 * (n : ℝ) + 1) * ((2 * (k : ℝ) - 1) * Real.pi / (2 * n + 1)) / 2 =
      ((k - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
    rw [Nat.cast_sub hk.1]; field_simp [hden]; ring
  rw [hangle, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero] at hid
  have hcos_pos : 0 < Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * n + 1) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  exact (mul_eq_zero.mp hid).resolve_left hcos_pos.ne'

/-- Pointwise trigonometric product formula for $\frac{1}{2n+1} S_n(3, 1; t)$ for `1 ≤ n`. -/
theorem eval_mlotkowskiS_three_one_eq_prod {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (1 / (2 * n + 1 : ℝ)) * (mlotkowskiS n 3 1).eval t =
      ∏ k ∈ Finset.Icc 1 n, (t + 1 / (2 + 2 * Real.cos ((2 * k - 1) * Real.pi / (2 * n + 1)))) := by
  simpa [eval_prod] using congrArg (eval t) (mlotkowskiS_three_one_eq_prod hn)

/-! ### Cassini-type identity -/

/-- Cassini-type polynomial identity
$S_n(2, 1; X) S_n(a, b; X) - S_{n-1}(2, 1; X) S_{n+1}(a, b; X) = X^{2n}$ for `1 ≤ n`. -/
theorem mlotkowskiS_two_one_mul_sub {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    mlotkowskiS n 2 1 * mlotkowskiS n a b - mlotkowskiS (n - 1) 2 1 * mlotkowskiS (n + 1) a b =
      X ^ (2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [Nat.zero_add, mlotkowskiS_add_two, mlotkowskiS_one, mlotkowskiS_zero, map_one,
      map_ofNat, Nat.mul_one]
    ring
  | succ m ih =>
    have hstep : mlotkowskiS (m + 2) 2 1 * mlotkowskiS (m + 2) a b -
        mlotkowskiS (m + 1) 2 1 * mlotkowskiS (m + 3) a b =
        X ^ 2 * (mlotkowskiS (m + 1) 2 1 * mlotkowskiS (m + 1) a b -
          mlotkowskiS m 2 1 * mlotkowskiS (m + 2) a b) := by
      rw [mlotkowskiS_add_two m 2 1, mlotkowskiS_add_two (m + 1) a b]; ring
    rw [hstep, ih, ← pow_add, show 2 + 2 * (m + 1) = 2 * (m + 2) by omega]

/-- Pointwise Cassini-type identity
$S_n(2, 1; t) S_n(a, b; t) - S_{n-1}(2, 1; t) S_{n+1}(a, b; t) = t^{2n}$ for `1 ≤ n`. -/
theorem eval_mlotkowskiS_two_one_mul_sub {n : ℕ} (hn : 1 ≤ n) (a b t : ℝ) :
    (mlotkowskiS n 2 1).eval t * (mlotkowskiS n a b).eval t -
        (mlotkowskiS (n - 1) 2 1).eval t * (mlotkowskiS (n + 1) a b).eval t =
      t ^ (2 * n) := by
  simpa using congrArg (eval t) (mlotkowskiS_two_one_mul_sub hn a b)

/-! ### Threshold monotonicity and sign characterizations -/

/-- The threshold sequence `mlotkowskiThreshold` is strictly increasing for indices `1 ≤ m < n`. -/
theorem mlotkowskiThreshold_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    mlotkowskiThreshold m < mlotkowskiThreshold n := by
  rw [mlotkowskiThreshold_of_two_le (by omega : 2 ≤ n)]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [mlotkowskiThreshold_one]; exact EReal.bot_lt_coe _
  · rw [mlotkowskiThreshold_of_two_le hm2, EReal.coe_lt_coe_iff]
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm2
    have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hm_pos : (0 : ℝ) < m := by linarith
    have hn_pos : (0 : ℝ) < n := by linarith
    exact trigRoot_strictAntiOn
      ⟨by positivity, (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩
      ⟨by positivity, (div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])⟩
      (div_lt_div_of_pos_left Real.pi_pos hm_pos (by exact_mod_cast hmn))

/-- Every threshold `mlotkowskiThreshold n` with `1 ≤ n` is strictly bounded above by `-1 / 4`. -/
theorem mlotkowskiThreshold_lt_neg_quarter {n : ℕ} (hn : 1 ≤ n) :
    mlotkowskiThreshold n < ((-1 / 4 : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [mlotkowskiThreshold_one]; exact EReal.bot_lt_coe _
  · rw [mlotkowskiThreshold_of_two_le hn2, EReal.coe_lt_coe_iff]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn2
    have hpi_n : Real.pi / n < Real.pi := (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])
    have hd : 0 < 2 + 2 * Real.cos (Real.pi / n) := two_add_two_cos_pos (by positivity) hpi_n
    have hcos_lt : Real.cos (Real.pi / n) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, hpi_n.le⟩ (by positivity)
    rw [div_lt_div_iff₀ hd (by norm_num)]; linarith

private lemma eval_mlotkowskiS_two_one_eq_mul_prod_sub {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (mlotkowskiS m 2 1).eval t =
      (m + 1 : ℝ) * ∏ k ∈ Finset.Icc 1 m, (t - trigRoot (k * Real.pi / (m + 1))) := by
  have hprod := eval_mlotkowskiS_two_one_eq_prod hm t
  have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  calc
    (mlotkowskiS m 2 1).eval t =
        (m + 1 : ℝ) * ((1 / (m + 1 : ℝ)) * (mlotkowskiS m 2 1).eval t) := by field_simp [hm_ne]
    _ = (m + 1 : ℝ) * ∏ k ∈ Finset.Icc 1 m, (t - trigRoot (k * Real.pi / (m + 1))) := by
      rw [hprod]; congr 1
      exact Finset.prod_congr rfl fun k _ ↦ by simp [trigRoot, sub_eq_add_neg, neg_div]

/-- For `1 ≤ n`, if `mlotkowskiThreshold n < t`, then $S_{n-1}(2, 1; t) > 0$. -/
theorem eval_mlotkowskiS_two_one_pos_of_threshold_lt {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : mlotkowskiThreshold n < (t : EReal)) :
    0 < (mlotkowskiS (n - 1) 2 1).eval t := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rw [eval_mlotkowskiS_two_one_eq_mul_prod_sub (by omega : 1 ≤ n - 1) t]
    rw [mlotkowskiThreshold_of_two_le hn2, EReal.coe_lt_coe_iff] at ht
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub hn]; ring
    refine mul_pos (by positivity) (Finset.prod_pos fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk; rw [hn_cast]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkn : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hroot_le : trigRoot ((k : ℝ) * Real.pi / n) ≤ trigRoot (Real.pi / n) := by
      rcases eq_or_lt_of_le hk1 with hkeq | hkgt
      · rw [← hkeq, one_mul]
      · exact (trigRoot_strictAntiOn
          ⟨by positivity, (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩
          ⟨by positivity, (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩
          (div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hn_pos)).le
    have ht_gt : trigRoot (Real.pi / n) < t := ht
    linarith

private lemma tail_prod_pos_of_threshold_lt {n : ℕ} {t : ℝ}
    (hlo : mlotkowskiThreshold n < (t : EReal)) :
    0 < ∏ k ∈ Finset.Icc 2 n, (t - trigRoot ((k : ℝ) * Real.pi / (n + 1))) := by
  refine Finset.prod_pos fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hn2 : 2 ≤ n := le_trans hk.1 hk.2
  rw [mlotkowskiThreshold_of_two_le hn2, EReal.coe_lt_coe_iff] at hlo
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < n + 1 := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.2
  have hn2_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hangle_lt : Real.pi / n < (k : ℝ) * Real.pi / (n + 1) := by
    rw [div_lt_div_iff₀ hn_pos hn1_pos]
    have hkn_lt : (n : ℝ) + 1 < (k : ℝ) * n := by nlinarith
    calc Real.pi * ((n : ℝ) + 1) < Real.pi * ((k : ℝ) * n) :=
          mul_lt_mul_of_pos_left hkn_lt Real.pi_pos
      _ = (k : ℝ) * Real.pi * n := by ring
  have hroot_lt : trigRoot ((k : ℝ) * Real.pi / (n + 1)) < trigRoot (Real.pi / n) :=
    trigRoot_strictAntiOn
      ⟨by positivity, (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩
      ⟨by positivity, (div_lt_iff₀ hn1_pos).mpr (by nlinarith [Real.pi_pos])⟩
      hangle_lt
  have hlo' : trigRoot (Real.pi / n) < t := hlo
  linarith

private lemma icc_one_eq_insert_icc_two {n : ℕ} (hn : 1 ≤ n) :
    Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- For `1 ≤ n`, if $t_n < t < t_{n+1}$, then $S_{n-1}(2, 1; t) > 0$ and $S_n(2, 1; t) < 0$. -/
theorem eval_mlotkowskiS_two_one_signs_of_between_thresholds {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (hlo : mlotkowskiThreshold n < (t : EReal))
    (hhi : (t : EReal) < mlotkowskiThreshold (n + 1)) :
    0 < (mlotkowskiS (n - 1) 2 1).eval t ∧ (mlotkowskiS n 2 1).eval t < 0 := by
  refine ⟨eval_mlotkowskiS_two_one_pos_of_threshold_lt hn hlo, ?_⟩
  rw [mlotkowskiThreshold_of_two_le (by omega : 2 ≤ n + 1), EReal.coe_lt_coe_iff] at hhi
  rw [eval_mlotkowskiS_two_one_eq_mul_prod_sub hn t, icc_one_eq_insert_icc_two hn,
    Finset.prod_insert (by simp)]
  have h1 : t - trigRoot ((1 : ℕ) * Real.pi / (n + 1)) < 0 := by
    push_cast at hhi ⊢; rw [one_mul]; exact sub_neg.mpr hhi
  exact mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_neg_of_pos h1 (tail_prod_pos_of_threshold_lt hlo))

/-- For `1 ≤ n`, if $t_{n+1} < t$, then both $S_{n-1}(2, 1; t) > 0$ and $S_n(2, 1; t) > 0$. -/
theorem eval_mlotkowskiS_two_one_signs_of_threshold_lt {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : mlotkowskiThreshold (n + 1) < (t : EReal)) :
    0 < (mlotkowskiS (n - 1) 2 1).eval t ∧ 0 < (mlotkowskiS n 2 1).eval t := by
  have hlo : mlotkowskiThreshold n < (t : EReal) :=
    (mlotkowskiThreshold_strictMono hn (Nat.lt_succ_self n)).trans ht
  exact ⟨eval_mlotkowskiS_two_one_pos_of_threshold_lt hn hlo,
    eval_mlotkowskiS_two_one_pos_of_threshold_lt (by omega : 1 ≤ n + 1) ht⟩

/-- For `2 ≤ k`, if $t_{k-1} < t \le t_k$, then $S_{k-2}(2, 1; t) > 0$ and
$S_{k-1}(2, 1; t) \le 0$. -/
theorem eval_mlotkowskiS_two_one_nonpos_of_le_threshold {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (hlo : mlotkowskiThreshold (k - 1) < (t : EReal))
    (hhi : (t : EReal) ≤ mlotkowskiThreshold k) :
    0 < (mlotkowskiS (k - 2) 2 1).eval t ∧ (mlotkowskiS (k - 1) 2 1).eval t ≤ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at hlo ⊢
  refine ⟨eval_mlotkowskiS_two_one_pos_of_threshold_lt hn hlo, ?_⟩
  rw [mlotkowskiThreshold_of_two_le hk, EReal.coe_le_coe_iff] at hhi
  rw [eval_mlotkowskiS_two_one_eq_mul_prod_sub hn t, icc_one_eq_insert_icc_two hn,
    Finset.prod_insert (by simp)]
  have h1 : t - trigRoot ((1 : ℕ) * Real.pi / (n + 1)) ≤ 0 := by
    push_cast at hhi ⊢; rw [one_mul]; exact sub_nonpos.mpr hhi
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonpos_of_nonneg h1 (tail_prod_pos_of_threshold_lt hlo).le)

/-! ### Decomposition, binomial sum, and radical formulas for $S_n(1, s + 1; t)$ -/

/-- Affine decomposition $S_n(1, s + 1; X) = S_n(1, 1; X) + s S_{n-1}(2, 1; X)$ in
$\mathbb{R}[X]$ for `1 ≤ n`. -/
theorem mlotkowskiS_one_add_one {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    mlotkowskiS n 1 (s + 1) = mlotkowskiS n 1 1 + C s * mlotkowskiS (n - 1) 2 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn; simp only [Nat.add_sub_cancel]
  induction m using two_step_nat_ind with
  | h0 => simp only [Nat.zero_add, mlotkowskiS_one, mlotkowskiS_zero, C_add, map_one]; ring
  | h1 =>
    simp only [Nat.reduceAdd, mlotkowskiS_add_two, mlotkowskiS_one, mlotkowskiS_zero, C_add,
      map_one, map_ofNat]; ring
  | hstep m hm hm1 =>
    rw [mlotkowskiS_add_two (m + 1) 1 (s + 1), hm1, hm, mlotkowskiS_add_two (m + 1) 1 1,
      mlotkowskiS_add_two m 2 1]; ring

/-- Pointwise affine decomposition $S_n(1, s + 1; t) = S_n(1, 1; t) + s S_{n-1}(2, 1; t)$ for
`1 ≤ n`. -/
theorem eval_mlotkowskiS_one_add_one {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    (mlotkowskiS n 1 (s + 1)).eval t =
      (mlotkowskiS n 1 1).eval t + s * (mlotkowskiS (n - 1) 2 1).eval t := by
  simpa using congrArg (eval t) (mlotkowskiS_one_add_one hn s)

/-- Binomial expansion $S_n(1, 1; X) = \sum_{k=0}^n \binom{2n-k}{k} X^k$ for all `n : ℕ`. -/
theorem mlotkowskiS_one_one_eq_sum (n : ℕ) :
    mlotkowskiS n 1 1 = ∑ k ∈ Finset.range (n + 1), C (Nat.choose (2 * n - k) k : ℝ) * X ^ k := by
  simpa [chooseSumPoly] using (chooseSumPoly_eq_mlotkowskiS (Nat.zero_le 1) n).symm

/-- Explicit binomial polynomial expansion of $S_n(1, s + 1; X)$ for `1 ≤ n`. -/
theorem mlotkowskiS_one_add_one_eq_sum {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    mlotkowskiS n 1 (s + 1) =
      (∑ k ∈ Finset.range (n + 1), C (Nat.choose (2 * n - k) k : ℝ) * X ^ k) +
        C s * (∑ k ∈ Finset.range n, C (Nat.choose (2 * n - 1 - k) k : ℝ) * X ^ k) := by
  rw [mlotkowskiS_one_add_one hn s, mlotkowskiS_one_one_eq_sum n,
    ← mlotkowskiW_eq_mlotkowskiS (n - 1), mlotkowskiW_def]
  congr 2; rw [show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; rw [show 2 * (n - 1) - k + 1 = 2 * n - 1 - k by omega]

/-- Pointwise binomial sum expansion of $S_n(1, s + 1; t)$ for `1 ≤ n`. -/
theorem eval_mlotkowskiS_one_add_one_eq_sum {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    (mlotkowskiS n 1 (s + 1)).eval t =
      (∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n - k) k : ℝ) * t ^ k) +
        s * (∑ k ∈ Finset.range n, (Nat.choose (2 * n - 1 - k) k : ℝ) * t ^ k) := by
  rw [mlotkowskiS_one_add_one_eq_sum hn s]; simp [eval_finsetSum]

/-- Complex Binet radical formula for $S_n(1, s + 1; t)$ for `t ≠ -1 / 4`. -/
theorem coe_eval_mlotkowskiS_one_add_one_eq (n : ℕ) (s : ℝ) {t : ℝ} (ht : t ≠ -1 / 4) :
    (↑((mlotkowskiS n 1 (s + 1)).eval t) : ℂ) =
      (1 / (2 ^ (n + 1) * (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ))) *
        (((1 + 2 * s + (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)) *
            (1 + 2 * t + (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)) ^ n) -
          ((1 + 2 * s - (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)) *
            (1 + 2 * t - (1 + 4 * (t : ℂ)) ^ (2⁻¹ : ℂ)) ^ n)) := by
  rw [coe_eval_mlotkowskiS_eq n 1 (s + 1) ht]; push_cast; ring

/-- Pure-real Binet radical formula for $S_n(1, s + 1; t)$ in terms of `Real.sqrt (1 + 4 * t)` when
`-1 / 4 < t`. -/
theorem eval_mlotkowskiS_one_add_one_eq_sqrt_of_gt (n : ℕ) (s : ℝ) {t : ℝ} (ht : -1 / 4 < t) :
    (mlotkowskiS n 1 (s + 1)).eval t =
      (1 / (2 ^ (n + 1) * Real.sqrt (1 + 4 * t))) *
        (((1 + 2 * s + Real.sqrt (1 + 4 * t)) * (1 + 2 * t + Real.sqrt (1 + 4 * t)) ^ n) -
          ((1 + 2 * s - Real.sqrt (1 + 4 * t)) * (1 + 2 * t - Real.sqrt (1 + 4 * t)) ^ n)) := by
  rw [eval_mlotkowskiS_eq_sqrt_of_gt n 1 (s + 1) ht]; ring

/-- Special value of $S_n(1, s + 1; t)$ at $t = -1 / 4$:
$S_n(1, s + 1; -1/4) = (4 n s + 2 n + 1) / 4^n$. -/
theorem eval_mlotkowskiS_one_add_one_neg_quarter (n : ℕ) (s : ℝ) :
    (mlotkowskiS n 1 (s + 1)).eval (-1 / 4) = (4 * n * s + 2 * n + 1) / 4 ^ n := by
  rw [eval_mlotkowskiS_neg_quarter n 1 (s + 1)]; ring

end Papers.arxiv_2201_01351
