/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyu Ren, "A Generalization of
   Newton–Maclaurin’s Inequalities", arXiv:2205.00873, https://arxiv.org/abs/2205.00873, DOI:
   https://doi.org/10.1093/imrn/rnad120. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Homogenize
public import Papers.arxiv_2205_00873.Defs
public import Papers.arxiv_2205_00873.Sylvester

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Homogeneous Derivative Formula and Quadratic/Cubic Reductions

This module applies Sylvester's real-rootedness and multiplicity-lifting lemmas to the
homogenization `homogPoly n x` of `∏ i, (X - C (x i))`, obtaining the reduced quadratic and
cubic splitting polynomials and triple-root equality collapse.

## Main declarations

* `Papers.arxiv_2205_00873.homogPoly`: homogenization of `∏ i : Fin n, (X - C (x i))` in
  degree `n`.
* `Papers.arxiv_2205_00873.aeval_X_one_iterate_pderiv_homogPoly`: closed-form formula for
  `∂_t^a ∂_s^b F(X, 1)`.
* `Papers.arxiv_2205_00873.quadratic_form_splits`: splitting of
  `E_{k-1}(x) X^2 - 2 E_k(x) X + E_{k+1}(x)` over `ℝ`.
* `Papers.arxiv_2205_00873.cubic_form_splits`,
  `Papers.arxiv_2205_00873.cubic_splits_caseA`,
  `Papers.arxiv_2205_00873.cubic_splits_caseB`: splitting of the reduced cubic and extraction
  of 3-tuples `z` / `w`.
* `Papers.arxiv_2205_00873.const_of_cubic_triple_root`: equality collapse when the reduced cubic
  has a nonzero triple root.

## Source correspondence

* `main.tex`: Section 2, polynomial homogenization and cubic
  reduction.

## Formalization Notes

None in this module.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2205_00873

section DerivativeFormulaAndReduction

/-- Explicit formula for `(pderiv 0)^[a] ((pderiv 1)^[b] (X 0 ^ p * X 1 ^ q))`. -/
private theorem iterate_pderiv_X_pow_mul_X_pow (a b p q : ℕ) :
    (MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b]
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ p * MvPolynomial.X 1 ^ q)) =
      if a ≤ p ∧ b ≤ q then
        MvPolynomial.C (((Nat.descFactorial p a : ℕ) : ℝ) * (Nat.descFactorial q b : ℕ)) *
          MvPolynomial.X 0 ^ (p - a) * MvPolynomial.X 1 ^ (q - b)
      else 0 := by
  have h1 : ∀ k r : ℕ, (MvPolynomial.pderiv 1)^[k]
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ p * MvPolynomial.X 1 ^ r) =
      if k ≤ r then
        MvPolynomial.C ((Nat.descFactorial r k : ℕ) : ℝ) *
          MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ (r - k)
      else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply', ih r]
      split_ifs with hk1 hk2 hk2
      · rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
          mul_zero, zero_mul, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
          mul_one]
        have hsub : r - k - 1 = r - (k + 1) := by omega
        rw [hsub, Nat.descFactorial_succ, Nat.cast_mul, map_mul]
        simp only [← map_natCast MvPolynomial.C]
        ring
      · rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
          mul_zero, zero_mul, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
          mul_one]
        have hrk : r - k = 0 := by omega
        simp [hrk]
      · omega
      · simp
  have h0 : ∀ k r : ℕ, (MvPolynomial.pderiv 0)^[k]
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ r * MvPolynomial.X 1 ^ (q - b)) =
      if k ≤ r then
        MvPolynomial.C ((Nat.descFactorial r k : ℕ) : ℝ) *
          MvPolynomial.X 0 ^ (r - k) * MvPolynomial.X 1 ^ (q - b)
      else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply', ih r]
      split_ifs with hk1 hk2 hk2
      · rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
          mul_zero, mul_zero, add_zero]
        have hsub : r - k - 1 = r - (k + 1) := by omega
        rw [hsub, Nat.descFactorial_succ, Nat.cast_mul, map_mul]
        simp only [← map_natCast MvPolynomial.C]
        ring
      · rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
          mul_zero, mul_zero, add_zero]
        have hrk : r - k = 0 := by omega
        simp [hrk]
      · omega
      · simp
  have hlin : ∀ (c : ℝ) (f : MvPolynomial (Fin 2) ℝ),
      (MvPolynomial.pderiv 0)^[a] (MvPolynomial.C c * f) =
        MvPolynomial.C c * (MvPolynomial.pderiv 0)^[a] f := by
    intro c f
    induction a with
    | zero => rfl
    | succ a iha => rw [Function.iterate_succ_apply', iha, MvPolynomial.pderiv_C_mul,
        Function.iterate_succ_apply']
  have hlin0 : (MvPolynomial.pderiv 0)^[a] (0 : MvPolynomial (Fin 2) ℝ) = 0 := by
    clear hlin
    induction a with
    | zero => rfl
    | succ a iha => rw [Function.iterate_succ_apply', iha, map_zero]
  rw [h1 b q]
  by_cases hb : b ≤ q <;> by_cases ha : a ≤ p
  · simp only [ha, hb, and_self, ↓reduceIte, mul_assoc, hlin, h0 a p, map_mul]
    ring
  · simp only [ha, hb, false_and, ↓reduceIte, mul_assoc, hlin, h0 a p, mul_zero]
  · simp only [ha, hb, and_false, ↓reduceIte, hlin0]
  · simp only [ha, hb, and_self, ↓reduceIte, hlin0]

/-- Homogenization of `P(t) = ∏ (t - x_i)` in degree `n`. -/
@[expose] noncomputable def homogPoly (n : ℕ) (x : Fin n → ℝ) : MvPolynomial (Fin 2) ℝ :=
  (∏ i : Fin n, (X - C (x i))).homogenize n

/-- Definitional unfolding of `homogPoly`. -/
theorem homogPoly_def (n : ℕ) (x : Fin n → ℝ) :
    homogPoly n x = (∏ i : Fin n, (X - C (x i))).homogenize n := rfl

/-- The homogenized polynomial `homogPoly n x` is homogeneous of degree `n`. -/
theorem homogPoly_isHomogeneous (n : ℕ) (x : Fin n → ℝ) :
    (homogPoly n x).IsHomogeneous n :=
  isHomogeneous_homogenize _

/-- Evaluating `homogPoly n x` at `(X, 1)` recovers `∏ i : Fin n, (X - C (x i))`. -/
theorem aeval_X_one_homogPoly (n : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.aeval ![X, (1 : ℝ[X])] (homogPoly n x) = ∏ i : Fin n, (X - C (x i)) := by
  rw [homogPoly_def, aeval_homogenize_X_one]
  exact (natDegree_finsetProd_X_sub_C_eq_card Finset.univ x).trans_le (by simp)

/-- The dehomogenization `(homogPoly n x)(X, 1)` splits over `ℝ`. -/
theorem homogPoly_splits (n : ℕ) (x : Fin n → ℝ) :
    (MvPolynomial.aeval ![X, (1 : ℝ[X])] (homogPoly n x)).Splits := by
  rw [aeval_X_one_homogPoly]
  exact Splits.prod fun i _ ↦ Splits.X_sub_C (x i)

/-- Binomial expansion of `homogPoly n x` in terms of `esymmMean n m x`. -/
theorem homogPoly_eq_sum (n : ℕ) (x : Fin n → ℝ) :
    homogPoly n x = ∑ m ∈ Finset.range (n + 1),
      MvPolynomial.C ((-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * esymmMean n m x) *
        MvPolynomial.X 0 ^ (n - m) * MvPolynomial.X 1 ^ m := by
  rw [homogPoly_def, prod_X_sub_C_eq_sum_esymmMean, homogenize_finsetSum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [homogenize_C_mul, homogenize_X_pow (Nat.sub_le n m), Nat.sub_sub_self hmn]
  ring

/-- Helper for linear action of `(pderiv 0)^[a] ∘ (pderiv 1)^[b]` on sums. -/
private theorem iterate_pderiv_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ)
    (a b : ℕ) :
    (MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] (∑ i ∈ s, f i)) =
      ∑ i ∈ s, (MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] (f i)) := by
  have hb : (MvPolynomial.pderiv 1)^[b] (∑ i ∈ s, f i) =
      ∑ i ∈ s, (MvPolynomial.pderiv 1)^[b] (f i) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      simp [Function.iterate_succ_apply']
  rw [hb]
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp [Function.iterate_succ_apply']

private theorem iterate_pderiv_C_mul (c : ℝ) (f : MvPolynomial (Fin 2) ℝ) (a b : ℕ) :
    (MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] (MvPolynomial.C c * f)) =
      MvPolynomial.C c * (MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] f) := by
  have hb : (MvPolynomial.pderiv 1)^[b] (MvPolynomial.C c * f) =
      MvPolynomial.C c * (MvPolynomial.pderiv 1)^[b] f := by
    induction b with
    | zero => rfl
    | succ b ih => rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_C_mul,
        Function.iterate_succ_apply']
  rw [hb]
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_C_mul,
      Function.iterate_succ_apply']

/-- Combinatorial identity: `C(n, m) * descFactorial (n - m) a * descFactorial m b =
(n! / (n - a - b)!) * C(n - a - b, m - b)` when `b ≤ m` and `m + a ≤ n`. -/
private theorem choose_mul_descFactorial_eq {n m a b : ℕ} (hbm : b ≤ m) (hma : m + a ≤ n) :
    Nat.choose n m * Nat.descFactorial (n - m) a * Nat.descFactorial m b =
      (Nat.factorial n / Nat.factorial (n - a - b)) * Nat.choose (n - a - b) (m - b) := by
  have hmn : m ≤ n := by omega
  have h1 : Nat.choose n m * Nat.factorial m * Nat.factorial (n - m) = Nat.factorial n := by
    have := Nat.choose_mul_factorial_mul_factorial hmn
    linarith
  have h2 : Nat.factorial (n - m - a) * Nat.descFactorial (n - m) a = Nat.factorial (n - m) :=
    Nat.factorial_mul_descFactorial (by omega)
  have h3 : Nat.factorial (m - b) * Nat.descFactorial m b = Nat.factorial m :=
    Nat.factorial_mul_descFactorial hbm
  have h4 : Nat.choose (n - a - b) (m - b) * Nat.factorial (m - b) *
      Nat.factorial ((n - a - b) - (m - b)) = Nat.factorial (n - a - b) :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hsub : (n - a - b) - (m - b) = n - m - a := by omega
  rw [hsub] at h4
  have h5 : Nat.factorial (n - a - b) ∣ Nat.factorial n := Nat.factorial_dvd_factorial (by omega)
  have h6 : (Nat.factorial n / Nat.factorial (n - a - b)) * Nat.factorial (n - a - b) =
      Nat.factorial n := Nat.div_mul_cancel h5
  have hpos1 : 0 < Nat.factorial (m - b) := Nat.factorial_pos _
  have hpos2 : 0 < Nat.factorial (n - m - a) := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos1 hpos2)
  calc (Nat.choose n m * Nat.descFactorial (n - m) a * Nat.descFactorial m b) *
        (Nat.factorial (m - b) * Nat.factorial (n - m - a))
      = Nat.choose n m * (Nat.factorial (m - b) * Nat.descFactorial m b) *
          (Nat.factorial (n - m - a) * Nat.descFactorial (n - m) a) := by ring
    _ = Nat.choose n m * Nat.factorial m * Nat.factorial (n - m) := by rw [h2, h3]
    _ = Nat.factorial n := h1
    _ = (Nat.factorial n / Nat.factorial (n - a - b)) * Nat.factorial (n - a - b) := h6.symm
    _ = (Nat.factorial n / Nat.factorial (n - a - b)) *
          (Nat.choose (n - a - b) (m - b) * Nat.factorial (m - b) * Nat.factorial (n - m - a)) := by
        rw [h4]
    _ = ((Nat.factorial n / Nat.factorial (n - a - b)) * Nat.choose (n - a - b) (m - b)) *
          (Nat.factorial (m - b) * Nat.factorial (n - m - a)) := by ring

/-- Exact formula for `(pderiv 0)^[a] ((pderiv 1)^[b] (homogPoly n x))` evaluated at `(X, 1)`. -/
theorem aeval_X_one_iterate_pderiv_homogPoly {n a b : ℕ} (hab : a + b ≤ n) (x : Fin n → ℝ) :
    MvPolynomial.aeval ![X, (1 : ℝ[X])]
      ((MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] (homogPoly n x))) =
      C ((-1 : ℝ) ^ b * ((Nat.factorial n / Nat.factorial (n - a - b) : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (n - a - b + 1),
          C ((-1 : ℝ) ^ j * (Nat.choose (n - a - b) j : ℝ) * esymmMean n (b + j) x) *
            X ^ (n - a - b - j) := by
  rw [homogPoly_eq_sum, iterate_pderiv_sum]
  simp_rw [mul_assoc, iterate_pderiv_C_mul, ← mul_assoc, iterate_pderiv_X_pow_mul_X_pow]
  rw [map_sum]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      MvPolynomial.aeval ![X, (1 : ℝ[X])]
        (MvPolynomial.C ((-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * esymmMean n m x) *
          if a ≤ n - m ∧ b ≤ m then
            MvPolynomial.C (((Nat.descFactorial (n - m) a : ℕ) : ℝ) *
              (Nat.descFactorial m b : ℕ)) *
              MvPolynomial.X 0 ^ (n - m - a) * MvPolynomial.X 1 ^ (m - b)
          else 0) =
      if b ≤ m ∧ m ≤ n - a then
        C ((-1 : ℝ) ^ b * ((Nat.factorial n / Nat.factorial (n - a - b) : ℕ) : ℝ)) *
          (C ((-1 : ℝ) ^ (m - b) * (Nat.choose (n - a - b) (m - b) : ℝ) * esymmMean n m x) *
            X ^ (n - a - b - (m - b)))
      else 0 := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    split_ifs with h1 h2 h2
    · have hbm : b ≤ m := h1.2
      have hma : m + a ≤ n := by omega
      have hcomb := choose_mul_descFactorial_eq hbm hma
      have hcombR : (Nat.choose n m : ℝ) * (Nat.descFactorial (n - m) a : ℝ) *
          (Nat.descFactorial m b : ℝ) =
          ((Nat.factorial n / Nat.factorial (n - a - b) : ℕ) : ℝ) *
            (Nat.choose (n - a - b) (m - b) : ℝ) := by
        exact_mod_cast hcomb
      have hpow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ b * (-1 : ℝ) ^ (m - b) := by
        rw [← pow_add, Nat.add_sub_of_le hbm]
      have hexp : n - m - a = n - a - b - (m - b) := by omega
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, algebraMap_eq]
      rw [hexp]
      have hlhs : C (-1 : ℝ) ^ m * C (Nat.choose n m : ℝ) * C (esymmMean n m x) *
            (C ((Nat.descFactorial (n - m) a : ℕ) : ℝ) *
              C ((Nat.descFactorial m b : ℕ) : ℝ) * X ^ (n - a - b - (m - b))) =
          C ((-1 : ℝ) ^ b * ((Nat.factorial n / Nat.factorial (n - a - b) : ℕ) : ℝ)) *
            (C ((-1 : ℝ) ^ (m - b) * (Nat.choose (n - a - b) (m - b) : ℝ) *
              esymmMean n m x) * X ^ (n - a - b - (m - b))) := by
        rw [← C_pow]
        simp only [← mul_assoc]
        simp only [← C_mul]
        congr 1
        congr 1
        rw [hpow]
        calc (-1 : ℝ) ^ b * (-1 : ℝ) ^ (m - b) * (Nat.choose n m : ℝ) * esymmMean n m x *
              ((Nat.descFactorial (n - m) a : ℕ) : ℝ) * ((Nat.descFactorial m b : ℕ) : ℝ)
            = (-1 : ℝ) ^ b * (-1 : ℝ) ^ (m - b) *
                ((Nat.choose n m : ℝ) * (Nat.descFactorial (n - m) a : ℝ) *
                  (Nat.descFactorial m b : ℕ)) * esymmMean n m x := by ring
          _ = (-1 : ℝ) ^ b * ((Nat.factorial n / Nat.factorial (n - a - b) : ℕ) : ℝ) *
                ((-1 : ℝ) ^ (m - b) * (Nat.choose (n - a - b) (m - b) : ℝ) *
                  esymmMean n m x) := by rw [hcombR]; ring
      simpa only [map_mul, map_pow, map_neg, map_one, map_natCast] using hlhs
    · exfalso; omega
    · exfalso; omega
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ ↦ m - b) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_range]
    omega
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_filter] at hm₁ hm₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨b + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩,
      by omega⟩
  · intro m hm
    rw [Finset.mem_filter] at hm
    rw [Nat.add_sub_of_le hm.2.1]

/-- Helper: canceling a nonzero constant factor preserves `Splits`. -/
private theorem splits_of_C_mul_splits {c : ℝ} (hc : c ≠ 0) {q : ℝ[X]}
    (h : (C c * q).Splits) : q.Splits := by
  have hq : q = C c⁻¹ * (C c * q) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [hq]
  exact Splits.C_mul h c⁻¹

/-- Exact quadratic polynomial obtained from
`(pderiv 0)^[n - 1 - k] ((pderiv 1)^[k - 1] (homogPoly n x))`:
`E_{k-1}(x) X^2 - 2 E_k(x) X + E_{k+1}(x)` splits over `ℝ`. -/
theorem quadratic_form_splits {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    (x : Fin n → ℝ) :
    (C (esymmMean n (k - 1) x) * X ^ 2 - C (2 * esymmMean n k x) * X +
      C (esymmMean n (k + 1) x)).Splits := by
  have hab : (n - 1 - k) + (k - 1) ≤ n := by omega
  have hsub : n - (n - 1 - k) - (k - 1) = 2 := by omega
  have hsp := (splits_iterate_pderiv (homogPoly_isHomogeneous n x) (homogPoly_splits n x)
    (n - 1 - k) (k - 1)).2
  rw [aeval_X_one_iterate_pderiv_homogPoly hab, hsub] at hsp
  have hfac : ((-1 : ℝ) ^ (k - 1) * ((Nat.factorial n / Nat.factorial 2 : ℕ) : ℝ)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr ?_)
    have hdvd : Nat.factorial 2 ∣ Nat.factorial n := Nat.factorial_dvd_factorial hn
    have hpos : 0 < Nat.factorial n := Nat.factorial_pos n
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.factorial_pos 2))
  have hsum : ∑ j ∈ Finset.range 3,
      C ((-1 : ℝ) ^ j * (Nat.choose 2 j : ℝ) * esymmMean n (k - 1 + j) x) * X ^ (2 - j) =
      C (esymmMean n (k - 1) x) * X ^ 2 - C (2 * esymmMean n k x) * X +
        C (esymmMean n (k + 1) x) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (Nat.choose 2 0 : ℝ) = 1 := by norm_num
    have h1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
    have h2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
    have hk0 : k - 1 + 0 = k - 1 := by omega
    have hk1' : k - 1 + 1 = k := by omega
    have hk2' : k - 1 + 2 = k + 1 := by omega
    simp only [h0, h1, h2, hk0, hk1', hk2', pow_zero, pow_one, one_mul, mul_one,
      Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, C_1, map_neg, map_mul, map_ofNat]
    rw [show (-1 : ℝ) ^ 2 = 1 by norm_num]
    simp only [map_one, one_mul]
    ring
  rw [hsum] at hsp
  exact splits_of_C_mul_splits hfac hsp

/-- Exact cubic polynomial obtained from
`(pderiv 0)^[n - 2 - k] ((pderiv 1)^[k - 1] (homogPoly n x))`:
`E_{k-1}(x) X^3 - 3 E_k(x) X^2 + 3 E_{k+1}(x) X - E_{k+2}(x)` splits over `ℝ`. -/
theorem cubic_form_splits {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    (x : Fin n → ℝ) :
    (C (esymmMean n (k - 1) x) * X ^ 3 - C (3 * esymmMean n k x) * X ^ 2 +
      C (3 * esymmMean n (k + 1) x) * X - C (esymmMean n (k + 2) x)).Splits := by
  have hab : (n - 2 - k) + (k - 1) ≤ n := by omega
  have hsub : n - (n - 2 - k) - (k - 1) = 3 := by omega
  have hsp := (splits_iterate_pderiv (homogPoly_isHomogeneous n x) (homogPoly_splits n x)
    (n - 2 - k) (k - 1)).2
  rw [aeval_X_one_iterate_pderiv_homogPoly hab, hsub] at hsp
  have hfac : ((-1 : ℝ) ^ (k - 1) * ((Nat.factorial n / Nat.factorial 3 : ℕ) : ℝ)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr ?_)
    have hdvd : Nat.factorial 3 ∣ Nat.factorial n := Nat.factorial_dvd_factorial hn
    have hpos : 0 < Nat.factorial n := Nat.factorial_pos n
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.factorial_pos 3))
  have hsum : ∑ j ∈ Finset.range 4,
      C ((-1 : ℝ) ^ j * (Nat.choose 3 j : ℝ) * esymmMean n (k - 1 + j) x) * X ^ (3 - j) =
      C (esymmMean n (k - 1) x) * X ^ 3 - C (3 * esymmMean n k x) * X ^ 2 +
        C (3 * esymmMean n (k + 1) x) * X - C (esymmMean n (k + 2) x) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h0 : (Nat.choose 3 0 : ℝ) = 1 := by norm_num
    have h1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
    have h2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
    have h3 : (Nat.choose 3 3 : ℝ) = 1 := by norm_num
    have hk0 : k - 1 + 0 = k - 1 := by omega
    have hk1' : k - 1 + 1 = k := by omega
    have hk2' : k - 1 + 2 = k + 1 := by omega
    have hk3' : k - 1 + 3 = k + 2 := by omega
    simp only [h0, h1, h2, h3, hk0, hk1', hk2', hk3', pow_zero, pow_one, one_mul, mul_one,
      Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, C_1,
      map_neg, map_mul, map_ofNat]
    rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, show (-1 : ℝ) ^ 3 = -1 by norm_num]
    simp only [map_one, map_neg, one_mul, neg_mul]
    ring
  rw [hsum] at hsp
  exact splits_of_C_mul_splits hfac hsp

/-- Extracting a `Fin 3 → ℝ` root tuple from a degree-3 real-split polynomial. -/
private theorem exists_fin3_roots_of_card_eq_three {s : Multiset ℝ} (hs : s.card = 3) :
    ∃ z : Fin 3 → ℝ, s = {z 0, z 1, z 2} := by
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hs
  exact ⟨![a, b, c], by simp⟩

private theorem cubic_natDegree_le (a b c d : ℝ) :
    (C a * X ^ 3 - C (3 * b) * X ^ 2 + C (3 * c) * X - C d).natDegree ≤ 3 := by
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_X_pow_le a 3).trans (by norm_num))
      ((natDegree_C_mul_X_pow_le (3 * b) 2).trans (by norm_num))))
      ((natDegree_C_mul_le (3 * c) X).trans (by simp))))
    (by simp))

private theorem monic_cubic_vieta (w : Fin 3 → ℝ) :
    ∏ i : Fin 3, (X - C (w i)) =
      X ^ 3 - C (3 * esymmMean 3 1 w) * X ^ 2 +
        C (3 * esymmMean 3 2 w) * X - C (esymmMean 3 3 w) := by
  rw [prod_X_sub_C_eq_sum_esymmMean, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : (Nat.choose 3 0 : ℝ) = 1 := by norm_num
  have hc1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
  have hc2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
  have hc3 : (Nat.choose 3 3 : ℝ) = 1 := by norm_num
  simp only [esymmMean_zero, hc0, hc1, hc2, hc3, pow_zero, pow_one, one_mul, mul_one,
    Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self,
    map_one, map_neg, map_mul, map_ofNat]
  rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, show (-1 : ℝ) ^ 3 = -1 by norm_num]
  simp only [map_one, map_neg, one_mul, neg_mul]
  ring

/-- Cubic reduction when `E_{k-1}(x) ≠ 0`: there exists a 3-tuple `z : Fin 3 → ℝ` whose elementary
symmetric means equal `E_k/E_{k-1}`, `E_{k+1}/E_{k-1}`, `E_{k+2}/E_{k-1}` and whose monic cubic
factors `E_{k-1} t^3 - 3 E_k t^2 + 3 E_{k+1} t - E_{k+2}`. -/
theorem cubic_splits_caseA {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    {x : Fin n → ℝ} (hne : esymmMean n (k - 1) x ≠ 0) :
    ∃ z : Fin 3 → ℝ,
      esymmMean 3 1 z = esymmMean n k x / esymmMean n (k - 1) x ∧
      esymmMean 3 2 z = esymmMean n (k + 1) x / esymmMean n (k - 1) x ∧
      esymmMean 3 3 z = esymmMean n (k + 2) x / esymmMean n (k - 1) x ∧
      C (esymmMean n (k - 1) x) * ∏ i : Fin 3, (X - C (z i)) =
        C (esymmMean n (k - 1) x) * X ^ 3 - C (3 * esymmMean n k x) * X ^ 2 +
          C (3 * esymmMean n (k + 1) x) * X - C (esymmMean n (k + 2) x) := by
  set a := esymmMean n (k - 1) x
  set b := esymmMean n k x
  set c := esymmMean n (k + 1) x
  set d := esymmMean n (k + 2) x
  set q : ℝ[X] := C a * X ^ 3 - C (3 * b) * X ^ 2 + C (3 * c) * X - C d
  have hsp : q.Splits := cubic_form_splits hn hk1 hk2 x
  have hcoeff3 : q.coeff 3 = a := by
    simp only [q, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hdeg3 : q.natDegree = 3 :=
    le_antisymm (cubic_natDegree_le a b c d)
      (le_natDegree_of_ne_zero (by rw [hcoeff3]; exact hne))
  have hlc : q.leadingCoeff = a := by rw [leadingCoeff, hdeg3, hcoeff3]
  have hcard : q.roots.card = 3 := by rw [← hsp.natDegree_eq_card_roots, hdeg3]
  obtain ⟨z, hz⟩ := exists_fin3_roots_of_card_eq_three hcard
  have hfac : q = C a * ∏ i : Fin 3, (X - C (z i)) := by
    have h := hsp.eq_prod_roots
    rw [hlc, hz] at h
    simpa [Fin.prod_univ_three, mul_assoc] using h
  have hmonic : ∏ i : Fin 3, (X - C (z i)) =
      X ^ 3 - C (3 * (b / a)) * X ^ 2 + C (3 * (c / a)) * X - C (d / a) := by
    have hq_div : ∏ i : Fin 3, (X - C (z i)) = C a⁻¹ * q := by
      rw [hfac, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul]
    rw [hq_div]
    simp only [q, mul_sub, mul_add, ← mul_assoc, ← C_mul]
    have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ hne
    have h2 : a⁻¹ * (3 * b) = 3 * (b / a) := by ring
    have h3 : a⁻¹ * (3 * c) = 3 * (c / a) := by ring
    have h4 : a⁻¹ * d = d / a := by ring
    rw [h1, C_1, one_mul, mul_assoc a⁻¹, h2, mul_assoc a⁻¹, h3, h4]
  have hvieta := monic_cubic_vieta z
  have hcoeff2 := congrArg (fun f : ℝ[X] ↦ f.coeff 2) (hvieta.symm.trans hmonic)
  have hcoeff1 := congrArg (fun f : ℝ[X] ↦ f.coeff 1) (hvieta.symm.trans hmonic)
  have hcoeff0 := congrArg (fun f : ℝ[X] ↦ f.coeff 0) (hvieta.symm.trans hmonic)
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    at hcoeff2 hcoeff1 hcoeff0
  norm_num at hcoeff2 hcoeff1 hcoeff0
  refine ⟨z, ?_, hcoeff1, ?_, hfac.symm⟩
  · rw [esymmMean_one (by norm_num)]
    simpa using hcoeff2
  · rw [esymmMean_self, hcoeff0]

/-- Cubic reduction when `E_{k+2}(x) ≠ 0`: there exists a 3-tuple `w : Fin 3 → ℝ` whose elementary
symmetric means equal `E_{k+1}/E_{k+2}`, `E_k/E_{k+2}`, `E_{k-1}/E_{k+2}` and whose monic cubic
factors `E_{k+2} s^3 - 3 E_{k+1} s^2 + 3 E_k s - E_{k-1}`. -/
theorem cubic_splits_caseB {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    {x : Fin n → ℝ} (hne : esymmMean n (k + 2) x ≠ 0) :
    ∃ w : Fin 3 → ℝ,
      esymmMean 3 1 w = esymmMean n (k + 1) x / esymmMean n (k + 2) x ∧
      esymmMean 3 2 w = esymmMean n k x / esymmMean n (k + 2) x ∧
      esymmMean 3 3 w = esymmMean n (k - 1) x / esymmMean n (k + 2) x ∧
      C (esymmMean n (k + 2) x) * ∏ i : Fin 3, (X - C (w i)) =
        C (esymmMean n (k + 2) x) * X ^ 3 - C (3 * esymmMean n (k + 1) x) * X ^ 2 +
          C (3 * esymmMean n k x) * X - C (esymmMean n (k - 1) x) := by
  set a := esymmMean n (k - 1) x
  set b := esymmMean n k x
  set c := esymmMean n (k + 1) x
  set d := esymmMean n (k + 2) x
  set qA : ℝ[X] := C a * X ^ 3 - C (3 * b) * X ^ 2 + C (3 * c) * X - C d
  have hspA : qA.Splits := cubic_form_splits hn hk1 hk2 x
  have hdegA : qA.natDegree ≤ 3 := cubic_natDegree_le a b c d
  have hrefl : -qA.reflect 3 = C d * X ^ 3 - C (3 * c) * X ^ 2 + C (3 * b) * X - C a := by
    ext i
    rcases i with _ | _ | _ | _ | i
    · simp only [qA, coeff_neg, coeff_reflect, revAt_le (by omega : 0 ≤ 3),
        ↓reduceIte, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    · simp only [qA, coeff_neg, coeff_reflect, revAt_le (by omega : 1 ≤ 3),
        ↓reduceIte, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    · simp only [qA, coeff_neg, coeff_reflect, revAt_le (by omega : 2 ≤ 3),
        ↓reduceIte, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    · simp only [qA, coeff_neg, coeff_reflect, revAt_le (by omega : 3 ≤ 3),
        ↓reduceIte, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    · have hi : 3 < i + 4 := by omega
      simp only [coeff_neg, coeff_reflect, revAt_eq_self_of_lt hi,
        coeff_eq_zero_of_natDegree_lt (hdegA.trans_lt hi), neg_zero, coeff_sub, coeff_add,
        coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
  set qB : ℝ[X] := C d * X ^ 3 - C (3 * c) * X ^ 2 + C (3 * b) * X - C a
  have hspB : qB.Splits := by
    rw [← hrefl, splits_neg_iff]
    exact splits_reflect_of_splits hspA hdegA
  have hcoeff3 : qB.coeff 3 = d := by
    simp only [qB, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hdeg3 : qB.natDegree = 3 :=
    le_antisymm (cubic_natDegree_le d c b a)
      (le_natDegree_of_ne_zero (by rw [hcoeff3]; exact hne))
  have hlc : qB.leadingCoeff = d := by rw [leadingCoeff, hdeg3, hcoeff3]
  have hcard : qB.roots.card = 3 := by rw [← hspB.natDegree_eq_card_roots, hdeg3]
  obtain ⟨w, hw⟩ := exists_fin3_roots_of_card_eq_three hcard
  have hfac : qB = C d * ∏ i : Fin 3, (X - C (w i)) := by
    have h := hspB.eq_prod_roots
    rw [hlc, hw] at h
    simpa [Fin.prod_univ_three, mul_assoc] using h
  have hmonic : ∏ i : Fin 3, (X - C (w i)) =
      X ^ 3 - C (3 * (c / d)) * X ^ 2 + C (3 * (b / d)) * X - C (a / d) := by
    have hq_div : ∏ i : Fin 3, (X - C (w i)) = C d⁻¹ * qB := by
      rw [hfac, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul]
    rw [hq_div]
    simp only [qB, mul_sub, mul_add, ← mul_assoc, ← C_mul]
    have h1 : d⁻¹ * d = 1 := inv_mul_cancel₀ hne
    have h2 : d⁻¹ * (3 * c) = 3 * (c / d) := by ring
    have h3 : d⁻¹ * (3 * b) = 3 * (b / d) := by ring
    have h4 : d⁻¹ * a = a / d := by ring
    rw [h1, C_1, one_mul, mul_assoc d⁻¹, h2, mul_assoc d⁻¹, h3, h4]
  have hvieta := monic_cubic_vieta w
  have hcoeff2 := congrArg (fun f : ℝ[X] ↦ f.coeff 2) (hvieta.symm.trans hmonic)
  have hcoeff1 := congrArg (fun f : ℝ[X] ↦ f.coeff 1) (hvieta.symm.trans hmonic)
  have hcoeff0 := congrArg (fun f : ℝ[X] ↦ f.coeff 0) (hvieta.symm.trans hmonic)
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    at hcoeff2 hcoeff1 hcoeff0
  norm_num at hcoeff2 hcoeff1 hcoeff0
  refine ⟨w, ?_, hcoeff1, ?_, hfac.symm⟩
  · rw [esymmMean_one (by norm_num)]
    simpa using hcoeff2
  · rw [esymmMean_self, hcoeff0]

/-- Climbing from a nonzero multiple root of `(pderiv 0)^[a] ((pderiv 1)^[b] (homogPoly n x))`
of multiplicity `r` (with `r ≥ 2` and `a + b + r = n`) forces all entries of `x` to equal `α`. -/
theorem all_eq_of_iterate_pderiv_rootMultiplicity {n a b r : ℕ} (hr : 2 ≤ r)
    (hsum : a + b + r = n) {x : Fin n → ℝ} {α : ℝ} (hα : α ≠ 0)
    (hne : MvPolynomial.aeval ![X, (1 : ℝ[X])]
      ((MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] (homogPoly n x))) ≠ 0)
    (hmult : r ≤ (MvPolynomial.aeval ![X, (1 : ℝ[X])] ((MvPolynomial.pderiv 0)^[a]
      ((MvPolynomial.pderiv 1)^[b] (homogPoly n x)))).rootMultiplicity α) :
    ∀ i : Fin n, x i = α := by
  have hb := splits_iterate_pderiv (homogPoly_isHomogeneous n x) (homogPoly_splits n x) 0 b
  simp only [Function.iterate_zero, id_eq, Nat.sub_zero] at hb
  obtain ⟨hne1, hmult1⟩ :=
    rootMultiplicity_of_iterate_pderiv_zero hb.1 hb.2 a hne (α := α) (by omega)
  have hlt1 : 1 < (MvPolynomial.aeval ![X, (1 : ℝ[X])]
      ((MvPolynomial.pderiv 1)^[b] (homogPoly n x))).rootMultiplicity α := by
    omega
  obtain ⟨hne0, hmult0⟩ :=
    rootMultiplicity_of_iterate_pderiv_one (homogPoly_isHomogeneous n x) (homogPoly_splits n x)
      b hne1 hα hlt1
  rw [aeval_X_one_homogPoly] at hmult0
  have hn_le : n ≤ (∏ i : Fin n, (X - C (x i))).rootMultiplicity α := by
    omega
  have hroots_le : Multiset.replicate n α ≤ (∏ i : Fin n, (X - C (x i))).roots := by
    rw [Multiset.le_iff_count]
    intro y
    rw [Multiset.count_replicate]
    split_ifs with hy
    · subst hy
      rw [count_roots]
      exact hn_le
    · exact Nat.zero_le _
  have hP_splits : (∏ i : Fin n, (X - C (x i))).Splits := by
    rw [← aeval_X_one_homogPoly]
    exact homogPoly_splits n x
  have hcard : (∏ i : Fin n, (X - C (x i))).roots.card = n := by
    rw [← hP_splits.natDegree_eq_card_roots, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ, Fintype.card_fin]
  have hroots_eq : (∏ i : Fin n, (X - C (x i))).roots = Multiset.replicate n α :=
    (Multiset.eq_of_le_of_card_le hroots_le (by simp [hcard])).symm
  have hP_roots : (∏ i : Fin n, (X - C (x i))).roots = Finset.univ.val.map x := by
    have hprod : ∏ i : Fin n, (X - C (x i)) =
        ((Finset.univ.val.map x).map (X - C ·)).prod := by
      simp [Finset.prod_eq_multiset_prod, Function.comp_def]
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  intro i
  have hi : x i ∈ (∏ j : Fin n, (X - C (x j))).roots := by
    rw [hP_roots]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
  rw [hroots_eq] at hi
  exact Multiset.eq_of_mem_replicate hi

/-- If the reduced cubic `E_{k-1} X^3 - 3 E_k X^2 + 3 E_{k+1} X - E_{k+2}` has a nonzero triple
root `α` (and `E_{k-1}(x) ≠ 0`), then all entries of `x` are equal. -/
theorem const_of_cubic_triple_root {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    {x : Fin n → ℝ} (hne : esymmMean n (k - 1) x ≠ 0) {α : ℝ} (hα : α ≠ 0)
    (htriple : C (esymmMean n (k - 1) x) * (X - C α) ^ 3 =
      C (esymmMean n (k - 1) x) * X ^ 3 - C (3 * esymmMean n k x) * X ^ 2 +
        C (3 * esymmMean n (k + 1) x) * X - C (esymmMean n (k + 2) x)) :
    ∀ i j : Fin n, x i = x j := by
  set a := n - 2 - k
  set b := k - 1
  have hab : a + b ≤ n := by omega
  have hsub : n - a - b = 3 := by omega
  have hG : MvPolynomial.aeval ![X, (1 : ℝ[X])]
      ((MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] (homogPoly n x))) =
      C ((-1 : ℝ) ^ b * ((Nat.factorial n / Nat.factorial 3 : ℕ) : ℝ) *
        esymmMean n (k - 1) x) * (X - C α) ^ 3 := by
    rw [aeval_X_one_iterate_pderiv_homogPoly hab, hsub]
    have hsum : ∑ j ∈ Finset.range 4,
        C ((-1 : ℝ) ^ j * (Nat.choose 3 j : ℝ) * esymmMean n (b + j) x) * X ^ (3 - j) =
        C (esymmMean n (k - 1) x) * X ^ 3 - C (3 * esymmMean n k x) * X ^ 2 +
          C (3 * esymmMean n (k + 1) x) * X - C (esymmMean n (k + 2) x) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      have h0 : (Nat.choose 3 0 : ℝ) = 1 := by norm_num
      have h1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
      have h2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
      have h3 : (Nat.choose 3 3 : ℝ) = 1 := by norm_num
      have hk0 : b + 0 = k - 1 := by omega
      have hk1' : b + 1 = k := by omega
      have hk2' : b + 2 = k + 1 := by omega
      have hk3' : b + 3 = k + 2 := by omega
      simp only [h0, h1, h2, h3, hk0, hk1', hk2', hk3', pow_zero, pow_one, one_mul, mul_one,
        Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, C_1,
        map_neg, map_mul, map_ofNat]
      rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, show (-1 : ℝ) ^ 3 = -1 by norm_num]
      simp only [map_one, map_neg, one_mul, neg_mul]
      ring
    rw [hsum, ← htriple, ← mul_assoc, ← C_mul]
  have hfac : ((-1 : ℝ) ^ b * ((Nat.factorial n / Nat.factorial 3 : ℕ) : ℝ) *
      esymmMean n (k - 1) x) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr ?_)) hne
    have hdvd : Nat.factorial 3 ∣ Nat.factorial n := Nat.factorial_dvd_factorial hn
    have hpos : 0 < Nat.factorial n := Nat.factorial_pos n
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.factorial_pos 3))
  have hG_ne : MvPolynomial.aeval ![X, (1 : ℝ[X])]
      ((MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] (homogPoly n x))) ≠ 0 := by
    rw [hG]
    exact mul_ne_zero (C_ne_zero.mpr hfac) (pow_ne_zero 3 (X_sub_C_ne_zero α))
  have hG_mult : (MvPolynomial.aeval ![X, (1 : ℝ[X])]
      ((MvPolynomial.pderiv 0)^[a]
        ((MvPolynomial.pderiv 1)^[b] (homogPoly n x)))).rootMultiplicity α = 3 := by
    rw [hG, rootMultiplicity_C_mul hfac, rootMultiplicity_X_sub_C_pow]
  have hall := all_eq_of_iterate_pderiv_rootMultiplicity (r := 3) (by norm_num) (by omega) hα
    hG_ne (by omega)
  intro i j
  rw [hall i, hall j]

end DerivativeFormulaAndReduction

end Papers.arxiv_2205_00873
