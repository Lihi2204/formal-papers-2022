module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "Tur\'an
   Inequalities for Infinite Product Generating Functions", arXiv:2207.09409,
   https://arxiv.org/abs/2207.09409, DOI: https://doi.org/10.1007/s11139-023-00763-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09409.AssocPoly
public import Papers.arxiv_2207_09409.Defs

import Mathlib.Analysis.Polynomial.Basic

/-!
# Basic Formulas for $P_n^g(X)$ and $\Delta_n^g(X)$

Explicit small polynomials, degree and leading-coefficient identities, coefficient formulas
$A_{n, k}^g$ and $D_{n, k}^g$, asymptotic growth as $x \to \infty$, and special-case sign
analyses for $n = 1, 2$ in Bernhard Heim and Markus Neuhauser, *Turán Inequalities for Infinite
Product Generating Functions* (`arXiv:2207.09409`).

## Main declarations

* Explicit small associated polynomials and degrees:
  `Papers.arxiv_2207_09409.assocPoly_one`, `Papers.arxiv_2207_09409.assocPoly_two`,
  `Papers.arxiv_2207_09409.assocPoly_three`, `Papers.arxiv_2207_09409.assocPoly_four`,
  `Papers.arxiv_2207_09409.coeff_assocPoly_of_gt`,
  `Papers.arxiv_2207_09409.coeff_assocPoly_self`,
  `Papers.arxiv_2207_09409.natDegree_assocPoly`,
  `Papers.arxiv_2207_09409.degree_assocPoly`.
* Coefficient formulas $A_{n, k}^g$:
  `Papers.arxiv_2207_09409.coeff_assocPoly_zero_zero`,
  `Papers.arxiv_2207_09409.coeff_assocPoly_zero`,
  `Papers.arxiv_2207_09409.coeff_assocPoly_one`,
  `Papers.arxiv_2207_09409.coeff_assocPoly_sub_one`,
  `Papers.arxiv_2207_09409.coeff_assocPoly_sub_two`,
  `Papers.arxiv_2207_09409.coeff_assocPoly_sub_three`.
* Explicit small Turán polynomials and general properties:
  `Papers.arxiv_2207_09409.turanPoly_one`, `Papers.arxiv_2207_09409.turanPoly_two`,
  `Papers.arxiv_2207_09409.turanPoly_three`,
  `Papers.arxiv_2207_09409.coeff_turanPoly_two_mul`,
  `Papers.arxiv_2207_09409.natDegree_turanPoly`,
  `Papers.arxiv_2207_09409.tendsto_eval_turanPoly_atTop`,
  `Papers.arxiv_2207_09409.coeff_turanPoly_two`,
  `Papers.arxiv_2207_09409.coeff_turanPoly_three`.
* Special cases $n = 1, 2$ for class $\mathbb{D}$, $\psi_d$, and $\sigma_d$:
  `Papers.arxiv_2207_09409.eval_turanPoly_one_pos_iff`,
  `Papers.arxiv_2207_09409.eval_turanPoly_psiSeq_one_nonneg_iff`,
  `Papers.arxiv_2207_09409.eval_turanPoly_two_eq_zero_iff`,
  `Papers.arxiv_2207_09409.eval_turanPoly_two_pos_of_nonneg`,
  `Papers.arxiv_2207_09409.eval_turanPoly_psiSeq_two_pos`,
  `Papers.arxiv_2207_09409.eval_turanPoly_sigmaSeq_two_pos`,
  `Papers.arxiv_2207_09409.turanPoly_psiSeq_one_two`.

## Source correspondence

* `HN_Turan_19072022.tex` (`arXiv:2207.09409`):
  Section 3 (`lines 488-605`), including Subsections 3.1, 3.2, and 3.3.

## Formalization Notes

See `README.md#formalization-notes` regarding the sign reversal in the inequality
$4 g_d(3) - 3 g_d(2)^2 \ge 0$ in Section 3.3 (`line 600`), formalized by
`eval_turanPoly_two_pos_of_nonneg`, `four_mul_psiSeq_two_three_sub_lt_zero`, and
`exists_memClassD_turanPoly_two_neg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_09409

open Finset Polynomial
open scoped Nat BigOperators

/-! ### 1. Coefficient recurrence, explicit small polynomials, and degrees -/

private lemma coeff_assocPoly_succ_succ {K : Type*} [Field K] (g : ℕ → K) (n j : ℕ) :
    (assocPoly g (n + 1)).coeff (j + 1) =
      (1 / ((n : K) + 1)) *
        ∑ k ∈ Finset.Icc 1 (n + 1), g k * (assocPoly g (n + 1 - k)).coeff j := by
  rw [assocPoly_succ, mul_assoc, coeff_C_mul, coeff_X_mul]
  congr 1
  have hsum : (∑ k ∈ Finset.Icc 1 (n + 1), C (g k) * assocPoly g (n + 1 - k)).coeff j =
      ∑ k ∈ Finset.Icc 1 (n + 1), (C (g k) * assocPoly g (n + 1 - k)).coeff j := by
    simpa only [Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff K j) (fun k ↦ C (g k) * assocPoly g (n + 1 - k))
        (Finset.Icc 1 (n + 1))
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul]

private lemma poly_eq_of_eval_eq {K : Type*} [Field K] [CharZero K] {p q : K[X]}
    (h : ∀ x : K, p.eval x = q.eval x) : p = q := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact Polynomial.funext h

/-- Explicit formula $P_1^g(X) = X$ for a normalized arithmetic function $g$. -/
theorem assocPoly_one {K : Type*} [Field K] {g : ℕ → K} (hg : IsNormalizedArithFun g) :
    assocPoly g 1 = X := by
  rw [assocPoly_succ]
  simp [isNormalizedArithFun_iff.mp hg]

/-- Evaluation formula $P_1^g(x) = x$. -/
theorem eval_assocPoly_one {K : Type*} [Field K] {g : ℕ → K} (hg : IsNormalizedArithFun g)
    (x : K) :
    (assocPoly g 1).eval x = x := by
  rw [assocPoly_one hg, eval_X]

/-- Evaluation formula $P_2^g(x) = \frac{x}{2}(x + g(2))$. -/
theorem eval_assocPoly_two {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) (x : K) :
    (assocPoly g 2).eval x = x / 2 * (x + g 2) := by
  rw [eval_assocPoly_succ]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [show 2 - 1 = 1 by decide, show 2 - 2 = 0 by decide, eval_assocPoly_one hg,
    eval_assocPoly_zero, isNormalizedArithFun_iff.mp hg, Nat.cast_one]
  ring

/-- Explicit formula $P_2^g(X) = \frac{1}{2} X (X + g(2))$ for a normalized arithmetic function
$g$. -/
theorem assocPoly_two {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) :
    assocPoly g 2 = C (1 / 2 : K) * X * (X + C (g 2)) := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_assocPoly_two hg]
  simp only [eval_mul, eval_add, eval_C, eval_X]
  ring

/-- Evaluation formula $P_3^g(x) = \frac{x}{6}(x^2 + 3 g(2) x + 2 g(3))$. -/
theorem eval_assocPoly_three {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) (x : K) :
    (assocPoly g 3).eval x = x / 6 * (x ^ 2 + 3 * g 2 * x + 2 * g 3) := by
  rw [eval_assocPoly_succ]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp only [show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide, show 3 - 3 = 0 by decide,
    eval_assocPoly_two hg, eval_assocPoly_one hg, eval_assocPoly_zero,
    isNormalizedArithFun_iff.mp hg, Nat.cast_ofNat]
  ring

/-- Explicit formula $P_3^g(X) = \frac{1}{6} X (X^2 + 3 g(2) X + 2 g(3))$ for a normalized
arithmetic function $g$. -/
theorem assocPoly_three {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) :
    assocPoly g 3 = C (1 / 6 : K) * X * (X ^ 2 + C (3 * g 2) * X + C (2 * g 3)) := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_assocPoly_three hg]
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  ring

/-- Evaluation formula $P_4^g(x) = \frac{x}{24}(x^3 + 6 g(2) x^2 + (8 g(3) + 3 g(2)^2) x +
6 g(4))$. -/
theorem eval_assocPoly_four {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) (x : K) :
    (assocPoly g 4).eval x =
      x / 24 * (x ^ 3 + 6 * g 2 * x ^ 2 + (8 * g 3 + 3 * g 2 ^ 2) * x + 6 * g 4) := by
  rw [eval_assocPoly_succ]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  simp only [show 4 - 1 = 3 by decide, show 4 - 2 = 2 by decide, show 4 - 3 = 1 by decide,
    show 4 - 4 = 0 by decide, eval_assocPoly_three hg, eval_assocPoly_two hg,
    eval_assocPoly_one hg, eval_assocPoly_zero, isNormalizedArithFun_iff.mp hg, Nat.cast_ofNat]
  ring

/-- Explicit formula $P_4^g(X) = \frac{1}{24} X (X^3 + 6 g(2) X^2 + (8 g(3) + 3 g(2)^2) X +
6 g(4))$ for a normalized arithmetic function $g$. -/
theorem assocPoly_four {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) :
    assocPoly g 4 =
      C (1 / 24 : K) * X *
        (X ^ 3 + C (6 * g 2) * X ^ 2 + C (8 * g 3 + 3 * g 2 ^ 2) * X + C (6 * g 4)) := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_assocPoly_four hg]
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  ring

/-- All coefficients of $P_n^g(X)$ of degree strictly larger than $n$ vanish. -/
theorem coeff_assocPoly_of_gt {K : Type*} [Field K] (g : ℕ → K) {n k : ℕ} (h : n < k) :
    (assocPoly g n).coeff k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      rw [assocPoly_zero, coeff_one]
      exact ite_eq_right_iff.mpr fun hk ↦ by omega
    | succ m =>
      cases k with
      | zero => omega
      | succ j =>
        rw [coeff_assocPoly_succ_succ]
        have hsum : ∑ i ∈ Finset.Icc 1 (m + 1), g i * (assocPoly g (m + 1 - i)).coeff j = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [ih (m + 1 - i) (by omega) (by omega), mul_zero]
        rw [hsum, mul_zero]

/-- Constant coefficient $A_{0, 0}^g = 1$. -/
theorem coeff_assocPoly_zero_zero {K : Type*} [Field K] (g : ℕ → K) :
    (assocPoly g 0).coeff 0 = 1 := by
  simp

/-- Constant coefficient $A_{n, 0}^g = 0$ for all $n \ge 1$. -/
theorem coeff_assocPoly_zero {K : Type*} [Field K] (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (assocPoly g n).coeff 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact coeff_zero_assocPoly_succ g m

/-- Linear coefficient $A_{n, 1}^g = g(n) / n$ for all $n \ge 1$. -/
theorem coeff_assocPoly_one {K : Type*} [Field K] (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (assocPoly g n).coeff 1 = g n / (n : K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeff_assocPoly_succ_succ]
  have hsum : ∑ k ∈ Finset.Icc 1 (m + 1), g k * (assocPoly g (m + 1 - k)).coeff 0 = g (m + 1) := by
    rw [Finset.sum_eq_single (m + 1)]
    · simp
    · intro k hk hne
      rw [Finset.mem_Icc] at hk
      rw [coeff_assocPoly_zero g (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  rw [hsum, Nat.cast_add, Nat.cast_one]
  ring

/-- Leading coefficient $A_{n, n}^g = 1 / n!$ for a normalized arithmetic function $g$. -/
theorem coeff_assocPoly_self {K : Type*} [Field K] {g : ℕ → K} (hg : IsNormalizedArithFun g)
    (n : ℕ) :
    (assocPoly g n).coeff n = 1 / (n.factorial : K) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [coeff_assocPoly_succ_succ]
    have hsum : ∑ k ∈ Finset.Icc 1 (m + 1), g k * (assocPoly g (m + 1 - k)).coeff m =
        1 / (m.factorial : K) := by
      rw [Finset.sum_eq_single 1]
      · simp [isNormalizedArithFun_iff.mp hg, ih]
      · intro k hk hne
        rw [Finset.mem_Icc] at hk
        rw [coeff_assocPoly_of_gt g (by omega), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot
    rw [hsum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      one_div, one_div, one_div, ← mul_inv, mul_comm]

/-- The natural degree of $P_n^g(X)$ is $n$ for every $n \in \mathbb{N}$ when $g$ is normalized. -/
theorem natDegree_assocPoly {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) (n : ℕ) :
    (assocPoly g n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact coeff_assocPoly_of_gt g hk
  · rw [coeff_assocPoly_self hg n]
    have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact div_ne_zero one_ne_zero hfac

/-- The degree of $P_n^g(X)$ is $n$ in `WithBot ℕ` for every $n \in \mathbb{N}$ when $g$ is
normalized. -/
theorem degree_assocPoly {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) (n : ℕ) :
    (assocPoly g n).degree = (n : WithBot ℕ) := by
  have hne : assocPoly g n ≠ 0 := by
    intro h0
    have hc := coeff_assocPoly_self hg n
    rw [h0, coeff_zero] at hc
    have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact div_ne_zero one_ne_zero hfac hc.symm
  rw [Polynomial.degree_eq_natDegree hne, natDegree_assocPoly hg n]

/-! ### 2. Explicit coefficient formulas $A_{n, 2}^g$ and $A_{n, n - r}^g$ ($r = 1, 2, 3$) -/

/-- Quadratic coefficient formula
$A_{n, 2}^g = \frac{1}{n} \sum_{k = 1}^{n - 1} \frac{g(k) g(n - k)}{k}$ for $n \ge 1$. -/
theorem coeff_assocPoly_two_eq_sum_div {K : Type*} [Field K] (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (assocPoly g n).coeff 2 =
      (1 / (n : K)) * ∑ k ∈ Finset.Icc 1 (n - 1), g k * g (n - k) / (k : K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeff_assocPoly_succ_succ]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  congr 1
  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hlast : g (m + 1) * (assocPoly g (m + 1 - (m + 1))).coeff 1 = 0 := by
    rw [Nat.sub_self, coeff_assocPoly_of_gt g (by omega), mul_zero]
  rw [hlast, zero_add]
  refine Finset.sum_bij (fun k _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨m + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hsub : m + 1 - (m + 1 - k) = k := by omega
    rw [coeff_assocPoly_one g (by omega), hsub]
    ring

/-- Symmetrized quadratic coefficient formula
$A_{n, 2}^g = \sum_{k = 1}^{n - 1} \frac{g(n - k) g(k)}{2 (n - k) k}$ for $n \ge 1$. -/
theorem coeff_assocPoly_two_eq_sum_half {K : Type*} [Field K] [CharZero K] (g : ℕ → K) {n : ℕ}
    (hn : 1 ≤ n) :
    (assocPoly g n).coeff 2 =
      ∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) * g k / (2 * ((n : K) - (k : K)) * (k : K)) := by
  have h1 := coeff_assocPoly_two_eq_sum_div g hn
  have hsym : ∑ k ∈ Finset.Icc 1 (n - 1), g k * g (n - k) / (k : K) =
      ∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) * g k / ((n : K) - (k : K)) := by
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hsub : n - (n - k) = k := by omega
      have hcast : ((n - k : ℕ) : K) = (n : K) - (k : K) := Nat.cast_sub (by omega)
      rw [hsub, hcast]
      ring
  have h2 : (2 : K) * (assocPoly g n).coeff 2 =
      (2 : K) * ∑ k ∈ Finset.Icc 1 (n - 1),
        g (n - k) * g k / (2 * ((n : K) - (k : K)) * (k : K)) := by
    have hadd : (2 : K) * (assocPoly g n).coeff 2 =
        (1 / (n : K)) *
          ((∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) * g k / (k : K)) +
            ∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) * g k / ((n : K) - (k : K))) := by
      have hcomm : ∑ k ∈ Finset.Icc 1 (n - 1), g k * g (n - k) / (k : K) =
          ∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) * g k / (k : K) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      calc (2 : K) * (assocPoly g n).coeff 2
          = (assocPoly g n).coeff 2 + (assocPoly g n).coeff 2 := by ring
        _ = (1 / (n : K)) * (∑ k ∈ Finset.Icc 1 (n - 1), g k * g (n - k) / (k : K)) +
            (1 / (n : K)) * (∑ k ∈ Finset.Icc 1 (n - 1), g k * g (n - k) / (k : K)) := by
              rw [h1]
        _ = (1 / (n : K)) *
            ((∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) * g k / (k : K)) +
              ∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) * g k / ((n : K) - (k : K))) := by
              conv_lhs => rhs; rw [hsym]
              rw [hcomm]; ring
    rw [hadd, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnk0 : (n : K) - (k : K) ≠ 0 := by
      rw [← Nat.cast_sub (by omega)]
      exact Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) h2

private lemma sum_Icc_trunc_coeff {K : Type*} [Field K] (g : ℕ → K) (n r : ℕ) (hr : r ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n + 1), g k * (assocPoly g (n + 1 - k)).coeff (n - r) =
      ∑ k ∈ Finset.Icc 1 (r + 1), g k * (assocPoly g (n + 1 - k)).coeff (n - r) := by
  symm
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hk ⊢; omega
  · rw [Finset.mem_Icc] at hk hnot
    rw [coeff_assocPoly_of_gt g (by omega), mul_zero]

private lemma cast_choose_succ_succ {K : Type*} [Field K] (m k : ℕ) :
    ((m + 1).choose (k + 1) : K) = (m.choose (k + 1) : K) + (m.choose k : K) := by
  rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]

private lemma cast_mul_choose {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (m : K) * ((m - 1).choose k : K) = ((k : K) + 1) * (m.choose (k + 1) : K) := by
  have hnat : m * (m - 1).choose k = m.choose (k + 1) * (k + 1) := by
    have := Nat.add_one_mul_choose_eq (m - 1) k
    rwa [Nat.sub_add_cancel hm] at this
  have hcast := congr_arg (Nat.cast (R := K)) hnat
  push_cast at hcast
  rw [hcast, mul_comm]

private lemma cast_factorial_sub {K : Type*} [Field K] {m r : ℕ} (hr : r + 1 ≤ m) :
    ((m - r).factorial : K) = ((m : K) - (r : K)) * ((m - (r + 1)).factorial : K) := by
  have hnat : (m - r).factorial = (m - r) * (m - (r + 1)).factorial := by
    have h1 : m - r = (m - (r + 1)) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [← h1]
  have hcast := congr_arg (Nat.cast (R := K)) hnat
  push_cast [Nat.cast_sub (by omega : r ≤ m)] at hcast
  exact hcast

private lemma cast_sub_ne_zero {K : Type*} [Field K] [CharZero K] {m r : ℕ} (hr : r < m) :
    (m : K) - (r : K) ≠ 0 := by
  rw [← Nat.cast_sub (by omega)]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma coeff_assocPoly_sub_one_aux {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) {n : ℕ} (hn : 1 ≤ n) :
    (assocPoly g n).coeff (n - 1) = (1 / (n.factorial : K)) * g 2 * (n.choose 2 : K) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [coeff_assocPoly_zero g le_rfl]
  | succ m hm ih =>
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, coeff_assocPoly_succ_succ, sum_Icc_trunc_coeff g m 1 hm]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hm1 : m + 1 - 1 = m := by omega
    have hm2 : m + 1 - 2 = m - 1 := by omega
    rw [hm1, hm2, isNormalizedArithFun_iff.mp hg, one_mul, ih, coeff_assocPoly_self hg (m - 1)]
    have hfac1 : ((m + 1).factorial : K) = ((m : K) + 1) * (m.factorial : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac0 : (m.factorial : K) = (m : K) * ((m - 1).factorial : K) := by
      simpa using cast_factorial_sub (K := K) (m := m) (r := 0) hm
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm10 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hfm1 : ((m - 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [cast_choose_succ_succ m 1, Nat.choose_one_right, hfac1, hfac0]
    field_simp

/-- Sub-leading coefficient $A_{n, n - 1}^g = \frac{1}{n!} g(2) \binom{n}{2}$ for $n \ge 2$. -/
theorem coeff_assocPoly_sub_one {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) {n : ℕ} (hn : 2 ≤ n) :
    (assocPoly g n).coeff (n - 1) = (1 / (n.factorial : K)) * g 2 * (n.choose 2 : K) :=
  coeff_assocPoly_sub_one_aux hg (by omega)

private lemma coeff_assocPoly_sub_two_aux {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) {n : ℕ} (hn : 2 ≤ n) :
    (assocPoly g n).coeff (n - 2) =
      (1 / (n.factorial : K)) *
        (3 * g 2 ^ 2 * (n.choose 4 : K) + 2 * g 3 * (n.choose 3 : K)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, coeff_assocPoly_zero g (by omega)]
    norm_num [Nat.choose_eq_zero_of_lt]
  | succ m hm ih =>
    have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
    rw [hsub, coeff_assocPoly_succ_succ, sum_Icc_trunc_coeff g m 2 hm]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    have hm1 : m + 1 - 1 = m := by omega
    have hm2 : m + 1 - 2 = m - 1 := by omega
    have hm3 : m + 1 - 3 = m - 2 := by omega
    have hm2_sub : m - 1 - 1 = m - 2 := by omega
    rw [hm1, hm2, hm3, isNormalizedArithFun_iff.mp hg, one_mul, ih,
      ← hm2_sub, coeff_assocPoly_sub_one_aux hg (by omega), hm2_sub,
      coeff_assocPoly_self hg (m - 2)]
    have habs1 : (m : K) * ((m - 1).choose 2 : K) = 3 * (m.choose 3 : K) := by
      have h := cast_mul_choose (K := K) (by omega : 1 ≤ m) 2
      norm_num at h; exact h
    have habs2 : (m : K) * ((m : K) - 1) = 2 * (m.choose 2 : K) := by
      have h := cast_mul_choose (K := K) (by omega : 1 ≤ m) 1
      rw [Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h
      norm_num at h; exact h
    have hfac1 : ((m + 1).factorial : K) = ((m : K) + 1) * (m.factorial : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac0 : (m.factorial : K) = (m : K) * ((m - 1).factorial : K) := by
      simpa using cast_factorial_sub (K := K) (m := m) (r := 0) (by omega)
    have hfacm1 : ((m - 1).factorial : K) = ((m : K) - 1) * ((m - 2).factorial : K) := by
      simpa using cast_factorial_sub (K := K) (m := m) (r := 1) hm
    have hm10 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmm1 : (m : K) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (K := K) (r := 1) (by omega)
    have hfm2 : ((m - 2).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [cast_choose_succ_succ m 3, cast_choose_succ_succ m 2, hfac1, hfac0, hfacm1]
    field_simp
    linear_combination g 2 ^ 2 * habs1 + g 3 * habs2

/-- Coefficient $A_{n, n - 2}^g = \frac{1}{n!}(3 g(2)^2 \binom{n}{4} + 2 g(3) \binom{n}{3})$
for $n \ge 3$. -/
theorem coeff_assocPoly_sub_two {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) {n : ℕ} (hn : 3 ≤ n) :
    (assocPoly g n).coeff (n - 2) =
      (1 / (n.factorial : K)) *
        (3 * g 2 ^ 2 * (n.choose 4 : K) + 2 * g 3 * (n.choose 3 : K)) :=
  coeff_assocPoly_sub_two_aux hg (by omega)

private lemma coeff_assocPoly_sub_three_aux {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) {n : ℕ} (hn : 3 ≤ n) :
    (assocPoly g n).coeff (n - 3) =
      (1 / (n.factorial : K)) *
        (15 * g 2 ^ 3 * (n.choose 6 : K) + 20 * g 2 * g 3 * (n.choose 5 : K) +
          6 * g 4 * (n.choose 4 : K)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, coeff_assocPoly_zero g (by omega)]
    norm_num [Nat.choose_eq_zero_of_lt]
  | succ m hm ih =>
    have hsub : m + 1 - 3 = (m - 3) + 1 := by omega
    rw [hsub, coeff_assocPoly_succ_succ, sum_Icc_trunc_coeff g m 3 hm]
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
    have hm1 : m + 1 - 1 = m := by omega
    have hm2 : m + 1 - 2 = m - 1 := by omega
    have hm3 : m + 1 - 3 = m - 2 := by omega
    have hm4 : m + 1 - 4 = m - 3 := by omega
    have hs1 : m - 1 - 2 = m - 3 := by omega
    have hs2 : m - 2 - 1 = m - 3 := by omega
    rw [hm1, hm2, hm3, hm4, isNormalizedArithFun_iff.mp hg, one_mul, ih,
      ← hs1, coeff_assocPoly_sub_two_aux hg (by omega), hs1,
      ← hs2, coeff_assocPoly_sub_one_aux hg (by omega), hs2,
      coeff_assocPoly_self hg (m - 3)]
    have habs1 : (m : K) * ((m - 1).choose 4 : K) = 5 * (m.choose 5 : K) := by
      have h := cast_mul_choose (K := K) (by omega : 1 ≤ m) 4
      norm_num at h; exact h
    have habs2 : (m : K) * ((m - 1).choose 3 : K) = 4 * (m.choose 4 : K) := by
      have h := cast_mul_choose (K := K) (by omega : 1 ≤ m) 3
      norm_num at h; exact h
    have habs3 : (m : K) * ((m : K) - 1) * ((m - 2).choose 2 : K) = 12 * (m.choose 4 : K) := by
      have h1 := cast_mul_choose (K := K) (m := m - 1) (by omega) 2
      have hsub' : m - 1 - 1 = m - 2 := by omega
      rw [hsub', Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h1
      norm_num at h1
      calc (m : K) * ((m : K) - 1) * ((m - 2).choose 2 : K)
          = (m : K) * (((m : K) - 1) * ((m - 2).choose 2 : K)) := by ring
        _ = (m : K) * (3 * ((m - 1).choose 3 : K)) := by rw [h1]
        _ = 3 * ((m : K) * ((m - 1).choose 3 : K)) := by ring
        _ = 3 * (4 * (m.choose 4 : K)) := by rw [habs2]
        _ = 12 * (m.choose 4 : K) := by ring
    have habs4 : (m : K) * ((m : K) - 1) * ((m : K) - 2) = 6 * (m.choose 3 : K) := by
      have h1 := cast_mul_choose (K := K) (m := m - 1) (by omega) 1
      have h2 := cast_mul_choose (K := K) (m := m) (by omega) 2
      have hsub' : m - 1 - 1 = m - 2 := by omega
      rw [hsub', Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_one, Nat.cast_ofNat] at h1
      norm_num at h1 h2
      calc (m : K) * ((m : K) - 1) * ((m : K) - 2)
          = (m : K) * (((m : K) - 1) * ((m : K) - 2)) := by ring
        _ = (m : K) * (2 * ((m - 1).choose 2 : K)) := by rw [h1]
        _ = 2 * ((m : K) * ((m - 1).choose 2 : K)) := by ring
        _ = 2 * (3 * (m.choose 3 : K)) := by rw [h2]
        _ = 6 * (m.choose 3 : K) := by ring
    have hfac1 : ((m + 1).factorial : K) = ((m : K) + 1) * (m.factorial : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac0 : (m.factorial : K) = (m : K) * ((m - 1).factorial : K) := by
      simpa using cast_factorial_sub (K := K) (m := m) (r := 0) (by omega)
    have hfacm1 : ((m - 1).factorial : K) = ((m : K) - 1) * ((m - 2).factorial : K) := by
      simpa using cast_factorial_sub (K := K) (m := m) (r := 1) (by omega)
    have hfacm2 : ((m - 2).factorial : K) = ((m : K) - 2) * ((m - 3).factorial : K) := by
      simpa using cast_factorial_sub (K := K) (m := m) (r := 2) hm
    have hm10 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmm1 : (m : K) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (K := K) (r := 1) (by omega)
    have hmm2 : (m : K) - 2 ≠ 0 := by simpa using cast_sub_ne_zero (K := K) (r := 2) (by omega)
    have hfm3 : ((m - 3).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [cast_choose_succ_succ m 5, cast_choose_succ_succ m 4, cast_choose_succ_succ m 3,
      hfac1, hfac0, hfacm1, hfacm2]
    field_simp
    linear_combination
      3 * g 2 ^ 3 * habs1 + 2 * g 2 * g 3 * habs2 + g 2 * g 3 * habs3 + g 4 * habs4

/-- Coefficient
$A_{n, n - 3}^g = \frac{1}{n!}(15 g(2)^3 \binom{n}{6} + 20 g(2) g(3) \binom{n}{5} +
6 g(4) \binom{n}{4})$ for $n \ge 4$. -/
theorem coeff_assocPoly_sub_three {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) {n : ℕ} (hn : 4 ≤ n) :
    (assocPoly g n).coeff (n - 3) =
      (1 / (n.factorial : K)) *
        (15 * g 2 ^ 3 * (n.choose 6 : K) + 20 * g 2 * g 3 * (n.choose 5 : K) +
          6 * g 4 * (n.choose 4 : K)) :=
  coeff_assocPoly_sub_three_aux hg (by omega)

/-! ### 3. Explicit Turán polynomials $\Delta_1^g, \Delta_2^g, \Delta_3^g$ -/

/-- Evaluation formula $\Delta_1^g(x) = \frac{x}{2}(x - g(2))$. -/
theorem eval_turanPoly_one {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) (x : K) :
    (turanPoly g 1).eval x = x / 2 * (x - g 2) := by
  rw [eval_turanPoly_of_one_le g le_rfl, show 1 - 1 = 0 by decide, show 1 + 1 = 2 by decide,
    eval_assocPoly_zero, eval_assocPoly_one hg, eval_assocPoly_two hg]
  ring

/-- Explicit formula $\Delta_1^g(X) = \frac{1}{2} X (X - g(2))$ for a normalized arithmetic
function $g$. -/
theorem turanPoly_one {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) :
    turanPoly g 1 = C (1 / 2 : K) * X * (X - C (g 2)) := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_turanPoly_one hg]
  simp only [eval_mul, eval_sub, eval_C, eval_X]
  ring

/-- Evaluation formula $\Delta_2^g(x) = \frac{x^2}{12}(x^2 + 3 g(2)^2 - 4 g(3))$. -/
theorem eval_turanPoly_two {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) (x : K) :
    (turanPoly g 2).eval x = x ^ 2 / 12 * (x ^ 2 + 3 * g 2 ^ 2 - 4 * g 3) := by
  rw [eval_turanPoly_of_one_le g (by omega), show 2 - 1 = 1 by decide, show 2 + 1 = 3 by decide,
    eval_assocPoly_one hg, eval_assocPoly_two hg, eval_assocPoly_three hg]
  ring

/-- Explicit formula $\Delta_2^g(X) = \frac{1}{12} X^2 (X^2 + 3 g(2)^2 - 4 g(3))$ for a
normalized arithmetic function $g$. -/
theorem turanPoly_two {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) :
    turanPoly g 2 = C (1 / 12 : K) * X ^ 2 * (X ^ 2 + C (3 * g 2 ^ 2 - 4 * g 3)) := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_turanPoly_two hg]
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  ring

/-- Evaluation formula for $\Delta_3^g(x)$. -/
theorem eval_turanPoly_three {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) (x : K) :
    (turanPoly g 3).eval x =
      (1 / 144 : K) * x ^ 6 + (1 / 48 : K) * g 2 * x ^ 5 +
      ((1 / 16 : K) * g 2 ^ 2 - (1 / 18 : K) * g 3) * x ^ 4 +
      (-(1 / 16 : K) * g 2 ^ 3 + (1 / 6 : K) * g 3 * g 2 - (1 / 8 : K) * g 4) * x ^ 3 +
      (-(1 / 8 : K) * g 4 * g 2 + (1 / 9 : K) * g 3 ^ 2) * x ^ 2 := by
  rw [eval_turanPoly_of_one_le g (by omega), show 3 - 1 = 2 by decide, show 3 + 1 = 4 by decide,
    eval_assocPoly_two hg, eval_assocPoly_three hg, eval_assocPoly_four hg]
  ring

/-- Explicit degree-$6$ formula for $\Delta_3^g(X)$ for a normalized arithmetic function $g$. -/
theorem turanPoly_three {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) :
    turanPoly g 3 =
      C (1 / 144 : K) * X ^ 6 +
      C ((1 / 48 : K) * g 2) * X ^ 5 +
      C ((1 / 16 : K) * g 2 ^ 2 - (1 / 18 : K) * g 3) * X ^ 4 +
      C (-(1 / 16 : K) * g 2 ^ 3 + (1 / 6 : K) * g 3 * g 2 - (1 / 8 : K) * g 4) * X ^ 3 +
      C (-(1 / 8 : K) * g 4 * g 2 + (1 / 9 : K) * g 3 ^ 2) * X ^ 2 := by
  refine poly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_turanPoly_three hg]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]

/-! ### 4. Properties of $\Delta_n^g(X)$: degree, asymptotics, and low coefficients -/

/-- All coefficients of $\Delta_n^g(X)$ of degree strictly greater than $2 n$ vanish. -/
theorem coeff_turanPoly_of_two_mul_lt {K : Type*} [Field K] (g : ℕ → K) {n k : ℕ}
    (h : 2 * n < k) :
    (turanPoly g n).coeff k = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [turanPoly_succ, coeff_sub, sq, coeff_mul, coeff_mul]
    have hs1 : ∑ p ∈ Finset.antidiagonal k,
        (assocPoly g (m + 1)).coeff p.1 * (assocPoly g (m + 1)).coeff p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_sum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      by_cases h1 : m + 1 < p.1
      · rw [coeff_assocPoly_of_gt g h1, zero_mul]
      · have h2 : m + 1 < p.2 := by omega
        rw [coeff_assocPoly_of_gt g h2, mul_zero]
    have hs2 : ∑ p ∈ Finset.antidiagonal k,
        (assocPoly g m).coeff p.1 * (assocPoly g (m + 2)).coeff p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_sum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      by_cases h1 : m < p.1
      · rw [coeff_assocPoly_of_gt g h1, zero_mul]
      · have h2 : m + 2 < p.2 := by omega
        rw [coeff_assocPoly_of_gt g h2, mul_zero]
    rw [hs1, hs2, sub_zero]

/-- Leading coefficient $D_{n, 2 n}^g = \frac{1}{(n!)^2 (n + 1)}$ for $n \ge 1$ when $g$ is
normalized. -/
theorem coeff_turanPoly_two_mul {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) {n : ℕ} (hn : 1 ≤ n) :
    (turanPoly g n).coeff (2 * n) = 1 / ((n.factorial : K) ^ 2 * ((n : K) + 1)) := by
  rw [turanPoly_of_one_le g hn, coeff_sub, sq, coeff_mul, coeff_mul]
  have hs1 : ∑ p ∈ Finset.antidiagonal (2 * n),
      (assocPoly g n).coeff p.1 * (assocPoly g n).coeff p.2 =
      (1 / (n.factorial : K)) * (1 / (n.factorial : K)) := by
    rw [Finset.sum_eq_single (n, n)]
    · rw [coeff_assocPoly_self hg n]
    · intro p hp hne
      have hp_sum : p.1 + p.2 = 2 * n := Finset.mem_antidiagonal.mp hp
      by_cases h1 : n < p.1
      · rw [coeff_assocPoly_of_gt g h1, zero_mul]
      · have h2 : n < p.2 := by
          by_contra hle; apply hne; ext <;> omega
        rw [coeff_assocPoly_of_gt g h2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  have hs2 : ∑ p ∈ Finset.antidiagonal (2 * n),
      (assocPoly g (n - 1)).coeff p.1 * (assocPoly g (n + 1)).coeff p.2 =
      (1 / ((n - 1).factorial : K)) * (1 / ((n + 1).factorial : K)) := by
    rw [Finset.sum_eq_single (n - 1, n + 1)]
    · rw [coeff_assocPoly_self hg (n - 1), coeff_assocPoly_self hg (n + 1)]
    · intro p hp hne
      have hp_sum : p.1 + p.2 = 2 * n := Finset.mem_antidiagonal.mp hp
      by_cases h1 : n - 1 < p.1
      · rw [coeff_assocPoly_of_gt g h1, zero_mul]
      · have h2 : n + 1 < p.2 := by
          by_contra hle; apply hne; ext <;> omega
        rw [coeff_assocPoly_of_gt g h2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  rw [hs1, hs2]
  have hfac1 : ((n + 1).factorial : K) = ((n : K) + 1) * (n.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac0 : (n.factorial : K) = (n : K) * ((n - 1).factorial : K) := by
    simpa using cast_factorial_sub (K := K) (m := n) (r := 0) hn
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfm1 : ((n - 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac1, hfac0]
  field_simp
  ring

/-- The natural degree of $\Delta_n^g(X)$ is $2 n$ for $n \ge 1$ when $g$ is normalized. -/
theorem natDegree_turanPoly {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) {n : ℕ} (hn : 1 ≤ n) :
    (turanPoly g n).natDegree = 2 * n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact coeff_turanPoly_of_two_mul_lt g hk
  · rw [coeff_turanPoly_two_mul hg hn]
    have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact div_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero 2 hfac) hn1)

/-- The degree of $\Delta_n^g(X)$ is $2 n$ in `WithBot ℕ` for $n \ge 1$ when $g$ is normalized. -/
theorem degree_turanPoly {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) {n : ℕ} (hn : 1 ≤ n) :
    (turanPoly g n).degree = ((2 * n : ℕ) : WithBot ℕ) := by
  have hne : turanPoly g n ≠ 0 := by
    intro h0
    have hc := coeff_turanPoly_two_mul hg hn
    rw [h0, coeff_zero] at hc
    have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact div_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero 2 hfac) hn1) hc.symm
  rw [Polynomial.degree_eq_natDegree hne, natDegree_turanPoly hg hn]

/-- Asymptotic growth $\lim_{x \to \infty} \Delta_n^g(x) = \infty$ for $n \ge 1$ when $g$ is
normalized. -/
theorem tendsto_eval_turanPoly_atTop {g : ℕ → ℝ} (hg : IsNormalizedArithFun g) {n : ℕ}
    (hn : 1 ≤ n) :
    Filter.Tendsto (fun x : ℝ ↦ (turanPoly g n).eval x) Filter.atTop Filter.atTop := by
  have hdeg : 0 < (turanPoly g n).degree := by
    rw [degree_turanPoly hg hn]
    exact_mod_cast (by omega : 0 < 2 * n)
  have hlead : 0 ≤ (turanPoly g n).leadingCoeff := by
    rw [Polynomial.leadingCoeff, natDegree_turanPoly hg hn, coeff_turanPoly_two_mul hg hn]
    positivity
  simpa using Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlead

/-- Constant coefficient $D_{n, 0}^g = 0$ for every $n \in \mathbb{N}$. -/
theorem coeff_turanPoly_zero {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) :
    (turanPoly g n).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_turanPoly]

/-- Linear coefficient $D_{n, 1}^g = 0$ for every $n \ge 2$. -/
theorem coeff_turanPoly_one {K : Type*} [Field K] (g : ℕ → K) {n : ℕ} (hn : 2 ≤ n) :
    (turanPoly g n).coeff 1 = 0 := by
  rw [turanPoly_of_one_le g (by omega), coeff_sub, sq, coeff_mul, coeff_mul]
  have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [hanti, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)),
    Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))]
  simp only [coeff_assocPoly_zero g (by omega : 1 ≤ n),
    coeff_assocPoly_zero g (by omega : 1 ≤ n - 1),
    coeff_assocPoly_zero g (by omega : 1 ≤ n + 1),
    zero_mul, mul_zero, add_zero, sub_self]

/-- Quadratic coefficient
$D_{n, 2}^g = \frac{1}{n^2}\bigl(g(n)^2 - \frac{n^2}{n^2 - 1} g(n - 1) g(n + 1)\bigr)$
for $n \ge 2$. -/
theorem coeff_turanPoly_two {K : Type*} [Field K] [CharZero K] (g : ℕ → K) {n : ℕ} (hn : 2 ≤ n) :
    (turanPoly g n).coeff 2 =
      (1 / (n : K) ^ 2) *
        (g n ^ 2 - ((n : K) ^ 2 / ((n : K) ^ 2 - 1)) * g (n - 1) * g (n + 1)) := by
  rw [turanPoly_of_one_le g (by omega), coeff_sub, sq, coeff_mul, coeff_mul]
  have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hanti,
    Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_pair (by decide : (1, 1) ≠ (2, 0)),
    Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_pair (by decide : (1, 1) ≠ (2, 0))]
  simp only [coeff_assocPoly_zero g (by omega : 1 ≤ n),
    coeff_assocPoly_zero g (by omega : 1 ≤ n - 1),
    coeff_assocPoly_zero g (by omega : 1 ≤ n + 1),
    zero_mul, mul_zero, zero_add, add_zero,
    coeff_assocPoly_one g (by omega : 1 ≤ n),
    coeff_assocPoly_one g (by omega : 1 ≤ n - 1),
    coeff_assocPoly_one g (by omega : 1 ≤ n + 1)]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_add, Nat.cast_one]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1 : (n : K) - 1 ≠ 0 := by simpa using cast_sub_ne_zero (K := K) (r := 1) (by omega)
  have hnp1 : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n : K) ^ 2 - 1 ≠ 0 := by
    have hfac : (n : K) ^ 2 - 1 = ((n : K) - 1) * ((n : K) + 1) := by ring
    rw [hfac]
    exact mul_ne_zero hnm1 hnp1
  field_simp
  ring

/-- Cubic coefficient formula for $D_{n, 3}^g$ when $n \ge 2$. -/
theorem coeff_turanPoly_three {K : Type*} [Field K] [CharZero K] (g : ℕ → K) {n : ℕ}
    (hn : 2 ≤ n) :
    (turanPoly g n).coeff 3 =
      2 * (g n / (n : K) ^ 2) *
        ∑ k ∈ Finset.Icc 1 (n - 1), g k * g (n - k) / (k : K) -
      (g (n - 1) / ((n : K) - 1)) *
        ∑ k ∈ Finset.Icc 1 n,
          g (n + 1 - k) * g k / (2 * ((n : K) + 1 - (k : K)) * (k : K)) -
      (g (n + 1) / ((n : K) + 1)) *
        ∑ k ∈ Finset.Icc 1 (n - 2),
          g (n - 1 - k) * g k / (2 * ((n : K) - 1 - (k : K)) * (k : K)) := by
  rw [turanPoly_of_one_le g (by omega), coeff_sub, sq, coeff_mul, coeff_mul]
  have hanti : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [hanti,
    Finset.sum_insert (by decide : (0, 3) ∉ ({(1, 2), (2, 1), (3, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (1, 2) ∉ ({(2, 1), (3, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_pair (by decide : (2, 1) ≠ (3, 0)),
    Finset.sum_insert (by decide : (0, 3) ∉ ({(1, 2), (2, 1), (3, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (1, 2) ∉ ({(2, 1), (3, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_pair (by decide : (2, 1) ≠ (3, 0))]
  simp only [coeff_assocPoly_zero g (by omega : 1 ≤ n),
    coeff_assocPoly_zero g (by omega : 1 ≤ n - 1),
    coeff_assocPoly_zero g (by omega : 1 ≤ n + 1),
    zero_mul, mul_zero, zero_add, add_zero,
    coeff_assocPoly_one g (by omega : 1 ≤ n),
    coeff_assocPoly_one g (by omega : 1 ≤ n - 1),
    coeff_assocPoly_one g (by omega : 1 ≤ n + 1)]
  rw [coeff_assocPoly_two_eq_sum_div g (by omega : 1 ≤ n),
    coeff_assocPoly_two_eq_sum_half g (by omega : 1 ≤ n + 1),
    coeff_assocPoly_two_eq_sum_half g (by omega : 1 ≤ n - 1)]
  have hsub1 : n + 1 - 1 = n := by omega
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  rw [hsub1, hsub2, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_add, Nat.cast_one]
  ring

/-! ### 5. Special cases $n = 1$ and $n = 2$ for class $\mathbb{D}$, $\psi_d$, and $\sigma_d$ -/

/-- Zero locus of $\Delta_1^g(x)$: $\Delta_1^g(x) = 0$ if and only if $x = 0$ or $x = g(2)$. -/
theorem eval_turanPoly_one_eq_zero_iff {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) (x : K) :
    (turanPoly g 1).eval x = 0 ↔ x = 0 ∨ x = g 2 := by
  rw [eval_turanPoly_one hg, mul_eq_zero, div_eq_zero_iff, sub_eq_zero]
  norm_num

/-- For $g \in \mathbb{D}$ and $d \ge 1$, $\Delta_1^{g_d}(1) < 0$. -/
theorem eval_turanPoly_one_at_one_neg {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d : ℕ} (hd : 1 ≤ d) :
    (turanPoly (g d) 1).eval 1 < 0 := by
  rw [eval_turanPoly_one (hg.isNormalizedArithFun hd)]
  have h2 : (2 : ℝ) ≤ g d 2 := by
    have hpow : (2 : ℝ) ^ d ≤ g d 2 := by simpa using hg.pow_le hd (by omega : 1 ≤ 2)
    have h2d : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    linarith
  linarith

/-- For $g \in \mathbb{D}$ and $d \ge 1$, $\Delta_1^{g_d}(x) > 0$ if and only if
$x \notin [0, g_d(2)]$. -/
theorem eval_turanPoly_one_pos_iff {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d : ℕ} (hd : 1 ≤ d)
    (x : ℝ) :
    0 < (turanPoly (g d) 1).eval x ↔ x ∉ Set.Icc 0 (g d 2) := by
  rw [eval_turanPoly_one (hg.isNormalizedArithFun hd), Set.mem_Icc]
  have hpos : 0 < g d 2 := hg.pos hd (by omega)
  constructor
  · intro h hmem
    have hle : x / 2 * (x - g d 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hmem.1]) (by linarith [hmem.2])
    linarith
  · intro hnot
    by_cases hx0 : x < 0
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have hgt : g d 2 < x := by
        by_contra hle; exact hnot ⟨by linarith, by linarith⟩
      exact mul_pos (by linarith) (by linarith)

/-- For $g \in \mathbb{D}$ and $d \ge 1$, $\Delta_1^{g_d}(x) < 0$ for every
$x \in (0, g_d(2))$. -/
theorem eval_turanPoly_one_neg_of_mem_Ioo {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d : ℕ}
    (hd : 1 ≤ d) {x : ℝ} (hx : x ∈ Set.Ioo 0 (g d 2)) :
    (turanPoly (g d) 1).eval x < 0 := by
  rw [eval_turanPoly_one (hg.isNormalizedArithFun hd)]
  exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])

/-- For $\psi_d(n) = n^d$ and $x > 0$, $\Delta_1^{\psi_d}(x) \ge 0$ if and only if
$2^d \le x$. -/
theorem eval_turanPoly_psiSeq_one_nonneg_iff (d : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ (turanPoly (psiSeq d) 1).eval x ↔ (2 : ℝ) ^ d ≤ x := by
  rw [eval_turanPoly_one (isNormalizedArithFun_psiSeq d), psiSeq_apply]
  have hx2 : 0 < x / 2 := by linarith
  rw [mul_nonneg_iff_of_pos_left hx2, sub_nonneg]
  norm_num

/-- Zero locus of $\Delta_2^g(x)$: $\Delta_2^g(x) = 0$ if and only if $x = 0$ or
$x^2 = 4 g(3) - 3 g(2)^2$. -/
theorem eval_turanPoly_two_eq_zero_iff {K : Type*} [Field K] [CharZero K] {g : ℕ → K}
    (hg : IsNormalizedArithFun g) (x : K) :
    (turanPoly g 2).eval x = 0 ↔ x = 0 ∨ x ^ 2 = 4 * g 3 - 3 * g 2 ^ 2 := by
  rw [eval_turanPoly_two hg, mul_eq_zero, div_eq_zero_iff]
  constructor
  · rintro ((hsq | h12) | hlin)
    · exact Or.inl (sq_eq_zero_iff.mp hsq)
    · norm_num at h12
    · exact Or.inr (by linear_combination hlin)
  · rintro (rfl | hsq)
    · left; left; norm_num
    · right; linear_combination hsq

/-- Positivity of $\Delta_2^g(x)$ for $x \ne 0$ whenever $3 g(2)^2 - 4 g(3) \ge 0$ (equivalently
$4 g(3) - 3 g(2)^2 \le 0$). -/
theorem eval_turanPoly_two_pos_of_nonneg {g : ℕ → ℝ} (hg : IsNormalizedArithFun g)
    (h : 0 ≤ 3 * g 2 ^ 2 - 4 * g 3) {x : ℝ} (hx : x ≠ 0) :
    0 < (turanPoly g 2).eval x := by
  rw [eval_turanPoly_two hg]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  exact mul_pos (by positivity) (by linarith)

/-- Negativity of $\Delta_2^g(x)$ when $0 < x^2 < 4 g(3) - 3 g(2)^2$. -/
theorem eval_turanPoly_two_neg_of_lt {g : ℕ → ℝ} (hg : IsNormalizedArithFun g) {x : ℝ}
    (hx0 : x ≠ 0) (hx : x ^ 2 < 4 * g 3 - 3 * g 2 ^ 2) :
    (turanPoly g 2).eval x < 0 := by
  rw [eval_turanPoly_two hg]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- Explicit formula $\Delta_2^{\psi_1}(X) = \frac{1}{12} X^4$. -/
theorem turanPoly_psiSeq_one_two :
    turanPoly (psiSeq 1) 2 = C (1 / 12 : ℝ) * X ^ 4 := by
  rw [turanPoly_two (isNormalizedArithFun_psiSeq 1)]
  have hc : 3 * psiSeq 1 2 ^ 2 - 4 * psiSeq 1 3 = 0 := by
    simp [psiSeq_apply]; norm_num
  rw [hc, map_zero, add_zero]
  ring

private lemma three_mul_four_pow_ge {d : ℕ} (hd : 1 ≤ d) :
    4 * (3 : ℝ) ^ d ≤ 3 * (4 : ℝ) ^ d := by
  have hpow : (3 : ℝ) ^ (d - 1) ≤ (4 : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (d - 1)
  have h3 : (3 : ℝ) ^ d = 3 * (3 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have h4 : (4 : ℝ) ^ d = 4 * (4 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  rw [h3, h4]
  linarith

/-- For every $d \ge 1$ and $x \ne 0$, $\Delta_2^{\psi_d}(x) > 0$. -/
theorem eval_turanPoly_psiSeq_two_pos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ≠ 0) :
    0 < (turanPoly (psiSeq d) 2).eval x := by
  refine eval_turanPoly_two_pos_of_nonneg (isNormalizedArithFun_psiSeq d) ?_ hx
  simp only [psiSeq_apply, Nat.cast_ofNat]
  have hsq : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsq]
  linarith [three_mul_four_pow_ge hd]

private lemma sigmaSeq_two (d : ℕ) : sigmaSeq d 2 = 1 + (2 : ℝ) ^ d := by
  rw [sigmaSeq_apply, ArithmeticFunction.sigma_apply]
  have hdiv : Nat.divisors 2 = {1, 2} := by decide
  rw [hdiv, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  push_cast
  simp

private lemma sigmaSeq_three (d : ℕ) : sigmaSeq d 3 = 1 + (3 : ℝ) ^ d := by
  rw [sigmaSeq_apply, ArithmeticFunction.sigma_apply]
  have hdiv : Nat.divisors 3 = {1, 3} := by decide
  rw [hdiv, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
  push_cast
  simp

/-- For every $d \ge 1$ and $x \ne 0$, $\Delta_2^{\sigma_d}(x) > 0$. -/
theorem eval_turanPoly_sigmaSeq_two_pos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ≠ 0) :
    0 < (turanPoly (sigmaSeq d) 2).eval x := by
  refine eval_turanPoly_two_pos_of_nonneg (isNormalizedArithFun_sigmaSeq d) ?_ hx
  rw [sigmaSeq_two, sigmaSeq_three]
  have hsq : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h43 := three_mul_four_pow_ge hd
  nlinarith

/-- For $\psi_2$, $4 \psi_2(3) - 3 \psi_2(2)^2 = -12 < 0$, illustrating that positivity of
$\Delta_2^{g_d}(x)$ corresponds to $4 g_d(3) - 3 g_d(2)^2 \le 0$ rather than $\ge 0$. -/
theorem four_mul_psiSeq_two_three_sub_lt_zero :
    4 * psiSeq 2 3 - 3 * psiSeq 2 2 ^ 2 < 0 := by
  simp only [psiSeq_apply, Nat.cast_ofNat]
  norm_num

/-- There exists a double sequence $g \in \mathbb{D}$ satisfying $4 g_1(3) - 3 g_1(2)^2 > 0$
whose Turán polynomial satisfies $\Delta_2^{g_1}(1) < 0$. -/
theorem exists_memClassD_turanPoly_two_neg :
    ∃ g : ℕ → ℕ → ℝ, MemClassD g ∧
      0 < 4 * g 1 3 - 3 * g 1 2 ^ 2 ∧ (turanPoly (g 1) 2).eval 1 < 0 := by
  let g : ℕ → ℕ → ℝ := fun d n ↦
    if n = 3 then (3 : ℝ) ^ d + (2 : ℝ) ^ (d - 1) else (n : ℝ) ^ d
  have hgD : MemClassD g := by
    rw [memClassD_def]
    refine ⟨fun d _ ↦ by simp [g], fun d _ ↦ ?_, fun d n hd hn ↦ ?_⟩
    · have hrad : ((1 / 2 : NNReal) : ENNReal) < (shiftedGenSeries (psiSeq d)).radius := by
        rw [radius_shiftedGenSeries_psiSeq d]
        norm_num
      have hsum_psi := (shiftedGenSeries (psiSeq d)).summable_norm_mul_pow hrad
      have hsum_g : Summable fun m : ℕ ↦
          ‖shiftedGenSeries (g d) m‖ * ((1 / 2 : NNReal) : ℝ) ^ m := by
        rw [← summable_nat_add_iff 3]
        refine ((summable_nat_add_iff 3).mpr hsum_psi).congr fun m ↦ ?_
        simp [shiftedGenSeries_def, g, psiSeq_apply]
      have hle : ((1 / 2 : NNReal) : ENNReal) ≤ (shiftedGenSeries (g d)).radius :=
        (shiftedGenSeries (g d)).le_radius_of_summable_norm hsum_g
      exact lt_of_lt_of_le (by norm_num) hle
    · by_cases hn3 : n = 3
      · subst hn3
        simp only [g, ↓reduceIte, Nat.cast_ofNat, add_sub_cancel_left, pow_one, Nat.sub_self,
          pow_zero]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by positivity
        have hle : (2 : ℝ) ^ (d - 1) ≤ ((3 : ℝ) + 1) * ((3 : ℝ) - 1) ^ (d - 1) := by
          have : (3 : ℝ) - 1 = 2 := by norm_num
          rw [this]
          linarith
        exact ⟨hpos, hle⟩
      · simp only [g, hn3, ↓reduceIte, sub_self, pow_one]
        have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact ⟨le_rfl, by positivity⟩
  refine ⟨g, hgD, ?_, ?_⟩
  · simp only [g]
    norm_num
  · refine eval_turanPoly_two_neg_of_lt (hgD.isNormalizedArithFun le_rfl) one_ne_zero ?_
    simp only [g]
    norm_num

end Papers.arxiv_2207_09409
