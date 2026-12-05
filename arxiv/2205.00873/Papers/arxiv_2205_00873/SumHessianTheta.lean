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

public import Papers.arxiv_2205_00873.NewtonMaclaurin
public import Papers.arxiv_2205_00873.SumHessianParams

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Sum-Hessian Newton–Maclaurin Inequality (Theorem 1.3 and Section 3)

This module formalizes Changyu Ren's quantitative Newton–Maclaurin type inequality for the sum
Hessian operators `\alpha \sigma_k(x) + \sigma_{k+1}(x)` (`Theorem 1.3`, `eq. (1.7)`),
together with `Remark 1.4` counterexamples at the endpoints `k = 0` and `k = n - 1` and the
three-variable quadratic decomposition (`Subsection 3.1` and `Subsection 3.2`).

## Main declarations

* `Papers.arxiv_2205_00873.wPoly`, `Papers.arxiv_2205_00873.vPoly`,
  `Papers.arxiv_2205_00873.lPoly`: three-variable forms `W(z, t)`, `V(z)`, and `L(z)`.
* `Papers.arxiv_2205_00873.lPoly_eq_decomp`,
  `Papers.arxiv_2205_00873.L_fin3_ge_theta1`: decomposition `(3.6)` and three-variable
  inequality `(3.2)`.
* `Papers.arxiv_2205_00873.theorem_1_3_k_zero`, `Papers.arxiv_2205_00873.theorem_1_3_k_pred`,
  `Papers.arxiv_2205_00873.theorem_1_3_n_three_k_one`: special cases (`Subsection 3.1`,
  `\theta = 1 / 2`).
* `Papers.arxiv_2205_00873.sum_hessian_newton_theta`: `Theorem 1.3` (`eq. (1.7)`) for all
  `n ≥ 3`, `0 ≤ k ≤ n - 1`, `\alpha ∈ \mathbb{R}`, and `x : Fin n → \mathbb{R}`.
* `Papers.arxiv_2205_00873.remark_1_4_counterexample_zero`,
  `Papers.arxiv_2205_00873.remark_1_4_counterexample_pred`: failure of `(1.3)` at `k = 0` and
  `k = n - 1` on constant tuples (`Remark 1.4`).

## Source correspondence

* `main.tex`: Theorem 1.3 (, `eq. (1.7)`),
  Remark 1.4, Subsection 3.1, and Subsection 3.2 (`eqs. (3.2)`–`(3.8)`).

## Formalization Notes

None in this module.
-/

public section

open Finset

namespace Papers.arxiv_2205_00873

section ThreeVariableDecomposition

/-- Auxiliary non-negative polynomial `W(z, t)` in three variables. -/
@[expose] def wPoly (α t : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  (z 0 - z 1) ^ 2 * (α + t * z 2) ^ 2 + (z 0 - z 2) ^ 2 * (α + t * z 1) ^ 2 +
    (z 1 - z 2) ^ 2 * (α + t * z 0) ^ 2

/-- Definitional unfolding of `wPoly`. -/
theorem wPoly_def (α t : ℝ) (z : Fin 3 → ℝ) :
    wPoly α t z =
      (z 0 - z 1) ^ 2 * (α + t * z 2) ^ 2 + (z 0 - z 2) ^ 2 * (α + t * z 1) ^ 2 +
        (z 1 - z 2) ^ 2 * (α + t * z 0) ^ 2 := rfl

/-- Non-negativity of the auxiliary sum-of-squares form `W(z, t)`. -/
theorem wPoly_nonneg (α t : ℝ) (z : Fin 3 → ℝ) : 0 ≤ wPoly α t z := by
  rw [wPoly_def]
  positivity

/-- Residual quadratic form `V(z)` in the three-variable decomposition. -/
@[expose] noncomputable def vPoly (n k : ℕ) (α : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  coeffA1 n k * α ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) +
    coeffA2 n k * (z 0 ^ 2 * z 1 ^ 2 + z 0 ^ 2 * z 2 ^ 2 + z 1 ^ 2 * z 2 ^ 2) +
    coeffA3 n k * α * esymm 3 3 z

/-- Definitional unfolding of `vPoly`. -/
theorem vPoly_def (n k : ℕ) (α : ℝ) (z : Fin 3 → ℝ) :
    vPoly n k α z =
      coeffA1 n k * α ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) +
        coeffA2 n k * (z 0 ^ 2 * z 1 ^ 2 + z 0 ^ 2 * z 2 ^ 2 + z 1 ^ 2 * z 2 ^ 2) +
        coeffA3 n k * α * esymm 3 3 z := rfl

/-- Non-negativity of the residual quadratic form `V(z)` for `n ≥ 4` and `1 ≤ k ≤ n - 2`. -/
theorem vPoly_nonneg {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    (α : ℝ) (z : Fin 3 → ℝ) : 0 ≤ vPoly n k α z := by
  rcases lemma_3_2 hn hk1 hk2 with ⟨hA1, _, hdisc⟩
  have h3 : esymm 3 3 z = z 0 * z 1 * z 2 := (esymm_fin3 z).2.2
  have hid : coeffA1 n k * vPoly n k α z =
      (coeffA1 n k * α * z 0 + coeffA3 n k / 6 * (z 1 * z 2)) ^ 2 +
        (coeffA1 n k * α * z 1 + coeffA3 n k / 6 * (z 0 * z 2)) ^ 2 +
        (coeffA1 n k * α * z 2 + coeffA3 n k / 6 * (z 0 * z 1)) ^ 2 +
        (coeffA1 n k * coeffA2 n k - coeffA3 n k ^ 2 / 36) *
          (z 0 ^ 2 * z 1 ^ 2 + z 0 ^ 2 * z 2 ^ 2 + z 1 ^ 2 * z 2 ^ 2) := by
    rw [vPoly_def, h3]
    ring
  have hrhs : 0 ≤ coeffA1 n k * vPoly n k α z := by
    rw [hid]
    have hdisc_le : 0 ≤ coeffA1 n k * coeffA2 n k - coeffA3 n k ^ 2 / 36 := hdisc.le
    positivity
  exact nonneg_of_mul_nonneg_right hrhs hA1

/-- Three-variable quadratic expression `L(z)` for the reduced sum-Hessian inequality. -/
@[expose] def lPoly (n k : ℕ) (α : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  (α * coeffB n k * esymm 3 1 z + coeffC n k * esymm 3 2 z) ^ 2 -
    (3 * α * coeffA n k + coeffB n k * esymm 3 1 z) *
      (α * coeffC n k * esymm 3 2 z + 3 * coeffD n k * esymm 3 3 z)

/-- Definitional unfolding of `lPoly`. -/
theorem lPoly_def (n k : ℕ) (α : ℝ) (z : Fin 3 → ℝ) :
    lPoly n k α z =
      (α * coeffB n k * esymm 3 1 z + coeffC n k * esymm 3 2 z) ^ 2 -
        (3 * α * coeffA n k + coeffB n k * esymm 3 1 z) *
          (α * coeffC n k * esymm 3 2 z + 3 * coeffD n k * esymm 3 3 z) := rfl

/-- Exact quadratic decomposition `L(z) = \theta_1 (\alpha b \sigma_1 + c \sigma_2)^2 +
\theta_2 W(z, t) + V(z)`. -/
theorem lPoly_eq_decomp {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    (α : ℝ) (z : Fin 3 → ℝ) :
    lPoly n k α z =
      theta1 n k * (α * coeffB n k * esymm 3 1 z + coeffC n k * esymm 3 2 z) ^ 2 +
        theta2 n k * wPoly α (tParam n k) z + vPoly n k α z := by
  have hD : thetaDenom n k ≠ 0 := (thetaDenom_pos hn hk1 hk2).ne'
  have htt := tParam_mul_theta2 hn hk1 hk2
  have htsq := tParam_sq_mul_theta2 hn hk1 hk2
  rcases esymm_fin3 z with ⟨hs1, hs2, hs3⟩
  have hw : theta2 n k * wPoly α (tParam n k) z =
      theta2 n k * α ^ 2 * ((z 0 - z 1) ^ 2 + (z 0 - z 2) ^ 2 + (z 1 - z 2) ^ 2) +
        2 * (tParam n k * theta2 n k) * α *
          ((z 0 - z 1) ^ 2 * z 2 + (z 0 - z 2) ^ 2 * z 1 + (z 1 - z 2) ^ 2 * z 0) +
        (tParam n k ^ 2 * theta2 n k) *
          ((z 0 - z 1) ^ 2 * z 2 ^ 2 + (z 0 - z 2) ^ 2 * z 1 ^ 2 +
            (z 1 - z 2) ^ 2 * z 0 ^ 2) := by
    rw [wPoly_def]
    ring
  have hv : vPoly n k α z =
      (coeffB n k ^ 2 - coeffB n k ^ 2 * theta1 n k - 2 * theta2 n k) * α ^ 2 *
          (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) +
        (coeffC n k ^ 2 - coeffC n k ^ 2 * theta1 n k - 2 * (tParam n k ^ 2 * theta2 n k)) *
          (z 0 ^ 2 * z 1 ^ 2 + z 0 ^ 2 * z 2 ^ 2 + z 1 ^ 2 * z 2 ^ 2) +
        (18 * (tParam n k * theta2 n k) - 9 * coeffA n k * coeffD n k) * α * (z 0 * z 1 * z 2) := by
    rw [vPoly_def, coeffA1_def, coeffA2_def, coeffA3_def, hs3]
    ring
  rw [lPoly_def, hs1, hs2, hs3, hw, hv, htt, htsq, theta1_def, theta2_def]
  field_simp [hD]
  rw [thetaDenom_def]
  ring

/-- Quantitative three-variable lower bound `L(z) ≥ \theta_1 (\alpha b \sigma_1 + c \sigma_2)^2`.
-/
theorem L_fin3_ge_theta1 {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    (α : ℝ) (z : Fin 3 → ℝ) :
    lPoly n k α z ≥
      theta1 n k * (α * coeffB n k * esymm 3 1 z + coeffC n k * esymm 3 2 z) ^ 2 := by
  rw [lPoly_eq_decomp hn hk1 hk2]
  have h1 : 0 ≤ theta2 n k * wPoly α (tParam n k) z :=
    mul_nonneg (theta2_pos hn hk1 hk2).le (wPoly_nonneg α (tParam n k) z)
  have h2 : 0 ≤ vPoly n k α z := vPoly_nonneg hn hk1 hk2 α z
  linarith

/-- Dual `\alpha = 0` bound on `Fin 3 → ℝ`:
`9 (c^2 E_1(w)^2 - b d E_2(w)) ≥ \theta_1 (3 c E_1(w))^2`. -/
theorem dual_alpha_zero_bound {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    (w : Fin 3 → ℝ) :
    9 * (coeffC n k ^ 2 * esymmMean 3 1 w ^ 2 - coeffB n k * coeffD n k * esymmMean 3 2 w) ≥
      theta1 n k * (3 * coeffC n k * esymmMean 3 1 w) ^ 2 := by
  have hA2 : 0 < coeffA2 n k := (lemma_3_2 hn hk1 hk2).2.1
  have hA2f : coeffA2 n k = 3 * (coeffC n k ^ 2 * (1 - theta1 n k) - coeffB n k * coeffD n k) :=
    (lemma_3_2_formulas hn hk1 hk2).2.2.1
  have hb : 0 < coeffB n k := coeffB_pos (by omega)
  have hd : 0 < coeffD n k := coeffD_pos (by omega)
  rcases esymmMean_fin3 w with ⟨_, hm1, hm2, _⟩
  have hid :
      9 * (coeffC n k ^ 2 * esymmMean 3 1 w ^ 2 - coeffB n k * coeffD n k * esymmMean 3 2 w) -
          theta1 n k * (3 * coeffC n k * esymmMean 3 1 w) ^ 2 =
        (coeffA2 n k / 3) * (w 0 + w 1 + w 2) ^ 2 +
          (coeffB n k * coeffD n k / 2) *
            ((w 0 - w 1) ^ 2 + (w 0 - w 2) ^ 2 + (w 1 - w 2) ^ 2) := by
    rw [hm1, hm2, hA2f]
    ring
  have hnonneg : 0 ≤ (coeffA2 n k / 3) * (w 0 + w 1 + w 2) ^ 2 +
      (coeffB n k * coeffD n k / 2) *
        ((w 0 - w 1) ^ 2 + (w 0 - w 2) ^ 2 + (w 1 - w 2) ^ 2) := by
    positivity
  linarith

end ThreeVariableDecomposition

section SpecialCasesAndMainTheorem

/-- Helper expressing `esymm n m x` as `C_n^m * E_m(x)` when `m ≤ n`. -/
private theorem esymm_eq_choose_mul_esymmMean {n m : ℕ} (hm : m ≤ n) (x : Fin n → ℝ) :
    esymm n m x = (Nat.choose n m : ℝ) * esymmMean n m x := by
  rw [esymmMean_of_le hm]
  have hpos : (Nat.choose n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  field_simp

/-- Special case `k = 0` with `\theta = 1 / 2` for all `n : ℕ`. -/
theorem theorem_1_3_k_zero {n : ℕ} (α : ℝ) (x : Fin n → ℝ) :
    (1 - (1 / 2 : ℝ)) * (α * esymmZ n 0 x + esymmZ n 1 x) ^ 2 -
      (α * esymmZ n (-1) x + esymmZ n 0 x) * (α * esymmZ n 1 x + esymmZ n 2 x) ≥ 0 := by
  have hm : esymmZ n (-1) x = 0 := esymmZ_of_neg n (by norm_num) x
  have h0 : esymmZ n 0 x = 1 := esymmZ_zero n x
  have h1 : esymmZ n 1 x = esymm n 1 x := esymmZ_of_nonneg n (by norm_num) x
  have h2 : esymmZ n 2 x = esymm n 2 x := esymmZ_of_nonneg n (by norm_num) x
  rw [hm, h0, h1, h2]
  have hsq : esymm n 1 x ^ 2 = (∑ i : Fin n, x i ^ 2) + 2 * esymm n 2 x := sq_esymm_one n x
  have hid : (1 - (1 / 2 : ℝ)) * (α * 1 + esymm n 1 x) ^ 2 -
      (α * 0 + 1) * (α * esymm n 1 x + esymm n 2 x) =
      (1 / 2 : ℝ) * α ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin n, x i ^ 2 := by
    linarith [hsq]
  rw [hid]
  have hsum : 0 ≤ ∑ i : Fin n, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  positivity

/-- Special case `k = n - 1` with `\theta = 1 / 2` for all `n ≥ 3`. -/
theorem theorem_1_3_k_pred {n : ℕ} (hn : 3 ≤ n) (α : ℝ) (x : Fin n → ℝ) :
    (1 - (1 / 2 : ℝ)) *
        (α * esymmZ n ((n - 1 : ℕ) : ℤ) x + esymmZ n (((n - 1 : ℕ) : ℤ) + 1) x) ^ 2 -
      (α * esymmZ n (((n - 1 : ℕ) : ℤ) - 1) x + esymmZ n ((n - 1 : ℕ) : ℤ) x) *
        (α * esymmZ n (((n - 1 : ℕ) : ℤ) + 1) x + esymmZ n (((n - 1 : ℕ) : ℤ) + 2) x) ≥ 0 := by
  have hm2 : (((n - 1 : ℕ) : ℤ) - 1) = ((n - 2 : ℕ) : ℤ) := by omega
  have h0 : (((n - 1 : ℕ) : ℤ) + 1) = (n : ℤ) := by omega
  have hp1 : (((n - 1 : ℕ) : ℤ) + 2) = ((n + 1 : ℕ) : ℤ) := by omega
  rw [hm2, h0, hp1, esymmZ_natCast, esymmZ_natCast, esymmZ_natCast, esymmZ_natCast,
    esymm_of_gt (Nat.lt_succ_self n)]
  have hsq : esymm n (n - 1) x ^ 2 =
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) ^ 2) +
        2 * esymm n (n - 2) x * esymm n n x := sq_esymm_pred (by omega) x
  have hid : (1 - (1 / 2 : ℝ)) * (α * esymm n (n - 1) x + esymm n n x) ^ 2 -
      (α * esymm n (n - 2) x + esymm n (n - 1) x) * (α * esymm n n x + 0) =
      (1 / 2 : ℝ) * α ^ 2 * ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) ^ 2 +
        (1 / 2 : ℝ) * esymm n n x ^ 2 := by
    calc (1 - (1 / 2 : ℝ)) * (α * esymm n (n - 1) x + esymm n n x) ^ 2 -
          (α * esymm n (n - 2) x + esymm n (n - 1) x) * (α * esymm n n x + 0)
        = (1 / 2 : ℝ) * α ^ 2 * esymm n (n - 1) x ^ 2 + (1 / 2 : ℝ) * esymm n n x ^ 2 -
            α ^ 2 * esymm n (n - 2) x * esymm n n x := by ring
      _ = (1 / 2 : ℝ) * α ^ 2 *
            ((∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) ^ 2) +
              2 * esymm n (n - 2) x * esymm n n x) + (1 / 2 : ℝ) * esymm n n x ^ 2 -
            α ^ 2 * esymm n (n - 2) x * esymm n n x := by rw [hsq]
      _ = (1 / 2 : ℝ) * α ^ 2 * ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) ^ 2 +
            (1 / 2 : ℝ) * esymm n n x ^ 2 := by ring
  rw [hid]
  have hsum : 0 ≤ ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  positivity

/-- Special case `n = 3`, `k = 1` with `\theta = 1 / 2`. -/
theorem theorem_1_3_n_three_k_one (α : ℝ) (x : Fin 3 → ℝ) :
    (1 - (1 / 2 : ℝ)) * (α * esymmZ 3 1 x + esymmZ 3 2 x) ^ 2 -
      (α * esymmZ 3 0 x + esymmZ 3 1 x) * (α * esymmZ 3 2 x + esymmZ 3 3 x) ≥ 0 := by
  rcases esymm_fin3 x with ⟨hs1, hs2, hs3⟩
  have h0 : esymmZ 3 0 x = 1 := esymmZ_zero 3 x
  have h1 : esymmZ 3 1 x = x 0 + x 1 + x 2 := by
    rw [esymmZ_of_nonneg 3 (by norm_num)]
    exact hs1
  have h2 : esymmZ 3 2 x = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
    rw [esymmZ_of_nonneg 3 (by norm_num)]
    exact hs2
  have h3 : esymmZ 3 3 x = x 0 * x 1 * x 2 := by
    rw [esymmZ_of_nonneg 3 (by norm_num)]
    exact hs3
  rw [h0, h1, h2, h3]
  have hid : (1 - (1 / 2 : ℝ)) * (α * (x 0 + x 1 + x 2) + (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) ^ 2 -
      (α * 1 + (x 0 + x 1 + x 2)) * (α * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) + x 0 * x 1 * x 2) =
      (1 / 2 : ℝ) * (α * x 0 - x 1 * x 2) ^ 2 + (1 / 2 : ℝ) * (α * x 1) ^ 2 +
        (1 / 2 : ℝ) * (α * x 2) ^ 2 + (1 / 2 : ℝ) * (x 0 * x 1) ^ 2 +
        (1 / 2 : ℝ) * (x 0 * x 2) ^ 2 := by
    ring
  rw [hid]
  positivity

/-- Quantitative sum-Hessian Newton–Maclaurin inequality: for `n ≥ 3` and `0 ≤ k ≤ n - 1`, there
exists `0 < \theta < 1` depending only on `n` and `k` such that for all `\alpha ∈ \mathbb{R}` and
`x : Fin n → \mathbb{R}`,
`(1 - \theta)[\alpha \sigma_k(x) + \sigma_{k+1}(x)]^2 -
[\alpha \sigma_{k-1}(x) + \sigma_k(x)][\alpha \sigma_{k+1}(x) + \sigma_{k+2}(x)] ≥ 0`. -/
theorem sum_hessian_newton_theta {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n - 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (α : ℝ) (x : Fin n → ℝ),
        (1 - θ) * (α * esymmZ n (k : ℤ) x + esymmZ n ((k : ℤ) + 1) x) ^ 2 -
          (α * esymmZ n ((k : ℤ) - 1) x + esymmZ n (k : ℤ) x) *
            (α * esymmZ n ((k : ℤ) + 1) x + esymmZ n ((k : ℤ) + 2) x) ≥ 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1 / 2, by norm_num, by norm_num, fun α x ↦ ?_⟩
    simpa using theorem_1_3_k_zero α x
  by_cases hkn : k = n - 1
  · subst hkn
    refine ⟨1 / 2, by norm_num, by norm_num, fun α x ↦ ?_⟩
    exact theorem_1_3_k_pred hn α x
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hk2 : k ≤ n - 2 := by omega
  by_cases hn3 : n = 3
  · subst hn3
    have hk_one : k = 1 := by omega
    subst hk_one
    refine ⟨1 / 2, by norm_num, by norm_num, fun α x ↦ ?_⟩
    simpa using theorem_1_3_n_three_k_one α x
  have hn4 : 4 ≤ n := by omega
  refine ⟨theta1 n k, theta1_pos hn4 hk1 hk2, theta1_lt_one hn4 hk1 hk2, fun α x ↦ ?_⟩
  have hkm : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  have hkp1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
  have hkp2 : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by omega
  rw [hkm, hkp1, hkp2, esymmZ_natCast, esymmZ_natCast, esymmZ_natCast, esymmZ_natCast]
  rw [esymm_eq_choose_mul_esymmMean (by omega) x, esymm_eq_choose_mul_esymmMean (by omega) x,
    esymm_eq_choose_mul_esymmMean (by omega) x, esymm_eq_choose_mul_esymmMean (by omega) x]
  rw [← coeffA_def, ← coeffB_def, ← coeffC_def, ← coeffD_def]
  simp only [← mul_assoc]
  set A := esymmMean n (k - 1) x
  set B := esymmMean n k x
  set C := esymmMean n (k + 1) x
  set D := esymmMean n (k + 2) x
  by_cases hA : A ≠ 0
  · obtain ⟨z, hz1, hz2, hz3, _⟩ := cubic_splits_caseA hn hk1 hk2 hA
    have hL := L_fin3_ge_theta1 hn4 hk1 hk2 α z
    rcases esymmMean_fin3 z with ⟨_, hm1, hm2, hm3⟩
    rcases esymm_fin3 z with ⟨hf1, hf2, hf3⟩
    have hs1 : esymm 3 1 z = 3 * B / A := by
      rw [hf1, show z 0 + z 1 + z 2 = 3 * ((z 0 + z 1 + z 2) / 3) by ring, ← hm1, hz1]
      ring
    have hs2 : esymm 3 2 z = 3 * C / A := by
      rw [hf2, show z 0 * z 1 + z 0 * z 2 + z 1 * z 2 =
        3 * ((z 0 * z 1 + z 0 * z 2 + z 1 * z 2) / 3) by ring, ← hm2, hz2]
      ring
    have hs3 : esymm 3 3 z = D / A := by
      rw [hf3, ← hm3, hz3]
    have hid :
        (1 - theta1 n k) * (α * coeffB n k * B + coeffC n k * C) ^ 2 -
            (α * coeffA n k * A + coeffB n k * B) * (α * coeffC n k * C + coeffD n k * D) =
          (A ^ 2 / 9) * (lPoly n k α z -
            theta1 n k * (α * coeffB n k * esymm 3 1 z + coeffC n k * esymm 3 2 z) ^ 2) := by
      rw [lPoly_def, hs1, hs2, hs3]
      field_simp
      ring
    rw [hid]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hL)
  have hA0 : A = 0 := not_ne_iff.mp hA
  by_cases hD : D ≠ 0
  · by_cases hα : α = 0
    · subst hα
      have hA2 : 0 < coeffA2 n k := (lemma_3_2 hn4 hk1 hk2).2.1
      have hA2f : coeffA2 n k =
          3 * (coeffC n k ^ 2 * (1 - theta1 n k) - coeffB n k * coeffD n k) :=
        (lemma_3_2_formulas hn4 hk1 hk2).2.2.1
      have hb : 0 < coeffB n k := coeffB_pos (by omega)
      have hd : 0 < coeffD n k := coeffD_pos (by omega)
      have hnewt : B * D ≤ C ^ 2 := by
        simpa [B, C, D] using newton_ineq (n := n) (k := k + 1) (by omega) (by omega) (by omega) x
      have hid :
          (1 - theta1 n k) * (0 * coeffB n k * B + coeffC n k * C) ^ 2 -
              (0 * coeffA n k * A + coeffB n k * B) * (0 * coeffC n k * C + coeffD n k * D) =
            (coeffA2 n k / 3) * C ^ 2 + coeffB n k * coeffD n k * (C ^ 2 - B * D) := by
        rw [hA2f]
        ring
      rw [hid]
      have hnewt' : 0 ≤ C ^ 2 - B * D := sub_nonneg.mpr hnewt
      positivity
    · set k' := n - 1 - k
      have hk1' : 1 ≤ k' := by omega
      have hk2' : k' ≤ n - 2 := by omega
      have ha' : coeffA n k' = coeffD n k := by
        rw [coeffA_def, coeffD_def, show k' - 1 = n - (k + 2) by omega, Nat.choose_symm (by omega)]
      have hb' : coeffB n k' = coeffC n k := by
        rw [coeffB_def, coeffC_def, show k' = n - (k + 1) by omega, Nat.choose_symm (by omega)]
      have hc' : coeffC n k' = coeffB n k := by
        rw [coeffC_def, coeffB_def, show k' + 1 = n - k by omega, Nat.choose_symm (by omega)]
      have hd' : coeffD n k' = coeffA n k := by
        rw [coeffD_def, coeffA_def, show k' + 2 = n - (k - 1) by omega, Nat.choose_symm (by omega)]
      have hth' : theta1 n k' = theta1 n k := theta1_symm hn4 hk1 hk2
      obtain ⟨w, hw1, hw2, hw3, _⟩ := cubic_splits_caseB hn hk1 hk2 hD
      have hL := L_fin3_ge_theta1 hn4 hk1' hk2' α⁻¹ w
      rcases esymmMean_fin3 w with ⟨_, hm1, hm2, hm3⟩
      rcases esymm_fin3 w with ⟨hf1, hf2, hf3⟩
      have hs1 : esymm 3 1 w = 3 * C / D := by
        rw [hf1, show w 0 + w 1 + w 2 = 3 * ((w 0 + w 1 + w 2) / 3) by ring, ← hm1, hw1]
        ring
      have hs2 : esymm 3 2 w = 3 * B / D := by
        rw [hf2, show w 0 * w 1 + w 0 * w 2 + w 1 * w 2 =
          3 * ((w 0 * w 1 + w 0 * w 2 + w 1 * w 2) / 3) by ring, ← hm2, hw2]
        ring
      have hs3 : esymm 3 3 w = A / D := by
        rw [hf3, ← hm3, hw3]
      have hid :
          (1 - theta1 n k) * (α * coeffB n k * B + coeffC n k * C) ^ 2 -
              (α * coeffA n k * A + coeffB n k * B) * (α * coeffC n k * C + coeffD n k * D) =
            ((α * D) ^ 2 / 9) * (lPoly n k' α⁻¹ w -
              theta1 n k' * (α⁻¹ * coeffB n k' * esymm 3 1 w + coeffC n k' * esymm 3 2 w) ^ 2) := by
        rw [lPoly_def, ha', hb', hc', hd', hth', hs1, hs2, hs3]
        field_simp
        ring
      rw [hid]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hL)
  have hD0 : D = 0 := not_ne_iff.mp hD
  have hth_half : theta1 n k < 1 / 2 := theta1_lt_half hn4 hk1 hk2
  have hid :
      (1 - theta1 n k) * (α * coeffB n k * B + coeffC n k * C) ^ 2 -
          (α * coeffA n k * A + coeffB n k * B) * (α * coeffC n k * C + coeffD n k * D) =
        (3 / 4 - theta1 n k) * (α * coeffB n k * B + coeffC n k * C) ^ 2 +
          (1 / 4 : ℝ) * (α * coeffB n k * B - coeffC n k * C) ^ 2 := by
    rw [hA0, hD0]
    ring
  rw [hid]
  have h34 : 0 < 3 / 4 - theta1 n k := by linarith
  positivity

end SpecialCasesAndMainTheorem

section Remark14Counterexamples

/-- Endpoint counterexample at `k = 0`: for `n ≥ 3`, taking the constant tuple `x = (1, ..., 1)`
and `\alpha = -1 / 2` gives `[\alpha E_0 + E_1]^2 < [\alpha E_{-1} + E_0][\alpha E_1 + E_2]`. -/
theorem remark_1_4_counterexample_zero {n : ℕ} (hn : 3 ≤ n) :
    let x : Fin n → ℝ := fun _ ↦ 1
    let α : ℝ := -1 / 2
    (α * esymmMeanZ n 0 x + esymmMeanZ n 1 x) ^ 2 <
      (α * esymmMeanZ n (-1) x + esymmMeanZ n 0 x) *
        (α * esymmMeanZ n 1 x + esymmMeanZ n 2 x) := by
  intro x α
  have hm : esymmMeanZ n (-1) x = 0 := esymmMeanZ_of_neg n (by norm_num) x
  have h0 : esymmMeanZ n 0 x = 1 := by
    rw [esymmMeanZ_of_nonneg n le_rfl]
    exact esymmMean_const (Nat.zero_le n) 1
  have h1 : esymmMeanZ n 1 x = 1 := by
    rw [esymmMeanZ_of_nonneg n (by norm_num)]
    simpa using esymmMean_const (by omega : 1 ≤ n) (1 : ℝ)
  have h2 : esymmMeanZ n 2 x = 1 := by
    rw [esymmMeanZ_of_nonneg n (by norm_num)]
    simpa using esymmMean_const (by omega : 2 ≤ n) (1 : ℝ)
  rw [hm, h0, h1, h2]
  norm_num [α]

/-- Endpoint counterexample at `k = n - 1`: for `n ≥ 3`, taking the constant tuple
`x = (1, ..., 1)` and `\alpha = -2` gives `[\alpha E_{n-1} + E_n]^2 <
[\alpha E_{n-2} + E_{n-1}][\alpha E_n + E_{n+1}]`. -/
theorem remark_1_4_counterexample_pred {n : ℕ} (hn : 3 ≤ n) :
    let x : Fin n → ℝ := fun _ ↦ 1
    let α : ℝ := -2
    (α * esymmMeanZ n ((n - 1 : ℕ) : ℤ) x + esymmMeanZ n (((n - 1 : ℕ) : ℤ) + 1) x) ^ 2 <
      (α * esymmMeanZ n (((n - 1 : ℕ) : ℤ) - 1) x + esymmMeanZ n ((n - 1 : ℕ) : ℤ) x) *
        (α * esymmMeanZ n (((n - 1 : ℕ) : ℤ) + 1) x +
          esymmMeanZ n (((n - 1 : ℕ) : ℤ) + 2) x) := by
  intro x α
  have hm2 : (((n - 1 : ℕ) : ℤ) - 1) = ((n - 2 : ℕ) : ℤ) := by omega
  have h0 : (((n - 1 : ℕ) : ℤ) + 1) = (n : ℤ) := by omega
  have hp1 : (((n - 1 : ℕ) : ℤ) + 2) = ((n + 1 : ℕ) : ℤ) := by omega
  rw [hm2, h0, hp1, esymmMeanZ_natCast, esymmMeanZ_natCast, esymmMeanZ_natCast,
    esymmMeanZ_natCast]
  have e2 : esymmMean n (n - 2) x = 1 := by
    simpa only [one_pow] using esymmMean_const (by omega : n - 2 ≤ n) (1 : ℝ)
  have e1 : esymmMean n (n - 1) x = 1 := by
    simpa only [one_pow] using esymmMean_const (by omega : n - 1 ≤ n) (1 : ℝ)
  have e0 : esymmMean n n x = 1 := by
    simpa only [one_pow] using esymmMean_const (le_refl n) (1 : ℝ)
  have ep : esymmMean n (n + 1) x = 0 := esymmMean_of_gt (Nat.lt_succ_self n) x
  rw [e2, e1, e0, ep]
  norm_num [α]

end Remark14Counterexamples

end Papers.arxiv_2205_00873
