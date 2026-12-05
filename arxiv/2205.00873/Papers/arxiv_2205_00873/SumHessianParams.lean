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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Coefficients and Auxiliary Parameters for Sum-Hessian Inequalities

This module formalizes the binomial coefficient identities and positivity lemmas (`Lemma 3.1`
and `Lemma 3.2`) for the quantitative sum-Hessian Newton–Maclaurin inequality (`Theorem 1.3`).

## Main declarations

* `Papers.arxiv_2205_00873.coeffA`, `Papers.arxiv_2205_00873.coeffB`,
  `Papers.arxiv_2205_00873.coeffC`, `Papers.arxiv_2205_00873.coeffD`: consecutive binomial
  coefficients `a = C_n^{k-1}`, `b = C_n^k`, `c = C_n^{k+1}`, `d = C_n^{k+2}` (`eq. (3.1)`).
* `Papers.arxiv_2205_00873.lemma_3_1`: positivity of `3bd - c^2`, `3ac - b^2`, and
  `2ac^3 + 2b^3 d - b^2 c^2 - 3abcd` for `n ≥ 4`, `1 ≤ k ≤ n - 2` (`Lemma 3.1`).
* `Papers.arxiv_2205_00873.theta1`, `Papers.arxiv_2205_00873.theta2`,
  `Papers.arxiv_2205_00873.tParam`, `Papers.arxiv_2205_00873.coeffA1`,
  `Papers.arxiv_2205_00873.coeffA2`, `Papers.arxiv_2205_00873.coeffA3`: parameters `(3.7)`
  and residual quadratic coefficients in `V(z)`.
* `Papers.arxiv_2205_00873.lemma_3_2`: positivity of `A_1`, `A_2`, and `A_1 A_2 - A_3^2 / 36`
  for `n ≥ 4`, `1 ≤ k ≤ n - 2` (`Lemma 3.2`).

## Source correspondence

* `main.tex`: Section 3.2 (`eqs. (3.1)`, `(3.7)`, `(3.9)`–`(3.12)`),
  Lemma 3.1, and Lemma 3.2.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_00873

section CoefficientsAndLemma31

/-- Binomial coefficient `a = C_n^{k-1}`. -/
@[expose] def coeffA (n k : ℕ) : ℝ := (Nat.choose n (k - 1) : ℝ)

/-- Definitional unfolding of `coeffA`. -/
theorem coeffA_def (n k : ℕ) : coeffA n k = (Nat.choose n (k - 1) : ℝ) := rfl

/-- Binomial coefficient `b = C_n^k`. -/
@[expose] def coeffB (n k : ℕ) : ℝ := (Nat.choose n k : ℝ)

/-- Definitional unfolding of `coeffB`. -/
theorem coeffB_def (n k : ℕ) : coeffB n k = (Nat.choose n k : ℝ) := rfl

/-- Binomial coefficient `c = C_n^{k+1}`. -/
@[expose] def coeffC (n k : ℕ) : ℝ := (Nat.choose n (k + 1) : ℝ)

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (n k : ℕ) : coeffC n k = (Nat.choose n (k + 1) : ℝ) := rfl

/-- Binomial coefficient `d = C_n^{k+2}`. -/
@[expose] def coeffD (n k : ℕ) : ℝ := (Nat.choose n (k + 2) : ℝ)

/-- Definitional unfolding of `coeffD`. -/
theorem coeffD_def (n k : ℕ) : coeffD n k = (Nat.choose n (k + 2) : ℝ) := rfl

/-- Positivity of `coeffA n k` when `k - 1 ≤ n`. -/
theorem coeffA_pos {n k : ℕ} (hk : k - 1 ≤ n) : 0 < coeffA n k := by
  rw [coeffA_def]
  exact Nat.cast_pos.mpr (Nat.choose_pos hk)

/-- Positivity of `coeffB n k` when `k ≤ n`. -/
theorem coeffB_pos {n k : ℕ} (hk : k ≤ n) : 0 < coeffB n k := by
  rw [coeffB_def]
  exact Nat.cast_pos.mpr (Nat.choose_pos hk)

/-- Positivity of `coeffC n k` when `k + 1 ≤ n`. -/
theorem coeffC_pos {n k : ℕ} (hk : k + 1 ≤ n) : 0 < coeffC n k := by
  rw [coeffC_def]
  exact Nat.cast_pos.mpr (Nat.choose_pos hk)

/-- Positivity of `coeffD n k` when `k + 2 ≤ n`. -/
theorem coeffD_pos {n k : ℕ} (hk : k + 2 ≤ n) : 0 < coeffD n k := by
  rw [coeffD_def]
  exact Nat.cast_pos.mpr (Nat.choose_pos hk)

/-- Non-negativity and strict sum positivity for `u = k - 1` and `v = n - 2 - k`. -/
private theorem uv_bounds {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    0 ≤ (k : ℝ) - 1 ∧ 0 ≤ (n : ℝ) - 2 - k ∧ 0 < ((k : ℝ) - 1) + ((n : ℝ) - 2 - k) := by
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk_le : (k : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : k + 2 ≤ n)
  have hn_ge : (4 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Adjacent binomial coefficient identity `C_n^m (n - m) = C_n^{m+1} (m + 1)`. -/
theorem choose_succ_ratio {n m : ℕ} (hm : m < n) :
    (Nat.choose n m : ℝ) * ((n : ℝ) - m) =
      (Nat.choose n (m + 1) : ℝ) * ((m : ℝ) + 1) := by
  have hnat : Nat.choose n (m + 1) * (m + 1) = Nat.choose n m * (n - m) :=
    Nat.choose_succ_right_eq n m
  have hreal : (Nat.choose n (m + 1) : ℝ) * ((m : ℝ) + 1) =
      (Nat.choose n m : ℝ) * ((n - m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hm.le] at hreal
  exact hreal.symm

/-- Cleared-denominator binomial relations for `a, b, c, d` (`n ≥ 4`, `1 ≤ k ≤ n - 2`). -/
private theorem coeff_mul_relations {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    coeffA n k * ((n : ℝ) - k + 1) = coeffB n k * (k : ℝ) ∧
      coeffB n k * ((n : ℝ) - k) = coeffC n k * ((k : ℝ) + 1) ∧
      coeffC n k * ((n : ℝ) - k - 1) = coeffD n k * ((k : ℝ) + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := choose_succ_ratio (n := n) (m := k - 1) (by omega)
    have hsucc : k - 1 + 1 = k := by omega
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hsucc, hksub] at h
    rw [coeffA_def, coeffB_def]
    linarith
  · rw [coeffB_def, coeffC_def]
    exact choose_succ_ratio (by omega)
  · have h := choose_succ_ratio (n := n) (m := k + 1) (by omega)
    have hkp : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_cast
    rw [hkp] at h
    rw [coeffC_def, coeffD_def]
    linarith

/-- Exact ratios: `a/b = k/(n-k+1)`, `b/c = (k+1)/(n-k)`, `c/d = (k+2)/(n-k-1)`. -/
theorem sum_hessian_coeff_identities {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    coeffA n k / coeffB n k = (k : ℝ) / ((n : ℝ) - k + 1) ∧
      coeffB n k / coeffC n k = ((k : ℝ) + 1) / ((n : ℝ) - k) ∧
      coeffC n k / coeffD n k = ((k : ℝ) + 2) / ((n : ℝ) - k - 1) := by
  rcases coeff_mul_relations hn hk1 hk2 with ⟨h1, h2, h3⟩
  have hb : coeffB n k ≠ 0 := (coeffB_pos (by omega)).ne'
  have hc : coeffC n k ≠ 0 := (coeffC_pos (by omega)).ne'
  have hd : coeffD n k ≠ 0 := (coeffD_pos (by omega)).ne'
  have hd1 : (n : ℝ) - k + 1 ≠ 0 := by
    have : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    linarith
  have hd2 : (n : ℝ) - k ≠ 0 := by
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
    linarith
  have hd3 : (n : ℝ) - k - 1 ≠ 0 := by
    have : (k : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : k + 2 ≤ n)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff hb hd1]; linarith
  · rw [div_eq_div_iff hc hd2]; linarith
  · rw [div_eq_div_iff hd hd3]; linarith

/-- Express `coeffA`, `coeffC`, `coeffD` in terms of `coeffB` and `u = k - 1`, `v = n - 2 - k`. -/
private theorem coeff_eq_uv {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    {u v : ℝ} (hu : u = (k : ℝ) - 1) (hv : v = (n : ℝ) - 2 - k) :
    coeffA n k = coeffB n k * (u + 1) / (v + 3) ∧
      coeffC n k = coeffB n k * (v + 2) / (u + 2) ∧
      coeffD n k = coeffB n k * (v + 2) * (v + 1) / ((u + 2) * (u + 3)) := by
  rcases coeff_mul_relations hn hk1 hk2 with ⟨h1, h2, h3⟩
  rcases uv_bounds hn hk1 hk2 with ⟨hu0, hv0, _⟩
  rw [← hu] at hu0
  rw [← hv] at hv0
  have h1' : coeffA n k * (v + 3) = coeffB n k * (u + 1) := by
    have hkv : (n : ℝ) - k + 1 = v + 3 := by linarith
    have hku : (k : ℝ) = u + 1 := by linarith
    rw [hkv, hku] at h1
    exact h1
  have h2' : coeffB n k * (v + 2) = coeffC n k * (u + 2) := by
    have hkv : (n : ℝ) - k = v + 2 := by linarith
    have hku : (k : ℝ) + 1 = u + 2 := by linarith
    rw [hkv, hku] at h2
    exact h2
  have h3' : coeffC n k * (v + 1) = coeffD n k * (u + 3) := by
    have hkv : (n : ℝ) - k - 1 = v + 1 := by linarith
    have hku : (k : ℝ) + 2 = u + 3 := by linarith
    rw [hkv, hku] at h3
    exact h3
  have hv3 : v + 3 ≠ 0 := by positivity
  have hu2 : u + 2 ≠ 0 := by positivity
  have hu3 : u + 3 ≠ 0 := by positivity
  have ha : coeffA n k = coeffB n k * (u + 1) / (v + 3) := (eq_div_iff hv3).mpr h1'
  have hc : coeffC n k = coeffB n k * (v + 2) / (u + 2) := (eq_div_iff hu2).mpr h2'.symm
  have hd : coeffD n k = coeffB n k * (v + 2) * (v + 1) / ((u + 2) * (u + 3)) := by
    refine (eq_div_iff (mul_ne_zero hu2 hu3)).mpr ?_
    calc coeffD n k * ((u + 2) * (u + 3))
        = (coeffD n k * (u + 3)) * (u + 2) := by ring
      _ = (coeffC n k * (v + 1)) * (u + 2) := by rw [← h3']
      _ = (coeffC n k * (u + 2)) * (v + 1) := by ring
      _ = coeffB n k * (v + 2) * (v + 1) := by rw [← h2']
  exact ⟨ha, hc, hd⟩

/-- Cleared-denominator identities for `lemma_3_1`. -/
private theorem lemma_3_1_identities {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    {u v : ℝ} (hu : u = (k : ℝ) - 1) (hv : v = (n : ℝ) - 2 - k) :
    3 * coeffB n k * coeffD n k - coeffC n k ^ 2 =
        coeffC n k ^ 2 * (2 * (u + 1) * v + (u + v)) / ((u + 3) * (v + 2)) ∧
      3 * coeffA n k * coeffC n k - coeffB n k ^ 2 =
        coeffB n k ^ 2 * (2 * u * (v + 1) + (u + v)) / ((u + 2) * (v + 3)) ∧
      2 * coeffA n k * coeffC n k ^ 3 + 2 * coeffB n k ^ 3 * coeffD n k -
          coeffB n k ^ 2 * coeffC n k ^ 2 -
          3 * coeffA n k * coeffB n k * coeffC n k * coeffD n k =
        coeffB n k ^ 2 * coeffC n k ^ 2 * 2 * (u + v + 4) * (u * v + (u + v)) /
          ((u + 2) * (u + 3) * (v + 2) * (v + 3)) := by
  rcases coeff_eq_uv hn hk1 hk2 hu hv with ⟨ha, hc, hd⟩
  rcases uv_bounds hn hk1 hk2 with ⟨hu0, hv0, _⟩
  rw [← hu] at hu0
  rw [← hv] at hv0
  have hu2 : u + 2 ≠ 0 := by positivity
  have hu3 : u + 3 ≠ 0 := by positivity
  have hv2 : v + 2 ≠ 0 := by positivity
  have hv3 : v + 3 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, hd]
    field_simp [hu2, hu3, hv2]
    ring
  · rw [ha, hc]
    field_simp [hu2, hv3]
    ring
  · rw [ha, hc, hd]
    field_simp [hu2, hu3, hv2, hv3]
    ring

/-- Positivity of the three binomial expressions (`3bd - c^2`, `3ac - b^2`, and
`2ac^3 + 2b^3 d - b^2 c^2 - 3abcd`) for `n ≥ 4` and `1 ≤ k ≤ n - 2`. -/
theorem lemma_3_1 {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    3 * coeffB n k * coeffD n k - coeffC n k ^ 2 > 0 ∧
      3 * coeffA n k * coeffC n k - coeffB n k ^ 2 > 0 ∧
      2 * coeffA n k * coeffC n k ^ 3 + 2 * coeffB n k ^ 3 * coeffD n k -
          coeffB n k ^ 2 * coeffC n k ^ 2 -
          3 * coeffA n k * coeffB n k * coeffC n k * coeffD n k > 0 := by
  rcases lemma_3_1_identities hn hk1 hk2 rfl rfl with ⟨h1, h2, h3⟩
  rcases uv_bounds hn hk1 hk2 with ⟨hu, hv, huv⟩
  have hb : 0 < coeffB n k := coeffB_pos (by omega)
  have hc : 0 < coeffC n k := coeffC_pos (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [gt_iff_lt, h1]
    positivity
  · rw [gt_iff_lt, h2]
    positivity
  · rw [gt_iff_lt, h3]
    positivity

end CoefficientsAndLemma31

section ParametersAndLemma32

/-- Common denominator `6 a c^3 + 6 b^3 d - 4 b^2 c^2`. -/
@[expose] def thetaDenom (n k : ℕ) : ℝ :=
  6 * coeffA n k * coeffC n k ^ 3 + 6 * coeffB n k ^ 3 * coeffD n k -
    4 * coeffB n k ^ 2 * coeffC n k ^ 2

/-- Definitional unfolding of `thetaDenom`. -/
theorem thetaDenom_def (n k : ℕ) :
    thetaDenom n k =
      6 * coeffA n k * coeffC n k ^ 3 + 6 * coeffB n k ^ 3 * coeffD n k -
        4 * coeffB n k ^ 2 * coeffC n k ^ 2 := rfl

/-- Decomposition of `thetaDenom` as a positive-coefficient combination of `3ac - b^2` and
`3bd - c^2`. -/
theorem thetaDenom_eq_sum (n k : ℕ) :
    thetaDenom n k =
      2 * coeffC n k ^ 2 * (3 * coeffA n k * coeffC n k - coeffB n k ^ 2) +
        2 * coeffB n k ^ 2 * (3 * coeffB n k * coeffD n k - coeffC n k ^ 2) := by
  rw [thetaDenom_def]
  ring

/-- Positivity of `thetaDenom` for `n ≥ 4` and `1 ≤ k ≤ n - 2`. -/
theorem thetaDenom_pos {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    0 < thetaDenom n k := by
  rcases lemma_3_1 hn hk1 hk2 with ⟨hbd, hac, _⟩
  have hb : 0 < coeffB n k := coeffB_pos (by omega)
  have hc : 0 < coeffC n k := coeffC_pos (by omega)
  rw [thetaDenom_eq_sum]
  positivity

/-- Constant `\theta_1` in the three-variable quantitative decomposition. -/
@[expose] noncomputable def theta1 (n k : ℕ) : ℝ :=
  3 * (2 * coeffA n k * coeffC n k ^ 3 + 2 * coeffB n k ^ 3 * coeffD n k -
      coeffB n k ^ 2 * coeffC n k ^ 2 -
      3 * coeffA n k * coeffB n k * coeffC n k * coeffD n k) /
    thetaDenom n k

/-- Definitional unfolding of `theta1`. -/
theorem theta1_def (n k : ℕ) :
    theta1 n k =
      3 * (2 * coeffA n k * coeffC n k ^ 3 + 2 * coeffB n k ^ 3 * coeffD n k -
          coeffB n k ^ 2 * coeffC n k ^ 2 -
          3 * coeffA n k * coeffB n k * coeffC n k * coeffD n k) /
        thetaDenom n k := rfl

/-- Constant `\theta_2` in the three-variable quantitative decomposition. -/
@[expose] noncomputable def theta2 (n k : ℕ) : ℝ :=
  coeffC n k ^ 2 * (3 * coeffA n k * coeffC n k - coeffB n k ^ 2) ^ 2 / thetaDenom n k

/-- Definitional unfolding of `theta2`. -/
theorem theta2_def (n k : ℕ) :
    theta2 n k =
      coeffC n k ^ 2 * (3 * coeffA n k * coeffC n k - coeffB n k ^ 2) ^ 2 / thetaDenom n k := rfl

/-- Parameter `t` in the auxiliary sum-of-squares form `W(z, t)`. -/
@[expose] noncomputable def tParam (n k : ℕ) : ℝ :=
  coeffB n k * (3 * coeffB n k * coeffD n k - coeffC n k ^ 2) /
    (coeffC n k * (3 * coeffA n k * coeffC n k - coeffB n k ^ 2))

/-- Definitional unfolding of `tParam`. -/
theorem tParam_def (n k : ℕ) :
    tParam n k =
      coeffB n k * (3 * coeffB n k * coeffD n k - coeffC n k ^ 2) /
        (coeffC n k * (3 * coeffA n k * coeffC n k - coeffB n k ^ 2)) := rfl

/-- Residual coefficient `A_1 = b^2 - b^2 \theta_1 - 2 \theta_2` in `V(z)`. -/
@[expose] noncomputable def coeffA1 (n k : ℕ) : ℝ :=
  coeffB n k ^ 2 - coeffB n k ^ 2 * theta1 n k - 2 * theta2 n k

/-- Definitional unfolding of `coeffA1`. -/
theorem coeffA1_def (n k : ℕ) :
    coeffA1 n k = coeffB n k ^ 2 - coeffB n k ^ 2 * theta1 n k - 2 * theta2 n k := rfl

/-- Residual coefficient `A_2 = c^2 - c^2 \theta_1 - 2 t^2 \theta_2` in `V(z)`. -/
@[expose] noncomputable def coeffA2 (n k : ℕ) : ℝ :=
  coeffC n k ^ 2 - coeffC n k ^ 2 * theta1 n k - 2 * tParam n k ^ 2 * theta2 n k

/-- Definitional unfolding of `coeffA2`. -/
theorem coeffA2_def (n k : ℕ) :
    coeffA2 n k =
      coeffC n k ^ 2 - coeffC n k ^ 2 * theta1 n k - 2 * tParam n k ^ 2 * theta2 n k := rfl

/-- Residual coefficient `A_3 = 18 t \theta_2 - 9 a d` in `V(z)`. -/
@[expose] noncomputable def coeffA3 (n k : ℕ) : ℝ :=
  18 * tParam n k * theta2 n k - 9 * coeffA n k * coeffD n k

/-- Definitional unfolding of `coeffA3`. -/
theorem coeffA3_def (n k : ℕ) :
    coeffA3 n k = 18 * tParam n k * theta2 n k - 9 * coeffA n k * coeffD n k := rfl

/-- Strict positivity of `theta1 n k` for `n ≥ 4` and `1 ≤ k ≤ n - 2`. -/
theorem theta1_pos {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    0 < theta1 n k := by
  have hden : 0 < thetaDenom n k := thetaDenom_pos hn hk1 hk2
  have hnum := (lemma_3_1 hn hk1 hk2).2.2
  rw [theta1_def]
  positivity

/-- Strict positivity of `theta2 n k` for `n ≥ 4` and `1 ≤ k ≤ n - 2`. -/
theorem theta2_pos {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    0 < theta2 n k := by
  have hden : 0 < thetaDenom n k := thetaDenom_pos hn hk1 hk2
  have hc : 0 < coeffC n k := coeffC_pos (by omega)
  have hac := (lemma_3_1 hn hk1 hk2).2.1
  rw [theta2_def]
  positivity

/-- Cleared-denominator `(u, v)` identity for `theta1 < 1 / 2`. -/
private theorem theta1_half_diff_uv {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    {u v : ℝ} (hu : u = (k : ℝ) - 1) (hv : v = (n : ℝ) - 2 - k) :
    thetaDenom n k -
        2 * (3 * (2 * coeffA n k * coeffC n k ^ 3 + 2 * coeffB n k ^ 3 * coeffD n k -
          coeffB n k ^ 2 * coeffC n k ^ 2 -
          3 * coeffA n k * coeffB n k * coeffC n k * coeffD n k)) =
      2 * coeffB n k ^ 4 * (v + 2) ^ 2 * (4 * u ^ 2 * v ^ 2 + (8 * (u + v) + 4) * u * v +
          3 * (u + v) ^ 2) /
        ((u + 2) ^ 3 * (u + 3) * (v + 2) * (v + 3)) := by
  rcases coeff_eq_uv hn hk1 hk2 hu hv with ⟨ha, hc, hd⟩
  rcases uv_bounds hn hk1 hk2 with ⟨hu0, hv0, _⟩
  rw [← hu] at hu0
  rw [← hv] at hv0
  have hu2 : u + 2 ≠ 0 := by positivity
  have hu3 : u + 3 ≠ 0 := by positivity
  have hv2 : v + 2 ≠ 0 := by positivity
  have hv3 : v + 3 ≠ 0 := by positivity
  rw [thetaDenom_def, ha, hc, hd]
  field_simp [hu2, hu3, hv2, hv3]
  ring

/-- Upper bound `theta1 n k < 1 / 2` for `n ≥ 4` and `1 ≤ k ≤ n - 2`. -/
theorem theta1_lt_half {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    theta1 n k < 1 / 2 := by
  have hden : 0 < thetaDenom n k := thetaDenom_pos hn hk1 hk2
  rw [theta1_def, div_lt_div_iff₀ hden two_pos, one_mul]
  have hdiff := theta1_half_diff_uv hn hk1 hk2 rfl rfl
  rcases uv_bounds hn hk1 hk2 with ⟨hu, hv, huv⟩
  have hb : 0 < coeffB n k := coeffB_pos (by omega)
  have hpos : 0 <
      2 * coeffB n k ^ 4 * (((n : ℝ) - 2 - k) + 2) ^ 2 *
          (4 * ((k : ℝ) - 1) ^ 2 * ((n : ℝ) - 2 - k) ^ 2 +
            (8 * (((k : ℝ) - 1) + ((n : ℝ) - 2 - k)) + 4) * ((k : ℝ) - 1) * ((n : ℝ) - 2 - k) +
            3 * (((k : ℝ) - 1) + ((n : ℝ) - 2 - k)) ^ 2) /
        ((((k : ℝ) - 1) + 2) ^ 3 * (((k : ℝ) - 1) + 3) * (((n : ℝ) - 2 - k) + 2) *
          (((n : ℝ) - 2 - k) + 3)) := by
    positivity
  rw [← hdiff] at hpos
  linarith

/-- Upper bound `theta1 n k < 1` for `n ≥ 4` and `1 ≤ k ≤ n - 2`. -/
theorem theta1_lt_one {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    theta1 n k < 1 :=
  (theta1_lt_half hn hk1 hk2).trans (by norm_num)

/-- Symmetry of `\theta_1`: `\theta_1(n, n - 1 - k) = \theta_1(n, k)`. -/
theorem theta1_symm {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    theta1 n (n - 1 - k) = theta1 n k := by
  have ha : coeffA n (n - 1 - k) = coeffD n k := by
    rw [coeffA_def, coeffD_def, show n - 1 - k - 1 = n - (k + 2) by omega,
      Nat.choose_symm (by omega)]
  have hb : coeffB n (n - 1 - k) = coeffC n k := by
    rw [coeffB_def, coeffC_def, show n - 1 - k = n - (k + 1) by omega,
      Nat.choose_symm (by omega)]
  have hc : coeffC n (n - 1 - k) = coeffB n k := by
    rw [coeffC_def, coeffB_def, show n - 1 - k + 1 = n - k by omega,
      Nat.choose_symm (by omega)]
  have hd : coeffD n (n - 1 - k) = coeffA n k := by
    rw [coeffD_def, coeffA_def, show n - 1 - k + 2 = n - (k - 1) by omega,
      Nat.choose_symm (by omega)]
  rw [theta1_def, thetaDenom_def, ha, hb, hc, hd, theta1_def, thetaDenom_def]
  congr 1 <;> ring

/-- Cancellation of `(3ac - b^2)` in `tParam * theta2`. -/
theorem tParam_mul_theta2 {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    tParam n k * theta2 n k =
      coeffB n k * coeffC n k * (3 * coeffB n k * coeffD n k - coeffC n k ^ 2) *
        (3 * coeffA n k * coeffC n k - coeffB n k ^ 2) / thetaDenom n k := by
  have hc : coeffC n k ≠ 0 := (coeffC_pos (by omega)).ne'
  have hac : 3 * coeffA n k * coeffC n k - coeffB n k ^ 2 ≠ 0 :=
    (lemma_3_1 hn hk1 hk2).2.1.ne'
  have hD : thetaDenom n k ≠ 0 := (thetaDenom_pos hn hk1 hk2).ne'
  rw [tParam_def, theta2_def]
  field_simp [hc, hac, hD]

/-- Cancellation of `(3ac - b^2)` in `tParam ^ 2 * theta2`. -/
theorem tParam_sq_mul_theta2 {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    tParam n k ^ 2 * theta2 n k =
      coeffB n k ^ 2 * (3 * coeffB n k * coeffD n k - coeffC n k ^ 2) ^ 2 / thetaDenom n k := by
  have hc : coeffC n k ≠ 0 := (coeffC_pos (by omega)).ne'
  have hac : 3 * coeffA n k * coeffC n k - coeffB n k ^ 2 ≠ 0 :=
    (lemma_3_1 hn hk1 hk2).2.1.ne'
  have hD : thetaDenom n k ≠ 0 := (thetaDenom_pos hn hk1 hk2).ne'
  rw [tParam_def, theta2_def, div_pow, mul_pow, mul_pow]
  refine (eq_div_iff hD).mpr ?_
  have hy : coeffC n k ^ 2 * (3 * coeffA n k * coeffC n k - coeffB n k ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hac)
  calc coeffB n k ^ 2 * (3 * coeffB n k * coeffD n k - coeffC n k ^ 2) ^ 2 /
          (coeffC n k ^ 2 * (3 * coeffA n k * coeffC n k - coeffB n k ^ 2) ^ 2) *
        (coeffC n k ^ 2 * (3 * coeffA n k * coeffC n k - coeffB n k ^ 2) ^ 2 /
          thetaDenom n k) * thetaDenom n k
      = coeffB n k ^ 2 * (3 * coeffB n k * coeffD n k - coeffC n k ^ 2) ^ 2 /
          (coeffC n k ^ 2 * (3 * coeffA n k * coeffC n k - coeffB n k ^ 2) ^ 2) *
        (coeffC n k ^ 2 * (3 * coeffA n k * coeffC n k - coeffB n k ^ 2) ^ 2) := by
        rw [mul_assoc, div_mul_cancel₀ _ hD]
    _ = coeffB n k ^ 2 * (3 * coeffB n k * coeffD n k - coeffC n k ^ 2) ^ 2 :=
        div_mul_cancel₀ _ hy

/-- Algebraic formulas for `A_1`, `A_2`, and `A_1 A_2 - A_3^2 / 36`. -/
theorem lemma_3_2_formulas {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    coeffA1 n k = 3 * coeffC n k * (4 * coeffA n k * coeffB n k ^ 2 * coeffC n k ^ 2 +
        3 * coeffA n k * coeffB n k ^ 3 * coeffD n k - 6 * coeffA n k ^ 2 * coeffC n k ^ 3 -
        coeffB n k ^ 4 * coeffC n k) / thetaDenom n k ∧
      coeffA2 n k = 3 * coeffB n k * (4 * coeffB n k ^ 2 * coeffC n k ^ 2 * coeffD n k +
        3 * coeffA n k * coeffC n k ^ 3 * coeffD n k - 6 * coeffB n k ^ 3 * coeffD n k ^ 2 -
        coeffB n k * coeffC n k ^ 4) / thetaDenom n k ∧
      coeffA2 n k = 3 * (coeffC n k ^ 2 * (1 - theta1 n k) - coeffB n k * coeffD n k) ∧
      coeffA1 n k * coeffA2 n k - coeffA3 n k ^ 2 / 36 =
        9 * (12 * coeffA n k * coeffB n k ^ 3 * coeffC n k ^ 3 * coeffD n k +
            20 * coeffA n k ^ 2 * coeffB n k ^ 2 * coeffC n k ^ 2 * coeffD n k ^ 2 -
            coeffA n k * coeffB n k ^ 2 * coeffC n k ^ 5 -
            coeffB n k ^ 5 * coeffC n k ^ 2 * coeffD n k -
            12 * coeffA n k ^ 2 * coeffB n k * coeffC n k ^ 4 * coeffD n k -
            12 * coeffA n k * coeffB n k ^ 4 * coeffC n k * coeffD n k ^ 2 -
            3 * coeffA n k ^ 3 * coeffC n k ^ 3 * coeffD n k ^ 2 -
            3 * coeffA n k ^ 2 * coeffB n k ^ 3 * coeffD n k ^ 3) /
          (2 * thetaDenom n k) := by
  have hD : thetaDenom n k ≠ 0 := (thetaDenom_pos hn hk1 hk2).ne'
  have htt := tParam_mul_theta2 hn hk1 hk2
  have htsq := tParam_sq_mul_theta2 hn hk1 hk2
  have hA1 : coeffA1 n k = 3 * coeffC n k * (4 * coeffA n k * coeffB n k ^ 2 * coeffC n k ^ 2 +
      3 * coeffA n k * coeffB n k ^ 3 * coeffD n k - 6 * coeffA n k ^ 2 * coeffC n k ^ 3 -
      coeffB n k ^ 4 * coeffC n k) / thetaDenom n k := by
    rw [coeffA1_def, theta1_def, theta2_def]
    field_simp [hD]
    rw [thetaDenom_def]
    ring
  have hA2 : coeffA2 n k = 3 * coeffB n k * (4 * coeffB n k ^ 2 * coeffC n k ^ 2 * coeffD n k +
      3 * coeffA n k * coeffC n k ^ 3 * coeffD n k - 6 * coeffB n k ^ 3 * coeffD n k ^ 2 -
      coeffB n k * coeffC n k ^ 4) / thetaDenom n k := by
    rw [coeffA2_def, mul_assoc 2, htsq, theta1_def]
    field_simp [hD]
    rw [thetaDenom_def]
    ring
  have hA2' : coeffA2 n k = 3 * (coeffC n k ^ 2 * (1 - theta1 n k) - coeffB n k * coeffD n k) := by
    rw [hA2, theta1_def]
    field_simp [hD]
    rw [thetaDenom_def]
    ring
  have hA3 : coeffA3 n k = 18 * (coeffB n k ^ 3 * coeffC n k ^ 3 -
      3 * coeffA n k * coeffB n k * coeffC n k ^ 4 - 3 * coeffB n k ^ 4 * coeffC n k * coeffD n k +
      11 * coeffA n k * coeffB n k ^ 2 * coeffC n k ^ 2 * coeffD n k -
      3 * coeffA n k ^ 2 * coeffC n k ^ 3 * coeffD n k -
      3 * coeffA n k * coeffB n k ^ 3 * coeffD n k ^ 2) / thetaDenom n k := by
    rw [coeffA3_def, mul_assoc 18, htt]
    field_simp [hD]
    rw [thetaDenom_def]
    ring
  refine ⟨hA1, hA2, hA2', ?_⟩
  rw [hA1, hA2, hA3]
  field_simp [hD]
  rw [thetaDenom_def]
  ring

/-- Cleared-denominator `(u, v)` positivity identities for `lemma_3_2`. -/
private theorem lemma_3_2_uv {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    {u v : ℝ} (hu : u = (k : ℝ) - 1) (hv : v = (n : ℝ) - 2 - k) :
    4 * coeffA n k * coeffB n k ^ 2 * coeffC n k ^ 2 +
        3 * coeffA n k * coeffB n k ^ 3 * coeffD n k -
        6 * coeffA n k ^ 2 * coeffC n k ^ 3 - coeffB n k ^ 4 * coeffC n k =
        coeffA n k * coeffB n k ^ 2 * coeffC n k ^ 2 * 2 * (u + v + 4) *
            (u * v * (u + 5) + 3 * (u + v)) /
          ((u + 1) * (u + 2) * (u + 3) * (v + 2) * (v + 3)) ∧
      4 * coeffB n k ^ 2 * coeffC n k ^ 2 * coeffD n k +
          3 * coeffA n k * coeffC n k ^ 3 * coeffD n k -
          6 * coeffB n k ^ 3 * coeffD n k ^ 2 - coeffB n k * coeffC n k ^ 4 =
        coeffB n k ^ 2 * coeffC n k ^ 2 * coeffD n k * 2 * (u + v + 4) *
            (u * v * (v + 5) + 3 * (u + v)) /
          ((u + 2) * (u + 3) * (v + 1) * (v + 2) * (v + 3)) ∧
      12 * coeffA n k * coeffB n k ^ 3 * coeffC n k ^ 3 * coeffD n k +
          20 * coeffA n k ^ 2 * coeffB n k ^ 2 * coeffC n k ^ 2 * coeffD n k ^ 2 -
          coeffA n k * coeffB n k ^ 2 * coeffC n k ^ 5 -
          coeffB n k ^ 5 * coeffC n k ^ 2 * coeffD n k -
          12 * coeffA n k ^ 2 * coeffB n k * coeffC n k ^ 4 * coeffD n k -
          12 * coeffA n k * coeffB n k ^ 4 * coeffC n k * coeffD n k ^ 2 -
          3 * coeffA n k ^ 3 * coeffC n k ^ 3 * coeffD n k ^ 2 -
          3 * coeffA n k ^ 2 * coeffB n k ^ 3 * coeffD n k ^ 3 =
        coeffA n k ^ 2 * coeffB n k ^ 2 * coeffC n k ^ 2 * coeffD n k ^ 2 * 4 *
            (u + v + 4) ^ 2 * ((u + v + 8) * u * v + 3 * (u + v)) /
          ((u + 1) ^ 2 * (u + 2) * (u + 3) * (v + 1) ^ 2 * (v + 2) * (v + 3)) := by
  rcases coeff_eq_uv hn hk1 hk2 hu hv with ⟨ha, hc, hd⟩
  rcases uv_bounds hn hk1 hk2 with ⟨hu0, hv0, _⟩
  rw [← hu] at hu0
  rw [← hv] at hv0
  have hu1 : u + 1 ≠ 0 := by positivity
  have hu2 : u + 2 ≠ 0 := by positivity
  have hu3 : u + 3 ≠ 0 := by positivity
  have hv1 : v + 1 ≠ 0 := by positivity
  have hv2 : v + 2 ≠ 0 := by positivity
  have hv3 : v + 3 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, hc, hd]
    field_simp [hu1, hu2, hu3, hv2, hv3]
    ring
  · rw [ha, hc, hd]
    field_simp [hu2, hu3, hv1, hv2, hv3]
    ring
  · rw [ha, hc, hd]
    field_simp [hu1, hu2, hu3, hv1, hv2, hv3]
    ring

/-- Positivity of the residual coefficients `A_1 > 0`, `A_2 > 0`, and `A_1 A_2 - A_3^2 / 36 > 0`
for `n ≥ 4` and `1 ≤ k ≤ n - 2`. -/
theorem lemma_3_2 {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    coeffA1 n k > 0 ∧ coeffA2 n k > 0 ∧ coeffA1 n k * coeffA2 n k - coeffA3 n k ^ 2 / 36 > 0 := by
  rcases lemma_3_2_formulas hn hk1 hk2 with ⟨hA1, hA2, _, hdisc⟩
  rcases lemma_3_2_uv hn hk1 hk2 rfl rfl with ⟨hf2, hf3, hf4⟩
  rcases uv_bounds hn hk1 hk2 with ⟨hu, hv, huv⟩
  have ha : 0 < coeffA n k := coeffA_pos (by omega)
  have hb : 0 < coeffB n k := coeffB_pos (by omega)
  have hc : 0 < coeffC n k := coeffC_pos (by omega)
  have hd : 0 < coeffD n k := coeffD_pos (by omega)
  have hD : 0 < thetaDenom n k := thetaDenom_pos hn hk1 hk2
  refine ⟨?_, ?_, ?_⟩
  · rw [gt_iff_lt, hA1, hf2]
    positivity
  · rw [gt_iff_lt, hA2, hf3]
    positivity
  · rw [gt_iff_lt, hdisc, hf4]
    positivity

end ParametersAndLemma32

end Papers.arxiv_2205_00873
