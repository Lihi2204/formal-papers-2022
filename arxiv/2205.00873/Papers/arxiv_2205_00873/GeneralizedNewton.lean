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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Newton Inequality (Lemma 2.1 and Theorem 1.2 Eq. (1.3))

This module formalizes Lemma 2.1, the generalized Newton inequality (`Theorem 1.2`, eq. `(1.3)`),
and its sharp equality characterizations (both the nonzero-denominator ratio condition and the
complete unguarded characterization).

## Main declarations

* `Papers.arxiv_2205_00873.lemma_2_1_identity`, `Papers.arxiv_2205_00873.lemma_2_1`:
  sum-of-squares identity and inequality for `\alpha E_1(z) + E_2(z)` on `Fin 3 → ℝ`
  (`Lemma 2.1`).
* `Papers.arxiv_2205_00873.lemma_2_1_eq_iff`,
  `Papers.arxiv_2205_00873.lemma_2_1_eq_ratio_of_two_eq`: exact equality characterization for
  Lemma 2.1 and analysis of the ratio expression when two entries equal `-\alpha`.
* `Papers.arxiv_2205_00873.generalized_newton_ineq`: generalized Newton inequality `(1.3)`
  (`Theorem 1.2`) for `n ≥ 3`, `1 ≤ k ≤ n - 2`, `\alpha : ℝ`, and `x : Fin n → ℝ`.
* `Papers.arxiv_2205_00873.generalized_newton_eq_of_const_or_special`,
  `Papers.arxiv_2205_00873.generalized_newton_eq_ratio_iff_of_ne_zero`,
  `Papers.arxiv_2205_00873.generalized_newton_eq_iff`: equality sufficiency for constant tuples
  and `(n - 1)`-fold `-\alpha` tuples, ratio `iff` under nonzero denominators, and full sharp
  equality characterization for `(1.3)`.

## Source correspondence

* `main.tex`: Theorem 1.2 (, eq. `(1.3)`) and
  Section 2 (`Lemma 2.1`, , proof of `(1.3)` and equality cases).

## Formalization Notes

* `README.md#formalization-notes` item 3 (Theorem 1.2 and Lemma 2.1 equality ratio condition
  when denominators `\alpha E_{k-1}(x) + E_k(x)` or `\alpha E_k(x) + E_{k+1}(x)` vanish).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2205_00873

section Lemma2_1

/-- Sum-of-squares algebraic identity on `Fin 3 → ℝ`:
`18 [\alpha E_1(z) + E_2(z)]^2 - 18 [\alpha E_0(z) + E_1(z)][\alpha E_2(z) + E_3(z)]`
equals the sum of three squared pairwise differences of `(z_i + \alpha)(z_j + \alpha)`. -/
theorem lemma_2_1_identity (α : ℝ) (z : Fin 3 → ℝ) :
    18 * (α * esymmMean 3 1 z + esymmMean 3 2 z) ^ 2 -
        18 * (α * esymmMean 3 0 z + esymmMean 3 1 z) *
          (α * esymmMean 3 2 z + esymmMean 3 3 z) =
      ((z 0 + α) * (z 1 + α) - (z 0 + α) * (z 2 + α)) ^ 2 +
        ((z 0 + α) * (z 1 + α) - (z 1 + α) * (z 2 + α)) ^ 2 +
        ((z 0 + α) * (z 2 + α) - (z 1 + α) * (z 2 + α)) ^ 2 := by
  rcases esymmMean_fin3 z with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  ring

/-- Three-variable generalized Newton inequality: for all `\alpha : ℝ` and `z : Fin 3 → ℝ`,
`(\alpha E_1(z) + E_2(z))^2 ≥ (\alpha E_0(z) + E_1(z))(\alpha E_2(z) + E_3(z))`. -/
theorem lemma_2_1 (α : ℝ) (z : Fin 3 → ℝ) :
    (α * esymmMean 3 1 z + esymmMean 3 2 z) ^ 2 ≥
      (α * esymmMean 3 0 z + esymmMean 3 1 z) *
        (α * esymmMean 3 2 z + esymmMean 3 3 z) := by
  have hid := lemma_2_1_identity α z
  have hnonneg :
      0 ≤ ((z 0 + α) * (z 1 + α) - (z 0 + α) * (z 2 + α)) ^ 2 +
          ((z 0 + α) * (z 1 + α) - (z 1 + α) * (z 2 + α)) ^ 2 +
          ((z 0 + α) * (z 2 + α) - (z 1 + α) * (z 2 + α)) ^ 2 := by
    positivity
  linarith

/-- Sharp equality characterization for the three-variable generalized Newton inequality: equality
holds iff either all entries of `z` coincide or at least two entries of `z` equal `-\alpha`. -/
theorem lemma_2_1_eq_iff (α : ℝ) (z : Fin 3 → ℝ) :
    (α * esymmMean 3 1 z + esymmMean 3 2 z) ^ 2 =
        (α * esymmMean 3 0 z + esymmMean 3 1 z) *
          (α * esymmMean 3 2 z + esymmMean 3 3 z) ↔
      (z 0 = z 1 ∧ z 1 = z 2) ∨
        (z 0 = -α ∧ z 1 = -α) ∨ (z 0 = -α ∧ z 2 = -α) ∨ (z 1 = -α ∧ z 2 = -α) := by
  have hid := lemma_2_1_identity α z
  set s0 := ((z 0 + α) * (z 1 + α) - (z 0 + α) * (z 2 + α)) ^ 2
  set s1 := ((z 0 + α) * (z 1 + α) - (z 1 + α) * (z 2 + α)) ^ 2
  set s2 := ((z 0 + α) * (z 2 + α) - (z 1 + α) * (z 2 + α)) ^ 2
  constructor
  · intro heq
    have hsum : s0 + s1 + s2 = 0 := by linarith
    have hs0_nn : 0 ≤ s0 := sq_nonneg _
    have hs1_nn : 0 ≤ s1 := sq_nonneg _
    have hs2_nn : 0 ≤ s2 := sq_nonneg _
    have hs0 : s0 = 0 := by linarith
    have hs1 : s1 = 0 := by linarith
    have hs2 : s2 = 0 := by linarith
    have h01 : (z 0 + α) * (z 1 - z 2) = 0 := by
      have hsub : (z 0 + α) * (z 1 + α) - (z 0 + α) * (z 2 + α) = 0 := sq_eq_zero_iff.mp hs0
      linarith
    have h12 : (z 1 + α) * (z 0 - z 2) = 0 := by
      have hsub : (z 0 + α) * (z 1 + α) - (z 1 + α) * (z 2 + α) = 0 := sq_eq_zero_iff.mp hs1
      linarith
    have h20 : (z 2 + α) * (z 0 - z 1) = 0 := by
      have hsub : (z 0 + α) * (z 2 + α) - (z 1 + α) * (z 2 + α) = 0 := sq_eq_zero_iff.mp hs2
      linarith
    by_cases hz0 : z 0 = -α
    · by_cases hz1 : z 1 = -α
      · exact Or.inr (Or.inl ⟨hz0, hz1⟩)
      · by_cases hz2 : z 2 = -α
        · exact Or.inr (Or.inr (Or.inl ⟨hz0, hz2⟩))
        · have h02 : z 0 - z 2 = 0 :=
            (mul_eq_zero.mp h12).resolve_left (fun h ↦ hz1 (by linarith))
          exact absurd (by linarith : z 2 = -α) hz2
    · by_cases hz1 : z 1 = -α
      · by_cases hz2 : z 2 = -α
        · exact Or.inr (Or.inr (Or.inr ⟨hz1, hz2⟩))
        · have h12' : z 1 - z 2 = 0 :=
            (mul_eq_zero.mp h01).resolve_left (fun h ↦ hz0 (by linarith))
          exact absurd (by linarith : z 2 = -α) hz2
      · have h12' : z 1 - z 2 = 0 := (mul_eq_zero.mp h01).resolve_left (fun h ↦ hz0 (by linarith))
        have h02' : z 0 - z 2 = 0 := (mul_eq_zero.mp h12).resolve_left (fun h ↦ hz1 (by linarith))
        exact Or.inl ⟨by linarith, by linarith⟩
  · intro hdisj
    have h0 : s0 = 0 ∧ s1 = 0 ∧ s2 = 0 := by
      rcases hdisj with ⟨h01, h12⟩ | ⟨h0a, h1a⟩ | ⟨h0a, h2a⟩ | ⟨h1a, h2a⟩
      · simp [s0, s1, s2, h01, h12]
      · simp [s0, s1, s2, h0a, h1a]
      · simp [s0, s1, s2, h0a, h2a]
      · simp [s0, s1, s2, h1a, h2a]
    linarith

/-- Existential form of the three-variable generalized Newton equality characterization. -/
theorem lemma_2_1_eq_iff_exists (α : ℝ) (z : Fin 3 → ℝ) :
    (α * esymmMean 3 1 z + esymmMean 3 2 z) ^ 2 =
        (α * esymmMean 3 0 z + esymmMean 3 1 z) *
          (α * esymmMean 3 2 z + esymmMean 3 3 z) ↔
      (∀ i j : Fin 3, z i = z j) ∨ ∃ i j : Fin 3, i ≠ j ∧ z i = -α ∧ z j = -α := by
  rw [lemma_2_1_eq_iff]
  constructor
  · rintro (⟨h01, h12⟩ | ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩)
    · left
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp <;> linarith
    · exact Or.inr ⟨0, 1, by decide, h0, h1⟩
    · exact Or.inr ⟨0, 2, by decide, h0, h2⟩
    · exact Or.inr ⟨1, 2, by decide, h1, h2⟩
  · rintro (hconst | ⟨i, j, hij, hi, hj⟩)
    · exact Or.inl ⟨hconst 0 1, hconst 1 2⟩
    · fin_cases i <;> fin_cases j <;> simp_all

/-- Explicit formulas for the three linear combinations `\alpha E_m(z) + E_{m+1}(z)` when two
distinct entries of `z : Fin 3 → ℝ` equal `-\alpha`. -/
theorem lemma_2_1_linear_of_two_eq {α : ℝ} {z : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : z i = -α) (hj : z j = -α) :
    α * esymmMean 3 0 z + esymmMean 3 1 z = (z k + α) / 3 ∧
      α * esymmMean 3 1 z + esymmMean 3 2 z = -α * (z k + α) / 3 ∧
      α * esymmMean 3 2 z + esymmMean 3 3 z = α ^ 2 * (z k + α) / 3 := by
  rcases esymmMean_fin3 z with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp at hi hj ⊢ <;>
    (try exact absurd rfl hij) <;> (try exact absurd rfl hik) <;> (try exact absurd rfl hjk) <;>
    (rw [hi, hj]; refine ⟨by ring, by ring, by ring⟩)

/-- Ratio characterization on `Fin 3 → ℝ` when two entries of `z` equal `-\alpha`:
if the third entry satisfies `z k ≠ -\alpha` and `\alpha ≠ 0`, both denominators are nonzero and
both ratios equal `-\alpha`; whereas if `z k = -\alpha`, all three linear combinations vanish. -/
theorem lemma_2_1_eq_ratio_of_two_eq {α : ℝ} {z : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : z i = -α) (hj : z j = -α) :
    (z k ≠ -α → α ≠ 0 →
      α * esymmMean 3 0 z + esymmMean 3 1 z ≠ 0 ∧
      α * esymmMean 3 1 z + esymmMean 3 2 z ≠ 0 ∧
      (α * esymmMean 3 1 z + esymmMean 3 2 z) /
          (α * esymmMean 3 0 z + esymmMean 3 1 z) = -α ∧
      (α * esymmMean 3 2 z + esymmMean 3 3 z) /
          (α * esymmMean 3 1 z + esymmMean 3 2 z) = -α) ∧
    (z k = -α →
      α * esymmMean 3 0 z + esymmMean 3 1 z = 0 ∧
      α * esymmMean 3 1 z + esymmMean 3 2 z = 0 ∧
      α * esymmMean 3 2 z + esymmMean 3 3 z = 0) := by
  obtain ⟨hA, hB, hC⟩ := lemma_2_1_linear_of_two_eq hij hik hjk hi hj
  constructor
  · intro hk hα
    have hzk : z k + α ≠ 0 := fun h ↦ hk (by linarith)
    have hA_ne : α * esymmMean 3 0 z + esymmMean 3 1 z ≠ 0 := by
      rw [hA]; exact div_ne_zero hzk (by norm_num)
    have hB_ne : α * esymmMean 3 1 z + esymmMean 3 2 z ≠ 0 := by
      rw [hB]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα) hzk) (by norm_num)
    refine ⟨hA_ne, hB_ne, ?_, ?_⟩
    · rw [hA, hB]
      field_simp [hzk]
    · rw [hB, hC]
      field_simp [hα, hzk]
  · intro hk
    rw [hA, hB, hC, hk]
    simp

end Lemma2_1

section GeneralizedNewton

/-- Generalized Newton inequality: for `n ≥ 3`, `1 ≤ k ≤ n - 2`, `\alpha : ℝ`, and
`x : Fin n → ℝ`,
`(\alpha E_k(x) + E_{k+1}(x))^2 ≥ (\alpha E_{k-1}(x) + E_k(x))(\alpha E_{k+1}(x) + E_{k+2}(x))`. -/
theorem generalized_newton_ineq {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    (α : ℝ) (x : Fin n → ℝ) :
    (α * esymmMean n k x + esymmMean n (k + 1) x) ^ 2 ≥
      (α * esymmMean n (k - 1) x + esymmMean n k x) *
        (α * esymmMean n (k + 1) x + esymmMean n (k + 2) x) := by
  set a := esymmMean n (k - 1) x
  set b := esymmMean n k x
  set c := esymmMean n (k + 1) x
  set d := esymmMean n (k + 2) x
  by_cases ha : a = 0
  · by_cases hd : d = 0
    · have hid : (α * b + c) ^ 2 - (α * a + b) * (α * c + d) =
          (α * b + c) ^ 2 / 2 + α ^ 2 * b ^ 2 / 2 + c ^ 2 / 2 := by
        rw [ha, hd]
        ring
      have hnonneg : 0 ≤ (α * b + c) ^ 2 / 2 + α ^ 2 * b ^ 2 / 2 + c ^ 2 / 2 := by positivity
      linarith
    · obtain ⟨w, hw1, hw2, hw3, _⟩ := cubic_splits_caseB hn hk1 hk2 hd
      by_cases hα : α = 0
      · subst hα
        simpa [b, c, d] using newton_ineq (by omega) (by omega : 1 ≤ k + 1)
          (by omega : k + 1 ≤ n - 1) x
      · have hlem := lemma_2_1 α⁻¹ w
        rw [esymmMean_zero, hw1, hw2, hw3] at hlem
        have hscaled : (α * d) ^ 2 *
            ((α⁻¹ * (c / d) + b / d) ^ 2 -
              (α⁻¹ * 1 + c / d) * (α⁻¹ * (b / d) + a / d)) =
            (α * b + c) ^ 2 - (α * a + b) * (α * c + d) := by
          field_simp [hα, hd]
          ring
        have hpos : 0 < (α * d) ^ 2 := sq_pos_iff.mpr (mul_ne_zero hα hd)
        have hdiff : 0 ≤ (α⁻¹ * (c / d) + b / d) ^ 2 -
            (α⁻¹ * 1 + c / d) * (α⁻¹ * (b / d) + a / d) := by linarith
        nlinarith
  · obtain ⟨z, hz1, hz2, hz3, _⟩ := cubic_splits_caseA hn hk1 hk2 ha
    have hlem := lemma_2_1 α z
    rw [esymmMean_zero, hz1, hz2, hz3] at hlem
    have hscaled : a ^ 2 *
        ((α * (b / a) + c / a) ^ 2 -
          (α * 1 + b / a) * (α * (c / a) + d / a)) =
        (α * b + c) ^ 2 - (α * a + b) * (α * c + d) := by
      field_simp [ha]
    have hpos : 0 < a ^ 2 := sq_pos_iff.mpr ha
    have hdiff : 0 ≤ (α * (b / a) + c / a) ^ 2 -
        (α * 1 + b / a) * (α * (c / a) + d / a) := by linarith
    nlinarith

/-- Explicit formula for `esymmMean n m x` when `n - 1` entries of `x : Fin n → ℝ` equal `-\alpha`
and the remaining entry is `x i₀`. -/
theorem esymmMean_of_n_sub_one_eq_neg {n : ℕ} (hn : 1 ≤ n) {α : ℝ} {x : Fin n → ℝ}
    {i₀ : Fin n} (hx : ∀ j : Fin n, j ≠ i₀ → x j = -α) {m : ℕ} (hm : m ≤ n) :
    esymmMean n m x =
      (-α) ^ m + if m = 0 then 0 else ((m : ℝ) / n) * (x i₀ + α) * (-α) ^ (m - 1) := by
  rcases m with _ | m
  · simp
  have hprod : ∏ j : Fin n, (X - C (x j)) =
      (X + C α) ^ n - C (x i₀ + α) * (X + C α) ^ (n - 1) := by
    have herase : ∏ j : Fin n, (X - C (x j)) =
        (X - C (x i₀)) * ∏ j ∈ Finset.univ.erase i₀, (X - C (x j)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (x j)) (Finset.mem_univ i₀)]
    have hconst : ∏ j ∈ Finset.univ.erase i₀, (X - C (x j)) = (X + C α) ^ (n - 1) := by
      have hcongr : ∏ j ∈ Finset.univ.erase i₀, (X - C (x j)) =
          ∏ _j ∈ Finset.univ.erase i₀, (X + C α) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [hx j (Finset.mem_erase.mp hj).1, map_neg, sub_neg_eq_add]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin]
    rw [herase, hconst]
    have hlin : X - C (x i₀) = (X + C α) - C (x i₀ + α) := by
      rw [map_add]
      ring
    rw [hlin, sub_mul, ← pow_succ', Nat.sub_add_cancel hn]
  have hcoeff := coeff_prod_X_sub_C hm x
  rw [hprod, coeff_sub, coeff_C_mul] at hcoeff
  have hsub : n - (m + 1) ≤ n - 1 := by omega
  have hexp1 : n - (n - (m + 1)) = m + 1 := by omega
  have hexp2 : (n - 1) - (n - (m + 1)) = m := by omega
  rw [coeff_X_add_C_pow, coeff_X_add_C_pow, hexp1, hexp2] at hcoeff
  have hsig : esymm n (m + 1) x =
      (-1 : ℝ) ^ (m + 1) *
        ((Nat.choose n (m + 1) : ℝ) * α ^ (m + 1) -
          (x i₀ + α) * ((Nat.choose (n - 1) m : ℝ) * α ^ m)) := by
    calc esymm n (m + 1) x
        = (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * esymm n (m + 1) x) := by
            rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
            norm_num
      _ = (-1 : ℝ) ^ (m + 1) *
            ((Nat.choose n (m + 1) : ℝ) * α ^ (m + 1) -
              (x i₀ + α) * ((Nat.choose (n - 1) m : ℝ) * α ^ m)) := by
            have hsym1 : Nat.choose n (n - (m + 1)) = Nat.choose n (m + 1) :=
              Nat.choose_symm hm
            have hsym2 : Nat.choose (n - 1) (n - (m + 1)) = Nat.choose (n - 1) m := by
              rw [show n - (m + 1) = (n - 1) - m by omega]
              exact Nat.choose_symm (by omega)
            rw [← hcoeff, hsym1, hsym2]
            simp [mul_comm]
  have hcho_pos : (Nat.choose n (m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomb : (Nat.choose (n - 1) m : ℝ) / (Nat.choose n (m + 1) : ℝ) =
      ((m + 1 : ℕ) : ℝ) / n := by
    have hnat : Nat.choose (n - 1) m * n = Nat.choose n (m + 1) * (m + 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) m
      rw [Nat.sub_add_cancel hn] at h
      linarith
    have hreal : (Nat.choose (n - 1) m : ℝ) * n = (Nat.choose n (m + 1) : ℝ) * (m + 1 : ℕ) := by
      exact_mod_cast hnat
    field_simp [hcho_pos, hn_pos]
    linarith
  rw [esymmMean_of_le hm, hsig]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hsimp : (-1 : ℝ) ^ (m + 1) *
        ((Nat.choose n (m + 1) : ℝ) * α ^ (m + 1) -
          (x i₀ + α) * ((Nat.choose (n - 1) m : ℝ) * α ^ m)) /
        (Nat.choose n (m + 1) : ℝ) =
      (-1 : ℝ) ^ (m + 1) * α ^ (m + 1) +
        (x i₀ + α) * ((-1 : ℝ) ^ m * α ^ m) *
          ((Nat.choose (n - 1) m : ℝ) / (Nat.choose n (m + 1) : ℝ)) := by
    rw [pow_succ (-1 : ℝ) m]
    field_simp [hcho_pos]
    ring
  rw [hsimp, hcomb, neg_eq_neg_one_mul, mul_pow, mul_pow]
  push_cast
  ring

/-- When `n - 1` entries of `x : Fin n → ℝ` equal `-\alpha` (`j ≠ i₀`), each linear combination
`\alpha E_m(x) + E_{m+1}(x)` (`m < n`) simplifies to `((x i₀ + \alpha) / n) * (-\alpha)^m`. -/
theorem linear_comb_of_n_sub_one_eq_neg {n : ℕ} (hn : 1 ≤ n) {α : ℝ} {x : Fin n → ℝ}
    {i₀ : Fin n} (hx : ∀ j : Fin n, j ≠ i₀ → x j = -α) {m : ℕ} (hm : m < n) :
    α * esymmMean n m x + esymmMean n (m + 1) x = ((x i₀ + α) / n) * (-α) ^ m := by
  have hm0 : m ≤ n := hm.le
  have hm1 : m + 1 ≤ n := hm
  rw [esymmMean_of_n_sub_one_eq_neg hn hx hm0, esymmMean_of_n_sub_one_eq_neg hn hx hm1]
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases m with _ | m
  · simp
    ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    have hp1 : (-α) ^ (m + 1) = (-α) * (-α) ^ m := pow_succ' (-α) m
    have hp2 : (-α) ^ (m + 2) = (-α) ^ 2 * (-α) ^ m := by rw [pow_add, mul_comm]
    rw [hp2, hp1]
    field_simp [hn_pos]
    ring

/-- Sufficiency for equality in the generalized Newton inequality: equality holds whenever all
entries of `x` coincide, or when `n - 1` entries of `x` equal `-\alpha`. -/
theorem generalized_newton_eq_of_const_or_special {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 2) {α : ℝ} {x : Fin n → ℝ}
    (h : (∀ i j : Fin n, x i = x j) ∨ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → x j = -α) :
    (α * esymmMean n k x + esymmMean n (k + 1) x) ^ 2 =
      (α * esymmMean n (k - 1) x + esymmMean n k x) *
        (α * esymmMean n (k + 1) x + esymmMean n (k + 2) x) := by
  rcases h with hconst | ⟨i₀, hi₀⟩
  · have hx : x = fun _ ↦ x ⟨0, by omega⟩ := funext fun i ↦ hconst i ⟨0, by omega⟩
    rw [hx]
    have hkm : esymmMean n (k - 1) (fun _ ↦ x ⟨0, by omega⟩) = x ⟨0, by omega⟩ ^ (k - 1) :=
      esymmMean_const (by omega) _
    have hk0 : esymmMean n k (fun _ ↦ x ⟨0, by omega⟩) = x ⟨0, by omega⟩ ^ k :=
      esymmMean_const (by omega) _
    have hk1' : esymmMean n (k + 1) (fun _ ↦ x ⟨0, by omega⟩) = x ⟨0, by omega⟩ ^ (k + 1) :=
      esymmMean_const (by omega) _
    have hk2' : esymmMean n (k + 2) (fun _ ↦ x ⟨0, by omega⟩) = x ⟨0, by omega⟩ ^ (k + 2) :=
      esymmMean_const (by omega) _
    rw [hkm, hk0, hk1', hk2']
    set c := x ⟨0, by omega⟩
    have hc : c ^ k = c ^ (k - 1) * c := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have hc1 : c ^ (k + 1) = c ^ (k - 1) * c ^ 2 := by
      rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
    have hc2 : c ^ (k + 2) = c ^ (k - 1) * c ^ 3 := by
      rw [← pow_add, show k - 1 + 3 = k + 2 by omega]
    rw [hc, hc1, hc2]
    ring
  · have hkm : α * esymmMean n (k - 1) x + esymmMean n k x =
        ((x i₀ + α) / n) * (-α) ^ (k - 1) := by
      simpa [Nat.sub_add_cancel hk1] using
        linear_comb_of_n_sub_one_eq_neg (by omega) hi₀ (by omega : k - 1 < n)
    rw [linear_comb_of_n_sub_one_eq_neg (by omega) hi₀ (by omega : k < n), hkm,
      linear_comb_of_n_sub_one_eq_neg (by omega) hi₀ (by omega : k + 1 < n)]
    have hpow : k - 1 + (k + 1) = 2 * k := by omega
    calc (((x i₀ + α) / n) * (-α) ^ k) ^ 2
        = ((x i₀ + α) / n) ^ 2 * (-α) ^ (2 * k) := by
            rw [mul_pow, ← pow_mul, mul_comm k 2]
      _ = ((x i₀ + α) / n) ^ 2 * ((-α) ^ (k - 1) * (-α) ^ (k + 1)) := by
            rw [← pow_add, hpow]
      _ = (((x i₀ + α) / n) * (-α) ^ (k - 1)) * (((x i₀ + α) / n) * (-α) ^ (k + 1)) := by
            ring

/-- Sharp equality characterization for the generalized Newton inequality when both denominators
`\alpha E_{k-1}(x) + E_k(x)` and `\alpha E_k(x) + E_{k+1}(x)` are nonzero. -/
theorem generalized_newton_eq_ratio_iff_of_ne_zero {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 2) {α : ℝ} {x : Fin n → ℝ}
    (hA : α * esymmMean n (k - 1) x + esymmMean n k x ≠ 0)
    (hB : α * esymmMean n k x + esymmMean n (k + 1) x ≠ 0) :
    (α * esymmMean n k x + esymmMean n (k + 1) x) ^ 2 =
        (α * esymmMean n (k - 1) x + esymmMean n k x) *
          (α * esymmMean n (k + 1) x + esymmMean n (k + 2) x) ↔
      (∀ i j : Fin n, x i = x j) ∨
        ((α * esymmMean n k x + esymmMean n (k + 1) x) /
            (α * esymmMean n (k - 1) x + esymmMean n k x) = -α ∧
          (α * esymmMean n (k + 1) x + esymmMean n (k + 2) x) /
            (α * esymmMean n k x + esymmMean n (k + 1) x) = -α) := by
  set a := esymmMean n (k - 1) x
  set b := esymmMean n k x
  set c := esymmMean n (k + 1) x
  set d := esymmMean n (k + 2) x
  set uA := α * a + b
  set uB := α * b + c
  set uC := α * c + d
  constructor
  · intro heq
    have ha_or_hd : a ≠ 0 ∨ d ≠ 0 := by
      by_contra h00
      push Not at h00
      have hid : uB ^ 2 - uA * uC = uB ^ 2 / 2 + α ^ 2 * b ^ 2 / 2 + c ^ 2 / 2 := by
        simp only [uA, uB, uC, h00.1, h00.2]
        ring
      have hzero : uB ^ 2 / 2 + α ^ 2 * b ^ 2 / 2 + c ^ 2 / 2 = 0 := by linarith
      have hB2 : uB ^ 2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
      exact hB (sq_eq_zero_iff.mp hB2)
    have hcaseA : a ≠ 0 →
        (∀ i j : Fin n, x i = x j) ∨ (uB / uA = -α ∧ uC / uB = -α) := by
      intro ha
      obtain ⟨z, hz1, hz2, hz3, hfac⟩ := cubic_splits_caseA hn hk1 hk2 ha
      have ha' : esymmMean n (k - 1) x = a := rfl
      have hb' : esymmMean n k x = b := rfl
      have hc' : esymmMean n (k + 1) x = c := rfl
      have hd' : esymmMean n (k + 2) x = d := rfl
      have hzA : α * esymmMean 3 0 z + esymmMean 3 1 z = uA / a := by
        rw [esymmMean_zero, hz1, ha', hb']
        dsimp only [uA]
        field_simp [ha]
      have hzB : α * esymmMean 3 1 z + esymmMean 3 2 z = uB / a := by
        rw [hz1, hz2, ha', hb', hc']
        dsimp only [uB]
        field_simp [ha]
      have hzC : α * esymmMean 3 2 z + esymmMean 3 3 z = uC / a := by
        rw [hz2, hz3, ha', hc', hd']
        dsimp only [uC]
        field_simp [ha]
      have hz_eq : (α * esymmMean 3 1 z + esymmMean 3 2 z) ^ 2 =
          (α * esymmMean 3 0 z + esymmMean 3 1 z) *
            (α * esymmMean 3 2 z + esymmMean 3 3 z) := by
        rw [hzA, hzB, hzC]
        have heq' : uB ^ 2 = uA * uC := heq
        field_simp [ha]
        linarith
      rw [lemma_2_1_eq_iff_exists] at hz_eq
      rcases hz_eq with hconst_z | ⟨i, j, hij, hi, hj⟩
      · left
        set β := z 0
        have hβ : β ≠ 0 := by
          intro hβ0
          have hz0 : ∀ m, z m = 0 := fun m ↦ (hconst_z m 0).trans hβ0
          have he1 : esymmMean 3 1 z = 0 := by
            rw [(esymmMean_fin3 z).2.1, hz0 0, hz0 1, hz0 2]; norm_num
          have he2 : esymmMean 3 2 z = 0 := by
            rw [(esymmMean_fin3 z).2.2.1, hz0 0, hz0 1, hz0 2]; norm_num
          have hb0 : b = 0 := by rw [hz1] at he1; exact div_eq_zero_iff.mp he1 |>.resolve_right ha
          have hc0 : c = 0 := by rw [hz2] at he2; exact div_eq_zero_iff.mp he2 |>.resolve_right ha
          exact hB (by simp [uB, hb0, hc0])
        have hprod_z : ∏ m : Fin 3, (X - C (z m)) = (X - C β) ^ 3 := by
          have hcongr : ∏ m : Fin 3, (X - C (z m)) = ∏ _m : Fin 3, (X - C β) :=
            Finset.prod_congr rfl fun m _ ↦ by rw [hconst_z m 0]
          rw [hcongr, Finset.prod_const, Finset.card_fin]
        rw [hprod_z] at hfac
        exact const_of_cubic_triple_root hn hk1 hk2 ha hβ hfac
      · right
        obtain ⟨m, him, hjm⟩ : ∃ m : Fin 3, i ≠ m ∧ j ≠ m := by
          fin_cases i <;> fin_cases j <;> simp at hij
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
        have hrat := lemma_2_1_eq_ratio_of_two_eq hij him hjm hi hj
        have hzm : z m ≠ -α := by
          intro hzm_eq
          have h0 := (hrat.2 hzm_eq).1
          rw [hzA] at h0
          exact hA (div_eq_zero_iff.mp h0 |>.resolve_right ha)
        have hα_ne : α ≠ 0 := by
          intro hα0
          have hlin := (lemma_2_1_linear_of_two_eq hij him hjm hi hj).2.1
          rw [hzB, hα0, neg_zero, zero_mul, zero_div] at hlin
          exact hB (div_eq_zero_iff.mp hlin |>.resolve_right ha)
        obtain ⟨_, _, hr1, hr2⟩ := hrat.1 hzm hα_ne
        rw [hzA, hzB] at hr1
        rw [hzB, hzC] at hr2
        refine ⟨?_, ?_⟩
        · simpa [div_div_div_cancel_right₀ ha] using hr1
        · simpa [div_div_div_cancel_right₀ ha] using hr2
    rcases ha_or_hd with ha | hd
    · exact hcaseA ha
    · by_cases ha : a = 0
      · by_cases hα : α = 0
        · left
          have hB_ne : esymmMean n (k + 1) x ≠ 0 := by simpa [uB, hα] using hB
          have hnewt_eq : esymmMean n (k + 1) x ^ 2 =
              esymmMean n k x * esymmMean n (k + 2) x := by
            simpa [uA, uB, uC, hα] using heq
          exact (newton_eq_iff_const_of_ne_zero (by omega) (by omega : 1 ≤ k + 1)
            (by omega : k + 1 ≤ n - 1) hB_ne).mp hnewt_eq
        · obtain ⟨w, hw1, hw2, hw3, _⟩ := cubic_splits_caseB hn hk1 hk2 hd
          have ha' : esymmMean n (k - 1) x = a := rfl
          have hb' : esymmMean n k x = b := rfl
          have hc' : esymmMean n (k + 1) x = c := rfl
          have hd' : esymmMean n (k + 2) x = d := rfl
          have hwA : α⁻¹ * esymmMean 3 0 w + esymmMean 3 1 w = uC / (α * d) := by
            rw [esymmMean_zero, hw1, hc', hd']
            dsimp only [uC]
            field_simp [hα, hd]
            ring
          have hwB : α⁻¹ * esymmMean 3 1 w + esymmMean 3 2 w = uB / (α * d) := by
            rw [hw1, hw2, hb', hc', hd']
            dsimp only [uB]
            field_simp [hα, hd]
            ring
          have hwC : α⁻¹ * esymmMean 3 2 w + esymmMean 3 3 w = uA / (α * d) := by
            rw [hw2, hw3, ha', hb', hd']
            dsimp only [uA]
            field_simp [hα, hd]
            ring
          have hw_eq : (α⁻¹ * esymmMean 3 1 w + esymmMean 3 2 w) ^ 2 =
              (α⁻¹ * esymmMean 3 0 w + esymmMean 3 1 w) *
                (α⁻¹ * esymmMean 3 2 w + esymmMean 3 3 w) := by
            rw [hwA, hwB, hwC]
            have heq' : uB ^ 2 = uA * uC := heq
            field_simp [hα, hd]
            linarith
          rw [lemma_2_1_eq_iff_exists] at hw_eq
          rcases hw_eq with hconst_w | ⟨i, j, hij, hi, hj⟩
          · left
            set β := w 0
            have hβ : β ≠ 0 := by
              intro hβ0
              have hw0 : ∀ m, w m = 0 := fun m ↦ (hconst_w m 0).trans hβ0
              have he1 : esymmMean 3 1 w = 0 := by
                rw [(esymmMean_fin3 w).2.1, hw0 0, hw0 1, hw0 2]; norm_num
              have he2 : esymmMean 3 2 w = 0 := by
                rw [(esymmMean_fin3 w).2.2.1, hw0 0, hw0 1, hw0 2]; norm_num
              have hc0 : c = 0 := by
                rw [hw1] at he1; exact div_eq_zero_iff.mp he1 |>.resolve_right hd
              have hb0 : b = 0 := by
                rw [hw2] at he2; exact div_eq_zero_iff.mp he2 |>.resolve_right hd
              exact hB (by simp [uB, hb0, hc0])
            have he3 : esymmMean 3 3 w = β ^ 3 := by
              rw [(esymmMean_fin3 w).2.2.2, hconst_w 1 0, hconst_w 2 0]; ring
            have ha_ne : esymmMean n (k - 1) x ≠ 0 := by
              intro ha0
              rw [hw3, ha0, zero_div] at he3
              exact pow_ne_zero 3 hβ he3.symm
            exact absurd ha_ne (not_not.mpr ha)
          · right
            obtain ⟨m, him, hjm⟩ : ∃ m : Fin 3, i ≠ m ∧ j ≠ m := by
              fin_cases i <;> fin_cases j <;> simp at hij
              · exact ⟨2, by decide, by decide⟩
              · exact ⟨1, by decide, by decide⟩
              · exact ⟨2, by decide, by decide⟩
              · exact ⟨0, by decide, by decide⟩
              · exact ⟨1, by decide, by decide⟩
              · exact ⟨0, by decide, by decide⟩
            have hrat := lemma_2_1_eq_ratio_of_two_eq hij him hjm hi hj
            have hwm : w m ≠ -α⁻¹ := by
              intro hwm_eq
              have h0 := (hrat.2 hwm_eq).2.1
              rw [hwB] at h0
              exact hB (div_eq_zero_iff.mp h0 |>.resolve_right (mul_ne_zero hα hd))
            obtain ⟨hC_ne, hB_ne, hr1, hr2⟩ := hrat.1 hwm (inv_ne_zero hα)
            rw [hwA] at hC_ne
            rw [hwA, hwB] at hr1
            rw [hwB, hwC] at hr2
            have hC_ne' : uC ≠ 0 := fun hC0 ↦ hC_ne (by simp [hC0])
            have hBA : (uB / (α * d)) / (uC / (α * d)) = -α⁻¹ := hr1
            have hAB : (uA / (α * d)) / (uB / (α * d)) = -α⁻¹ := hr2
            rw [div_div_div_cancel_right₀ (mul_ne_zero hα hd)] at hBA hAB
            have h1 : uB / uA = -α := by
              field_simp [hA, hB, hα] at hAB ⊢
              linarith
            have h2 : uC / uB = -α := by
              field_simp [hB, hC_ne', hα] at hBA ⊢
              linarith
            exact ⟨h1, h2⟩
      · exact hcaseA ha
  · rintro (hconst | ⟨h1, h2⟩)
    · exact generalized_newton_eq_of_const_or_special hn hk1 hk2 (Or.inl hconst)
    · have hB_eq : uB = -α * uA := by field_simp [hA] at h1; linarith
      have hC_eq : uC = -α * uB := by field_simp [hB] at h2; linarith
      calc uB ^ 2 = (-α * uA) * uB := by rw [sq, hB_eq]
        _ = uA * (-α * uB) := by ring
        _ = uA * uC := by rw [hC_eq]

/-- Complete equality characterization for the generalized Newton inequality without unguarded
division by zero: either `B = \alpha E_k(x) + E_{k+1}(x) = 0` and one of the outer factors
vanishes, or both `\alpha E_{k-1}(x) + E_k(x)` and `B` are nonzero and either `x` is constant or
the ratios equal `-\alpha`. -/
theorem generalized_newton_eq_iff {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    (α : ℝ) (x : Fin n → ℝ) :
    (α * esymmMean n k x + esymmMean n (k + 1) x) ^ 2 =
        (α * esymmMean n (k - 1) x + esymmMean n k x) *
          (α * esymmMean n (k + 1) x + esymmMean n (k + 2) x) ↔
      (α * esymmMean n k x + esymmMean n (k + 1) x = 0 ∧
        (α * esymmMean n (k - 1) x + esymmMean n k x = 0 ∨
          α * esymmMean n (k + 1) x + esymmMean n (k + 2) x = 0)) ∨
      ((α * esymmMean n (k - 1) x + esymmMean n k x ≠ 0 ∧
          α * esymmMean n k x + esymmMean n (k + 1) x ≠ 0) ∧
        ((∀ i j : Fin n, x i = x j) ∨
          ((α * esymmMean n k x + esymmMean n (k + 1) x) /
              (α * esymmMean n (k - 1) x + esymmMean n k x) = -α ∧
            (α * esymmMean n (k + 1) x + esymmMean n (k + 2) x) /
              (α * esymmMean n k x + esymmMean n (k + 1) x) = -α))) := by
  by_cases hB : α * esymmMean n k x + esymmMean n (k + 1) x = 0
  · constructor
    · intro heq
      left
      refine ⟨hB, ?_⟩
      rw [hB, zero_pow (by norm_num)] at heq
      exact mul_eq_zero.mp heq.symm
    · rintro (⟨hB0, hAC⟩ | ⟨⟨_, hBne⟩, _⟩)
      · rw [hB0, zero_pow (by norm_num)]
        rcases hAC with hA0 | hC0
        · simp [hA0]
        · simp [hC0]
      · exact absurd hB hBne
  · constructor
    · intro heq
      have hA : α * esymmMean n (k - 1) x + esymmMean n k x ≠ 0 := by
        intro hA0
        rw [hA0, zero_mul] at heq
        exact hB (sq_eq_zero_iff.mp heq)
      right
      exact ⟨⟨hA, hB⟩, (generalized_newton_eq_ratio_iff_of_ne_zero hn hk1 hk2 hA hB).mp heq⟩
    · rintro (⟨hB0, _⟩ | ⟨⟨hA, hBne⟩, hrest⟩)
      · exact absurd hB0 hB
      · exact (generalized_newton_eq_ratio_iff_of_ne_zero hn hk1 hk2 hA hBne).mpr hrest

end GeneralizedNewton

end Papers.arxiv_2205_00873
