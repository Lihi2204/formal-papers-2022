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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2205_00873.CubicReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Newton–Maclaurin Inequalities (Theorem 1.1 and Eq. (1.6))

This module formalizes the classical Newton–Maclaurin inequalities (`Theorem 1.1` and `eq. (1.6)`),
sharp equality and strictness characterizations, and the Lean counterexample documenting the
non-negative-with-zeros edge case in Theorem 1.1.

## Main declarations

* `Papers.arxiv_2205_00873.newton_ineq`: Newton's inequality `(1.1)` for arbitrary
  `x : Fin n → ℝ`.
* `Papers.arxiv_2205_00873.newton_eq_iff_const_of_ne_zero`: equality characterization for
  `(1.1)` when `E_k(x) ≠ 0`.
* `Papers.arxiv_2205_00873.esymm_newton_theta`: quantitative `\sigma_k^2 - \sigma_{k-1}
  \sigma_{k+1} ≥ \theta \sigma_k^2` inequality `(1.6)` with `0 < \theta < 1`.
* `Papers.arxiv_2205_00873.maclaurin_ineq`: Maclaurin's inequality `(1.2)` for non-negative
  tuples.
* `Papers.arxiv_2205_00873.theorem_1_1_strict_of_pos`,
  `Papers.arxiv_2205_00873.theorem_1_1_strict_iff`,
  `Papers.arxiv_2205_00873.maclaurin_strict_of_pos`: sharp strictness in `(1.1)` and `(1.2)`
  under the condition `0 < E_k(x)` (in particular for strictly positive tuples).
* `Papers.arxiv_2205_00873.theorem_1_1_nonneg_counterexample`: counterexample `x = ![1, 0, 0]`
  showing non-negativity alone does not force strictness in `(1.1)`–`(1.2)` (`main.tex`, lines
  100–110).

## Source correspondence

* `main.tex`: Theorem 1.1 (, eqs. `(1.1)`–`(1.2)`)
  and eq. `(1.6)`.

## Formalization Notes

* `README.md#formalization-notes` item 1 (Theorem 1.1 strictness on non-negative tuples with
  zeros).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2205_00873

section NewtonAndMaclaurin

/-- Extracting a pair of roots from a degree-2 real-split polynomial. -/
private theorem exists_pair_roots_of_card_eq_two {s : Multiset ℝ} (hs : s.card = 2) :
    ∃ r₁ r₂ : ℝ, s = {r₁, r₂} := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hs
  exact ⟨a, b, rfl⟩

/-- Newton's inequality for real tuples: for `2 ≤ n`, `1 ≤ k ≤ n - 1`, and `x : Fin n → ℝ`,
`E_k(x)^2 ≥ E_{k-1}(x) E_{k+1}(x)`. -/
theorem newton_ineq {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) (x : Fin n → ℝ) :
    esymmMean n k x ^ 2 ≥ esymmMean n (k - 1) x * esymmMean n (k + 1) x := by
  set a := esymmMean n (k - 1) x
  set b := esymmMean n k x
  set c := esymmMean n (k + 1) x
  by_cases ha : a = 0
  · rw [ha, zero_mul]
    exact sq_nonneg b
  set q : ℝ[X] := C a * X ^ 2 - C (2 * b) * X + C c
  have hsp : q.Splits := quadratic_form_splits hn hk1 hk2 x
  have hcoeff2 : q.coeff 2 = a := by
    simp only [q, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hdeg_le : q.natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_X_pow_le a 2).trans (by norm_num))
      ((natDegree_C_mul_le (2 * b) X).trans (by simp)))) (by simp))
  have hdeg2 : q.natDegree = 2 :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hcoeff2]; exact ha))
  have hlc : q.leadingCoeff = a := by rw [leadingCoeff, hdeg2, hcoeff2]
  have hcard : q.roots.card = 2 := by rw [← hsp.natDegree_eq_card_roots, hdeg2]
  obtain ⟨r₁, r₂, hr⟩ := exists_pair_roots_of_card_eq_two hcard
  have hfac : q = C a * (X - C r₁) * (X - C r₂) := by
    have h := hsp.eq_prod_roots
    rw [hlc, hr] at h
    simpa [mul_assoc] using h
  have hc1 := congrArg (fun f : ℝ[X] ↦ f.coeff 1) hfac
  have hc0 := congrArg (fun f : ℝ[X] ↦ f.coeff 0) hfac
  have h1 : -2 * b = -a * (r₁ + r₂) := by
    have hexp : C a * (X - C r₁) * (X - C r₂) =
        C a * X ^ 2 - C (a * (r₁ + r₂)) * X + C (a * (r₁ * r₂)) := by
      simp only [map_mul, map_add]
      ring
    have hR : (C a * (X - C r₁) * (X - C r₂)).coeff 1 = -a * (r₁ + r₂) := by
      rw [hexp]
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    have hq1 : q.coeff 1 = -2 * b := by
      simp only [q, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    linarith [hc1, hR, hq1]
  have h0 : c = a * (r₁ * r₂) := by
    have hexp : C a * (X - C r₁) * (X - C r₂) =
        C a * X ^ 2 - C (a * (r₁ + r₂)) * X + C (a * (r₁ * r₂)) := by
      simp only [map_mul, map_add]
      ring
    have hR : (C a * (X - C r₁) * (X - C r₂)).coeff 0 = a * (r₁ * r₂) := by
      rw [hexp]
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    have hq0 : q.coeff 0 = c := by
      simp only [q, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    linarith [hc0, hR, hq0]
  have hid : 4 * (b ^ 2 - a * c) = a ^ 2 * (r₁ - r₂) ^ 2 := by
    have hb_eq : 2 * b = a * (r₁ + r₂) := by linarith
    calc 4 * (b ^ 2 - a * c)
        = (2 * b) ^ 2 - 4 * a * c := by ring
      _ = (a * (r₁ + r₂)) ^ 2 - 4 * a * (a * (r₁ * r₂)) := by rw [hb_eq, h0]
      _ = a ^ 2 * (r₁ - r₂) ^ 2 := by ring
  have hnonneg : 0 ≤ a ^ 2 * (r₁ - r₂) ^ 2 := by positivity
  linarith

/-- Equality in Newton's inequality with `E_k(x) ≠ 0` holds iff all entries of `x` coincide. -/
theorem newton_eq_iff_const_of_ne_zero {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    {x : Fin n → ℝ} (hkne : esymmMean n k x ≠ 0) :
    esymmMean n k x ^ 2 = esymmMean n (k - 1) x * esymmMean n (k + 1) x ↔
      ∀ i j : Fin n, x i = x j := by
  constructor
  · intro heq
    set a := esymmMean n (k - 1) x
    set b := esymmMean n k x
    set c := esymmMean n (k + 1) x
    have ha : a ≠ 0 := by
      intro h
      rw [h, zero_mul] at heq
      exact hkne (sq_eq_zero_iff.mp heq)
    set α := b / a
    have hα : α ≠ 0 := div_ne_zero hkne ha
    have hb_eq : b = a * α := by
      dsimp only [α]
      field_simp [ha]
    have hca : c = a * α ^ 2 := by
      dsimp only [α]
      field_simp [ha]
      linarith [heq]
    have hquad : C a * (X - C α) ^ 2 = C a * X ^ 2 - C (2 * b) * X + C c := by
      rw [hb_eq, hca]
      simp only [map_mul, map_ofNat, map_pow]
      ring
    set p_a := n - 1 - k
    set p_b := k - 1
    have hab : p_a + p_b ≤ n := by omega
    have hsub : n - p_a - p_b = 2 := by omega
    have hG : MvPolynomial.aeval ![X, (1 : ℝ[X])]
        ((MvPolynomial.pderiv 0)^[p_a] ((MvPolynomial.pderiv 1)^[p_b] (homogPoly n x))) =
        C ((-1 : ℝ) ^ p_b * ((Nat.factorial n / Nat.factorial 2 : ℕ) : ℝ) * a) *
          (X - C α) ^ 2 := by
      rw [aeval_X_one_iterate_pderiv_homogPoly hab, hsub]
      have hsum : ∑ j ∈ Finset.range 3,
          C ((-1 : ℝ) ^ j * (Nat.choose 2 j : ℝ) * esymmMean n (p_b + j) x) * X ^ (2 - j) =
          C a * X ^ 2 - C (2 * b) * X + C c := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : (Nat.choose 2 0 : ℝ) = 1 := by norm_num
        have h1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
        have h2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
        have hk0 : p_b + 0 = k - 1 := by omega
        have hk1' : p_b + 1 = k := by omega
        have hk2' : p_b + 2 = k + 1 := by omega
        simp only [h0, h1, h2, hk0, hk1', hk2', pow_zero, pow_one, one_mul, mul_one,
          Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, C_1, map_neg, map_mul, map_ofNat]
        rw [show (-1 : ℝ) ^ 2 = 1 by norm_num]
        simp only [map_one, one_mul]
        ring
      rw [hsum, ← hquad, ← mul_assoc, ← C_mul]
    have hfac : ((-1 : ℝ) ^ p_b * ((Nat.factorial n / Nat.factorial 2 : ℕ) : ℝ) * a) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr ?_)) ha
      have hdvd : Nat.factorial 2 ∣ Nat.factorial n := Nat.factorial_dvd_factorial hn
      have hpos : 0 < Nat.factorial n := Nat.factorial_pos n
      exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.factorial_pos 2))
    have hG_ne : MvPolynomial.aeval ![X, (1 : ℝ[X])]
        ((MvPolynomial.pderiv 0)^[p_a] ((MvPolynomial.pderiv 1)^[p_b] (homogPoly n x))) ≠ 0 := by
      rw [hG]
      exact mul_ne_zero (C_ne_zero.mpr hfac) (pow_ne_zero 2 (X_sub_C_ne_zero α))
    have hG_mult : (MvPolynomial.aeval ![X, (1 : ℝ[X])]
        ((MvPolynomial.pderiv 0)^[p_a]
          ((MvPolynomial.pderiv 1)^[p_b] (homogPoly n x)))).rootMultiplicity α = 2 := by
      rw [hG, rootMultiplicity_C_mul hfac, rootMultiplicity_X_sub_C_pow]
    have hall := all_eq_of_iterate_pderiv_rootMultiplicity (r := 2) le_rfl (by omega) hα
      hG_ne (by omega)
    intro i j
    rw [hall i, hall j]
  · intro hconst
    cases n with
    | zero => omega
    | succ m =>
      have hx : x = fun _ ↦ x 0 := funext fun i ↦ hconst i 0
      rw [hx, esymmMean_const (by omega), esymmMean_const (by omega),
        esymmMean_const (by omega)]
      have hpow : k - 1 + (k + 1) = 2 * k := by omega
      rw [← pow_add, hpow, two_mul, pow_add, sq]

/-- Quantitative Newton inequality for elementary symmetric functions: for all `n ≥ 2` and
`1 ≤ k ≤ n - 1`, there exists `0 < θ < 1` depending only on `n` and `k` such that
`\sigma_k(x)^2 - \sigma_{k-1}(x) \sigma_{k+1}(x) ≥ θ \sigma_k(x)^2` for all `x : Fin n → ℝ`. -/
theorem esymm_newton_theta {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ x : Fin n → ℝ,
        esymm n k x ^ 2 - esymm n (k - 1) x * esymm n (k + 1) x ≥ θ * esymm n k x ^ 2 := by
  let θ : ℝ := ((n : ℝ) + 1) / (((k : ℝ) + 1) * ((n : ℝ) - k + 1))
  refine ⟨θ, ?_, ?_, ?_⟩
  · have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos3 : (0 : ℝ) < (n : ℝ) - k + 1 := by
      have hk_le : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
      linarith
    exact div_pos hpos1 (mul_pos hpos2 hpos3)
  · have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos3 : (0 : ℝ) < (n : ℝ) - k + 1 := by
      have hk_le : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
      linarith
    rw [div_lt_one (mul_pos hpos2 hpos3)]
    have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hnk_ge : (1 : ℝ) ≤ (n : ℝ) - k := by
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
      linarith
    have hprod : (1 : ℝ) ≤ (k : ℝ) * ((n : ℝ) - k) := by nlinarith
    nlinarith
  · intro x
    have hk_le : k ≤ n := by omega
    have hkm_le : k - 1 ≤ n := by omega
    have hkp_le : k + 1 ≤ n := by omega
    have hck : esymm n k x = (Nat.choose n k : ℝ) * esymmMean n k x := by
      rw [esymmMean_of_le hk_le]
      have hpos : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
      field_simp
    have hckm : esymm n (k - 1) x = (Nat.choose n (k - 1) : ℝ) * esymmMean n (k - 1) x := by
      rw [esymmMean_of_le hkm_le]
      have hpos : (Nat.choose n (k - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkm_le).ne'
      field_simp
    have hckp : esymm n (k + 1) x = (Nat.choose n (k + 1) : ℝ) * esymmMean n (k + 1) x := by
      rw [esymmMean_of_le hkp_le]
      have hpos : (Nat.choose n (k + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkp_le).ne'
      field_simp
    have hrat1 : (Nat.choose n (k - 1) : ℝ) * ((n - k + 1 : ℕ) : ℝ) =
        (Nat.choose n k : ℝ) * (k : ℝ) := by
      have hnat : Nat.choose n (k - 1) * (n - k + 1) = Nat.choose n k * k := by
        have := Nat.choose_succ_right_eq n (k - 1)
        have hsub : k - 1 + 1 = k := by omega
        have hsub2 : n - (k - 1) = n - k + 1 := by omega
        rw [hsub, hsub2] at this
        linarith
      exact_mod_cast hnat
    have hrat2 : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) := by
      have hnat : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
        have := Nat.choose_succ_right_eq n k
        linarith
      exact_mod_cast hnat
    have hident : 1 - θ = ((k : ℝ) * ((n : ℝ) - k)) / (((k : ℝ) + 1) * ((n : ℝ) - k + 1)) := by
      have hpos2 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hpos3 : ((n : ℝ) - k + 1) ≠ 0 := by
        have hk_leR : (k : ℝ) ≤ n := by exact_mod_cast hk_le
        linarith
      dsimp only [θ]
      field_simp [hpos2, hpos3]
      ring
    have hcomb : (Nat.choose n (k - 1) : ℝ) * (Nat.choose n (k + 1) : ℝ) =
        (1 - θ) * (Nat.choose n k : ℝ) ^ 2 := by
      rw [hident]
      have hk_leR : (k : ℝ) ≤ n := by exact_mod_cast hk_le
      have hpos2 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hpos3 : ((n : ℝ) - k + 1) ≠ 0 := by linarith
      have h1' : (Nat.choose n (k - 1) : ℝ) * ((n : ℝ) - k + 1) = (Nat.choose n k : ℝ) * k := by
        have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - k + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hk_le]
          norm_num
        rwa [← hcast]
      have h2' : (Nat.choose n (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (Nat.choose n k : ℝ) * ((n : ℝ) - k) := by
        have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
        have hcast2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk_le
        rwa [← hcast1, ← hcast2]
      calc (Nat.choose n (k - 1) : ℝ) * (Nat.choose n (k + 1) : ℝ)
          = ((Nat.choose n (k - 1) : ℝ) * ((n : ℝ) - k + 1)) *
              ((Nat.choose n (k + 1) : ℝ) * ((k : ℝ) + 1)) /
                (((k : ℝ) + 1) * ((n : ℝ) - k + 1)) := by field_simp [hpos2, hpos3]
        _ = ((Nat.choose n k : ℝ) * k) * ((Nat.choose n k : ℝ) * ((n : ℝ) - k)) /
              (((k : ℝ) + 1) * ((n : ℝ) - k + 1)) := by rw [h1', h2']
        _ = (k * ((n : ℝ) - k)) / (((k : ℝ) + 1) * ((n : ℝ) - k + 1)) *
              (Nat.choose n k : ℝ) ^ 2 := by ring
    have hnewt : esymmMean n (k - 1) x * esymmMean n (k + 1) x ≤ esymmMean n k x ^ 2 :=
      newton_ineq hn hk1 hk2 x
    have htheta_lt : 1 - θ > 0 := by
      rw [hident]
      have hk_leR : (k : ℝ) ≤ n := by exact_mod_cast hk_le
      have hpos_k : (0 : ℝ) < k := by exact_mod_cast hk1
      have hpos_nk : (0 : ℝ) < (n : ℝ) - k := by
        have : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
        linarith
      positivity
    rw [hck, hckm, hckp]
    have hprod_eq : ((Nat.choose n (k - 1) : ℝ) * esymmMean n (k - 1) x) *
        ((Nat.choose n (k + 1) : ℝ) * esymmMean n (k + 1) x) =
        (1 - θ) * (Nat.choose n k : ℝ) ^ 2 *
          (esymmMean n (k - 1) x * esymmMean n (k + 1) x) := by
      rw [← hcomb]
      ring
    rw [ge_iff_le, hprod_eq]
    have hmul : (1 - θ) * (Nat.choose n k : ℝ) ^ 2 *
        (esymmMean n (k - 1) x * esymmMean n (k + 1) x) ≤
        (1 - θ) * ((Nat.choose n k : ℝ) * esymmMean n k x) ^ 2 := by
      have : (1 - θ) * ((Nat.choose n k : ℝ) * esymmMean n k x) ^ 2 =
          (1 - θ) * (Nat.choose n k : ℝ) ^ 2 * esymmMean n k x ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hnewt (mul_nonneg htheta_lt.le (sq_nonneg _))
    linarith

/-- Non-negativity of `esymm` for non-negative tuples. -/
theorem esymm_nonneg_of_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    0 ≤ esymm n k x := by
  rw [esymm_def]
  exact Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun i _ ↦ hx i

/-- Non-negativity of `esymmMean` for non-negative tuples. -/
theorem esymmMean_nonneg_of_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    0 ≤ esymmMean n k x := by
  by_cases hk : k ≤ n
  · rw [esymmMean_of_le hk]
    exact div_nonneg (esymm_nonneg_of_nonneg hx k) (Nat.cast_nonneg _)
  · rw [esymmMean_of_gt (not_le.mp hk)]

/-- For non-negative tuples, `0 < E_{k+1}(x)` implies `0 < E_k(x)`. -/
theorem esymmMean_pos_of_succ_pos {n k : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hpos : 0 < esymmMean n (k + 1) x) : 0 < esymmMean n k x := by
  have hk1 : k + 1 ≤ n := by
    by_contra hgt
    rw [esymmMean_of_gt (not_le.mp hgt)] at hpos
    exact lt_irrefl 0 hpos
  rw [esymmMean_of_le hk1] at hpos
  have hsig : 0 < esymm n (k + 1) x := by
    by_contra hle
    have h0 : esymm n (k + 1) x ≤ 0 := not_lt.mp hle
    have hdiv : esymm n (k + 1) x / (Nat.choose n (k + 1) : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h0 (Nat.cast_nonneg _)
    linarith
  rw [esymm_def] at hsig
  have hex : ∃ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
      0 < ∏ i ∈ s, x i := by
    by_contra hall
    push Not at hall
    have hle : ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1), ∏ i ∈ s, x i ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  obtain ⟨s, hs, hspos⟩ := hex
  have hscard : s.card = k + 1 := (Finset.mem_powersetCard.mp hs).2
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hj⟩ := hsne
  have hprod_pos : ∀ i ∈ s, 0 < x i := by
    intro i hi
    by_contra hle
    have hi0 : x i = 0 := le_antisymm (not_lt.mp hle) (hx i)
    have hprod0 : ∏ l ∈ s, x l = 0 := Finset.prod_eq_zero hi hi0
    linarith
  have herase_pos : 0 < ∏ i ∈ s.erase j, x i :=
    Finset.prod_pos fun i hi ↦ hprod_pos i (Finset.erase_subset _ _ hi)
  have herase_mem : s.erase j ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_erase_of_mem hj, hscard]; omega⟩
  have hterm_le : ∏ i ∈ s.erase j, x i ≤ esymm n k x := by
    rw [esymm_def]
    exact Finset.single_le_sum (f := fun t ↦ ∏ i ∈ t, x i)
      (fun t _ ↦ Finset.prod_nonneg fun i _ ↦ hx i) herase_mem
  have hsig_k : 0 < esymm n k x := lt_of_lt_of_le herase_pos hterm_le
  rw [esymmMean_of_le (by omega)]
  exact div_pos hsig_k (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

/-- For strictly positive tuples, `0 < E_k(x)` for all `k ≤ n`. -/
theorem esymmMean_pos_of_pos {n k : ℕ} (hk : k ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < esymmMean n k x := by
  rw [esymmMean_of_le hk]
  refine div_pos ?_ (Nat.cast_pos.mpr (Nat.choose_pos hk))
  rw [esymm_def]
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hk
  obtain ⟨s, hs⟩ := hne
  exact lt_of_lt_of_le (Finset.prod_pos fun i _ ↦ hx i)
    (Finset.single_le_sum (f := fun t ↦ ∏ i ∈ t, x i)
      (fun t _ ↦ Finset.prod_nonneg fun i _ ↦ (hx i).le) hs)

/-- Power-form Maclaurin inequality: for non-negative `x : Fin n → ℝ` and `1 ≤ k ≤ n - 1`,
`E_k(x) ^ (k + 1) ≥ E_{k+1}(x) ^ k`. -/
theorem maclaurin_pow_step {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    esymmMean n (k + 1) x ^ k ≤ esymmMean n k x ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hnewt := newton_ineq (n := n) (k := 1) (by omega) le_rfl hk2 x
      simpa using hnewt
    · have ihm := ih hm (by omega)
      have hnewt := newton_ineq (n := n) (k := m + 1) (by omega) (by omega) hk2 x
      set A := esymmMean n m x
      set B := esymmMean n (m + 1) x
      set C := esymmMean n (m + 2) x
      have hA : 0 ≤ A := esymmMean_nonneg_of_nonneg hx m
      have hB : 0 ≤ B := esymmMean_nonneg_of_nonneg hx (m + 1)
      have hC : 0 ≤ C := esymmMean_nonneg_of_nonneg hx (m + 2)
      by_cases hB0 : B = 0
      · have hC0 : C = 0 := by
          by_contra hne
          have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
          have hBpos : 0 < B := esymmMean_pos_of_succ_pos hx hCpos
          exact absurd hB0 hBpos.ne'
        simp [hB0, hC0]
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hpow1 : (A * C) ^ (m + 1) ≤ (B ^ 2) ^ (m + 1) :=
        pow_le_pow_left₀ (mul_nonneg hA hC) hnewt (m + 1)
      have hpow2 : B ^ m * C ^ (m + 1) ≤ A ^ (m + 1) * C ^ (m + 1) :=
        mul_le_mul_of_nonneg_right ihm (pow_nonneg hC (m + 1))
      have hcomb : B ^ m * C ^ (m + 1) ≤ B ^ (2 * (m + 1)) := by
        calc B ^ m * C ^ (m + 1)
            ≤ A ^ (m + 1) * C ^ (m + 1) := hpow2
          _ = (A * C) ^ (m + 1) := (mul_pow A C (m + 1)).symm
          _ ≤ (B ^ 2) ^ (m + 1) := hpow1
          _ = B ^ (2 * (m + 1)) := by rw [← pow_mul]
      have hexp : B ^ (2 * (m + 1)) = B ^ m * B ^ (m + 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp] at hcomb
      exact le_of_mul_le_mul_left hcomb (pow_pos hBpos m)

/-- Maclaurin's adjacent-step inequality: for non-negative `x : Fin n → ℝ` and
`1 ≤ k ≤ n - 1`, `E_k(x) ^ (1 / k) ≥ E_{k+1}(x) ^ (1 / (k + 1))`. -/
theorem maclaurin_step {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    esymmMean n (k + 1) x ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤
      esymmMean n k x ^ (1 / (k : ℝ)) := by
  have hpow := maclaurin_pow_step hk1 hk2 hx
  have hB : 0 ≤ esymmMean n k x := esymmMean_nonneg_of_nonneg hx k
  have hC : 0 ≤ esymmMean n (k + 1) x := esymmMean_nonneg_of_nonneg hx (k + 1)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hkpR : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : (0 : ℝ) < 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by positivity
  have hrpow := Real.rpow_le_rpow (pow_nonneg hC k) hpow hexp_pos.le
  rw [← Real.rpow_natCast (esymmMean n (k + 1) x) k,
    ← Real.rpow_natCast (esymmMean n k x) (k + 1),
    ← Real.rpow_mul hC, ← Real.rpow_mul hB] at hrpow
  have hleft : (k : ℝ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) = 1 / ((k + 1 : ℕ) : ℝ) := by
    field_simp [hkR.ne', hkpR.ne']
  have hright : ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) = 1 / (k : ℝ) := by
    field_simp [hkR.ne', hkpR.ne']
  rwa [hleft, hright] at hrpow

/-- Maclaurin's inequality: for non-negative `x : Fin n → ℝ` and `1 ≤ j ≤ k ≤ n`,
`E_j(x) ^ (1 / j) ≥ E_k(x) ^ (1 / k)`. -/
theorem maclaurin_ineq {n j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    esymmMean n k x ^ (1 / (k : ℝ)) ≤ esymmMean n j x ^ (1 / (j : ℝ)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j = m + 1
    · rw [hjm]
    · have hle : j ≤ m := by omega
      exact (maclaurin_step (by omega) (by omega) hx).trans (ih hle (by omega))

/-- Sharp strictness of Newton's and Maclaurin's inequalities on non-negative tuples: when
`0 < E_k(x)` and the entries of `x` do not all coincide, both `E_k(x)^2 > E_{k-1}(x) E_{k+1}(x)`
and `E_k(x)^{1/k} > E_{k+1}(x)^{1/(k+1)}` hold strictly. -/
theorem theorem_1_1_strict_of_pos {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hpos : 0 < esymmMean n k x)
    (hnot : ¬ ∀ i j : Fin n, x i = x j) :
    esymmMean n k x ^ 2 > esymmMean n (k - 1) x * esymmMean n (k + 1) x ∧
      esymmMean n k x ^ (1 / (k : ℝ)) > esymmMean n (k + 1) x ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
  have hnewt_le : esymmMean n (k - 1) x * esymmMean n (k + 1) x ≤ esymmMean n k x ^ 2 :=
    newton_ineq (by omega) hk1 hk2 x
  have hnewt_ne : esymmMean n k x ^ 2 ≠ esymmMean n (k - 1) x * esymmMean n (k + 1) x := by
    intro heq
    exact hnot ((newton_eq_iff_const_of_ne_zero (by omega) hk1 hk2 hpos.ne').mp heq)
  have hnewt_lt : esymmMean n (k - 1) x * esymmMean n (k + 1) x < esymmMean n k x ^ 2 :=
    lt_of_le_of_ne hnewt_le hnewt_ne.symm
  have hmac_le := maclaurin_step hk1 hk2 hx
  have hkp1_nn : 0 ≤ esymmMean n (k + 1) x := esymmMean_nonneg_of_nonneg hx (k + 1)
  have hmac_lt : esymmMean n (k + 1) x ^ (1 / ((k + 1 : ℕ) : ℝ)) <
      esymmMean n k x ^ (1 / (k : ℝ)) := by
    by_cases hkp1_0 : esymmMean n (k + 1) x = 0
    · rw [hkp1_0, Real.zero_rpow (by positivity)]
      exact Real.rpow_pos_of_pos hpos _
    · have hkp1_pos : 0 < esymmMean n (k + 1) x := lt_of_le_of_ne hkp1_nn (Ne.symm hkp1_0)
      have hmac_ne : esymmMean n (k + 1) x ^ (1 / ((k + 1 : ℕ) : ℝ)) ≠
          esymmMean n k x ^ (1 / (k : ℝ)) := by
        intro heq
        have hpow_eq : esymmMean n (k + 1) x ^ k = esymmMean n k x ^ (k + 1) := by
          have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
          have hkpR : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          have h1 := congrArg (fun t : ℝ ↦ t ^ (k * (k + 1))) heq
          rw [← Real.rpow_natCast _ (k * (k + 1)), ← Real.rpow_natCast _ (k * (k + 1)),
            ← Real.rpow_mul hkp1_pos.le, ← Real.rpow_mul hpos.le] at h1
          have ha : (1 / ((k + 1 : ℕ) : ℝ)) * ((k * (k + 1) : ℕ) : ℝ) = (k : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp [hkpR.ne']
          have hb : (1 / (k : ℝ)) * ((k * (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp [hkR.ne']
          rwa [ha, hb, Real.rpow_natCast, Real.rpow_natCast] at h1
        rcases k with _ | m
        · omega
        · rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp at hpow_eq
            exact hnewt_ne (by simpa using hpow_eq.symm)
          · have hA_nonneg : 0 ≤ esymmMean n m x := esymmMean_nonneg_of_nonneg hx m
            have hih := maclaurin_pow_step hm (by omega) hx
            have hmul1 : esymmMean n (m + 1) x ^ m * esymmMean n (m + 2) x ^ (m + 1) ≤
                esymmMean n m x ^ (m + 1) * esymmMean n (m + 2) x ^ (m + 1) :=
              mul_le_mul_of_nonneg_right hih (pow_nonneg hkp1_pos.le (m + 1))
            have hmul2 : esymmMean n m x ^ (m + 1) * esymmMean n (m + 2) x ^ (m + 1) <
                (esymmMean n (m + 1) x ^ 2) ^ (m + 1) := by
              rw [← mul_pow]
              exact pow_lt_pow_left₀ hnewt_lt (mul_nonneg hA_nonneg hkp1_pos.le) (by omega)
            have hlt_pow : esymmMean n (m + 1) x ^ m * esymmMean n (m + 1) x ^ (m + 2) <
                esymmMean n (m + 1) x ^ (2 * (m + 1)) := by
              calc esymmMean n (m + 1) x ^ m * esymmMean n (m + 1) x ^ (m + 2)
                  = esymmMean n (m + 1) x ^ m * esymmMean n (m + 2) x ^ (m + 1) := by
                    rw [show esymmMean n (m + 2) x ^ (m + 1) = esymmMean n (m + 1) x ^ (m + 2)
                      from hpow_eq]
                _ ≤ esymmMean n m x ^ (m + 1) * esymmMean n (m + 2) x ^ (m + 1) := hmul1
                _ < (esymmMean n (m + 1) x ^ 2) ^ (m + 1) := hmul2
                _ = esymmMean n (m + 1) x ^ (2 * (m + 1)) := by rw [← pow_mul]
            rw [← pow_add, show m + (m + 2) = 2 * (m + 1) by omega] at hlt_pow
            exact lt_irrefl _ hlt_pow
      exact lt_of_le_of_ne hmac_le hmac_ne
  exact ⟨hnewt_lt, hmac_lt⟩

/-- Necessary and sufficient condition for strictness of Newton's and Maclaurin's inequalities on
non-negative tuples whose entries do not all coincide: both strict inequalities hold iff
`0 < E_k(x)`. -/
theorem theorem_1_1_strict_iff {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hnot : ¬ ∀ i j : Fin n, x i = x j) :
    (esymmMean n k x ^ 2 > esymmMean n (k - 1) x * esymmMean n (k + 1) x ∧
        esymmMean n k x ^ (1 / (k : ℝ)) > esymmMean n (k + 1) x ^ (1 / ((k + 1 : ℕ) : ℝ))) ↔
      0 < esymmMean n k x := by
  constructor
  · rintro ⟨hnewt, _⟩
    have hk_nn : 0 ≤ esymmMean n k x := esymmMean_nonneg_of_nonneg hx k
    have hkm_nn : 0 ≤ esymmMean n (k - 1) x := esymmMean_nonneg_of_nonneg hx (k - 1)
    have hkp_nn : 0 ≤ esymmMean n (k + 1) x := esymmMean_nonneg_of_nonneg hx (k + 1)
    by_contra hle
    have hk0 : esymmMean n k x = 0 := le_antisymm (not_lt.mp hle) hk_nn
    have hprod_nn : 0 ≤ esymmMean n (k - 1) x * esymmMean n (k + 1) x :=
      mul_nonneg hkm_nn hkp_nn
    rw [hk0, zero_pow (by norm_num)] at hnewt
    exact not_lt_of_ge hprod_nn hnewt
  · intro hpos
    exact theorem_1_1_strict_of_pos hk1 hk2 hx hpos hnot

/-- Sharp strictness of Maclaurin's inequality for any `1 ≤ j < k ≤ n` on non-negative tuples
when `0 < E_j(x)` and the entries of `x` do not all coincide: `E_k(x)^{1/k} < E_j(x)^{1/j}`. -/
theorem maclaurin_strict_of_pos {n j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hpos : 0 < esymmMean n j x)
    (hnot : ¬ ∀ i l : Fin n, x i = x l) :
    esymmMean n k x ^ (1 / (k : ℝ)) < esymmMean n j x ^ (1 / (j : ℝ)) := by
  have hstep := (theorem_1_1_strict_of_pos hj (by omega) hx hpos hnot).2
  have hchain := maclaurin_ineq (n := n) (j := j + 1) (k := k) (by omega) (by omega) hk hx
  exact hchain.trans_lt hstep

/-- Counterexample showing non-negativity alone does not force strictness in Newton's or
Maclaurin's inequalities when `E_k(x) = E_{k+1}(x) = 0`: for `x = ![1, 0, 0] : Fin 3 → ℝ`,
all entries are non-negative and do not coincide (`x 0 ≠ x 1`), yet equality holds at `k = 2`
(`E_2^2 = 0 = E_1 E_3` and `E_2^{1/2} = 0 = E_3^{1/3}`). -/
theorem theorem_1_1_nonneg_counterexample :
    let x : Fin 3 → ℝ := ![1, 0, 0]
    (∀ i, 0 ≤ x i) ∧ x 0 ≠ x 1 ∧
      esymmMean 3 2 x ^ 2 = esymmMean 3 1 x * esymmMean 3 3 x ∧
      esymmMean 3 2 x ^ (1 / (2 : ℝ)) = esymmMean 3 3 x ^ (1 / (3 : ℝ)) := by
  intro x
  have hfin := esymmMean_fin3 x
  have h1 : esymmMean 3 1 x = 1 / 3 := by
    rw [hfin.2.1]; norm_num [x]
  have h2 : esymmMean 3 2 x = 0 := by
    rw [hfin.2.2.1]; norm_num [x]
  have h3 : esymmMean 3 3 x = 0 := by
    rw [hfin.2.2.2]; norm_num [x]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], by norm_num [x], ?_, ?_⟩
  · rw [h1, h2, h3]; norm_num
  · rw [h2, h3]
    norm_num

end NewtonAndMaclaurin

end Papers.arxiv_2205_00873
