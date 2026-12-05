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
public import Papers.arxiv_2205_00873.GeneralizedNewton

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Maclaurin Chain and Counterexamples (Theorem 1.2 Eq. (1.4) and Eq. (1.5))

This module formalizes the generalized Maclaurin inequality chain (`Theorem 1.2`, eq. `(1.4)`),
the Section 1 counterexample (`eq. (1.5)`) to non-adjacent linear combination inequalities, and the
vanishing-denominator equality counterexample for `(1.3)`.

## Main declarations

* `Papers.arxiv_2205_00873.generalized_maclaurin_step`,
  `Papers.arxiv_2205_00873.generalized_maclaurin_ineq`: generalized Maclaurin chain `(1.4)`
  (`Theorem 1.2`).
* `Papers.arxiv_2205_00873.esymmMean_fin4`: explicit formulas for elementary symmetric means
  on `Fin 4 → ℝ`.
* `Papers.arxiv_2205_00873.section_1_counterexample`: explicit 4-variable counterexample (`(1.5)`)
  showing Newton-type inequalities fail for non-adjacent combinations `\alpha = (1, 0, 1)`.
* `Papers.arxiv_2205_00873.theorem_1_2_eq_vanishing_counterexample`: counterexample `n = 4,
  k = 2, \alpha = 1, x = ![4, 0, 0, 0]` showing equality in `(1.3)` with vanishing denominator
  `\alpha E_2 + E_3 = 0`.

## Source correspondence

* `main.tex`: Theorem 1.2 (, eq. `(1.4)`),
  eq. `(1.5)`, Section 1 counterexample, and Section 2 proof of `(1.4)`.

## Formalization Notes

* `README.md#formalization-notes` item 3 (Theorem 1.2 vanishing-denominator counterexample).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2205_00873

section GeneralizedMaclaurin

/-- If two consecutive elementary symmetric means `E_s(x)` and `E_{s+1}(x)` vanish (`s + 2 ≤ n`),
then `E_{s+2}(x) = 0` as well (from real-rootedness of `P^{(n - s - 2)}`). -/
private theorem esymmMean_add_two_eq_zero_of_eq_zero {n s : ℕ} (hs : s + 2 ≤ n)
    {x : Fin n → ℝ} (h0 : esymmMean n s x = 0) (h1 : esymmMean n (s + 1) x = 0) :
    esymmMean n (s + 2) x = 0 := by
  by_contra h2
  set d := s + 2
  set f : ℝ[X] := ∑ j ∈ Finset.range (d + 1),
      C ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * esymmMean n j x) * X ^ (d - j)
  have hsp_raw := (splits_iterate_pderiv (homogPoly_isHomogeneous n x)
    (homogPoly_splits n x) (n - d) 0).2
  have hab : (n - d) + 0 ≤ n := by omega
  rw [aeval_X_one_iterate_pderiv_homogPoly hab] at hsp_raw
  have hsub : n - (n - d) - 0 = d := by omega
  simp only [hsub, Nat.zero_add] at hsp_raw
  have hfac_ne : ((-1 : ℝ) ^ 0 * ((Nat.factorial n / Nat.factorial d : ℕ) : ℝ)) ≠ 0 := by
    simp only [pow_zero, one_mul]
    refine Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.div_pos ?_ (Nat.factorial_pos d)))
    exact Nat.le_of_dvd (Nat.factorial_pos n) (Nat.factorial_dvd_factorial hs)
  have hf_splits : f.Splits := by
    have hq : f = C (((-1 : ℝ) ^ 0 * ((Nat.factorial n / Nat.factorial d : ℕ) : ℝ))⁻¹) *
        (C ((-1 : ℝ) ^ 0 * ((Nat.factorial n / Nat.factorial d : ℕ) : ℝ)) * f) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hfac_ne, C_1, one_mul]
    rw [hq]
    exact Splits.C_mul hsp_raw _
  have hf_deg : f.natDegree ≤ d := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hf_coeff : ∀ r ≤ d, f.coeff r =
      (-1 : ℝ) ^ (d - r) * (Nat.choose d (d - r) : ℝ) * esymmMean n (d - r) x := by
    intro r hr
    rw [finsetSum_coeff, Finset.sum_eq_single (d - r)]
    · rw [coeff_C_mul, coeff_X_pow]
      simp [show d - (d - r) = r by omega]
    · intro j hj hne
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_C_mul, coeff_X_pow]
      simp [show r ≠ d - j by omega]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  set R : ℝ[X] := f.reflect d
  have hR_splits : R.Splits := splits_reflect_of_splits hf_splits hf_deg
  have hR_coeff0 : R.coeff 0 = 1 := by
    rw [coeff_reflect, revAt_le (by omega : 0 ≤ d), Nat.sub_zero, hf_coeff d le_rfl,
      Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, esymmMean_zero]
    norm_num
  have hR_coeffd : R.coeff d = (-1 : ℝ) ^ d * esymmMean n d x := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, hf_coeff 0 (Nat.zero_le d),
      Nat.sub_zero, Nat.choose_self, Nat.cast_one, mul_one]
  have hR_coeffd1 : R.coeff (d - 1) = 0 := by
    rw [coeff_reflect, revAt_le (by omega : d - 1 ≤ d), show d - (d - 1) = 1 by omega,
      hf_coeff 1 (by omega), show d - 1 = s + 1 by omega, h1, mul_zero]
  have hR_coeffd2 : R.coeff (d - 2) = 0 := by
    rw [coeff_reflect, revAt_le (by omega : d - 2 ≤ d), show d - (d - 2) = 2 by omega,
      hf_coeff 2 (by omega), show d - 2 = s by omega, h0, mul_zero]
  have hR_deg : R.natDegree = d := by
    have hle : R.natDegree ≤ d :=
      (natDegree_reflect_le (p := f) (N := d)).trans (max_le le_rfl hf_deg)
    have hge : d ≤ R.natDegree := by
      refine le_natDegree_of_ne_zero ?_
      rw [hR_coeffd]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h2
    exact le_antisymm hle hge
  have hR_ne : R ≠ 0 := fun h0' ↦ by rw [h0', coeff_zero] at hR_coeff0; norm_num at hR_coeff0
  have hR_lc : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hR_ne
  have hcard : R.roots.card = d := by rw [← hR_splits.natDegree_eq_card_roots, hR_deg]
  have hlen : R.roots.toList.length = d := by rw [Multiset.length_toList, hcard]
  let r : Fin d → ℝ := fun i ↦ R.roots.toList[i.1]'(by omega)
  have hroots_eq : R.roots = Finset.univ.val.map r := by
    have hlist : R.roots.toList = List.ofFn r := by
      refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_ofFn]
    calc R.roots = (R.roots.toList : Multiset ℝ) := (Multiset.coe_toList R.roots).symm
      _ = (List.ofFn r : Multiset ℝ) := by rw [hlist]
      _ = ((List.finRange d).map r : Multiset ℝ) := by rw [List.ofFn_eq_map]
      _ = Finset.univ.val.map r := rfl
  have hfac : R = C R.leadingCoeff * ∏ i : Fin d, (X - C (r i)) := by
    have h := hR_splits.eq_prod_roots
    rw [hroots_eq] at h
    simpa [Finset.prod_eq_multiset_prod, Function.comp_def] using h
  have hcoeff1 : esymm d 1 r = 0 := by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (d - 1)) hfac
    rw [hR_coeffd1, coeff_C_mul, coeff_prod_X_sub_C (by omega : 1 ≤ d)] at hc
    have hmul : R.leadingCoeff * ((-1 : ℝ) ^ 1 * esymm d 1 r) = 0 := hc.symm
    have h0' := (mul_eq_zero.mp hmul).resolve_left hR_lc
    simpa using h0'
  have hcoeff2 : esymm d 2 r = 0 := by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (d - 2)) hfac
    rw [hR_coeffd2, coeff_C_mul, coeff_prod_X_sub_C (by omega : 2 ≤ d)] at hc
    have hmul : R.leadingCoeff * ((-1 : ℝ) ^ 2 * esymm d 2 r) = 0 := hc.symm
    have h0' := (mul_eq_zero.mp hmul).resolve_left hR_lc
    simpa using h0'
  have hsq := sq_esymm_one d r
  rw [hcoeff1, hcoeff2] at hsq
  have hsum_sq : ∑ i : Fin d, r i ^ 2 = 0 := by linarith
  have hr0 : ∀ i : Fin d, r i = 0 := by
    intro i
    have hsq_i := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (r j))).mp
      hsum_sq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq_i
  have hprod0 : ∏ i : Fin d, (X - C (r i)) = X ^ d := by
    have hcongr : ∏ i : Fin d, (X - C (r i)) = ∏ _i : Fin d, X :=
      Finset.prod_congr rfl fun i _ ↦ by simp [hr0 i]
    rw [hcongr, Finset.prod_const, Finset.card_fin]
  rw [hprod0] at hfac
  have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hfac
  rw [hR_coeff0, coeff_C_mul_X_pow] at hc0
  simp [show 0 ≠ d by omega] at hc0

/-- If two consecutive linear combinations `\alpha E_r + E_{r+1}` and `\alpha E_{r+1} + E_{r+2}`
vanish (with `r + 1 ≤ n - 2`), then `\alpha E_{r+2} + E_{r+3} = 0`. -/
private theorem lin_comb_succ_eq_zero_of_eq_zero {n r : ℕ} (hn : 3 ≤ n) (hr : r + 1 ≤ n - 2)
    (α : ℝ) {x : Fin n → ℝ}
    (h0 : α * esymmMean n r x + esymmMean n (r + 1) x = 0)
    (h1 : α * esymmMean n (r + 1) x + esymmMean n (r + 2) x = 0) :
    α * esymmMean n (r + 2) x + esymmMean n (r + 3) x = 0 := by
  by_cases hEr : esymmMean n r x = 0
  · have hEr1 : esymmMean n (r + 1) x = 0 := by simpa [hEr] using h0
    have hEr2 : esymmMean n (r + 2) x = 0 := by simpa [hEr1] using h1
    have hEr3 : esymmMean n (r + 3) x = 0 :=
      esymmMean_add_two_eq_zero_of_eq_zero (by omega : r + 1 + 2 ≤ n) hEr1 hEr2
    simp [hEr2, hEr3]
  · obtain ⟨z, hz1, hz2, hz3, _⟩ :=
      cubic_splits_caseA hn (by omega : 1 ≤ r + 1) hr (by simpa using hEr)
    set y : Fin 3 → ℝ := fun i ↦ z i + α
    rcases esymmMean_fin3 z with ⟨_, hz1', hz2', hz3'⟩
    rcases esymmMean_fin3 y with ⟨_, hy1', hy2', hy3'⟩
    have hy1 : esymmMean 3 1 y = 0 := by
      have hsum : y 0 + y 1 + y 2 = (z 0 + z 1 + z 2) + 3 * α := by simp only [y]; ring
      rw [hy1', hsum]
      have hz1_div : (z 0 + z 1 + z 2) / 3 = esymmMean n (r + 1) x / esymmMean n r x := by
        rw [← hz1']; simpa using hz1
      have hz1_val : z 0 + z 1 + z 2 = 3 * (esymmMean n (r + 1) x / esymmMean n r x) := by
        linarith
      rw [hz1_val]
      field_simp [hEr]
      linarith
    have hy2 : esymmMean 3 2 y = 0 := by
      have hsum2 : y 0 * y 1 + y 0 * y 2 + y 1 * y 2 =
          (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) + 2 * α * (z 0 + z 1 + z 2) + 3 * α ^ 2 := by
        simp only [y]; ring
      rw [hy2', hsum2]
      have hz1_val : z 0 + z 1 + z 2 = 3 * (esymmMean n (r + 1) x / esymmMean n r x) := by
        have h : (z 0 + z 1 + z 2) / 3 = esymmMean n (r + 1) x / esymmMean n r x := by
          rw [← hz1']; simpa using hz1
        linarith
      have hz2_val : z 0 * z 1 + z 0 * z 2 + z 1 * z 2 =
          3 * (esymmMean n (r + 2) x / esymmMean n r x) := by
        have h : (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) / 3 =
            esymmMean n (r + 2) x / esymmMean n r x := by
          rw [← hz2']; simpa using hz2
        linarith
      rw [hz1_val, hz2_val]
      field_simp [hEr]
      linear_combination h1 + α * h0
    have hy_sq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 0 := by
      have hid : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 =
          9 * esymmMean 3 1 y ^ 2 - 6 * esymmMean 3 2 y := by
        rw [hy1', hy2']
        ring
      rw [hid, hy1, hy2]
      norm_num
    have hy0 : y 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)])
    have hy1_0 : y 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)])
    have hy2_0 : y 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])
    have hz0' : z 0 = -α := by dsimp only [y] at hy0; linarith
    have hz1'' : z 1 = -α := by dsimp only [y] at hy1_0; linarith
    have hz2'' : z 2 = -α := by dsimp only [y] at hy2_0; linarith
    have hE2 : esymmMean n (r + 2) x = esymmMean n r x * α ^ 2 := by
      have hz2_idx : esymmMean 3 2 z = esymmMean n (r + 2) x / esymmMean n r x := by
        simpa using hz2
      have h : esymmMean n (r + 2) x / esymmMean n r x = α ^ 2 := by
        rw [← hz2_idx, hz2', hz0', hz1'', hz2'']; ring
      field_simp [hEr] at h ⊢
      exact h
    have hE3 : esymmMean n (r + 3) x = esymmMean n r x * (-α ^ 3) := by
      have hz3_idx : esymmMean 3 3 z = esymmMean n (r + 3) x / esymmMean n r x := by
        simpa using hz3
      have h : esymmMean n (r + 3) x / esymmMean n r x = -α ^ 3 := by
        rw [← hz3_idx, hz3', hz0', hz1'', hz2'']; ring
      field_simp [hEr] at h ⊢
      exact h
    rw [hE2, hE3]
    ring

/-- Power-form generalized Maclaurin step: under `\alpha ≥ 0` and non-negativity of the prefix
`\alpha E_r(x) + E_{r+1}(x)` for `r ≤ m + 1`, we have
`(\alpha E_{m+1}(x) + E_{m+2}(x))^{m+1} ≤ (\alpha E_m(x) + E_{m+1}(x))^{m+2}`. -/
private theorem generalized_maclaurin_pow_step {n m : ℕ} (hn : 3 ≤ n) (hm_le : m ≤ n - 2)
    {α : ℝ} (hα : 0 ≤ α) {x : Fin n → ℝ}
    (hm : ∀ r ≤ m + 1, 0 ≤ α * esymmMean n r x + esymmMean n (r + 1) x) :
    (α * esymmMean n (m + 1) x + esymmMean n (m + 2) x) ^ (m + 1) ≤
      (α * esymmMean n m x + esymmMean n (m + 1) x) ^ (m + 2) := by
  induction m with
  | zero =>
    have hnewt := newton_ineq (by omega) le_rfl (by omega : 1 ≤ n - 1) x
    have hm0 := hm 0 (by omega)
    rw [esymmMean_zero] at hnewt hm0 ⊢
    have hid : (α + esymmMean n 1 x) ^ 2 - (α * esymmMean n 1 x + esymmMean n 2 x) =
        α * (α + esymmMean n 1 x) + (esymmMean n 1 x ^ 2 - esymmMean n 2 x) := by ring
    have h1 : 0 ≤ α * (α + esymmMean n 1 x) := mul_nonneg hα (by simpa using hm0)
    have h2 : 0 ≤ esymmMean n 1 x ^ 2 - esymmMean n 2 x := by linarith
    simpa using show α * esymmMean n 1 x + esymmMean n 2 x ≤ (α + esymmMean n 1 x) ^ 2 by
      linarith
  | succ r ih =>
    have ihr := ih (by omega) (fun s hs ↦ hm s (by omega))
    have hnewt := generalized_newton_ineq hn (by omega : 1 ≤ r + 1) hm_le α x
    set A := α * esymmMean n r x + esymmMean n (r + 1) x
    set B := α * esymmMean n (r + 1) x + esymmMean n (r + 2) x
    set C := α * esymmMean n (r + 2) x + esymmMean n (r + 3) x
    have hA : 0 ≤ A := hm r (by omega)
    have hB : 0 ≤ B := hm (r + 1) (by omega)
    have hC : 0 ≤ C := hm (r + 2) (by omega)
    have hnewt' : A * C ≤ B ^ 2 := by simpa [A, B, C] using hnewt
    by_cases hB0 : B = 0
    · have hC0 : C = 0 := by
        by_cases hA0 : A = 0
        · exact lin_comb_succ_eq_zero_of_eq_zero hn hm_le α hA0 hB0
        · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
          have hmul : A * C ≤ 0 := by
            rw [hB0, zero_pow (by norm_num)] at hnewt'
            exact hnewt'
          have hCle : C ≤ 0 := by nlinarith
          exact le_antisymm hCle hC
      simp [B, C, hB0, hC0]
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hpow1 : (A * C) ^ (r + 2) ≤ (B ^ 2) ^ (r + 2) :=
        pow_le_pow_left₀ (mul_nonneg hA hC) (by simpa [A, B, C] using hnewt) (r + 2)
      have hpow2 : B ^ (r + 1) * C ^ (r + 2) ≤ A ^ (r + 2) * C ^ (r + 2) :=
        mul_le_mul_of_nonneg_right ihr (pow_nonneg hC (r + 2))
      have hcomb : B ^ (r + 1) * C ^ (r + 2) ≤ B ^ (2 * (r + 2)) := by
        calc B ^ (r + 1) * C ^ (r + 2)
            ≤ A ^ (r + 2) * C ^ (r + 2) := hpow2
          _ = (A * C) ^ (r + 2) := (mul_pow A C (r + 2)).symm
          _ ≤ (B ^ 2) ^ (r + 2) := hpow1
          _ = B ^ (2 * (r + 2)) := by rw [← pow_mul]
      have hexp : B ^ (2 * (r + 2)) = B ^ (r + 1) * B ^ (r + 3) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp] at hcomb
      exact le_of_mul_le_mul_left hcomb (pow_pos hBpos (r + 1))

/-- Adjacent generalized Maclaurin step: for `n ≥ 3`, `m ≤ n - 2`, `\alpha ≥ 0`, and
`\alpha E_r(x) + E_{r+1}(x) ≥ 0` (`r ≤ m + 1`),
`(\alpha E_{m+1}(x) + E_{m+2}(x))^{1/(m+2)} ≤ (\alpha E_m(x) + E_{m+1}(x))^{1/(m+1)}`. -/
theorem generalized_maclaurin_step {n m : ℕ} (hn : 3 ≤ n) (hm_le : m ≤ n - 2)
    {α : ℝ} (hα : 0 ≤ α) {x : Fin n → ℝ}
    (hm : ∀ r ≤ m + 1, 0 ≤ α * esymmMean n r x + esymmMean n (r + 1) x) :
    (α * esymmMean n (m + 1) x + esymmMean n (m + 2) x) ^ (1 / ((m + 2 : ℕ) : ℝ)) ≤
      (α * esymmMean n m x + esymmMean n (m + 1) x) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
  have hpow := generalized_maclaurin_pow_step hn hm_le hα hm
  have hB : 0 ≤ α * esymmMean n m x + esymmMean n (m + 1) x := hm m (by omega)
  have hC : 0 ≤ α * esymmMean n (m + 1) x + esymmMean n (m + 2) x := hm (m + 1) (by omega)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : (0 : ℝ) < 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by positivity
  have hrpow := Real.rpow_le_rpow (pow_nonneg hC (m + 1)) hpow hexp_pos.le
  rw [← Real.rpow_natCast (α * esymmMean n (m + 1) x + esymmMean n (m + 2) x) (m + 1),
    ← Real.rpow_natCast (α * esymmMean n m x + esymmMean n (m + 1) x) (m + 2),
    ← Real.rpow_mul hC, ← Real.rpow_mul hB] at hrpow
  have hleft : ((m + 1 : ℕ) : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) =
      1 / ((m + 2 : ℕ) : ℝ) := by
    field_simp [hm1_pos.ne', hm2_pos.ne']
  have hright : ((m + 2 : ℕ) : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) =
      1 / ((m + 1 : ℕ) : ℝ) := by
    field_simp [hm1_pos.ne', hm2_pos.ne']
  rwa [hleft, hright] at hrpow

/-- Generalized Maclaurin inequality: if `n ≥ 3`, `k ≤ n - 1`, `\alpha ≥ 0`, and
`\alpha E_m(x) + E_{m+1}(x) ≥ 0` for all `m ≤ k`, then for all `0 ≤ i ≤ j ≤ k`,
`(\alpha E_j(x) + E_{j+1}(x))^{1/(j+1)} ≤ (\alpha E_i(x) + E_{i+1}(x))^{1/(i+1)}`. -/
theorem generalized_maclaurin_ineq {n k i j : ℕ} (hn : 3 ≤ n) (hk : k ≤ n - 1)
    (hij : i ≤ j) (hjk : j ≤ k) {α : ℝ} (hα : 0 ≤ α) {x : Fin n → ℝ}
    (hm : ∀ m ≤ k, 0 ≤ α * esymmMean n m x + esymmMean n (m + 1) x) :
    (α * esymmMean n j x + esymmMean n (j + 1) x) ^ (1 / ((j + 1 : ℕ) : ℝ)) ≤
      (α * esymmMean n i x + esymmMean n (i + 1) x) ^ (1 / ((i + 1 : ℕ) : ℝ)) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    exact le_rfl
  | succ r ih =>
    by_cases hir : i = r + 1
    · rw [hir]
    · have hle : i ≤ r := by omega
      exact (generalized_maclaurin_step hn (by omega : r ≤ n - 2) hα
        (fun m hm_le ↦ hm m (by omega))).trans (ih hle (by omega))

end GeneralizedMaclaurin

section Counterexamples

/-- Explicit formulas for `esymmMean` on `n = 4`. -/
theorem esymmMean_fin4 (x : Fin 4 → ℝ) :
    esymmMean 4 0 x = 1 ∧
      esymmMean 4 1 x = (x 0 + x 1 + x 2 + x 3) / 4 ∧
      esymmMean 4 2 x =
        (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3) / 6 ∧
      esymmMean 4 3 x =
        (x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3) / 4 ∧
      esymmMean 4 4 x = x 0 * x 1 * x 2 * x 3 := by
  set p : ℝ[X] := (X - C (x 0)) * (X - C (x 1)) * (X - C (x 2)) * (X - C (x 3))
  have hp : p = ∏ i : Fin 4, (X - C (x i)) := by
    rw [Fin.prod_univ_four]
  have hexp : p = X ^ 4 - C (x 0 + x 1 + x 2 + x 3) * X ^ 3 +
      C (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3) * X ^ 2 -
      C (x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3) * X +
      C (x 0 * x 1 * x 2 * x 3) := by
    dsimp only [p]
    simp only [map_add, map_mul]
    ring
  have h1 : esymm 4 1 x = x 0 + x 1 + x 2 + x 3 := by
    rw [esymm_eq_neg_one_pow_mul_coeff hp (by omega), hexp]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have h2 : esymm 4 2 x =
      x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 := by
    rw [esymm_eq_neg_one_pow_mul_coeff hp (by omega), hexp]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have h3 : esymm 4 3 x =
      x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 := by
    rw [esymm_eq_neg_one_pow_mul_coeff hp (by omega), hexp]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have h4 : esymm 4 4 x = x 0 * x 1 * x 2 * x 3 := by
    rw [esymm_eq_neg_one_pow_mul_coeff hp (by omega), hexp]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hc2 : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  refine ⟨esymmMean_zero 4 x, ?_, ?_, ?_, ?_⟩
  · rw [esymmMean_of_le (by omega), h1]; norm_num
  · rw [esymmMean_of_le (by omega), h2, hc2]
  · rw [esymmMean_of_le (by omega), h3]; norm_num
  · rw [esymmMean_of_le (by omega), h4]; norm_num

/-- Counterexample showing Newton-type inequalities fail in general for non-adjacent linear
combinations: for `n = 3`, `\alpha = ![1, 0, 1]`, and `x = ![4, 4, 1 / 4, 1 / 4]`, we have
`E_1(x) = 17/8`, `E_2(x) = 107/32`, `E_3(x) = 17/8`, `E_4(x) = 1`, and
`(\sum_{k=1}^3 \alpha_k E_k(x))^2 - (\sum_{k=1}^3 \alpha_k E_{k-1}(x))
(\sum_{k=1}^3 \alpha_k E_{k+1}(x)) = -825 / 1024 < 0`. -/
theorem section_1_counterexample :
    let α : Fin 3 → ℝ := ![1, 0, 1]
    let x : Fin 4 → ℝ := ![4, 4, 1 / 4, 1 / 4]
    esymmMean 4 1 x = 17 / 8 ∧
      esymmMean 4 2 x = 107 / 32 ∧
      esymmMean 4 3 x = 17 / 8 ∧
      esymmMean 4 4 x = 1 ∧
      (∑ k ∈ (Finset.Icc 1 3 : Finset ℕ), α (Fin.ofNat 3 (k - 1)) * esymmMean 4 k x) ^ 2 -
        (∑ k ∈ (Finset.Icc 1 3 : Finset ℕ),
            α (Fin.ofNat 3 (k - 1)) * esymmMean 4 (k - 1) x) *
          (∑ k ∈ (Finset.Icc 1 3 : Finset ℕ),
            α (Fin.ofNat 3 (k - 1)) * esymmMean 4 (k + 1) x) = -825 / 1024 ∧
      (∑ k ∈ (Finset.Icc 1 3 : Finset ℕ), α (Fin.ofNat 3 (k - 1)) * esymmMean 4 k x) ^ 2 <
        (∑ k ∈ (Finset.Icc 1 3 : Finset ℕ),
            α (Fin.ofNat 3 (k - 1)) * esymmMean 4 (k - 1) x) *
          (∑ k ∈ (Finset.Icc 1 3 : Finset ℕ),
            α (Fin.ofNat 3 (k - 1)) * esymmMean 4 (k + 1) x) := by
  intro α x
  rcases esymmMean_fin4 x with ⟨h0, h1, h2, h3, h4⟩
  have he1 : esymmMean 4 1 x = 17 / 8 := by rw [h1]; norm_num [x]
  have he2 : esymmMean 4 2 x = 107 / 32 := by rw [h2]; norm_num [x]
  have he3 : esymmMean 4 3 x = 17 / 8 := by rw [h3]; norm_num [x]
  have he4 : esymmMean 4 4 x = 1 := by rw [h4]; norm_num [x]
  have hicc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  have hα0 : α (Fin.ofNat 3 0) = 1 := by change α 0 = 1; rfl
  have hα1 : α (Fin.ofNat 3 1) = 0 := by change α 1 = 0; rfl
  have hα2 : α (Fin.ofNat 3 2) = 1 := by change α 2 = 1; rfl
  have hs_mid : ∑ k ∈ (Finset.Icc 1 3 : Finset ℕ),
      α (Fin.ofNat 3 (k - 1)) * esymmMean 4 k x = esymmMean 4 1 x + esymmMean 4 3 x := by
    rw [hicc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, hα0, hα1, hα2]
    ring
  have hs_lo : ∑ k ∈ (Finset.Icc 1 3 : Finset ℕ),
      α (Fin.ofNat 3 (k - 1)) * esymmMean 4 (k - 1) x = esymmMean 4 0 x + esymmMean 4 2 x := by
    rw [hicc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, hα0, hα1, hα2]
    ring
  have hs_hi : ∑ k ∈ (Finset.Icc 1 3 : Finset ℕ),
      α (Fin.ofNat 3 (k - 1)) * esymmMean 4 (k + 1) x = esymmMean 4 2 x + esymmMean 4 4 x := by
    rw [hicc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, hα0, hα1, hα2]
    ring
  have hdiff : (∑ k ∈ (Finset.Icc 1 3 : Finset ℕ),
        α (Fin.ofNat 3 (k - 1)) * esymmMean 4 k x) ^ 2 -
      (∑ k ∈ (Finset.Icc 1 3 : Finset ℕ),
          α (Fin.ofNat 3 (k - 1)) * esymmMean 4 (k - 1) x) *
        (∑ k ∈ (Finset.Icc 1 3 : Finset ℕ),
          α (Fin.ofNat 3 (k - 1)) * esymmMean 4 (k + 1) x) = -825 / 1024 := by
    rw [hs_mid, hs_lo, hs_hi, h0, he1, he2, he3, he4]
    norm_num
  refine ⟨he1, he2, he3, he4, hdiff, by linarith⟩

/-- Vanishing-denominator equality counterexample for the generalized Newton inequality:
for `n = 4`, `k = 2`, `\alpha = 1`, and `x = ![4, 0, 0, 0]`, equality holds even though `x` is
neither constant (`x 0 ≠ x 1`) nor has `n - 1` entries equal to `-\alpha = -1`, while
`\alpha E_2(x) + E_3(x) = 0` (so `(\alpha E_3 + E_4) / (\alpha E_2 + E_3)` equals `0 ≠ -\alpha`
in Lean). -/
theorem theorem_1_2_eq_vanishing_counterexample :
    let α : ℝ := 1
    let x : Fin 4 → ℝ := ![4, 0, 0, 0]
    (α * esymmMean 4 2 x + esymmMean 4 3 x) ^ 2 =
        (α * esymmMean 4 1 x + esymmMean 4 2 x) *
          (α * esymmMean 4 3 x + esymmMean 4 4 x) ∧
      x 0 ≠ x 1 ∧
      (¬ ∃ i : Fin 4, ∀ j : Fin 4, j ≠ i → x j = -α) ∧
      α * esymmMean 4 2 x + esymmMean 4 3 x = 0 ∧
      (α * esymmMean 4 3 x + esymmMean 4 4 x) /
        (α * esymmMean 4 2 x + esymmMean 4 3 x) ≠ -α := by
  intro α x
  rcases esymmMean_fin4 x with ⟨_, h1, h2, h3, h4⟩
  have he1 : esymmMean 4 1 x = 1 := by rw [h1]; norm_num [x]
  have he2 : esymmMean 4 2 x = 0 := by rw [h2]; norm_num [x]
  have he3 : esymmMean 4 3 x = 0 := by rw [h3]; norm_num [x]
  have he4 : esymmMean 4 4 x = 0 := by rw [h4]; norm_num [x]
  refine ⟨?_, by norm_num [x], ?_, ?_, ?_⟩
  · rw [he1, he2, he3, he4]; norm_num [α]
  · rintro ⟨i, hi⟩
    fin_cases i
    · have h := hi 1 (by decide); norm_num [x, α] at h
    · have h := hi 0 (by decide); norm_num [x, α] at h
    · have h := hi 0 (by decide); norm_num [x, α] at h
    · have h := hi 0 (by decide); norm_num [x, α] at h
  · rw [he2, he3]; norm_num [α]
  · rw [he2, he3, he4]; norm_num [α]

end Counterexamples

end Papers.arxiv_2205_00873
