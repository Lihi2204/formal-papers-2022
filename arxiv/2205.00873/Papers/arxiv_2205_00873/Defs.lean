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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Elementary Symmetric Functions, Means, and Polynomial Identities

Foundational definitions and algebraic identities for Changyu Ren's paper
*A Generalization of Newton–Maclaurin's Inequalities* (`arXiv:2205.00873`).

## Main declarations

* `Papers.arxiv_2205_00873.esymm`, `Papers.arxiv_2205_00873.esymmZ`: the `k`-th elementary
  symmetric function `\sigma_k(x)` of an `n`-tuple `x : Fin n → ℝ` (for `k : ℕ` and `k : ℤ`,
  with `\sigma_0 = 1` and `\sigma_k = 0` for `k < 0` or `k > n`).
* `Papers.arxiv_2205_00873.esymmMean`, `Papers.arxiv_2205_00873.esymmMeanZ`: the `k`-th
  elementary symmetric mean `E_k(x) = \sigma_k(x) / C_n^k` (for `0 ≤ k ≤ n`, `0` outside).
* `Papers.arxiv_2205_00873.esymm_eq_mvPolynomial_eval`,
  `Papers.arxiv_2205_00873.esymmZ_eq_tauCeti_esymmInt_eval`: bridges to Mathlib's
  `MvPolynomial.esymm` and TauCeti's `TauCeti.esymmInt`.
* `Papers.arxiv_2205_00873.prod_X_sub_C_eq_sum_esymmMean`,
  `Papers.arxiv_2205_00873.sq_esymm_one`, `Papers.arxiv_2205_00873.sq_esymm_pred`,
  `Papers.arxiv_2205_00873.sq_esymm_two_fin3`: Vieta and quadratic symmetric identities used in
  Sections 2 and 3.

## Source correspondence

* `main.tex`: Section 1 definitions (`\sigma_k`, `E_k`, `n = 3`
  example), Section 2 polynomial expansion of `P(t)`, and Section 3 symmetric square identities.

## Formalization Notes

None in this module.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2205_00873

section Definitions

/-- The `k`-th elementary symmetric function `\sigma_k(x)` of an `n`-tuple `x : Fin n → ℝ`,
with `\sigma_0(x) = 1` and `\sigma_k(x) = 0` for `k > n`. -/
@[expose] def esymm (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i

/-- Definitional unfolding of `esymm`. -/
theorem esymm_def (n k : ℕ) (x : Fin n → ℝ) :
    esymm n k x = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i := rfl

/-- Integer-indexed elementary symmetric function `\sigma_k(x)` for `k : ℤ`, equal to `0` when
`k < 0` or `k > n` and `1` when `k = 0`. -/
@[expose] def esymmZ (n : ℕ) (k : ℤ) (x : Fin n → ℝ) : ℝ :=
  if 0 ≤ k then esymm n k.toNat x else 0

/-- Definitional unfolding of `esymmZ`. -/
theorem esymmZ_def (n : ℕ) (k : ℤ) (x : Fin n → ℝ) :
    esymmZ n k x = if 0 ≤ k then esymm n k.toNat x else 0 := rfl

/-- The `k`-th elementary symmetric mean `E_k(x) = \sigma_k(x) / C_n^k` for `k ≤ n` (and `0` for
`k > n`, avoiding division by zero). -/
@[expose] noncomputable def esymmMean (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  if k ≤ n then esymm n k x / (Nat.choose n k : ℝ) else 0

/-- Definitional unfolding of `esymmMean`. -/
theorem esymmMean_def (n k : ℕ) (x : Fin n → ℝ) :
    esymmMean n k x = if k ≤ n then esymm n k x / (Nat.choose n k : ℝ) else 0 := rfl

/-- Integer-indexed elementary symmetric mean `E_k(x)` for `k : ℤ`, equal to `0` when `k < 0` or
`k > n`. -/
@[expose] noncomputable def esymmMeanZ (n : ℕ) (k : ℤ) (x : Fin n → ℝ) : ℝ :=
  if 0 ≤ k then esymmMean n k.toNat x else 0

/-- Definitional unfolding of `esymmMeanZ`. -/
theorem esymmMeanZ_def (n : ℕ) (k : ℤ) (x : Fin n → ℝ) :
    esymmMeanZ n k x = if 0 ≤ k then esymmMean n k.toNat x else 0 := rfl

end Definitions

section BasicAPI

@[simp]
theorem esymm_zero (n : ℕ) (x : Fin n → ℝ) : esymm n 0 x = 1 := by
  simp [esymm]

@[simp]
theorem esymm_one (n : ℕ) (x : Fin n → ℝ) : esymm n 1 x = ∑ i : Fin n, x i := by
  simp [esymm, Finset.powersetCard_one]

@[simp]
theorem esymm_self (n : ℕ) (x : Fin n → ℝ) : esymm n n x = ∏ i : Fin n, x i := by
  have h : (Finset.univ : Finset (Fin n)).powersetCard n =
      {(Finset.univ : Finset (Fin n))} := by
    have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    simpa [hcard] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [esymm, h, Finset.sum_singleton]

theorem esymm_of_gt {n k : ℕ} (hk : n < k) (x : Fin n → ℝ) : esymm n k x = 0 := by
  rw [esymm, Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

@[simp]
theorem esymmZ_of_nonneg (n : ℕ) {k : ℤ} (hk : 0 ≤ k) (x : Fin n → ℝ) :
    esymmZ n k x = esymm n k.toNat x := by
  simp [esymmZ, hk]

@[simp]
theorem esymmZ_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) (x : Fin n → ℝ) :
    esymmZ n k x = 0 := by
  simp [esymmZ, not_le.mpr hk]

theorem esymmZ_natCast (n k : ℕ) (x : Fin n → ℝ) :
    esymmZ n (k : ℤ) x = esymm n k x := by
  simp [esymmZ]

theorem esymmZ_zero (n : ℕ) (x : Fin n → ℝ) : esymmZ n 0 x = 1 := by
  simp [esymmZ]

theorem esymmMean_of_le {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    esymmMean n k x = esymm n k x / (Nat.choose n k : ℝ) := by
  simp [esymmMean, hk]

theorem esymmMean_of_gt {n k : ℕ} (hk : n < k) (x : Fin n → ℝ) :
    esymmMean n k x = 0 := by
  simp [esymmMean, not_le.mpr hk]

@[simp]
theorem esymmMean_zero (n : ℕ) (x : Fin n → ℝ) : esymmMean n 0 x = 1 := by
  simp [esymmMean]

@[simp]
theorem esymmMean_one {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    esymmMean n 1 x = (∑ i : Fin n, x i) / (n : ℝ) := by
  simp [esymmMean, hn]

@[simp]
theorem esymmMean_self (n : ℕ) (x : Fin n → ℝ) :
    esymmMean n n x = ∏ i : Fin n, x i := by
  simp [esymmMean]

@[simp]
theorem esymmMeanZ_of_nonneg (n : ℕ) {k : ℤ} (hk : 0 ≤ k) (x : Fin n → ℝ) :
    esymmMeanZ n k x = esymmMean n k.toNat x := by
  simp [esymmMeanZ, hk]

@[simp]
theorem esymmMeanZ_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) (x : Fin n → ℝ) :
    esymmMeanZ n k x = 0 := by
  simp [esymmMeanZ, not_le.mpr hk]

theorem esymmMeanZ_natCast (n k : ℕ) (x : Fin n → ℝ) :
    esymmMeanZ n (k : ℤ) x = esymmMean n k x := by
  simp [esymmMeanZ]

/-- Bridge between `esymm` and `Multiset.esymm`. -/
theorem esymm_eq_multiset_esymm (n k : ℕ) (x : Fin n → ℝ) :
    esymm n k x = Multiset.esymm (Finset.univ.val.map x) k := by
  rw [esymm, Finset.esymm_map_val]

/-- Bridge between `esymm` and Mathlib's `MvPolynomial.esymm`. -/
theorem esymm_eq_mvPolynomial_eval (n k : ℕ) (x : Fin n → ℝ) :
    esymm n k x = MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ k) := by
  rw [esymm_eq_multiset_esymm, ← MvPolynomial.aeval_eq_eval]
  exact (MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℝ k x).symm

/-- Bridge between `esymmZ` and TauCeti's `TauCeti.esymmInt`. -/
theorem esymmZ_eq_tauCeti_esymmInt_eval (n : ℕ) (k : ℤ) (x : Fin n → ℝ) :
    esymmZ n k x = MvPolynomial.eval x (TauCeti.esymmInt (Fin n) ℝ k) := by
  by_cases hk : 0 ≤ k
  · rw [esymmZ_of_nonneg n hk, TauCeti.esymmInt_of_nonneg hk, esymm_eq_mvPolynomial_eval]
  · rw [esymmZ_of_neg n (not_le.mp hk), TauCeti.esymmInt_of_neg (not_le.mp hk), map_zero]

/-- Permutation invariance of `esymm`. -/
theorem esymm_comp_perm (n k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    esymm n k (x ∘ σ) = esymm n k x := by
  rw [esymm_eq_multiset_esymm, esymm_eq_multiset_esymm]
  congr 1
  rw [← Multiset.map_map x σ, Multiset.map_univ_val_equiv]

/-- Permutation invariance of `esymmMean`. -/
theorem esymmMean_comp_perm (n k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    esymmMean n k (x ∘ σ) = esymmMean n k x := by
  by_cases hk : k ≤ n
  · simp [esymmMean, hk, esymm_comp_perm]
  · simp [esymmMean, hk]

/-- Evaluation of `esymm` on a constant tuple `fun _ ↦ c`. -/
theorem esymm_const (n k : ℕ) (c : ℝ) :
    esymm n k (fun _ : Fin n ↦ c) = (Nat.choose n k : ℝ) * c ^ k := by
  rw [esymm]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∏ _i ∈ s, c = c ^ k := fun s hs ↦ by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Evaluation of `esymmMean` on a constant tuple `fun _ ↦ c` for `k ≤ n`. -/
theorem esymmMean_const {n k : ℕ} (hk : k ≤ n) (c : ℝ) :
    esymmMean n k (fun _ : Fin n ↦ c) = c ^ k := by
  have hpos : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [esymmMean_of_le hk, esymm_const, mul_div_cancel_left₀ _ hpos]

/-- Explicit formulas for `n = 3`: `\sigma_1`, `\sigma_2`, and `\sigma_3`. -/
theorem esymm_fin3 (x : Fin 3 → ℝ) :
    esymm 3 1 x = x 0 + x 1 + x 2 ∧
      esymm 3 2 x = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 ∧
      esymm 3 3 x = x 0 * x 1 * x 2 := by
  have h1 : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  have h2 : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      {{0, 1}, {0, 2}, {1, 2}} := by decide
  have h3 : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {{0, 1, 2}} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [esymm, h1]
    simp [add_assoc]
  · rw [esymm, h2]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  · rw [esymm, h3]
    simp [mul_assoc]

/-- Explicit formulas for `esymmMean` on `n = 3`. -/
theorem esymmMean_fin3 (x : Fin 3 → ℝ) :
    esymmMean 3 0 x = 1 ∧
      esymmMean 3 1 x = (x 0 + x 1 + x 2) / 3 ∧
      esymmMean 3 2 x = (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) / 3 ∧
      esymmMean 3 3 x = x 0 * x 1 * x 2 := by
  rcases esymm_fin3 x with ⟨h1, h2, h3⟩
  refine ⟨esymmMean_zero 3 x, ?_, ?_, ?_⟩
  · rw [esymmMean_of_le (by omega), h1]; norm_num
  · rw [esymmMean_of_le (by omega), h2]; norm_num
  · rw [esymmMean_of_le (by omega), h3]; norm_num

end BasicAPI

section PolynomialAndQuadraticIdentities

/-- Vieta's expansion for `\prod_{i : Fin n} (X - C (x i))` in terms of `esymm n m x`. -/
theorem prod_X_sub_C_eq_sum_esymm (n : ℕ) (x : Fin n → ℝ) :
    ∏ i : Fin n, (X - C (x i)) =
      ∑ m ∈ Finset.range (n + 1), C ((-1 : ℝ) ^ m * esymm n m x) * X ^ (n - m) := by
  have hprod : ∏ i : Fin n, (X - C (x i)) =
      ((Finset.univ.val.map x).map fun r ↦ X - C r).prod := by
    simp [Finset.prod_eq_multiset_prod, Function.comp_def]
  rw [hprod, Multiset.prod_X_sub_X_eq_sum_esymm]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← esymm_eq_multiset_esymm, map_mul, map_pow, map_neg, map_one, mul_assoc]

/-- Vieta's expansion for `\prod_{i : Fin n} (X - C (x i))` in terms of `esymmMean n m x`. -/
theorem prod_X_sub_C_eq_sum_esymmMean (n : ℕ) (x : Fin n → ℝ) :
    ∏ i : Fin n, (X - C (x i)) =
      ∑ m ∈ Finset.range (n + 1),
        C ((-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * esymmMean n m x) * X ^ (n - m) := by
  rw [prod_X_sub_C_eq_sum_esymm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpos : (Nat.choose n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmn).ne'
  rw [esymmMean_of_le hmn, mul_assoc ((-1 : ℝ) ^ m), mul_div_cancel₀ _ hpos]

/-- Coefficient of `X ^ (n - m)` in `\prod_{i : Fin n} (X - C (x i))`. -/
theorem coeff_prod_X_sub_C {n m : ℕ} (hm : m ≤ n) (x : Fin n → ℝ) :
    (∏ i : Fin n, (X - C (x i))).coeff (n - m) = (-1 : ℝ) ^ m * esymm n m x := by
  rw [prod_X_sub_C_eq_sum_esymm, finsetSum_coeff]
  rw [Finset.sum_eq_single m]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  · intro j hj hjm
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : n - m ≠ n - j := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot

/-- Vieta coefficient recovery for any monic polynomial `p : ℝ[X]` splitting over `ℝ` with roots
indexed by `x : Fin n → ℝ`. -/
theorem esymm_eq_neg_one_pow_mul_coeff {n : ℕ} {x : Fin n → ℝ} {p : ℝ[X]}
    (hp : p = ∏ i : Fin n, (X - C (x i))) {m : ℕ} (hm : m ≤ n) :
    esymm n m x = (-1 : ℝ) ^ m * p.coeff (n - m) := by
  rw [hp, coeff_prod_X_sub_C hm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Identity `\sigma_1(x)^2 = \sum_{i=1}^n x_i^2 + 2 \sigma_2(x)`. -/
theorem sq_esymm_one (n : ℕ) (x : Fin n → ℝ) :
    esymm n 1 x ^ 2 = (∑ i : Fin n, x i ^ 2) + 2 * esymm n 2 x := by
  rw [esymm_one]
  have hsq : (∑ i : Fin n, x i) ^ 2 =
      (∑ i : Fin n, x i ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * x j := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  rw [hsq]
  congr 1
  have hord : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * x j =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), x i * x j := by
    have hsplit : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * x j =
        (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), x i * x j) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), x i * x j) := fun i ↦ by
      rw [← Finset.sum_union
        (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ lt_asymm h1 h2)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), x i * x j =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), x i * x j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hswap, two_mul]
  rw [hord]
  congr 1
  have hbi : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      x p.1 * x p.2 = esymm n 2 x := by
    rw [esymm]
    refine Finset.sum_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ by simp
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      ext <;> rcases hm1 with h | h <;> rcases hm2 with h' | h' <;> omega
    · intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    · intro p hp
      rw [Finset.prod_pair (Finset.mem_filter.mp hp).2.ne]
  rw [← hbi, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]

/-- Deleted-product formula for `\sigma_{n-1}(x)`:
`\sigma_{n-1}(x) = \sum_{i : Fin n} \prod_{j ≠ i} x_j`. -/
theorem esymm_pred_eq_sum_prod_erase {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    esymm n (n - 1) x = ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, x j := by
  rw [esymm]
  refine (Finset.sum_bij (fun i _ ↦ Finset.univ.erase i) ?_ ?_ ?_ ?_).symm
  · intro i _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
  · intro i₁ _ i₂ _ heq
    by_contra hne
    have hmem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← heq] at hmem
    exact Finset.notMem_erase i₁ _ hmem
  · intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨_, hcard⟩
    have hcomp : (Finset.univ \ s).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hcard]
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcomp
    refine ⟨i, Finset.mem_univ _, ?_⟩
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have hj : j ∉ Finset.univ \ s ↔ j ∈ s := by
      simp [Finset.mem_sdiff]
    rw [← hj, hi, Finset.mem_singleton]
  · intro _ _; rfl

/-- Polynomial identity for `\sigma_{n-1}(x)^2` (valid without assuming entries are nonzero):
`\sigma_{n-1}(x)^2 = \sum_{i : Fin n} (\prod_{j ≠ i} x_j)^2 + 2 \sigma_{n-2}(x) \sigma_n(x)`. -/
theorem sq_esymm_pred {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    esymm n (n - 1) x ^ 2 =
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) ^ 2) +
        2 * esymm n (n - 2) x * esymm n n x := by
  let y : Fin n → ℝ := fun i ↦ ∏ j ∈ Finset.univ.erase i, x j
  have h1 : esymm n (n - 1) x = esymm n 1 y := by
    rw [esymm_pred_eq_sum_prod_erase (by omega), esymm_one]
  rw [h1, sq_esymm_one]
  congr 1
  have hprod : ∀ i j : Fin n, i ≠ j →
      y i * y j = (∏ k ∈ (Finset.univ.erase i).erase j, x k) * (∏ k : Fin n, x k) := by
    intro i j hij
    have hi : ∏ k : Fin n, x k = x i * y i := by
      rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
    have hj : y i = x j * ∏ k ∈ (Finset.univ.erase i).erase j, x k := by
      dsimp only [y]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) x
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)]
    calc y i * y j
        = (x j * ∏ k ∈ (Finset.univ.erase i).erase j, x k) * y j := by rw [hj]
      _ = (∏ k ∈ (Finset.univ.erase i).erase j, x k) * (x j * y j) := by ring
      _ = (∏ k ∈ (Finset.univ.erase i).erase j, x k) * ∏ k : Fin n, x k := by
          rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ j)]
  have hsum2 : esymm n 2 y = esymm n (n - 2) x * esymm n n x := by
    rw [esymm, esymm, esymm_self, Finset.sum_mul]
    refine Finset.sum_bij
      (fun s _ ↦ (Finset.univ \ s : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro s hs
      have hcard := (Finset.mem_powersetCard.mp hs).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hcard]
    · intro s₁ _ s₂ _ heq
      have h1 := Finset.sdiff_sdiff_eq_self (Finset.subset_univ s₁)
      have h2 := Finset.sdiff_sdiff_eq_self (Finset.subset_univ s₂)
      rw [← h1, ← h2, heq]
    · intro t ht
      have hcard := (Finset.mem_powersetCard.mp ht).2
      refine ⟨Finset.univ \ t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ t)⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hcard]
      omega
    · intro s hs
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rw [Finset.prod_pair hij, hprod i j hij]
      refine congrArg (fun u ↦ (∏ k ∈ u, x k) * ∏ k : Fin n, x k) ?_
      ext k
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or]
      tauto
  rw [hsum2, mul_assoc]

/-- Three-variable quadratic identity `\sigma_2(z)^2 = z_0^2 z_1^2 + z_0^2 z_2^2 + z_1^2 z_2^2 +
2 \sigma_1(z) \sigma_3(z)`. -/
theorem sq_esymm_two_fin3 (z : Fin 3 → ℝ) :
    esymm 3 2 z ^ 2 =
      z 0 ^ 2 * z 1 ^ 2 + z 0 ^ 2 * z 2 ^ 2 + z 1 ^ 2 * z 2 ^ 2 +
        2 * esymm 3 1 z * esymm 3 3 z := by
  rcases esymm_fin3 z with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]
  ring

end PolynomialAndQuadraticIdentities

end Papers.arxiv_2205_00873
