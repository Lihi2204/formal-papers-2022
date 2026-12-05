/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Guo, Xin Li, Zhengyu Tao, Tao Wei,
   "The eigenvectors-eigenvalues identity and Sun's conjectures on determinants and permanents",
   arXiv:2206.02592 (v1), https://arxiv.org/abs/2206.02592. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PrincipalSubmatrix.OrderDeletion
public import Papers.arxiv_2206_02592.CycleSums

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Principal Submatrices and Vanishing of Signed Derangement Sums

This module recalls the canonical order-preserving principal submatrix deletion API from
`PaperLib.LinearAlgebra.Matrix.PrincipalSubmatrix.OrderDeletion` and formalizes the
denominator non-vanishing guards, signed derangement vanishing theorems, and
primitive-root-of-unity specializations in Section 3 of `arXiv:2206.02592v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2206_02592.deleteRowsColsEmb`, `Papers.arxiv_2206_02592.deleteRowsCols`,
  `deleteRowsColsEmb_def`, `deleteRowsCols_def`, `deleteRowsCols_apply`,
  `deleteRowsCols_eq_submatrix`, `deleteRowsCols_emb`: strictly monotone index complement
  embedding and `(n - k) × (n - k)` principal submatrix obtained by deleting `k` rows and columns.
- `Papers.arxiv_2206_02592.one_sub_zpow_ne_zero_of_pow_ne_one`: explicit non-vanishing of
  `1 - x ^ ((i : ℤ) - (j : ℤ))` for `i ≠ j` in `Fin n` when `x ≠ 0` and `x ^ m ≠ 1` for
  `0 < m < n`.
- `Papers.arxiv_2206_02592.thm_3_1_of_lt`, `Papers.arxiv_2206_02592.thm_3_1`,
  `Papers.arxiv_2206_02592.thm_3_1_witness`, `Papers.arxiv_2206_02592.thm_3_1_of_lt_k1_witness`:
  vanishing of signed derangement sums over `(n - k) × (n - k)` principal submatrices of
  `cotangentShiftMat`, together with concrete non-vacuity witnesses at `x = 2` for `k = 2`
  (`n = 5` and `n = 6`) and `k = 1` (`n = 4`).
- `Papers.arxiv_2206_02592.sum_derangements_filter_sign_eq_zero_even`,
  `Papers.arxiv_2206_02592.sum_derangements_sub_filter_sign_eq_zero_odd`: primitive `n`-th root
  of unity specializations at `k = 0` (`n` even) and `k = 1` (`n` odd).

## Source correspondence

- `main.tex` (`arXiv:2206.02592v1`):
  - Theorem 3.1 (, lines 266-304): `deleteRowsColsEmb`, `deleteRowsCols`,
    `deleteRowsCols_eq_submatrix`, `one_sub_zpow_ne_zero_of_pow_ne_one`, `thm_3_1_of_lt`,
    `thm_3_1`, `thm_3_1_witness`, `thm_3_1_of_lt_k1_witness`
  - Proof of Equations (1.1) and (1.2) (lines 305-309):
    `sum_derangements_filter_sign_eq_zero_even`, `sum_derangements_sub_filter_sign_eq_zero_odd`

## Formalization notes

None. Note that `thm_3_1_of_lt` establishes signed derangement vanishing for all `k < n`
(including `k = 1`, invoked in the proof of Equation (1.2)), while `thm_3_1` retains
`k = 0 ∨ (2 ≤ k ∧ k < n)`; both require `x ≠ 0` so negative integer powers are genuinely
defined.
-/

public section

namespace Papers.arxiv_2206_02592

open scoped BigOperators

section Submatrices

/-- The strict order embedding from `Fin (n - k)` into `Fin n` picking out the indices not in
the range of `s : Fin k ↪o Fin n`. -/
noncomputable abbrev deleteRowsColsEmb := @Matrix.deleteOrderEmb

/-- Principal `(n - k) × (n - k)` submatrix of `A` obtained by deleting the rows and columns
indexed by `s : Fin k ↪o Fin n`. -/
noncomputable abbrev deleteRowsCols := @Matrix.deleteOrderPrincipal

/-- Definitional equality for `deleteRowsColsEmb`. -/
theorem deleteRowsColsEmb_def {n k : ℕ} (s : Fin k ↪o Fin n) :
    deleteRowsColsEmb s =
      (Finset.univ \ Finset.univ.image s).orderEmbOfFin (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_image_of_injective _ s.injective, Finset.card_univ,
          Fintype.card_fin]) :=
  Matrix.deleteOrderEmb_def s

/-- Definitional equality for `deleteRowsCols`. -/
theorem deleteRowsCols_def {R : Type*} {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (s : Fin k ↪o Fin n) :
    deleteRowsCols A s = A.submatrix (deleteRowsColsEmb s) (deleteRowsColsEmb s) :=
  Matrix.deleteOrderPrincipal_def A s

/-- Entrywise evaluation of `deleteRowsCols`. -/
theorem deleteRowsCols_apply {R : Type*} {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (s : Fin k ↪o Fin n) (i j : Fin (n - k)) :
    deleteRowsCols A s i j = A (deleteRowsColsEmb s i) (deleteRowsColsEmb s j) :=
  Matrix.deleteOrderPrincipal_apply A s i j

/-- `deleteRowsCols A s` is `A.submatrix (deleteRowsColsEmb s) (deleteRowsColsEmb s)`. -/
theorem deleteRowsCols_eq_submatrix {R : Type*} {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (s : Fin k ↪o Fin n) :
    deleteRowsCols A s = A.submatrix (deleteRowsColsEmb s) (deleteRowsColsEmb s) :=
  Matrix.deleteOrderPrincipal_def A s

/-- The embedding `deleteRowsColsEmb s` is strictly monotone into `Fin n` and avoids
`Set.range s`. -/
theorem deleteRowsCols_emb {n k : ℕ} (s : Fin k ↪o Fin n) :
    StrictMono (deleteRowsColsEmb s) ∧
      ∀ i : Fin (n - k), deleteRowsColsEmb s i ∉ Set.range s :=
  ⟨Matrix.deleteOrderEmb_strictMono s, Matrix.deleteOrderEmb_notMem_range s⟩

end Submatrices

section SignedDerangementVanishing

private lemma pow_fin_injective {n : ℕ} {x : ℂ} (hx0 : x ≠ 0)
    (hx : ∀ m : ℕ, 0 < m → m < n → x ^ m ≠ 1) :
    Function.Injective (fun i : Fin n ↦ x ^ (i : ℕ)) := by
  intro i j hij; dsimp only at hij
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · exfalso
    have h1 : x ^ ((j : ℕ) - (i : ℕ)) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (i : ℕ) hx0)
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]; exact hij.symm
    exact hx _ (Nat.sub_pos_of_lt hlt) (by omega) h1
  · exact Fin.ext heq
  · exfalso
    have h1 : x ^ ((i : ℕ) - (j : ℕ)) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (j : ℕ) hx0)
      rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one]; exact hij
    exact hx _ (Nat.sub_pos_of_lt hgt) (by omega) h1

/-- For `x ≠ 0` satisfying `x ^ m ≠ 1` for all `0 < m < n`, the denominator
`1 - x ^ ((i : ℤ) - (j : ℤ))` is nonzero whenever `i ≠ j` in `Fin n`. -/
theorem one_sub_zpow_ne_zero_of_pow_ne_one {n : ℕ} {x : ℂ} (hx0 : x ≠ 0)
    (hx : ∀ m : ℕ, 0 < m → m < n → x ^ m ≠ 1) {i j : Fin n} (hij : i ≠ j) :
    1 - x ^ ((i : ℤ) - (j : ℤ)) ≠ 0 := by
  rw [zpow_sub₀ hx0, zpow_natCast, zpow_natCast]; intro h0
  have heq : x ^ (i : ℕ) = x ^ (j : ℕ) :=
    (div_eq_one_iff_eq (pow_ne_zero (j : ℕ) hx0)).mp (sub_eq_zero.mp h0).symm
  exact hij (pow_fin_injective hx0 hx heq)

private lemma length_eq_two_mul_of_cycles_le_two {ℓ : ℕ} (τ : Equiv.Perm (Fin ℓ))
    (hder : ∀ j, τ j ≠ j) (hle : ∀ c ∈ τ.cycleFactorsFinset, c.support.card ≤ 2) :
    ℓ = 2 * τ.cycleFactorsFinset.card ∧ τ.sign = (-1 : ℤˣ) ^ τ.cycleFactorsFinset.card := by
  have htwo : ∀ c ∈ τ.cycleFactorsFinset, c.support.card = 2 := fun c hc ↦
    le_antisymm (hle c hc) (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  have hsupp : τ.support = Finset.univ := by ext j; simp [hder j]
  have hsum : ℓ = 2 * τ.cycleFactorsFinset.card := by
    calc ℓ = τ.support.card := by rw [hsupp, Finset.card_univ, Fintype.card_fin]
      _ = τ.cycleType.sum := τ.sum_cycleType.symm
      _ = ∑ c ∈ τ.cycleFactorsFinset, c.support.card := by rw [Equiv.Perm.cycleType_def]; rfl
      _ = ∑ _c ∈ τ.cycleFactorsFinset, 2 := Finset.sum_congr rfl htwo
      _ = 2 * τ.cycleFactorsFinset.card := by simp [mul_comm]
  have hexp : τ.cycleType.sum + τ.cycleType.card =
      2 * τ.cycleFactorsFinset.card + τ.cycleFactorsFinset.card := by
    rw [τ.sum_cycleType, hsupp, Finset.card_univ, Fintype.card_fin, Equiv.Perm.cycleType_def,
      Multiset.card_map, Finset.card_val, ← hsum]
  have hsign : τ.sign = (-1 : ℤˣ) ^ τ.cycleFactorsFinset.card := by
    rw [Equiv.Perm.sign_of_cycleType, hexp, pow_add,
      show (-1 : ℤˣ) ^ (2 * τ.cycleFactorsFinset.card) = 1 from by rw [pow_mul]; norm_num,
      one_mul]
  exact ⟨hsum, hsign⟩

private lemma cycle_gt_two_of_odd {ℓ : ℕ} (hodd : Odd ℓ) (τ : Equiv.Perm (Fin ℓ))
    (hder : ∀ j, τ j ≠ j) : ∃ c ∈ τ.cycleFactorsFinset, 2 < c.support.card := by
  by_contra hnot; push Not at hnot
  have hlen := (length_eq_two_mul_of_cycles_le_two τ hder hnot).1
  obtain ⟨k, hk⟩ := hodd; omega

private lemma cycle_gt_two_of_even_sign {ℓ : ℕ} (τ : Equiv.Perm (Fin ℓ))
    (hder : ∀ j, τ j ≠ j) (hsign : τ.sign = (-1 : ℤˣ) ^ (ℓ / 2 + 1)) :
    ∃ c ∈ τ.cycleFactorsFinset, 2 < c.support.card := by
  by_contra hnot; push Not at hnot
  obtain ⟨hlen, hτ_sign⟩ := length_eq_two_mul_of_cycles_le_two τ hder hnot
  have hhalf : ℓ / 2 = τ.cycleFactorsFinset.card := by omega
  rw [hhalf, hτ_sign, pow_succ'] at hsign
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ τ.cycleFactorsFinset.card) with h | h <;>
    simp [h] at hsign

private lemma sum_deleteRowsCols_filter_eq_zero {n k : ℕ} (hk : k < n) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ∀ m : ℕ, 0 < m → m < n → x ^ m ≠ 1) (s : Fin k ↪o Fin n) (ε : ℤˣ)
    (hgt : ∀ τ : Equiv.Perm (Fin (n - k)), (∀ j, τ j ≠ j) → τ.sign = ε →
      ∃ c ∈ τ.cycleFactorsFinset, 2 < c.support.card) :
    ∑ τ ∈ (derangementsFinset (n - k)).filter (fun τ ↦ Equiv.Perm.sign τ = ε),
      ∏ j : Fin (n - k), deleteRowsCols (cotangentShiftMat x n) s j (τ j) = 0 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hk)) with h1 | _
  · refine Finset.sum_eq_zero fun τ hτ ↦ absurd ?_
      ((mem_derangementsFinset_iff.mp (Finset.mem_filter.mp hτ).1) ⟨0, Nat.sub_pos_of_lt hk⟩)
    exact Subsingleton.elim _ _ (h := Fin.subsingleton_iff_le_one.mpr h1.symm.le)
  · let ι := deleteRowsColsEmb s
    let z : Fin (n - k) → ℂ := fun i ↦ x ^ (ι i : ℕ)
    have hz_inj : Function.Injective z := (pow_fin_injective hx0 hx).comp ι.injective
    have hentry : ∀ i j : Fin (n - k), i ≠ j →
        deleteRowsCols (cotangentShiftMat x n) s i j = -(z i) * (z j - z i)⁻¹ := by
      intro i j hij
      rw [deleteRowsCols_apply, cotangentShiftMat_apply_ne x (ι.injective.ne hij)]
      have hdenom : 1 - x ^ ((ι i : ℤ) - (ι j : ℤ)) ≠ 0 :=
        one_sub_zpow_ne_zero_of_pow_ne_one hx0 hx (ι.injective.ne hij)
      have hpow : x ^ ((ι i : ℤ) - (ι j : ℤ)) = z i / z j := by
        simp [z, zpow_sub₀ hx0, zpow_natCast]
      have hzj : z j ≠ 0 := pow_ne_zero _ hx0
      have hdiff : z j - z i ≠ 0 := sub_ne_zero.mpr (hz_inj.ne hij.symm)
      rw [hpow] at hdenom ⊢; field_simp; ring
    let C : ℂ := ∏ j : Fin (n - k), -(z j)
    have hsum_congr :
        ∑ τ ∈ (derangementsFinset (n - k)).filter (fun τ ↦ Equiv.Perm.sign τ = ε),
            ∏ j : Fin (n - k), deleteRowsCols (cotangentShiftMat x n) s j (τ j) =
          C * ∑ τ ∈ Finset.univ.filter
              (fun τ : Equiv.Perm (Fin (n - k)) ↦ (∀ j, τ j ≠ j) ∧ τ.sign = ε),
            ∏ j : Fin (n - k), (z (τ j) - z j)⁻¹ := by
      rw [Finset.mul_sum]
      have hfilt : (derangementsFinset (n - k)).filter (fun τ ↦ Equiv.Perm.sign τ = ε) =
          Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - k)) ↦ (∀ j, τ j ≠ j) ∧ τ.sign = ε) := by
        ext τ; rw [Finset.mem_filter, Finset.mem_filter, mem_derangementsFinset_iff]
        simp only [Finset.mem_univ, true_and]
      rw [hfilt]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hder := (Finset.mem_filter.mp hτ).2.1
      calc ∏ j : Fin (n - k), deleteRowsCols (cotangentShiftMat x n) s j (τ j)
          = ∏ j : Fin (n - k), -(z j) * (z (τ j) - z j)⁻¹ :=
            Finset.prod_congr rfl fun j _ ↦ hentry j (τ j) (hder j).symm
        _ = C * ∏ j : Fin (n - k), (z (τ j) - z j)⁻¹ := Finset.prod_mul_distrib
    rw [hsum_congr]
    exact mul_eq_zero_of_right C (by convert derangements_sign_inv_diff_sum_eq_zero z hz_inj ε hgt)

/-- Vanishing of signed derangement sums over `(n - k) × (n - k)` principal submatrices of
`cotangentShiftMat x n` for any `k < n` whenever `x ≠ 0` and `x ^ m ≠ 1` for all `0 < m < n`. -/
theorem thm_3_1_of_lt {n k : ℕ} (hn : 0 < n) (hk : k < n) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ∀ m : ℕ, 0 < m → m < n → x ^ m ≠ 1) (s : Fin k ↪o Fin n) :
    let B := deleteRowsCols (cotangentShiftMat x n) s
    (Odd (n - k) →
      (∑ τ ∈ (derangementsFinset (n - k)).filter (fun τ ↦ Equiv.Perm.sign τ = 1),
          ∏ j : Fin (n - k), B j (τ j) = 0) ∧
        (∑ τ ∈ (derangementsFinset (n - k)).filter (fun τ ↦ Equiv.Perm.sign τ = -1),
          ∏ j : Fin (n - k), B j (τ j) = 0)) ∧
      (Even (n - k) →
        ∑ τ ∈ (derangementsFinset (n - k)).filter
            (fun τ ↦ Equiv.Perm.sign τ = (-1 : ℤˣ) ^ ((n - k) / 2 + 1)),
          ∏ j : Fin (n - k), B j (τ j) = 0) := by
  dsimp only; obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨fun hodd ↦ ⟨?_, ?_⟩, fun _ ↦ ?_⟩
  · exact sum_deleteRowsCols_filter_eq_zero hk hx0 hx s 1
      (fun τ hder _ ↦ cycle_gt_two_of_odd hodd τ hder)
  · exact sum_deleteRowsCols_filter_eq_zero hk hx0 hx s (-1)
      (fun τ hder _ ↦ cycle_gt_two_of_odd hodd τ hder)
  · exact sum_deleteRowsCols_filter_eq_zero hk hx0 hx s ((-1 : ℤˣ) ^ ((n' + 1 - k) / 2 + 1))
      (fun τ hder hsign ↦ cycle_gt_two_of_even_sign τ hder hsign)

/-- Vanishing of signed derangement sums over `(n - k) × (n - k)` principal submatrices of
`cotangentShiftMat x n` for `k = 0` or `2 ≤ k < n` when `x ≠ 0` and `x ^ m ≠ 1` for `0 < m < n`. -/
theorem thm_3_1 {n k : ℕ} (hn : 0 < n) (hk : k = 0 ∨ (2 ≤ k ∧ k < n)) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ∀ m : ℕ, 0 < m → m < n → x ^ m ≠ 1) (s : Fin k ↪o Fin n) :
    let B := deleteRowsCols (cotangentShiftMat x n) s
    (Odd (n - k) →
      (∑ τ ∈ (derangementsFinset (n - k)).filter (fun τ ↦ Equiv.Perm.sign τ = 1),
          ∏ j : Fin (n - k), B j (τ j) = 0) ∧
        (∑ τ ∈ (derangementsFinset (n - k)).filter (fun τ ↦ Equiv.Perm.sign τ = -1),
          ∏ j : Fin (n - k), B j (τ j) = 0)) ∧
      (Even (n - k) →
        ∑ τ ∈ (derangementsFinset (n - k)).filter
            (fun τ ↦ Equiv.Perm.sign τ = (-1 : ℤˣ) ^ ((n - k) / 2 + 1)),
          ∏ j : Fin (n - k), B j (τ j) = 0) :=
  thm_3_1_of_lt hn (hk.elim (fun h0 ↦ h0 ▸ hn) And.right) hx0 hx s

private lemma cotangentShiftMat_eq_inv_one_sub {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {a b : Fin n} (hab : a ≠ b) :
    cotangentShiftMat ζ n a b = 1 / (1 - ζ ^ ((b : ℤ) - (a : ℤ))) := by
  have hn0 : n ≠ 0 := by have := a.isLt; omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hpow_ne : ∀ m : ℕ, 0 < m → m < n → ζ ^ m ≠ 1 :=
    fun _ hm0 hmn ↦ hζ.pow_ne_one_of_pos_of_lt hm0.ne' hmn
  have h1ab := one_sub_zpow_ne_zero_of_pow_ne_one hζ0 hpow_ne hab
  have h1ba := one_sub_zpow_ne_zero_of_pow_ne_one hζ0 hpow_ne hab.symm
  rw [cotangentShiftMat_apply_ne ζ hab]; field_simp
  have hmul : ζ ^ ((a : ℤ) - (b : ℤ)) * ζ ^ ((b : ℤ) - (a : ℤ)) = 1 := by
    rw [← zpow_add₀ hζ0]; simp
  linear_combination hmul

private lemma sum_derangements_filter_inv_reindex {m : ℕ} (f : Fin m → Fin m → ℂ) (ε : ℤˣ) :
    ∑ τ ∈ (derangementsFinset m).filter (fun τ ↦ Equiv.Perm.sign τ = ε),
        ∏ j : Fin m, f j (τ j) =
      ∑ τ ∈ (derangementsFinset m).filter (fun τ ↦ Equiv.Perm.sign τ = ε),
        ∏ j : Fin m, f (τ j) j := by
  refine Finset.sum_nbij' (fun τ ↦ τ⁻¹) (fun τ ↦ τ⁻¹) ?_ ?_ (fun _ _ ↦ inv_inv _)
    (fun _ _ ↦ inv_inv _) (fun τ _ ↦ Fintype.prod_equiv τ _ _ fun j ↦ by simp) <;>
  · intro τ hτ; rw [Finset.mem_filter, mem_derangementsFinset_iff] at hτ ⊢
    exact ⟨fun j heq ↦ hτ.1 j (by simpa using (congrArg τ heq).symm),
      by simpa [Equiv.Perm.sign_inv] using hτ.2⟩

/-- Vanishing of the signed derangement sum for `n` even (`1 < n`) and `ζ` a primitive `n`-th root
of unity, at sign `(-1) ^ (n / 2 + 1)`. -/
theorem sum_derangements_filter_sign_eq_zero_even {n : ℕ} (hn : 1 < n) (heven : Even n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ ∈ (derangementsFinset n).filter
        (fun τ ↦ Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (n / 2 + 1)),
      ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) = 0 := by
  let s0 : Fin 0 ↪o Fin n := ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun {a} ↦ Fin.elim0 a⟩
  have hthm := (thm_3_1_of_lt (by omega) (by omega : 0 < n) (hζ.ne_zero (by omega))
    (fun m hm0 hmn ↦ hζ.pow_ne_one_of_pos_of_lt hm0.ne' hmn) s0).2 heven
  rw [sum_derangements_filter_inv_reindex (fun i j ↦ 1 / (1 - ζ ^ ((i : ℤ) - (j : ℤ))))]
  refine Eq.trans ?_ hthm
  refine Finset.sum_congr rfl fun τ hτ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hne : j ≠ τ j := ((mem_derangementsFinset_iff.mp (Finset.mem_filter.mp hτ).1) j).symm
  rw [deleteRowsCols_apply, Matrix.deleteOrderEmb_zero, Matrix.deleteOrderEmb_zero,
    cotangentShiftMat_eq_inv_one_sub hζ hne]

/-- Vanishing of the signed derangement sum on `Fin (n - 1)` for `n` odd (`1 < n`) and `ζ` a
primitive `n`-th root of unity, at sign `(-1) ^ ((n - 1) / 2 + 1)`. -/
theorem sum_derangements_sub_filter_sign_eq_zero_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ ∈ (derangementsFinset (n - 1)).filter
        (fun τ ↦ Equiv.Perm.sign τ = (-1 : ℤˣ) ^ ((n - 1) / 2 + 1)),
      ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) = 0 := by
  let s1 : Fin 1 ↪o Fin n :=
    ⟨⟨fun _ ↦ ⟨0, by omega⟩, fun a b _ ↦ Subsingleton.elim a b⟩,
      fun {a b} ↦ by simp [Subsingleton.elim a b]⟩
  have hι : ∀ i : Fin (n - 1), (deleteRowsColsEmb s1 i : ℕ) = i.1 + 1 :=
    Matrix.deleteOrderEmb_singleton_zero (by omega) s1 rfl
  have heven : Even (n - 1) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m, by omega⟩
  have hthm := (thm_3_1_of_lt (by omega) (by omega : 1 < n) (hζ.ne_zero (by omega))
    (fun m hm0 hmn ↦ hζ.pow_ne_one_of_pos_of_lt hm0.ne' hmn) s1).2 heven
  rw [sum_derangements_filter_inv_reindex (fun i j ↦ 1 / (1 - ζ ^ ((i : ℤ) - (j : ℤ))))]
  refine Eq.trans ?_ hthm
  refine Finset.sum_congr rfl fun τ hτ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hne : j ≠ τ j := ((mem_derangementsFinset_iff.mp (Finset.mem_filter.mp hτ).1) j).symm
  rw [deleteRowsCols_apply,
    cotangentShiftMat_eq_inv_one_sub hζ ((deleteRowsColsEmb s1).injective.ne hne)]
  have hexp : ((deleteRowsColsEmb s1 (τ j) : ℕ) : ℤ) - ((deleteRowsColsEmb s1 j : ℕ) : ℤ) =
      ((τ j : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by rw [hι (τ j), hι j]; push_cast; ring
  change 1 / (1 - ζ ^ (((τ j : ℕ) : ℤ) - ((j : ℕ) : ℤ))) =
    1 / (1 - ζ ^ (((deleteRowsColsEmb s1 (τ j) : ℕ) : ℤ) - ((deleteRowsColsEmb s1 j : ℕ) : ℤ)))
  rw [hexp]

private lemma cotangentShiftMat_deleteRowsCols_ne_zero {n k : ℕ} {x : ℂ} (hx0 : x ≠ 0)
    (hx : ∀ m : ℕ, 0 < m → m < n → x ^ m ≠ 1) (s : Fin k ↪o Fin n)
    {i j : Fin (n - k)} (hij : i ≠ j) :
    deleteRowsCols (cotangentShiftMat x n) s i j ≠ 0 := by
  have hne := (deleteRowsColsEmb s).injective.ne hij
  rw [deleteRowsCols_apply, cotangentShiftMat_apply_ne _ hne]
  have h1z := one_sub_zpow_ne_zero_of_pow_ne_one hx0 hx hne; intro h0
  exact zpow_ne_zero (((deleteRowsColsEmb s i : ℕ) : ℤ) - ((deleteRowsColsEmb s j : ℕ) : ℤ)) hx0
    (by linear_combination (div_eq_one_iff_eq h1z).mp (sub_eq_zero.mp h0).symm)

/-- Concrete non-vacuity witness for `thm_3_1` at `x = 2` and `k = 2` (deleting rows and columns `0`
and `2`), covering both `n = 5` (`n - k = 3` odd) and `n = 6` (`n - k = 4` even). -/
theorem thm_3_1_witness :
    let s5 : Fin 2 ↪o Fin 5 :=
      OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ ⟨2 * i.1, by omega⟩) (by decide)
    let s6 : Fin 2 ↪o Fin 6 :=
      OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ ⟨2 * i.1, by omega⟩) (by decide)
    (2 : ℂ) ≠ 0 ∧ (∀ m : ℕ, 0 < m → m < 5 → (2 : ℂ) ^ m ≠ 1) ∧
      deleteRowsCols (cotangentShiftMat 2 5) s5 0 1 ≠ 0 ∧
      (∑ τ ∈ (derangementsFinset 3).filter (fun τ ↦ Equiv.Perm.sign τ = 1),
          ∏ j : Fin 3, deleteRowsCols (cotangentShiftMat 2 5) s5 j (τ j) = 0) ∧
      (∑ τ ∈ (derangementsFinset 3).filter (fun τ ↦ Equiv.Perm.sign τ = -1),
          ∏ j : Fin 3, deleteRowsCols (cotangentShiftMat 2 5) s5 j (τ j) = 0) ∧
      (∑ τ ∈ (derangementsFinset 4).filter
          (fun τ ↦ Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (4 / 2 + 1)),
          ∏ j : Fin 4, deleteRowsCols (cotangentShiftMat 2 6) s6 j (τ j) = 0) := by
  intro s5 s6; have hx0 : (2 : ℂ) ≠ 0 := by norm_num
  have hx6 : ∀ m : ℕ, 0 < m → m < 6 → (2 : ℂ) ^ m ≠ 1 := fun m hm0 hm6 ↦ by
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hx5 : ∀ m : ℕ, 0 < m → m < 5 → (2 : ℂ) ^ m ≠ 1 := fun m hm0 hm5 ↦ hx6 m hm0 (by omega)
  have h5 := (thm_3_1 (by decide : 0 < 5) (Or.inr ⟨by decide, by decide⟩) hx0 hx5 s5).1 (by decide)
  have h6 := (thm_3_1 (by decide : 0 < 6) (Or.inr ⟨by decide, by decide⟩) hx0 hx6 s6).2 (by decide)
  exact ⟨hx0, hx5, cotangentShiftMat_deleteRowsCols_ne_zero hx0 hx5 s5 (by decide), h5.1, h5.2, h6⟩

/-- Concrete non-vacuity witness for `thm_3_1_of_lt` at `n = 4`, `k = 1` (`n - k = 3` odd),
`x = 2`, and `s : Fin 1 ↪o Fin 4` deleting index `0`. -/
theorem thm_3_1_of_lt_k1_witness :
    let s1 : Fin 1 ↪o Fin 4 := OrderEmbedding.ofStrictMono (fun _ ↦ (0 : Fin 4)) (by decide)
    (2 : ℂ) ≠ 0 ∧ (∀ m : ℕ, 0 < m → m < 4 → (2 : ℂ) ^ m ≠ 1) ∧
      deleteRowsCols (cotangentShiftMat 2 4) s1 0 1 ≠ 0 ∧
      (∑ τ ∈ (derangementsFinset 3).filter (fun τ ↦ Equiv.Perm.sign τ = 1),
          ∏ j : Fin 3, deleteRowsCols (cotangentShiftMat 2 4) s1 j (τ j) = 0) ∧
      (∑ τ ∈ (derangementsFinset 3).filter (fun τ ↦ Equiv.Perm.sign τ = -1),
          ∏ j : Fin 3, deleteRowsCols (cotangentShiftMat 2 4) s1 j (τ j) = 0) := by
  intro s1; have hx0 : (2 : ℂ) ≠ 0 := by norm_num
  have hx4 : ∀ m : ℕ, 0 < m → m < 4 → (2 : ℂ) ^ m ≠ 1 := fun m hm0 hm4 ↦ by
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl <;> norm_num
  have h4 := (thm_3_1_of_lt (by decide : 0 < 4) (by decide : 1 < 4) hx0 hx4 s1).1 (by decide)
  exact ⟨hx0, hx4, cotangentShiftMat_deleteRowsCols_ne_zero hx0 hx4 s1 (by decide), h4.1, h4.2⟩

end SignedDerangementVanishing

end Papers.arxiv_2206_02592
