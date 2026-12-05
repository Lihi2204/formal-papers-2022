module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bauckhage, Thore Gerlach, Nico
   Piatkowski, "QUBOs for Sorting Lists and Building Trees", arXiv:2203.08815,
   https://arxiv.org/abs/2203.08815. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Monotone.Monovary
public import Papers.arxiv_2203_08815.Defs
public import Papers.arxiv_2203_08815.Vectorization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sorting & Reordering LP, Exact Penalty QUBO Equivalence, and `L¹`-Normalization

Formalizes Section 2 (`main.tex:146–246`) and Section 4.1–4.2 (`main.tex:360–378`):

* **Rearrangement inequality & matrix LP (`eq:qubo-step1`)**: `P` minimizes `-xᵀ Zᵀ n` over
  permutation matrices `Z` iff `Monovary (P *ᵥ x) n` (and for `n = [1, …, n]ᵀ`, iff
  `Monotone (P *ᵥ x)`).
* **Constrained vector LP (`eq:qubo-step3`)**: `z` minimizes `-xᵀ N z` subject to
  `C_r z = 1`, `C_c z = 1` iff `matVec z` solves the matrix LP.
* **Exact penalty QUBO equivalence (`eq:qubo-step4`)**: Whenever `0 ≤ n_i ≤ M` and
  `M * ‖x‖₁ < 2 λ_r`, `M * ‖x‖₁ < 2 λ_c` (or `|n_i| ≤ M` and `M * ‖x‖₁ < λ_r, λ_c`), every
  global minimizer of the unconstrained QUBO over `{0, 1}^{n²}` is a vectorized permutation
  matrix, establishing full equivalence between Eqs. `eq:qubo-step1`, `eq:qubo-step3`, and
  `eq:qubo-step4`.
* **`L¹`-normalization & parameter choice (`eq:normalization`, `eq:parameters`)**: For `0 < n`,
  `x ≠ 0`, and `0 ≤ n_i ≤ n`, setting `x' = x / ‖x‖₁` and `λ_r = λ_c = n` makes the unconstrained
  QUBO exact.
* **Formalization note on `mat(z_*)ᵀ` (`main.tex:210, 245, 431`)**: Concrete counterexample
  (`n = 3`, `x = [2, 3, 1]ᵀ`) showing that under the column-stacking convention of Lemma 1, the
  sorting permutation matrix is `mat(z_*)`, while `mat(z_*)ᵀ x` is not monotone.
-/

public section

namespace Papers.arxiv_2203_08815

open Matrix
open scoped BigOperators

/-! ### Rearrangement Inequality and Constrained Binary LPs (`eq:qubo-step1`, `eq:qubo-step3`) -/

/-- For any two finite real vectors `x, nvec : Fin n → ℝ`, there exists a permutation `σ` making
`x ∘ σ` similarly ordered (`Monovary`) with `nvec`. -/
theorem exists_perm_monovary {n : ℕ} (x nvec : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Monovary (x ∘ σ) nvec := by
  refine ⟨(Tuple.sort nvec).symm.trans (Tuple.sort x), ?_⟩
  intro i j hij
  set a := (Tuple.sort nvec).symm i
  set b := (Tuple.sort nvec).symm j
  have hab : a ≤ b := by
    by_contra hba
    have hle : b ≤ a := le_of_not_ge hba
    have hmono := Tuple.monotone_sort nvec hle
    simp only [Function.comp_apply, a, b, Equiv.apply_symm_apply] at hmono
    linarith
  simpa only [Function.comp_apply, Equiv.trans_apply] using Tuple.monotone_sort x hab

/-- **Programmed ordering matrix LP characterization (`main.tex:163–175`, `eq:qubo-step1`)**:
A square matrix `P` solves the binary matrix LP minimizing `-xᵀ Zᵀ n` over permutation matrices
if and only if `P` is a permutation matrix and `P x` is similarly ordered with `n`
(`Monovary (P *ᵥ x) n`). -/
theorem isMatrixLPMinimizer_iff_monovary {n : ℕ} (x nvec : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixLPMinimizer x nvec P ↔ Matrix.IsPermutationMatrix P ∧ Monovary (P *ᵥ x) nvec := by
  rw [isMatrixLPMinimizer_iff]
  constructor
  · rintro ⟨hbin, hrow, hcol, hmin⟩
    have hP : Matrix.IsPermutationMatrix P :=
      (isPermutationMatrix_iff_binary_row_col_sum P).mpr ⟨hbin, hrow, hcol⟩
    refine ⟨hP, ?_⟩
    obtain ⟨σP, rfl⟩ := hP
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_monovary x nvec
    have hP₀ : Matrix.IsPermutationMatrix (σ₀.permMatrix ℝ) := ⟨σ₀, rfl⟩
    obtain ⟨hbin₀, hrow₀, hcol₀⟩ :=
      (isPermutationMatrix_iff_binary_row_col_sum (σ₀.permMatrix ℝ)).mp hP₀
    have hle_min := hmin (σ₀.permMatrix ℝ) hbin₀ hrow₀ hcol₀
    rw [← neg_dotProduct_mulVec_eq, ← neg_dotProduct_mulVec_eq,
      permMatrix_mulVec, permMatrix_mulVec] at hle_min
    have hge_sum : ∑ i, (x ∘ σ₀) i * nvec i ≤ ∑ i, (x ∘ σP) i * nvec i := by
      simpa [dotProduct] using hle_min
    let τ : Equiv.Perm (Fin n) := σP.trans σ₀.symm
    have hcomp : (x ∘ σ₀) ∘ τ = x ∘ σP := by
      ext i; simp [τ]
    have hle_sum : ∑ i, (x ∘ σ₀) (τ i) * nvec i ≤ ∑ i, (x ∘ σ₀) i * nvec i :=
      hσ₀.sum_comp_perm_mul_le_sum_mul
    have hsum_eq : ∑ i, (x ∘ σ₀) (τ i) * nvec i = ∑ i, (x ∘ σ₀) i * nvec i := by
      have hrewrite : (∑ i, (x ∘ σ₀) (τ i) * nvec i) = ∑ i, (x ∘ σP) i * nvec i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := congr_fun hcomp i
        simp only [Function.comp_apply] at hi ⊢
        rw [hi]
      linarith
    have hmono := (hσ₀.sum_comp_perm_mul_eq_sum_mul_iff).mp hsum_eq
    rw [hcomp] at hmono
    rwa [permMatrix_mulVec]
  · rintro ⟨hP, hmono⟩
    obtain ⟨hbin, hrow, hcol⟩ := (isPermutationMatrix_iff_binary_row_col_sum P).mp hP
    refine ⟨hbin, hrow, hcol, fun Z hZbin hZrow hZcol ↦ ?_⟩
    have hZ : Matrix.IsPermutationMatrix Z :=
      (isPermutationMatrix_iff_binary_row_col_sum Z).mpr ⟨hZbin, hZrow, hZcol⟩
    obtain ⟨σP, rfl⟩ := hP
    obtain ⟨σZ, rfl⟩ := hZ
    rw [permMatrix_mulVec] at hmono
    rw [← neg_dotProduct_mulVec_eq, ← neg_dotProduct_mulVec_eq,
      permMatrix_mulVec, permMatrix_mulVec]
    let τ : Equiv.Perm (Fin n) := σZ.trans σP.symm
    have hcomp : ∀ i, (x ∘ σP) (τ i) = (x ∘ σZ) i := fun i ↦ by simp [τ]
    have hle := hmono.sum_comp_perm_mul_le_sum_mul (σ := τ)
    have hrewrite : (∑ i, (x ∘ σP) (τ i) * nvec i) = ∑ i, (x ∘ σZ) i * nvec i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcomp i]
    rw [hrewrite] at hle
    simpa [dotProduct] using neg_le_neg hle

/-- `Monovary y (sortWeights n)` holds if and only if `y` is sorted in ascending order
(`Monotone y`) (`main.tex:160–163`). -/
theorem monovary_sortWeights_iff_monotone {n : ℕ} (y : Fin n → ℝ) :
    Monovary y (sortWeights n) ↔ Monotone y := by
  constructor
  · intro h i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · apply h
      rw [sortWeights_apply, sortWeights_apply]
      have hval : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hlt
      linarith
  · intro h i j hlt
    rw [sortWeights_apply, sortWeights_apply] at hlt
    have hval : (i.val : ℝ) < (j.val : ℝ) := by linarith
    have hij : i < j := Fin.lt_def.mpr (Nat.cast_lt.mp hval)
    exact h (le_of_lt hij)

/-- **Sorting matrix LP (`main.tex:166–175`, `eq:qubo-step1`)**:
`P` minimizes `-xᵀ Zᵀ [1, …, n]ᵀ` over binary matrices with `Z 1 = 1` and `Zᵀ 1 = 1` if and only
if `P` is a permutation matrix and `P x` is sorted in ascending order. -/
theorem sorting_matrix_lp_iff_monotone {n : ℕ} (x : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixLPMinimizer x (sortWeights n) P ↔ Matrix.IsPermutationMatrix P ∧ Monotone (P *ᵥ x) := by
  rw [isMatrixLPMinimizer_iff_monovary, monovary_sortWeights_iff_monotone]

/-- **Vector LP equivalence (`main.tex:198–208`, `eq:qubo-step3`)**:
`z` solves the constrained binary vector LP iff `matVec z` solves the binary matrix LP. -/
theorem isVectorLPMinimizer_iff_isMatrixLPMinimizer {n : ℕ} (x nvec : Fin n → ℝ)
    (z : Fin (n * n) → ℝ) :
    IsVectorLPMinimizer x nvec z ↔ IsMatrixLPMinimizer x nvec (matVec z) := by
  rw [isVectorLPMinimizer_iff, isMatrixLPMinimizer_iff, isBinaryMatrix_matVec_iff,
    matCr_mulVec_eq, matCc_mulVec_eq, matN_mulVec_eq]
  constructor
  · rintro ⟨hbin, hrow, hcol, hmin⟩
    refine ⟨hbin, hrow, hcol, fun Z hZbin hZrow hZcol ↦ ?_⟩
    have hle := hmin (vecMat Z) ((isBinaryVec_vecMat_iff Z).mpr hZbin)
      (by rw [← matCr_mulVec_vecMat]; exact hZrow)
      (by rw [← matCc_mulVec_vecMat]; exact hZcol)
    rwa [← matN_mulVec_vecMat] at hle
  · rintro ⟨hbin, hrow, hcol, hmin⟩
    refine ⟨hbin, hrow, hcol, fun z' hz'bin hz'row hz'col ↦ ?_⟩
    rw [matCr_mulVec_eq] at hz'row
    rw [matCc_mulVec_eq] at hz'col
    rw [matN_mulVec_eq nvec z']
    exact hmin (matVec z') ((isBinaryMatrix_matVec_iff z').mpr hz'bin) hz'row hz'col

/-- Vector LP characterization in terms of `Matrix.IsPermutationMatrix` and `Monovary`. -/
theorem isVectorLPMinimizer_iff_monovary {n : ℕ} (x nvec : Fin n → ℝ) (z : Fin (n * n) → ℝ) :
    IsVectorLPMinimizer x nvec z ↔
      Matrix.IsPermutationMatrix (matVec z) ∧ Monovary (matVec z *ᵥ x) nvec := by
  rw [isVectorLPMinimizer_iff_isMatrixLPMinimizer, isMatrixLPMinimizer_iff_monovary]

/-! ### Exact Penalty Theorem: Equivalence of Constrained LP and Unconstrained QUBO -/

private def penEnergy {n : ℕ} (x nvec : Fin n → ℝ) (lamR lamC : ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -((Z *ᵥ x) ⬝ᵥ nvec) + lamR * sqNorm (Z *ᵥ 1 - 1) + lamC * sqNorm (Zᵀ *ᵥ 1 - 1)

private theorem quboObj_vecMat_eq_penEnergy {n : ℕ} (x nvec : Fin n → ℝ) (lamR lamC : ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    quboObj (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) (vecMat Z) =
      penEnergy x nvec lamR lamC Z - (lamR + lamC) * n := by
  rw [quboObj_eq_penalized_sub_const, penEnergy, ← matN_mulVec_vecMat, ← matCr_mulVec_vecMat,
    ← matCc_mulVec_vecMat, neg_dotProduct_mulVec_eq]

private noncomputable def rowCard {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ Z i j = 1).card

private noncomputable def colCard {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ Z i j = 1).card

private theorem rowSum_eq_rowCard {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsBinaryMatrix Z) (i : Fin n) :
    (Z *ᵥ 1) i = (rowCard Z i : ℝ) := by
  rw [mulVec, dotProduct, rowCard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases (isBinaryMatrix_iff Z).mp hZ i j with h | h <;> simp [h]

private theorem colSum_eq_colCard {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsBinaryMatrix Z) (j : Fin n) :
    (Zᵀ *ᵥ 1) j = (colCard Z j : ℝ) := by
  rw [mulVec, dotProduct, colCard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (isBinaryMatrix_iff Z).mp hZ i j with h | h <;> simp [transpose_apply, h]

private theorem sum_rowCard_eq_sum_colCard {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsBinaryMatrix Z) :
    ∑ i : Fin n, rowCard Z i = ∑ j : Fin n, colCard Z j := by
  have hreal : (∑ i : Fin n, (rowCard Z i : ℝ)) = ∑ j : Fin n, (colCard Z j : ℝ) := by
    calc
      ∑ i : Fin n, (rowCard Z i : ℝ) = ∑ i : Fin n, (Z *ᵥ 1) i :=
        Finset.sum_congr rfl fun i _ ↦ (rowSum_eq_rowCard hZ i).symm
      _ = ∑ i : Fin n, ∑ j : Fin n, Z i j :=
        Finset.sum_congr rfl fun i _ ↦ by simp [mulVec, dotProduct]
      _ = ∑ j : Fin n, ∑ i : Fin n, Z i j := Finset.sum_comm
      _ = ∑ j : Fin n, (Zᵀ *ᵥ 1) j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [mulVec, dotProduct, transpose_apply]
      _ = ∑ j : Fin n, (colCard Z j : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ colSum_eq_colCard hZ j
  exact_mod_cast hreal

private theorem rowCard_eq_zero_iff {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsBinaryMatrix Z) (i : Fin n) :
    rowCard Z i = 0 ↔ ∀ j : Fin n, Z i j = 0 := by
  rw [rowCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h j
    exact ((isBinaryMatrix_iff Z).mp hZ i j).resolve_right (h (Finset.mem_univ j))
  · intro h j _
    rw [h j]; norm_num

private theorem colCard_eq_zero_iff {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsBinaryMatrix Z) (j : Fin n) :
    colCard Z j = 0 ↔ ∀ i : Fin n, Z i j = 0 := by
  rw [colCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i
    exact ((isBinaryMatrix_iff Z).mp hZ i j).resolve_right (h (Finset.mem_univ i))
  · intro h i _
    rw [h i]; norm_num

private theorem exists_one_in_row {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (hi : 1 ≤ rowCard Z i) : ∃ j : Fin n, Z i j = 1 := by
  have hne : (Finset.univ.filter fun j : Fin n ↦ Z i j = 1).Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hi)
  obtain ⟨j, hj⟩ := hne
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

private theorem exists_one_in_col {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} {j : Fin n}
    (hj : 1 ≤ colCard Z j) : ∃ i : Fin n, Z i j = 1 := by
  have hne : (Finset.univ.filter fun i : Fin n ↦ Z i j = 1).Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
  obtain ⟨i, hi⟩ := hne
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private theorem abs_le_l1Norm {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    |x j| ≤ l1Norm x := by
  rw [l1Norm_eq_sum]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ j)

private theorem abs_add_abs_le_l1Norm {n : ℕ} (x : Fin n → ℝ) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    |x j₁| + |x j₂| ≤ l1Norm x := by
  rw [l1Norm_eq_sum]
  have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ abs_nonneg (x k)
  rwa [Finset.sum_pair hne] at hle

/-! #### Matrix Edit Helpers for Local Improvement -/

private def setEntry {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (i₀ j₀ : Fin n) (val : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then val else Z i j

private theorem setEntry_isBinary {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsBinaryMatrix Z) (i₀ j₀ : Fin n) {val : ℝ} (hv : val = 0 ∨ val = 1) :
    IsBinaryMatrix (setEntry Z i₀ j₀ val) := by
  rw [isBinaryMatrix_iff] at hZ ⊢
  intro i j
  simp only [setEntry, Matrix.of_apply]
  split_ifs
  · exact hv
  · exact hZ i j

private theorem setEntry_rowSum {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (i₀ j₀ : Fin n) (val : ℝ) (i : Fin n) :
    (setEntry Z i₀ j₀ val *ᵥ 1) i =
      (Z *ᵥ 1) i + if i = i₀ then val - Z i₀ j₀ else 0 := by
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceIte, mulVec, dotProduct, Pi.one_apply, mul_one, setEntry, Matrix.of_apply,
      true_and]
    have hdiff :
        (∑ j : Fin n, (if j = j₀ then val else Z i j)) - ∑ j : Fin n, Z i j =
          val - Z i j₀ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    linarith
  · simp only [hi, ↓reduceIte, add_zero, mulVec, dotProduct, Pi.one_apply, mul_one, setEntry,
      Matrix.of_apply, false_and]

private theorem setEntry_colSum {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (i₀ j₀ : Fin n) (val : ℝ) (j : Fin n) :
    ((setEntry Z i₀ j₀ val)ᵀ *ᵥ 1) j =
      (Zᵀ *ᵥ 1) j + if j = j₀ then val - Z i₀ j₀ else 0 := by
  by_cases hj : j = j₀
  · subst hj
    simp only [↓reduceIte, mulVec, dotProduct, Pi.one_apply, mul_one, transpose_apply,
      setEntry, Matrix.of_apply, and_true]
    have hdiff :
        (∑ i : Fin n, (if i = i₀ then val else Z i j)) - ∑ i : Fin n, Z i j =
          val - Z i₀ j := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    linarith
  · simp only [hj, ↓reduceIte, add_zero, mulVec, dotProduct, Pi.one_apply, mul_one,
      transpose_apply, setEntry, Matrix.of_apply, and_false]

private theorem setEntry_obj {n : ℕ} (x nvec : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ)
    (i₀ j₀ : Fin n) (val : ℝ) :
    (setEntry Z i₀ j₀ val *ᵥ x) ⬝ᵥ nvec =
      (Z *ᵥ x) ⬝ᵥ nvec + (val - Z i₀ j₀) * nvec i₀ * x j₀ := by
  have hdiff :
      (setEntry Z i₀ j₀ val *ᵥ x) ⬝ᵥ nvec - (Z *ᵥ x) ⬝ᵥ nvec =
        (val - Z i₀ j₀) * nvec i₀ * x j₀ := by
    simp only [dotProduct, mulVec, setEntry, Matrix.of_apply]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · rw [← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
      · simp only [true_and, ↓reduceIte]; ring
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro i _ hi
      have hrow : (∑ j : Fin n, (if i = i₀ ∧ j = j₀ then val else Z i j) * x j) =
          ∑ j : Fin n, Z i j * x j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [hi]
      rw [hrow, sub_self]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  linarith

private theorem sqNorm_sub_one_add_delta {n : ℕ} (v : Fin n → ℝ) (k : Fin n) (δ : ℝ) :
    sqNorm ((fun i ↦ v i + if i = k then δ else 0) - 1) - sqNorm (v - 1) =
      (v k + δ - 1) ^ 2 - (v k - 1) ^ 2 := by
  rw [sqNorm_eq_sum, sqNorm_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ k) h

private theorem penEnergy_setEntry_sub {n : ℕ} (x nvec : Fin n → ℝ) (lamR lamC : ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) (i₀ j₀ : Fin n) (val : ℝ) :
    penEnergy x nvec lamR lamC (setEntry Z i₀ j₀ val) - penEnergy x nvec lamR lamC Z =
      -((val - Z i₀ j₀) * nvec i₀ * x j₀)
        + lamR * (((Z *ᵥ 1) i₀ + (val - Z i₀ j₀) - 1) ^ 2 - ((Z *ᵥ 1) i₀ - 1) ^ 2)
        + lamC * (((Zᵀ *ᵥ 1) j₀ + (val - Z i₀ j₀) - 1) ^ 2 - ((Zᵀ *ᵥ 1) j₀ - 1) ^ 2) := by
  have hobj := setEntry_obj x nvec Z i₀ j₀ val
  have hr : sqNorm (setEntry Z i₀ j₀ val *ᵥ 1 - 1) - sqNorm (Z *ᵥ 1 - 1) =
      ((Z *ᵥ 1) i₀ + (val - Z i₀ j₀) - 1) ^ 2 - ((Z *ᵥ 1) i₀ - 1) ^ 2 := by
    have hfun : setEntry Z i₀ j₀ val *ᵥ 1 =
        fun i ↦ (Z *ᵥ 1) i + if i = i₀ then val - Z i₀ j₀ else 0 := by
      ext i; exact setEntry_rowSum Z i₀ j₀ val i
    rw [hfun]
    exact sqNorm_sub_one_add_delta (Z *ᵥ 1) i₀ (val - Z i₀ j₀)
  have hc : sqNorm ((setEntry Z i₀ j₀ val)ᵀ *ᵥ 1 - 1) - sqNorm (Zᵀ *ᵥ 1 - 1) =
      ((Zᵀ *ᵥ 1) j₀ + (val - Z i₀ j₀) - 1) ^ 2 - ((Zᵀ *ᵥ 1) j₀ - 1) ^ 2 := by
    have hfun : (setEntry Z i₀ j₀ val)ᵀ *ᵥ 1 =
        fun j ↦ (Zᵀ *ᵥ 1) j + if j = j₀ then val - Z i₀ j₀ else 0 := by
      ext j; exact setEntry_colSum Z i₀ j₀ val j
    rw [hfun]
    exact sqNorm_sub_one_add_delta (Zᵀ *ᵥ 1) j₀ (val - Z i₀ j₀)
  have hr' : lamR * sqNorm (setEntry Z i₀ j₀ val *ᵥ 1 - 1) - lamR * sqNorm (Z *ᵥ 1 - 1) =
      lamR * (((Z *ᵥ 1) i₀ + (val - Z i₀ j₀) - 1) ^ 2 - ((Z *ᵥ 1) i₀ - 1) ^ 2) := by
    rw [← mul_sub, hr]
  have hc' : lamC * sqNorm ((setEntry Z i₀ j₀ val)ᵀ *ᵥ 1 - 1) - lamC * sqNorm (Zᵀ *ᵥ 1 - 1) =
      lamC * (((Zᵀ *ᵥ 1) j₀ + (val - Z i₀ j₀) - 1) ^ 2 - ((Zᵀ *ᵥ 1) j₀ - 1) ^ 2) := by
    rw [← mul_sub, hc]
  simp only [penEnergy]
  linarith

private theorem sq_dec_le_neg_one {t : ℝ} (ht : 2 ≤ t) :
    (t + (0 - 1) - 1) ^ 2 - (t - 1) ^ 2 ≤ -1 := by
  have heq : (t + (0 - 1) - 1) ^ 2 - (t - 1) ^ 2 = 3 - 2 * t := by ring
  linarith

private theorem pen_no_case1 {n : ℕ} {x nvec : Fin n → ℝ} {lamR lamC B : ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZbin : IsBinaryMatrix Z) (hB : 0 ≤ B)
    (hval : ∀ i, |nvec i| ≤ B) (hR : B * l1Norm x < 2 * lamR) (hC : B * l1Norm x < 2 * lamC)
    (hminZ : ∀ Z', IsBinaryMatrix Z' →
      penEnergy x nvec lamR lamC Z ≤ penEnergy x nvec lamR lamC Z')
    {i₀ j₀ : Fin n} (hij : Z i₀ j₀ = 1) (hr : 2 ≤ rowCard Z i₀) (hc : 2 ≤ colCard Z j₀) :
    False := by
  have hlamR : 0 ≤ lamR := by linarith [mul_nonneg hB (l1Norm_nonneg x)]
  have hlamC : 0 ≤ lamC := by linarith [mul_nonneg hB (l1Norm_nonneg x)]
  let Z' := setEntry Z i₀ j₀ 0
  have hle := hminZ Z' (setEntry_isBinary hZbin i₀ j₀ (Or.inl rfl))
  have hΔ := penEnergy_setEntry_sub x nvec lamR lamC Z i₀ j₀ 0
  rw [hij, rowSum_eq_rowCard hZbin i₀, colSum_eq_colCard hZbin j₀] at hΔ
  have hterm : nvec i₀ * x j₀ ≤ B * l1Norm x := calc
    nvec i₀ * x j₀ ≤ |nvec i₀ * x j₀| := le_abs_self _
    _ = |nvec i₀| * |x j₀| := abs_mul _ _
    _ ≤ B * l1Norm x := mul_le_mul (hval i₀) (abs_le_l1Norm x j₀) (abs_nonneg _) hB
  have hrpen := sq_dec_le_neg_one (by exact_mod_cast hr : (2 : ℝ) ≤ (rowCard Z i₀ : ℝ))
  have hcpen := sq_dec_le_neg_one (by exact_mod_cast hc : (2 : ℝ) ≤ (colCard Z j₀ : ℝ))
  have hRmul : lamR * (((rowCard Z i₀ : ℝ) + (0 - 1) - 1) ^ 2 -
      ((rowCard Z i₀ : ℝ) - 1) ^ 2) ≤ lamR * (-1) :=
    mul_le_mul_of_nonneg_left hrpen hlamR
  have hCmul : lamC * (((colCard Z j₀ : ℝ) + (0 - 1) - 1) ^ 2 -
      ((colCard Z j₀ : ℝ) - 1) ^ 2) ≤ lamC * (-1) :=
    mul_le_mul_of_nonneg_left hcpen hlamC
  linarith

private theorem pen_no_case2 {n : ℕ} {x nvec : Fin n → ℝ} {lamR lamC B : ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZbin : IsBinaryMatrix Z) (hB : 0 ≤ B)
    (hval : ∀ i, |nvec i| ≤ B) (hR : B * l1Norm x < 2 * lamR) (hC : B * l1Norm x < 2 * lamC)
    (hminZ : ∀ Z', IsBinaryMatrix Z' →
      penEnergy x nvec lamR lamC Z ≤ penEnergy x nvec lamR lamC Z')
    {i₀ j₀ : Fin n} (hr : rowCard Z i₀ = 0) (hc : colCard Z j₀ = 0) : False := by
  have hij : Z i₀ j₀ = 0 := (rowCard_eq_zero_iff hZbin i₀).mp hr j₀
  let Z' := setEntry Z i₀ j₀ 1
  have hle := hminZ Z' (setEntry_isBinary hZbin i₀ j₀ (Or.inr rfl))
  have hΔ := penEnergy_setEntry_sub x nvec lamR lamC Z i₀ j₀ 1
  rw [hij, rowSum_eq_rowCard hZbin i₀, colSum_eq_colCard hZbin j₀, hr, hc] at hΔ
  have hterm : -(nvec i₀ * x j₀) ≤ B * l1Norm x := calc
    -(nvec i₀ * x j₀) ≤ |nvec i₀ * x j₀| := neg_le_abs _
    _ = |nvec i₀| * |x j₀| := abs_mul _ _
    _ ≤ B * l1Norm x := mul_le_mul (hval i₀) (abs_le_l1Norm x j₀) (abs_nonneg _) hB
  norm_num at hΔ
  linarith

private theorem pen_no_case3 {n : ℕ} {x nvec : Fin n → ℝ} {lamR lamC B : ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZbin : IsBinaryMatrix Z) (hB : 0 ≤ B)
    (hval : ∀ i, |nvec i| ≤ B) (hC : B * l1Norm x < 2 * lamC)
    (hminZ : ∀ Z', IsBinaryMatrix Z' →
      penEnergy x nvec lamR lamC Z ≤ penEnergy x nvec lamR lamC Z')
    {j₁ j₂ : Fin n} (hj₁ : 2 ≤ colCard Z j₁) (hj₂ : colCard Z j₂ = 0) : False := by
  have hlamC : 0 ≤ lamC := by linarith [mul_nonneg hB (l1Norm_nonneg x)]
  have hne : j₁ ≠ j₂ := fun h ↦ by subst h; omega
  obtain ⟨i₀, hi₀⟩ := exists_one_in_col (by omega : 1 ≤ colCard Z j₁)
  have hi₀₂ : Z i₀ j₂ = 0 := (colCard_eq_zero_iff hZbin j₂).mp hj₂ i₀
  let Z₁ := setEntry Z i₀ j₁ 0
  let Z₂ := setEntry Z₁ i₀ j₂ 1
  have hZ₁bin : IsBinaryMatrix Z₁ := setEntry_isBinary hZbin i₀ j₁ (Or.inl rfl)
  have hle := hminZ Z₂ (setEntry_isBinary hZ₁bin i₀ j₂ (Or.inr rfl))
  have hΔ1 := penEnergy_setEntry_sub x nvec lamR lamC Z i₀ j₁ 0
  have hΔ2 := penEnergy_setEntry_sub x nvec lamR lamC Z₁ i₀ j₂ 1
  have hZ₁_val : Z₁ i₀ j₂ = 0 := by simp [Z₁, setEntry, hne.symm, hi₀₂]
  have hZ₁_row : (Z₁ *ᵥ 1) i₀ = (Z *ᵥ 1) i₀ - 1 := by
    rw [setEntry_rowSum]; simp only [↓reduceIte, hi₀]; ring
  have hZ₁_col : (Z₁ᵀ *ᵥ 1) j₂ = (Zᵀ *ᵥ 1) j₂ := by
    rw [setEntry_colSum]; simp only [hne.symm, ↓reduceIte, add_zero]
  rw [hi₀, colSum_eq_colCard hZbin j₁] at hΔ1
  rw [hZ₁_val, hZ₁_row, hZ₁_col, colSum_eq_colCard hZbin j₂, hj₂] at hΔ2
  have hterm : nvec i₀ * (x j₁ - x j₂) ≤ B * l1Norm x := calc
    nvec i₀ * (x j₁ - x j₂) ≤ |nvec i₀ * (x j₁ - x j₂)| := le_abs_self _
    _ = |nvec i₀| * |x j₁ - x j₂| := abs_mul _ _
    _ ≤ |nvec i₀| * (|x j₁| + |x j₂|) :=
      mul_le_mul_of_nonneg_left (abs_sub (x j₁) (x j₂)) (abs_nonneg _)
    _ ≤ B * l1Norm x :=
      mul_le_mul (hval i₀) (abs_add_abs_le_l1Norm x hne) (add_nonneg (abs_nonneg _) (abs_nonneg _))
        hB
  have hrow_cancel :
      lamR * (((Z *ᵥ 1) i₀ + (0 - 1) - 1) ^ 2 - ((Z *ᵥ 1) i₀ - 1) ^ 2) +
        lamR * (((Z *ᵥ 1) i₀ - 1 + (1 - 0) - 1) ^ 2 - ((Z *ᵥ 1) i₀ - 1 - 1) ^ 2) = 0 := by ring
  have hcol1 := sq_dec_le_neg_one (by exact_mod_cast hj₁ : (2 : ℝ) ≤ (colCard Z j₁ : ℝ))
  have hcol2 : (((0 : ℕ) : ℝ) + (1 - 0) - 1) ^ 2 - (((0 : ℕ) : ℝ) - 1) ^ 2 = -1 := by norm_num
  have hCmul1 : lamC * (((colCard Z j₁ : ℝ) + (0 - 1) - 1) ^ 2 -
      ((colCard Z j₁ : ℝ) - 1) ^ 2) ≤ lamC * (-1) :=
    mul_le_mul_of_nonneg_left hcol1 hlamC
  rw [hcol2] at hΔ2
  linarith

private theorem pen_no_case4 {n : ℕ} {x nvec : Fin n → ℝ} {lamR lamC B : ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZbin : IsBinaryMatrix Z) (hB : 0 ≤ B)
    (hdiff : ∀ i₁ i₂, |nvec i₁ - nvec i₂| ≤ B) (hR : B * l1Norm x < 2 * lamR)
    (hminZ : ∀ Z', IsBinaryMatrix Z' →
      penEnergy x nvec lamR lamC Z ≤ penEnergy x nvec lamR lamC Z')
    {i₁ i₂ : Fin n} (hi₁ : 2 ≤ rowCard Z i₁) (hi₂ : rowCard Z i₂ = 0) : False := by
  have hlamR : 0 ≤ lamR := by linarith [mul_nonneg hB (l1Norm_nonneg x)]
  have hne : i₁ ≠ i₂ := fun h ↦ by subst h; omega
  obtain ⟨j₀, hj₀⟩ := exists_one_in_row (by omega : 1 ≤ rowCard Z i₁)
  have hj₀₂ : Z i₂ j₀ = 0 := (rowCard_eq_zero_iff hZbin i₂).mp hi₂ j₀
  let Z₁ := setEntry Z i₁ j₀ 0
  let Z₂ := setEntry Z₁ i₂ j₀ 1
  have hZ₁bin : IsBinaryMatrix Z₁ := setEntry_isBinary hZbin i₁ j₀ (Or.inl rfl)
  have hle := hminZ Z₂ (setEntry_isBinary hZ₁bin i₂ j₀ (Or.inr rfl))
  have hΔ1 := penEnergy_setEntry_sub x nvec lamR lamC Z i₁ j₀ 0
  have hΔ2 := penEnergy_setEntry_sub x nvec lamR lamC Z₁ i₂ j₀ 1
  have hZ₁_val : Z₁ i₂ j₀ = 0 := by simp [Z₁, setEntry, hne.symm, hj₀₂]
  have hZ₁_col : (Z₁ᵀ *ᵥ 1) j₀ = (Zᵀ *ᵥ 1) j₀ - 1 := by
    rw [setEntry_colSum]; simp only [↓reduceIte, hj₀]; ring
  have hZ₁_row : (Z₁ *ᵥ 1) i₂ = (Z *ᵥ 1) i₂ := by
    rw [setEntry_rowSum]; simp only [hne.symm, ↓reduceIte, add_zero]
  rw [hj₀, rowSum_eq_rowCard hZbin i₁] at hΔ1
  rw [hZ₁_val, hZ₁_col, hZ₁_row, rowSum_eq_rowCard hZbin i₂, hi₂] at hΔ2
  have hterm : (nvec i₁ - nvec i₂) * x j₀ ≤ B * l1Norm x := calc
    (nvec i₁ - nvec i₂) * x j₀ ≤ |(nvec i₁ - nvec i₂) * x j₀| := le_abs_self _
    _ = |nvec i₁ - nvec i₂| * |x j₀| := abs_mul _ _
    _ ≤ B * l1Norm x := mul_le_mul (hdiff i₁ i₂) (abs_le_l1Norm x j₀) (abs_nonneg _) hB
  have hcol_cancel :
      lamC * (((Zᵀ *ᵥ 1) j₀ + (0 - 1) - 1) ^ 2 - ((Zᵀ *ᵥ 1) j₀ - 1) ^ 2) +
        lamC * (((Zᵀ *ᵥ 1) j₀ - 1 + (1 - 0) - 1) ^ 2 - ((Zᵀ *ᵥ 1) j₀ - 1 - 1) ^ 2) = 0 := by ring
  have hrow1 := sq_dec_le_neg_one (by exact_mod_cast hi₁ : (2 : ℝ) ≤ (rowCard Z i₁ : ℝ))
  have hrow2 : (((0 : ℕ) : ℝ) + (1 - 0) - 1) ^ 2 - (((0 : ℕ) : ℝ) - 1) ^ 2 = -1 := by norm_num
  have hRmul1 : lamR * (((rowCard Z i₁ : ℝ) + (0 - 1) - 1) ^ 2 -
      ((rowCard Z i₁ : ℝ) - 1) ^ 2) ≤ lamR * (-1) :=
    mul_le_mul_of_nonneg_left hrow1 hlamR
  rw [hrow2] at hΔ2
  linarith

private theorem pen_no_case5 {n : ℕ} {x nvec : Fin n → ℝ} {lamR lamC B : ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZbin : IsBinaryMatrix Z) (hB : 0 ≤ B)
    (hval : ∀ i, |nvec i| ≤ B) (hdiff : ∀ i₁ i₂, |nvec i₁ - nvec i₂| ≤ B)
    (hR : B * l1Norm x < 2 * lamR) (hC : B * l1Norm x < 2 * lamC)
    (hminZ : ∀ Z', IsBinaryMatrix Z' →
      penEnergy x nvec lamR lamC Z ≤ penEnergy x nvec lamR lamC Z')
    {i₀ i₁ j₀ j₁ : Fin n} (hi_ne : i₁ ≠ i₀) (hj_ne : j₁ ≠ j₀)
    (hi₀ : 2 ≤ rowCard Z i₀) (hj₀ : 2 ≤ colCard Z j₀)
    (hj₁_one : Z i₀ j₁ = 1) (hi₁_one : Z i₁ j₀ = 1) (hZ_i1_j1 : Z i₁ j₁ = 0) : False := by
  have hlamR : 0 ≤ lamR := by linarith [mul_nonneg hB (l1Norm_nonneg x)]
  have hlamC : 0 ≤ lamC := by linarith [mul_nonneg hB (l1Norm_nonneg x)]
  let Z₁ := setEntry Z i₀ j₁ 0
  let Z₂ := setEntry Z₁ i₁ j₀ 0
  let Z₃ := setEntry Z₂ i₁ j₁ 1
  have hZ₁bin : IsBinaryMatrix Z₁ := setEntry_isBinary hZbin i₀ j₁ (Or.inl rfl)
  have hZ₂bin : IsBinaryMatrix Z₂ := setEntry_isBinary hZ₁bin i₁ j₀ (Or.inl rfl)
  have hle := hminZ Z₃ (setEntry_isBinary hZ₂bin i₁ j₁ (Or.inr rfl))
  have hΔ1 := penEnergy_setEntry_sub x nvec lamR lamC Z i₀ j₁ 0
  have hΔ2 := penEnergy_setEntry_sub x nvec lamR lamC Z₁ i₁ j₀ 0
  have hΔ3 := penEnergy_setEntry_sub x nvec lamR lamC Z₂ i₁ j₁ 1
  have hZ₁_i1j0 : Z₁ i₁ j₀ = 1 := by simp [Z₁, setEntry, hi_ne, hi₁_one]
  have hZ₂_i1j1 : Z₂ i₁ j₁ = 0 := by simp [Z₂, Z₁, setEntry, hi_ne, hj_ne, hZ_i1_j1]
  have hZ₁_row_i1 : (Z₁ *ᵥ 1) i₁ = (Z *ᵥ 1) i₁ := by
    rw [setEntry_rowSum]; simp only [hi_ne, ↓reduceIte, add_zero]
  have hZ₁_col_j0 : (Z₁ᵀ *ᵥ 1) j₀ = (Zᵀ *ᵥ 1) j₀ := by
    rw [setEntry_colSum]; simp only [hj_ne.symm, ↓reduceIte, add_zero]
  have hZ₂_row_i1 : (Z₂ *ᵥ 1) i₁ = (Z *ᵥ 1) i₁ - 1 := by
    rw [setEntry_rowSum]; simp only [↓reduceIte, hZ₁_row_i1, hZ₁_i1j0]; ring
  have hZ₂_col_j1 : (Z₂ᵀ *ᵥ 1) j₁ = (Zᵀ *ᵥ 1) j₁ - 1 := by
    rw [setEntry_colSum]; simp only [hj_ne, ↓reduceIte, add_zero]
    rw [setEntry_colSum]; simp only [↓reduceIte, hj₁_one]; ring
  rw [hj₁_one, rowSum_eq_rowCard hZbin i₀] at hΔ1
  rw [hZ₁_i1j0, hZ₁_row_i1, hZ₁_col_j0, colSum_eq_colCard hZbin j₀] at hΔ2
  rw [hZ₂_i1j1, hZ₂_row_i1, hZ₂_col_j1] at hΔ3
  have hterm : (nvec i₀ - nvec i₁) * x j₁ + nvec i₁ * x j₀ ≤ B * l1Norm x := calc
    (nvec i₀ - nvec i₁) * x j₁ + nvec i₁ * x j₀
        ≤ |(nvec i₀ - nvec i₁) * x j₁| + |nvec i₁ * x j₀| :=
          add_le_add (le_abs_self _) (le_abs_self _)
    _ = |nvec i₀ - nvec i₁| * |x j₁| + |nvec i₁| * |x j₀| := by
          rw [abs_mul, abs_mul]
    _ ≤ B * |x j₁| + B * |x j₀| :=
          add_le_add (mul_le_mul_of_nonneg_right (hdiff i₀ i₁) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hval i₁) (abs_nonneg _))
    _ = B * (|x j₁| + |x j₀|) := by ring
    _ ≤ B * l1Norm x := mul_le_mul_of_nonneg_left (abs_add_abs_le_l1Norm x hj_ne) hB
  have hrow_i1_cancel :
      lamR * (((Z *ᵥ 1) i₁ + (0 - 1) - 1) ^ 2 - ((Z *ᵥ 1) i₁ - 1) ^ 2) +
        lamR * (((Z *ᵥ 1) i₁ - 1 + (1 - 0) - 1) ^ 2 - ((Z *ᵥ 1) i₁ - 1 - 1) ^ 2) = 0 := by ring
  have hcol_j1_cancel :
      lamC * (((Zᵀ *ᵥ 1) j₁ + (0 - 1) - 1) ^ 2 - ((Zᵀ *ᵥ 1) j₁ - 1) ^ 2) +
        lamC * (((Zᵀ *ᵥ 1) j₁ - 1 + (1 - 0) - 1) ^ 2 - ((Zᵀ *ᵥ 1) j₁ - 1 - 1) ^ 2) = 0 := by ring
  have hrpen := sq_dec_le_neg_one (by exact_mod_cast hi₀ : (2 : ℝ) ≤ (rowCard Z i₀ : ℝ))
  have hcpen := sq_dec_le_neg_one (by exact_mod_cast hj₀ : (2 : ℝ) ≤ (colCard Z j₀ : ℝ))
  have hRmul : lamR * (((rowCard Z i₀ : ℝ) + (0 - 1) - 1) ^ 2 -
      ((rowCard Z i₀ : ℝ) - 1) ^ 2) ≤ lamR * (-1) :=
    mul_le_mul_of_nonneg_left hrpen hlamR
  have hCmul : lamC * (((colCard Z j₀ : ℝ) + (0 - 1) - 1) ^ 2 -
      ((colCard Z j₀ : ℝ) - 1) ^ 2) ≤ lamC * (-1) :=
    mul_le_mul_of_nonneg_left hcpen hlamC
  linarith

/-- Core exact-penalty theorem: if `|n_i| ≤ B` and `|n_{i₁} - n_{i₂}| ≤ B` with
`B * ‖x‖₁ < 2 λ_r` and `B * ‖x‖₁ < 2 λ_c`, then every global minimizer of the QUBO
(`eq:qubo-step4`) over `{0, 1}^{n²}` is a vectorized permutation matrix. -/
theorem qubo_minimizer_isPermutationMatrix_of_bound {n : ℕ} (x nvec : Fin n → ℝ)
    (lamR lamC B : ℝ) (hB : 0 ≤ B)
    (hval : ∀ i, |nvec i| ≤ B) (hdiff : ∀ i₁ i₂, |nvec i₁ - nvec i₂| ≤ B)
    (hR : B * l1Norm x < 2 * lamR) (hC : B * l1Norm x < 2 * lamC)
    {z : Fin (n * n) → ℝ}
    (hz : IsQuboMinimizer (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z) :
    Matrix.IsPermutationMatrix (matVec z) := by
  obtain ⟨hzbin, hzmin⟩ := (isQuboMinimizer_iff ..).mp hz
  set Z := matVec z
  have hZbin : IsBinaryMatrix Z := (isBinaryMatrix_matVec_iff z).mpr hzbin
  have hminZ : ∀ Z' : Matrix (Fin n) (Fin n) ℝ, IsBinaryMatrix Z' →
      penEnergy x nvec lamR lamC Z ≤ penEnergy x nvec lamR lamC Z' := by
    intro Z' hZ'
    have hle := hzmin (vecMat Z') ((isBinaryVec_vecMat_iff Z').mpr hZ')
    have h1 := quboObj_vecMat_eq_penEnergy x nvec lamR lamC Z
    have h2 := quboObj_vecMat_eq_penEnergy x nvec lamR lamC Z'
    rw [vecMat_matVec] at h1
    linarith
  have hrc : (∀ i, rowCard Z i = 1) ∧ (∀ j, colCard Z j = 1) := by
    by_contra hnot
    have hno_zero_row : ∀ i, 1 ≤ rowCard Z i := by
      intro i₀
      by_contra hlt
      have hr0 : rowCard Z i₀ = 0 := by omega
      have hrow_le1 : ∀ i, rowCard Z i ≤ 1 := by
        intro i
        by_contra hge
        exact pen_no_case4 hZbin hB hdiff hR hminZ (i₁ := i) (by omega) hr0
      have hsum_lt : ∑ i : Fin n, rowCard Z i < n := by
        have hlt_sum : ∑ i : Fin n, rowCard Z i < ∑ _ : Fin n, 1 :=
          Finset.sum_lt_sum (fun i _ ↦ hrow_le1 i) ⟨i₀, Finset.mem_univ i₀, by omega⟩
        simpa using hlt_sum
      rw [sum_rowCard_eq_sum_colCard hZbin] at hsum_lt
      have hex_col0 : ∃ j₀ : Fin n, colCard Z j₀ = 0 := by
        by_contra hall
        push Not at hall
        have hge : ∑ _ : Fin n, 1 ≤ ∑ j : Fin n, colCard Z j :=
          Finset.sum_le_sum fun j _ ↦ by have := hall j; omega
        simp at hge; omega
      obtain ⟨j₀, hc0⟩ := hex_col0
      exact pen_no_case2 hZbin hB hval hR hC hminZ hr0 hc0
    have hno_zero_col : ∀ j, 1 ≤ colCard Z j := by
      intro j₀
      by_contra hlt
      have hc0 : colCard Z j₀ = 0 := by omega
      have hcol_le1 : ∀ j, colCard Z j ≤ 1 := by
        intro j
        by_contra hge
        exact pen_no_case3 hZbin hB hval hC hminZ (j₁ := j) (by omega) hc0
      have hsum_lt : ∑ j : Fin n, colCard Z j < n := by
        have hlt_sum : ∑ j : Fin n, colCard Z j < ∑ _ : Fin n, 1 :=
          Finset.sum_lt_sum (fun j _ ↦ hcol_le1 j) ⟨j₀, Finset.mem_univ j₀, by omega⟩
        simpa using hlt_sum
      rw [← sum_rowCard_eq_sum_colCard hZbin] at hsum_lt
      have hge : ∑ _ : Fin n, 1 ≤ ∑ i : Fin n, rowCard Z i :=
        Finset.sum_le_sum fun i _ ↦ hno_zero_row i
      simp at hge; omega
    have hex_ge2 : (∃ i₀, 2 ≤ rowCard Z i₀) ∧ (∃ j₀, 2 ≤ colCard Z j₀) := by
      have hsum_gt : n < ∑ i : Fin n, rowCard Z i := by
        by_contra hle
        have hrow_eq1 : ∀ i, rowCard Z i = 1 := by
          intro i
          by_contra hne1
          have hgt : ∑ _ : Fin n, 1 < ∑ k : Fin n, rowCard Z k :=
            Finset.sum_lt_sum (fun k _ ↦ hno_zero_row k)
              ⟨i, Finset.mem_univ i, by have := hno_zero_row i; omega⟩
          simp at hgt; omega
        have hcol_eq1 : ∀ j, colCard Z j = 1 := by
          intro j
          by_contra hne1
          have hgt : ∑ _ : Fin n, 1 < ∑ k : Fin n, colCard Z k :=
            Finset.sum_lt_sum (fun k _ ↦ hno_zero_col k)
              ⟨j, Finset.mem_univ j, by have := hno_zero_col j; omega⟩
          rw [← sum_rowCard_eq_sum_colCard hZbin] at hgt
          simp at hgt; omega
        exact hnot ⟨hrow_eq1, hcol_eq1⟩
      constructor
      · by_contra hall
        push Not at hall
        have hle : ∑ i : Fin n, rowCard Z i ≤ ∑ _ : Fin n, 1 :=
          Finset.sum_le_sum fun i _ ↦ by have := hall i; omega
        simp at hle; omega
      · rw [sum_rowCard_eq_sum_colCard hZbin] at hsum_gt
        by_contra hall
        push Not at hall
        have hle : ∑ j : Fin n, colCard Z j ≤ ∑ _ : Fin n, 1 :=
          Finset.sum_le_sum fun j _ ↦ by have := hall j; omega
        simp at hle; omega
    obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hex_ge2
    obtain ⟨j₁, hj₁_one⟩ := exists_one_in_row (by omega : 1 ≤ rowCard Z i₀)
    have hcol_j1_eq1 : colCard Z j₁ = 1 := by
      have hge1 := hno_zero_col j₁
      by_contra hne1
      exact pen_no_case1 hZbin hB hval hR hC hminZ hj₁_one hi₀ (by omega)
    have hj_ne : j₁ ≠ j₀ := fun h ↦ by subst h; omega
    obtain ⟨i₁, hi₁_one⟩ := exists_one_in_col (by omega : 1 ≤ colCard Z j₀)
    have hrow_i1_eq1 : rowCard Z i₁ = 1 := by
      have hge1 := hno_zero_row i₁
      by_contra hne1
      exact pen_no_case1 hZbin hB hval hR hC hminZ hi₁_one (by omega) hj₀
    have hi_ne : i₁ ≠ i₀ := fun h ↦ by subst h; omega
    have hZ_i1_j1 : Z i₁ j₁ = 0 := by
      have hsum : ∑ j : Fin n, Z i₁ j = 1 := by
        have h1 := rowSum_eq_rowCard hZbin i₁
        rw [hrow_i1_eq1] at h1
        simpa [mulVec, dotProduct] using h1
      rcases (isBinaryMatrix_iff Z).mp hZbin i₁ j₁ with h0 | h1
      · exact h0
      · exfalso
        have hsub : ({j₀, j₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hnonneg : ∀ j : Fin n, 0 ≤ Z i₁ j := fun j ↦ by
          rcases (isBinaryMatrix_iff Z).mp hZbin i₁ j with h | h <;> linarith
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnonneg j
        rw [Finset.sum_pair hj_ne.symm, hi₁_one, h1] at hle
        linarith
    exact pen_no_case5 hZbin hB hval hdiff hR hC hminZ hi_ne hj_ne hi₀ hj₀
      hj₁_one hi₁_one hZ_i1_j1
  rw [isPermutationMatrix_iff_binary_row_col_sum]
  refine ⟨hZbin, ?_, ?_⟩
  · ext i; rw [rowSum_eq_rowCard hZbin i, hrc.1 i]; simp
  · ext j; rw [colSum_eq_colCard hZbin j, hrc.2 j]; simp

/-- Exact penalty theorem for nonnegative bounded program weights `0 ≤ n_i ≤ M`:
if `M * ‖x‖₁ < 2 λ_r` and `M * ‖x‖₁ < 2 λ_c`, every QUBO minimizer (`eq:qubo-step4`) encodes
a permutation matrix (`main.tex:234–245`). -/
theorem qubo_minimizer_isPermutationMatrix {n : ℕ} (x nvec : Fin n → ℝ)
    (lamR lamC M : ℝ) (hM : 0 ≤ M)
    (hnvec : ∀ i, 0 ≤ nvec i ∧ nvec i ≤ M)
    (hR : M * l1Norm x < 2 * lamR) (hC : M * l1Norm x < 2 * lamC)
    {z : Fin (n * n) → ℝ}
    (hz : IsQuboMinimizer (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z) :
    Matrix.IsPermutationMatrix (matVec z) := by
  refine qubo_minimizer_isPermutationMatrix_of_bound x nvec lamR lamC M hM ?_ ?_ hR hC hz
  · intro i
    rw [abs_of_nonneg (hnvec i).1]
    exact (hnvec i).2
  · intro i₁ i₂
    rw [abs_le]
    have h1 := hnvec i₁
    have h2 := hnvec i₂
    constructor <;> linarith

/-- Exact penalty theorem for arbitrary signed bounded program weights `|n_i| ≤ M`:
if `M * ‖x‖₁ < λ_r` and `M * ‖x‖₁ < λ_c`, every QUBO minimizer encodes a permutation matrix. -/
theorem qubo_minimizer_isPermutationMatrix_general {n : ℕ} (x nvec : Fin n → ℝ)
    (lamR lamC M : ℝ) (hM : 0 ≤ M)
    (hnvec : ∀ i, |nvec i| ≤ M)
    (hR : M * l1Norm x < lamR) (hC : M * l1Norm x < lamC)
    {z : Fin (n * n) → ℝ}
    (hz : IsQuboMinimizer (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z) :
    Matrix.IsPermutationMatrix (matVec z) := by
  refine qubo_minimizer_isPermutationMatrix_of_bound x nvec lamR lamC (2 * M) (by linarith)
    ?_ ?_ (by linarith) (by linarith) hz
  · intro i; linarith [hnvec i]
  · intro i₁ i₂
    calc |nvec i₁ - nvec i₂| ≤ |nvec i₁| + |nvec i₂| := abs_sub _ _
      _ ≤ M + M := add_le_add (hnvec i₁) (hnvec i₂)
      _ = 2 * M := by ring

/-- **Main QUBO Equivalence Theorem (`main.tex:234–245`, `eq:qubo-step4`)**:
Under the exact penalty threshold (`0 ≤ n_i ≤ M`, `M * ‖x‖₁ < 2 λ_r`, `M * ‖x‖₁ < 2 λ_c`),
`z` is a global minimizer of the unconstrained QUBO (`eq:qubo-step4`) if and only if `z` solves
the constrained vector LP (`eq:qubo-step3`), if and only if `matVec z` is a permutation matrix
such that `Monovary (matVec z *ᵥ x) nvec`. -/
theorem qubo_minimizer_iff_monovary {n : ℕ} (x nvec : Fin n → ℝ)
    (lamR lamC M : ℝ) (hM : 0 ≤ M)
    (hnvec : ∀ i, 0 ≤ nvec i ∧ nvec i ≤ M)
    (hR : M * l1Norm x < 2 * lamR) (hC : M * l1Norm x < 2 * lamC)
    (z : Fin (n * n) → ℝ) :
    IsQuboMinimizer (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z ↔
      Matrix.IsPermutationMatrix (matVec z) ∧ Monovary (matVec z *ᵥ x) nvec := by
  constructor
  · intro hz
    have hP : Matrix.IsPermutationMatrix (matVec z) :=
      qubo_minimizer_isPermutationMatrix x nvec lamR lamC M hM hnvec hR hC hz
    obtain ⟨_, hzmin⟩ := (isQuboMinimizer_iff ..).mp hz
    rw [← isVectorLPMinimizer_iff_monovary, isVectorLPMinimizer_iff]
    obtain ⟨hbin, hrow, hcol⟩ := (isPermutationMatrix_matVec_iff z).mp hP
    refine ⟨hbin, hrow, hcol, fun z' hz'bin hz'row hz'col ↦ ?_⟩
    have hle := hzmin z' hz'bin
    rw [quboObj_eq_penalized_sub_const, quboObj_eq_penalized_sub_const] at hle
    have hr0 : sqNorm (matCr n *ᵥ z - 1) = 0 := (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hrow
    have hc0 : sqNorm (matCc n *ᵥ z - 1) = 0 := (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hcol
    have hr0' : sqNorm (matCr n *ᵥ z' - 1) = 0 := (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hz'row
    have hc0' : sqNorm (matCc n *ᵥ z' - 1) = 0 := (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hz'col
    rw [hr0, hc0, hr0', hc0'] at hle
    linarith
  · rintro ⟨hP, hmono⟩
    have hvecLP : IsVectorLPMinimizer x nvec z :=
      (isVectorLPMinimizer_iff_monovary x nvec z).mpr ⟨hP, hmono⟩
    obtain ⟨hbin, hrow, hcol, hlpMin⟩ := (isVectorLPMinimizer_iff x nvec z).mp hvecLP
    let f := fun b : Fin (n * n) → Bool ↦
      quboObj (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) (fun k ↦ if b k then 1 else 0)
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n * n) → Bool)) f
      Finset.univ_nonempty
    let z₀ : Fin (n * n) → ℝ := fun k ↦ if b₀ k then 1 else 0
    have hz₀ : IsQuboMinimizer (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z₀ := by
      rw [isQuboMinimizer_iff]
      refine ⟨(isBinaryVec_iff z₀).mpr fun k ↦ by dsimp [z₀]; split_ifs <;> simp,
        fun z' hz' ↦ ?_⟩
      classical
      let b' : Fin (n * n) → Bool := fun k ↦ decide (z' k = 1)
      have hzb' : (fun k ↦ if b' k then (1 : ℝ) else 0) = z' := by
        ext k
        rcases (isBinaryVec_iff z').mp hz' k with h | h <;> simp [b', h]
      have hle := hb₀ b' (Finset.mem_univ b')
      simpa [f, z₀, hzb'] using hle
    have hP₀ : Matrix.IsPermutationMatrix (matVec z₀) :=
      qubo_minimizer_isPermutationMatrix x nvec lamR lamC M hM hnvec hR hC hz₀
    obtain ⟨hz₀bin, hz₀row, hz₀col⟩ := (isPermutationMatrix_matVec_iff z₀).mp hP₀
    have hlp_le := hlpMin z₀ hz₀bin hz₀row hz₀col
    have hobj_le : quboObj (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z ≤
        quboObj (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z₀ := by
      rw [quboObj_eq_penalized_sub_const, quboObj_eq_penalized_sub_const]
      rw [(eq_one_iff_sqNorm_sub_one_eq_zero _).mp hrow,
        (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hcol,
        (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hz₀row,
        (eq_one_iff_sqNorm_sub_one_eq_zero _).mp hz₀col]
      linarith
    obtain ⟨_, hz₀min⟩ := (isQuboMinimizer_iff ..).mp hz₀
    exact (isQuboMinimizer_iff ..).mpr ⟨hbin, fun z' hz' ↦ le_trans hobj_le (hz₀min z' hz')⟩

/-- Exact equivalence between the unconstrained QUBO (`eq:qubo-step4`) and the constrained vector
LP (`eq:qubo-step3`). -/
theorem qubo_minimizer_iff_isVectorLPMinimizer {n : ℕ} (x nvec : Fin n → ℝ)
    (lamR lamC M : ℝ) (hM : 0 ≤ M)
    (hnvec : ∀ i, 0 ≤ nvec i ∧ nvec i ≤ M)
    (hR : M * l1Norm x < 2 * lamR) (hC : M * l1Norm x < 2 * lamC)
    (z : Fin (n * n) → ℝ) :
    IsQuboMinimizer (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z ↔
      IsVectorLPMinimizer x nvec z := by
  rw [qubo_minimizer_iff_monovary x nvec lamR lamC M hM hnvec hR hC,
    isVectorLPMinimizer_iff_monovary]

/-- Existence of a global minimizer for the reordering QUBO (`eq:qubo-step4`). -/
theorem exists_qubo_minimizer {n : ℕ} (x nvec : Fin n → ℝ)
    (lamR lamC M : ℝ) (hM : 0 ≤ M)
    (hnvec : ∀ i, 0 ≤ nvec i ∧ nvec i ≤ M)
    (hR : M * l1Norm x < 2 * lamR) (hC : M * l1Norm x < 2 * lamC) :
    ∃ z : Fin (n * n) → ℝ,
      IsQuboMinimizer (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z := by
  obtain ⟨σ, hσ⟩ := exists_perm_monovary x nvec
  refine ⟨vecMat (σ.permMatrix ℝ), ?_⟩
  rw [qubo_minimizer_iff_monovary x nvec lamR lamC M hM hnvec hR hC, matVec_vecMat]
  exact ⟨⟨σ, rfl⟩, by rwa [permMatrix_mulVec]⟩

/-- **Sorting QUBO characterization (`main.tex:234–245`, `eq:qubo-step4`)**:
With `n = [1, …, n]ᵀ` and `n * ‖x‖₁ < 2 λ_r, 2 λ_c`, `z` minimizes the sorting QUBO iff
`P = mat(z)` is a permutation matrix such that `P x` is sorted in ascending order. -/
theorem sorting_qubo_minimizer_iff_monotone {n : ℕ} (x : Fin n → ℝ) (lamR lamC : ℝ)
    (hR : (n : ℝ) * l1Norm x < 2 * lamR) (hC : (n : ℝ) * l1Norm x < 2 * lamC)
    (z : Fin (n * n) → ℝ) :
    IsQuboMinimizer (quboMatR n lamR lamC) (quboVecR x (sortWeights n) lamR lamC) z ↔
      Matrix.IsPermutationMatrix (matVec z) ∧ Monotone (matVec z *ᵥ x) := by
  have hbounds : ∀ i : Fin n, 0 ≤ sortWeights n i ∧ sortWeights n i ≤ (n : ℝ) := by
    intro i
    rw [sortWeights_apply]
    constructor
    · positivity
    · have hi : i.val + 1 ≤ n := i.isLt
      exact_mod_cast hi
  rw [qubo_minimizer_iff_monovary x (sortWeights n) lamR lamC n (Nat.cast_nonneg n) hbounds hR hC,
    monovary_sortWeights_iff_monotone]

/-! ### Section 4.1–4.2: `L¹`-Normalization and `λ_r = λ_c = n` -/

/-- `l1Norm x > 0` whenever `x ≠ 0`. -/
theorem l1Norm_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < l1Norm x := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨i, hi⟩ := hex
  rw [l1Norm_eq_sum]
  exact lt_of_lt_of_le (abs_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i))

/-- Every nonzero vector normalizes to unit `L¹` norm (`main.tex:365`, `eq:normalization`). -/
theorem l1Norm_l1Normalize {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    l1Norm (l1Normalize x) = 1 := by
  have hpos : 0 < l1Norm x := l1Norm_pos_of_ne_zero hx
  have hne : l1Norm x ≠ 0 := ne_of_gt hpos
  rw [l1Norm_eq_sum]
  calc
    ∑ i, |l1Normalize x i| = ∑ i, |x i| / l1Norm x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [l1Normalize_apply, abs_div, abs_of_pos hpos]
    _ = (∑ i, |x i|) / l1Norm x := (Finset.sum_div _ _ _).symm
    _ = l1Norm x / l1Norm x := by rw [l1Norm_eq_sum]
    _ = 1 := div_self hne

/-- `l1Normalize x` is bounded in `L¹` norm by `1` for all `x` (including `x = 0`). -/
theorem l1Norm_l1Normalize_le_one {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l1Norm (l1Normalize x) ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    have h0 : l1Norm (0 : ι → ℝ) = 0 := by simp [l1Norm_eq_sum]
    have hnorm0 : l1Normalize (0 : ι → ℝ) = 0 := by
      ext i; simp [l1Normalize_apply, h0]
    rw [hnorm0, h0]
    norm_num
  · rw [l1Norm_l1Normalize hx]

/-- `L¹`-normalization of a nonzero vector preserves `Monovary` under every permutation matrix. -/
theorem monovary_l1Normalize_iff {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0)
    (nvec : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Monovary (P *ᵥ l1Normalize x) nvec ↔ Monovary (P *ᵥ x) nvec := by
  have hpos : 0 < l1Norm x := l1Norm_pos_of_ne_zero hx
  have hscale : P *ᵥ l1Normalize x = (l1Norm x)⁻¹ • (P *ᵥ x) := by
    have hx' : l1Normalize x = (l1Norm x)⁻¹ • x := by
      ext i; rw [l1Normalize_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hx', mulVec_smul]
  rw [hscale]
  have hinv_pos : 0 < (l1Norm x)⁻¹ := inv_pos.mpr hpos
  constructor
  · intro h i j hij
    have hle := h hij
    simp only [Pi.smul_apply, smul_eq_mul] at hle
    exact le_of_mul_le_mul_left hle hinv_pos
  · intro h i j hij
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h hij) (le_of_lt hinv_pos)

/-- **Section 4.1–4.2 Main Parameterization Theorem (`main.tex:362–378`, `eq:normalization`,
`eq:parameters`)**:
For any `n ≥ 1`, any nonzero `x ∈ ℝ^n`, and any program vector `nvec` with `0 ≤ nvec_i ≤ n`,
setting `x' = l1Normalize x` and `λ_r = λ_c = n` yields an exact QUBO whose global minimizers
over `{0, 1}^{n²}` are precisely the vectorized permutation matrices `vec(P)` such that
`Monovary (P *ᵥ x) nvec`. -/
theorem normalized_qubo_exact {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : x ≠ 0)
    (nvec : Fin n → ℝ) (hnvec : ∀ i, 0 ≤ nvec i ∧ nvec i ≤ (n : ℝ))
    (z : Fin (n * n) → ℝ) :
    IsQuboMinimizer (quboMatR n n n) (quboVecR (l1Normalize x) nvec n n) z ↔
      Matrix.IsPermutationMatrix (matVec z) ∧ Monovary (matVec z *ᵥ x) nvec := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbound : (n : ℝ) * l1Norm (l1Normalize x) < 2 * (n : ℝ) := by
    rw [l1Norm_l1Normalize hx]; linarith
  rw [qubo_minimizer_iff_monovary (l1Normalize x) nvec n n n (le_of_lt hnpos) hnvec hbound hbound,
    monovary_l1Normalize_iff hx]

/-- Specialization of `normalized_qubo_exact` to ascending sorting (`n = [1, …, n]ᵀ`). -/
theorem normalized_sorting_qubo_exact {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : x ≠ 0)
    (z : Fin (n * n) → ℝ) :
    IsQuboMinimizer (quboMatR n n n) (quboVecR (l1Normalize x) (sortWeights n) n n) z ↔
      Matrix.IsPermutationMatrix (matVec z) ∧ Monotone (matVec z *ᵥ x) := by
  have hbounds : ∀ i : Fin n, 0 ≤ sortWeights n i ∧ sortWeights n i ≤ (n : ℝ) := by
    intro i
    rw [sortWeights_apply]
    constructor
    · positivity
    · have hi : i.val + 1 ≤ n := i.isLt
      exact_mod_cast hi
  rw [normalized_qubo_exact hn hx (sortWeights n) hbounds, monovary_sortWeights_iff_monotone]

/-! ### Formalization Note 1: Counterexample to `P = mat(z_*)ᵀ` (`main.tex:210, 245, 431`) -/

/-- Counterexample showing that under the column-stacking convention of Section 1.1 and
Appendix Lemma 1 (`vecMat`/`matVec`), taking the transposed matricization `P = (matVec z_*)ᵀ`
as written in `main.tex:210, 245, 431` fails to sort `x = [2, 3, 1]ᵀ`, whereas `matVec z_*`
correctly sorts `x` into `[1, 2, 3]ᵀ`. -/
theorem transpose_matricization_not_monotone_counterexample :
    ∃ (x : Fin 3 → ℝ) (z : Fin (3 * 3) → ℝ),
      x ≠ 0 ∧
      IsQuboMinimizer (quboMatR 3 3 3) (quboVecR (l1Normalize x) (sortWeights 3) 3 3) z ∧
      IsVectorLPMinimizer x (sortWeights 3) z ∧
      Monotone (matVec z *ᵥ x) ∧
      ¬ Monotone ((matVec z)ᵀ *ᵥ x) := by
  let x : Fin 3 → ℝ := ![2, 3, 1]
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  let P : Matrix (Fin 3) (Fin 3) ℝ := σ.permMatrix ℝ
  let z : Fin (3 * 3) → ℝ := vecMat P
  have hx : x ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [x] at h0
  have hP_perm : Matrix.IsPermutationMatrix P := ⟨σ, rfl⟩
  have hPx : P *ᵥ x = ![1, 2, 3] := by
    ext i
    rw [permMatrix_mulVec]
    fin_cases i <;> simp [x, σ]
  have hmono : Monotone (matVec z *ᵥ x) := by
    rw [matVec_vecMat, hPx]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hqubo :
      IsQuboMinimizer (quboMatR 3 3 3) (quboVecR (l1Normalize x) (sortWeights 3) 3 3) z := by
    have h := (normalized_sorting_qubo_exact (by omega : 0 < 3) hx z).mpr
      ⟨by rwa [matVec_vecMat], hmono⟩
    simpa using h
  have hvecLP : IsVectorLPMinimizer x (sortWeights 3) z := by
    rw [isVectorLPMinimizer_iff_monovary, matVec_vecMat, monovary_sortWeights_iff_monotone]
    exact ⟨hP_perm, by rwa [matVec_vecMat] at hmono⟩
  have hnot_mono : ¬ Monotone ((matVec z)ᵀ *ᵥ x) := by
    intro h
    have h01 : ((matVec z)ᵀ *ᵥ x) 0 ≤ ((matVec z)ᵀ *ᵥ x) 1 := h (by decide : (0 : Fin 3) ≤ 1)
    have hPT : Pᵀ = (σ⁻¹ : Equiv.Perm (Fin 3)).permMatrix ℝ := by
      ext i j
      simp only [P, transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
      by_cases h1 : σ j = i
      · have h2 : σ⁻¹ i = j := by rw [← h1]; simp
        simp [h1, h2]
      · have h2 : σ.symm i ≠ j := fun hc ↦ h1 (by rw [← hc]; simp)
        simp [h1, h2]
    have hval0 : ((matVec z)ᵀ *ᵥ x) 0 = 3 := by
      rw [matVec_vecMat, hPT, permMatrix_mulVec]
      simp [x, σ]
    have hval1 : ((matVec z)ᵀ *ᵥ x) 1 = 1 := by
      rw [matVec_vecMat, hPT, permMatrix_mulVec]
      simp [x, σ]
    linarith
  exact ⟨x, z, hx, hqubo, hvecLP, hmono, hnot_mono⟩

end Papers.arxiv_2203_08815
