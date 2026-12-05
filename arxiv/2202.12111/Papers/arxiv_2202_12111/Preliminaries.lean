module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paskal Piperkov, Iliya Bouyukliev, Stefka
   Bouyuklieva, "An Algorithm for Computing the Covering Radius of a Linear Code Based on
   Vilenkin-Chrestenson Transform", arXiv:2202.12111 (v1), https://arxiv.org/abs/2202.12111.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.DirectSum
public import TauCeti.InformationTheory.Coding.Reindex
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Preliminaries for Covering Radius via Parity-Check Matrices and Zero-Coordinate Padding

Formalizes the coding-theoretic preliminaries of Piperkov, Bouyukliev, and Bouyuklieva
(`arXiv:2202.12111v1`) under standard Lean axioms, reusing the linear-code, parity-check,
covering-radius, coset-weight, direct-sum, reindexing, weight-distribution, and full-length APIs.

## Main declarations

* `Papers.arxiv_2202_12111.isLinearCombCols`: representation of a syndrome vector as a linear
  combination of at most `j` columns of a matrix `H`, together with `isLinearCombCols_def`,
  `isLinearCombCols_iff_exists_finset`, `isLinearCombCols_iff_exists_hammingNorm_le`,
  `isLinearCombCols_zero`, and `isLinearCombCols_mono`.
* `Papers.arxiv_2202_12111.surjective_mulVecLin_of_linearIndependent_row`,
  `Papers.arxiv_2202_12111.linearIndependent_row_of_rank_eq`,
  `Papers.arxiv_2202_12111.isParityCheckMatrix_rank_eq`, and
  `Papers.arxiv_2202_12111.surjective_mulVecLin_of_isParityCheckMatrix_card_eq`: rank, row
  independence, and surjectivity of the syndrome map for parity-check matrices.
* `Papers.arxiv_2202_12111.IsParityCheckMatrix.coveringRadius_le_iff_isLinearCombCols`,
  `Papers.arxiv_2202_12111.IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols`,
  `Papers.arxiv_2202_12111.IsParityCheckMatrix.coveringRadius_eq_sInf_isLinearCombCols`,
  `Papers.arxiv_2202_12111.IsParityCheckMatrix.exists_not_isLinearCombCols_of_lt`,
  and `Papers.arxiv_2202_12111.IsParityCheckMatrix.exists_requires_coveringRadius_cols`:
  covering-radius characterization in terms of parity-check column combinations.
* `Papers.arxiv_2202_12111.eq_zero_of_mem_of_isCosetLeader` and
  `Papers.arxiv_2202_12111.IsGeneratorMatrix.isFullLength_iff_forall_col_ne_zero`: uniqueness of
  zero as coset leader in the code and zero-column characterization of full-length codes.
* `Papers.arxiv_2202_12111.coveringRadius_reindex`,
  `Papers.arxiv_2202_12111.coveringRadius_bot`,
  `Papers.arxiv_2202_12111.coveringRadius_directSum`: invariance under reindexing and additivity
  of covering radius on direct sums.
* `Papers.arxiv_2202_12111.zeroPadCode`, `Papers.arxiv_2202_12111.zeroPadCode_def`,
  `Papers.arxiv_2202_12111.mem_zeroPadCode`, `Papers.arxiv_2202_12111.finrank_zeroPadCode`,
  `Papers.arxiv_2202_12111.weightDistribution_zeroPadCode`,
  `Papers.arxiv_2202_12111.coveringRadius_zeroPadCode`, and
  `Papers.arxiv_2202_12111.zeroPadCode_parameters_of_isFullLength`: zero-coordinate padding of
  linear codes and preservation of dimension, weight distribution, and shifted covering radius.

## Source correspondence

* `main.tex`, Section "Preliminaries", Subsection "Linear codes"
  (lines 115--137):
  * Uniqueness of `0` as coset leader of `C`: `eq_zero_of_mem_of_isCosetLeader`.
  * Row independence and surjectivity of an `(n - k) × n` parity-check matrix:
    `isParityCheckMatrix_rank_eq`, `linearIndependent_row_of_rank_eq`,
    `IsParityCheckMatrix.linearIndependent_row_of_card_eq`,
    `surjective_mulVecLin_of_isParityCheckMatrix_card_eq`,
    `surjective_mulVecLin_of_linearIndependent_row`.
  * Syndrome-column characterization of covering radius (Huffman--Pless):
    `isLinearCombCols`, `IsParityCheckMatrix.coveringRadius_le_iff_isLinearCombCols`,
    `IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols`,
    `IsParityCheckMatrix.coveringRadius_eq_sInf_isLinearCombCols`,
    `IsParityCheckMatrix.exists_not_isLinearCombCols_of_lt`,
    `IsParityCheckMatrix.exists_requires_coveringRadius_cols`.
  * Full-length codes and zero-coordinate padding:
    `IsGeneratorMatrix.isFullLength_iff_forall_col_ne_zero`, `zeroPadCode`,
    `finrank_zeroPadCode`, `weightDistribution_zeroPadCode`, `coveringRadius_zeroPadCode`,
    `zeroPadCode_parameters_of_isFullLength`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_12111

open Finset Matrix TauCeti
open TauCeti.LinearCode (IsCosetLeader IsFullLength IsGeneratorMatrix IsParityCheckMatrix
  cosetWeight cosetWeight_mk_eq_hammingDistInf isCosetLeader_iff isGeneratorMatrix_iff_forall
  isParityCheckMatrix_def isParityCheckMatrix_iff_mem)

/-! ### Linear combinations of parity-check columns and covering radius -/

section ParityCheckCoveringRadius

/-- A vector `y : ρ → F` is a linear combination of at most `j` columns of `H` when there is a
finset `S` of column indices of cardinality at most `j` and scalar coefficients `a : ι → F` with
`∑ i ∈ S, a i • H.col i = y`. -/
def isLinearCombCols {F ρ ι : Type*} [Field F] (H : Matrix ρ ι F) (j : ℕ) (y : ρ → F) : Prop :=
  ∃ S : Finset ι, S.card ≤ j ∧ ∃ a : ι → F, ∑ i ∈ S, a i • H.col i = y

/-- Definitional expansion of `isLinearCombCols`. -/
theorem isLinearCombCols_def {F ρ ι : Type*} [Field F] (H : Matrix ρ ι F) (j : ℕ) (y : ρ → F) :
    isLinearCombCols H j y =
      ∃ S : Finset ι, S.card ≤ j ∧ ∃ a : ι → F, ∑ i ∈ S, a i • H.col i = y := by
  rfl

/-- Equivalence between `isLinearCombCols` and indexing coefficients over a subtype `S`. -/
theorem isLinearCombCols_iff_exists_finset {F ρ ι : Type*} [Field F] (H : Matrix ρ ι F) (j : ℕ)
    (y : ρ → F) :
    isLinearCombCols H j y ↔
      ∃ S : Finset ι, S.card ≤ j ∧ ∃ coeff : S → F, ∑ i : S, coeff i • H.col i.1 = y := by
  classical
  constructor
  · rintro ⟨S, hS, a, ha⟩
    refine ⟨S, hS, fun i ↦ a i.1, ?_⟩
    rw [Finset.sum_coe_sort S (fun i ↦ a i • H.col i)]
    exact ha
  · rintro ⟨S, hS, coeff, hcoeff⟩
    refine ⟨S, hS, fun i ↦ if hi : i ∈ S then coeff ⟨i, hi⟩ else 0, ?_⟩
    rw [← hcoeff, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.2]

private theorem mulVec_eq_sum_smul_col {F ρ ι : Type*} [Field F] [Fintype ι] (H : Matrix ρ ι F)
    (w : ι → F) : H *ᵥ w = ∑ i : ι, w i • H.col i := by
  ext r
  simp [Matrix.mulVec_apply, dotProduct, mul_comm]

/-- A vector `y : ρ → F` is a linear combination of at most `j` columns of `H` if and only if
`y = H *ᵥ w` for some word `w : ι → F` of Hamming weight at most `j`. -/
theorem isLinearCombCols_iff_exists_hammingNorm_le {F ρ ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (H : Matrix ρ ι F) (j : ℕ) (y : ρ → F) :
    isLinearCombCols H j y ↔ ∃ w : ι → F, hammingNorm w ≤ j ∧ H *ᵥ w = y := by
  classical
  constructor
  · rintro ⟨S, hS, a, ha⟩
    let w : ι → F := fun i ↦ if i ∈ S then a i else 0
    refine ⟨w, ?_, ?_⟩
    · refine (Finset.card_le_card fun i hi ↦ ?_).trans hS
      rw [Finset.mem_filter] at hi
      by_contra hiS
      exact hi.2 (by simp [w, hiS])
    · rw [mulVec_eq_sum_smul_col]
      have hsub : ∑ i ∈ S, w i • H.col i = ∑ i : ι, w i • H.col i :=
        Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by simp [w, hiS]
      refine hsub.symm.trans ((Finset.sum_congr rfl fun i hi ↦ by simp [w, hi]).trans ha)
  · rintro ⟨w, hw, rfl⟩
    let S : Finset ι := Finset.univ.filter fun i ↦ w i ≠ 0
    refine ⟨S, hw, w, ?_⟩
    rw [mulVec_eq_sum_smul_col]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    have hwi : w i = 0 := by simpa [S] using hiS
    simp [hwi]

/-- The zero syndrome is a linear combination of at most `j` columns of `H` for every `j`. -/
@[simp]
theorem isLinearCombCols_zero_right {F ρ ι : Type*} [Field F] (H : Matrix ρ ι F) (j : ℕ) :
    isLinearCombCols H j 0 :=
  ⟨∅, Nat.zero_le j, 0, by simp⟩

/-- A vector is a linear combination of `0` columns of `H` if and only if it is zero. -/
@[simp]
theorem isLinearCombCols_zero {F ρ ι : Type*} [Field F] (H : Matrix ρ ι F) (y : ρ → F) :
    isLinearCombCols H 0 y ↔ y = 0 := by
  constructor
  · rintro ⟨S, hS, a, rfl⟩
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    simp [hSe]
  · rintro rfl
    exact isLinearCombCols_zero_right H 0

/-- Monotonicity of `isLinearCombCols` in the column bound `j`. -/
theorem isLinearCombCols_mono {F ρ ι : Type*} [Field F] {H : Matrix ρ ι F} {j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) {y : ρ → F} (hy : isLinearCombCols H j₁ y) : isLinearCombCols H j₂ y :=
  let ⟨S, hS, a, ha⟩ := hy
  ⟨S, hS.trans hj, a, ha⟩

/-- A matrix with linearly independent rows induces a surjective syndrome map `H.mulVecLin`. -/
theorem surjective_mulVecLin_of_linearIndependent_row {F ρ ι : Type*} [Field F] [Fintype ι]
    {H : Matrix ρ ι F} (hH : LinearIndependent F H.row) : Function.Surjective H.mulVecLin :=
  hH.mulVec_surjective

/-- A matrix over a field whose rank equals its number of rows has linearly independent rows. -/
theorem linearIndependent_row_of_rank_eq {F ρ ι : Type*} [Field F] [Fintype ρ] [Fintype ι]
    {H : Matrix ρ ι F} (hrank : H.rank = Fintype.card ρ) : LinearIndependent F H.row := by
  rw [Matrix.rank_eq_finrank_span_row] at hrank
  exact linearIndependent_iff_card_eq_finrank_span.mpr hrank.symm

/-- A parity-check matrix of a linear code `C ≤ ι → F` has rank `|ι| - dim C`. -/
theorem isParityCheckMatrix_rank_eq {F ρ ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) :
    H.rank = Fintype.card ι - Module.finrank F C := by
  have h := H.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, ← Matrix.checkedBy_def, (isParityCheckMatrix_def C H).mp hH,
    Module.finrank_fintype_fun_eq_card] at h
  omega

/-- A parity-check matrix for `C` whose row count equals `|ι| - dim C` has linearly independent
rows. -/
theorem IsParityCheckMatrix.linearIndependent_row_of_card_eq {F ρ ι : Type*} [Field F]
    [Fintype ρ] [Fintype ι] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (hcard : Fintype.card ρ = Fintype.card ι - Module.finrank F C) :
    LinearIndependent F H.row :=
  linearIndependent_row_of_rank_eq ((isParityCheckMatrix_rank_eq hH).trans hcard.symm)

/-- Specialization of row independence to an `(n - dim C) × n` parity-check matrix on `Fin`. -/
theorem IsParityCheckMatrix.linearIndependent_row_of_fin_eq {F : Type*} [Field F] {s n : ℕ}
    {C : LinearCode F (Fin n)} {H : Matrix (Fin s) (Fin n) F} (hH : C.IsParityCheckMatrix H)
    (hs : s = n - Module.finrank F C) : LinearIndependent F H.row :=
  IsParityCheckMatrix.linearIndependent_row_of_card_eq hH (by simpa using hs)

/-- A parity-check matrix for `C` whose row count equals `|ι| - dim C` has surjective syndrome map
`H.mulVecLin`. -/
theorem surjective_mulVecLin_of_isParityCheckMatrix_card_eq {F ρ ι : Type*} [Field F]
    [Fintype ρ] [Fintype ι] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (hcard : Fintype.card ρ = Fintype.card ι - Module.finrank F C) :
    Function.Surjective H.mulVecLin :=
  Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    ((isParityCheckMatrix_rank_eq hH).trans hcard.symm)

/-- The coset weight corresponding to a syndrome `y ∈ LinearMap.range H.mulVecLin` is at most `s`
if and only if `y` is a linear combination of at most `s` columns of `H`. -/
theorem IsParityCheckMatrix.cosetWeight_syndromeQuotientEquiv_symm_le_iff {F ρ ι : Type*}
    [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (y : LinearMap.range H.mulVecLin) (s : ℕ) :
    cosetWeight C (hH.syndromeQuotientEquiv.symm y) ≤ s ↔ isLinearCombCols H s y.1 := by
  obtain ⟨x, hx⟩ := y.2
  have hy : y = ⟨H *ᵥ x, LinearMap.mem_range_self H.mulVecLin x⟩ :=
    Subtype.ext (by simpa [Matrix.mulVecLin_apply] using hx.symm)
  rw [hy, TauCeti.LinearCode.IsParityCheckMatrix.syndromeQuotientEquiv_symm_apply,
    cosetWeight_mk_eq_hammingDistInf, hammingDistInf_le_iff ⟨0, C.zero_mem⟩,
    isLinearCombCols_iff_exists_hammingNorm_le]
  constructor
  · rintro ⟨c, hc, hdist⟩
    refine ⟨x - c, ?_, ?_⟩
    · simpa [hammingDist_eq_hammingNorm_sub] using hdist
    · rw [Matrix.mulVec_sub, (isParityCheckMatrix_iff_mem.mp hH c).mp hc, sub_zero]
  · rintro ⟨w, hw, hwy⟩
    refine ⟨x - w, (isParityCheckMatrix_iff_mem.mp hH (x - w)).mpr ?_, ?_⟩
    · rw [Matrix.mulVec_sub, hwy]
      exact sub_self _
    · simpa [hammingDist_eq_hammingNorm_sub] using hw

/-- Covering radius bound via parity-check column combinations over the syndrome range:
`coveringRadius C ≤ s` if and only if every syndrome in `LinearMap.range H.mulVecLin` is a linear
combination of at most `s` columns of `H`. -/
theorem IsParityCheckMatrix.coveringRadius_le_iff_isLinearCombCols {F ρ ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) {s : ℕ} :
    coveringRadius (C : Set (ι → F)) ≤ s ↔
      ∀ y ∈ LinearMap.range H.mulVecLin, isLinearCombCols H s y := by
  rw [coveringRadius_le_iff ⟨0, C.zero_mem⟩]
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨c, hc, hx⟩ := h x
    rw [isLinearCombCols_iff_exists_hammingNorm_le]
    refine ⟨x - c, ?_, ?_⟩
    · simpa [hammingDist_comm c x, hammingDist_eq_hammingNorm_sub] using mem_hammingBall.mp hx
    · rw [Matrix.mulVec_sub, (isParityCheckMatrix_iff_mem.mp hH c).mp hc, sub_zero]
      rfl
  · intro h x
    obtain ⟨w, hw, hwx⟩ := (isLinearCombCols_iff_exists_hammingNorm_le H s (H *ᵥ x)).mp
      (h (H *ᵥ x) (LinearMap.mem_range_self H.mulVecLin x))
    refine ⟨x - w, (isParityCheckMatrix_iff_mem.mp hH (x - w)).mpr ?_, ?_⟩
    · rw [Matrix.mulVec_sub, hwx, sub_self]
    · rw [mem_hammingBall, hammingDist_comm, hammingDist_eq_hammingNorm_sub]
      simpa using hw

/-- Covering radius bound via parity-check column combinations when the syndrome map `H.mulVecLin`
is surjective: `coveringRadius C ≤ s` if and only if every vector `y : ρ → F` is a linear
combination of at most `s` columns of `H`. -/
theorem IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols {F ρ ι : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) {s : ℕ} :
    coveringRadius (C : Set (ι → F)) ≤ s ↔ ∀ y : ρ → F, isLinearCombCols H s y := by
  rw [IsParityCheckMatrix.coveringRadius_le_iff_isLinearCombCols hH]
  refine ⟨fun h y ↦ h y (hsurj y), fun h y _ ↦ h y⟩

/-- Characterization of the covering radius of a linear code as the least `j : ℕ` such that every
nonzero syndrome `y : ρ → F` is a linear combination of at most `j` columns of a full-row-rank
parity-check matrix `H`. -/
theorem IsParityCheckMatrix.coveringRadius_eq_sInf_isLinearCombCols {F ρ ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ y : ρ → F, y ≠ 0 → isLinearCombCols H j y} := by
  have hmem : ∀ j : ℕ,
      coveringRadius (C : Set (ι → F)) ≤ j ↔
        j ∈ {j : ℕ | ∀ y : ρ → F, y ≠ 0 → isLinearCombCols H j y} := by
    intro j
    rw [IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols hH hsurj]
    refine ⟨fun h y _ ↦ h y, fun h y ↦ ?_⟩
    by_cases hy : y = 0
    · subst hy
      exact isLinearCombCols_zero_right H j
    · exact h y hy
  exact le_antisymm
    (le_csInf ⟨coveringRadius (C : Set (ι → F)), (hmem _).mp le_rfl⟩ fun j hj ↦ (hmem j).mpr hj)
    (Nat.sInf_le ((hmem _).mp le_rfl))

/-- Covering radius bound via parity-check column combinations when the rows of `H` are linearly
independent. -/
theorem IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols_of_linearIndependent
    {F ρ ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row)
    {s : ℕ} :
    coveringRadius (C : Set (ι → F)) ≤ s ↔ ∀ y : ρ → F, isLinearCombCols H s y :=
  IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols hH
    (surjective_mulVecLin_of_linearIndependent_row hli)

/-- Characterization of the covering radius as the least `j : ℕ` such that every nonzero
syndrome is a linear combination of at most `j` columns of a parity-check matrix `H` with linearly
independent rows. -/
theorem IsParityCheckMatrix.coveringRadius_eq_sInf_isLinearCombCols_of_linearIndependent
    {F ρ ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ y : ρ → F, y ≠ 0 → isLinearCombCols H j y} :=
  IsParityCheckMatrix.coveringRadius_eq_sInf_isLinearCombCols hH
    (surjective_mulVecLin_of_linearIndependent_row hli)

/-- Any threshold strictly below the covering radius fails on some nonzero syndrome. -/
theorem IsParityCheckMatrix.exists_not_isLinearCombCols_of_lt {F ρ ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) {j : ℕ}
    (hj : j < coveringRadius (C : Set (ι → F))) :
    ∃ y : ρ → F, y ≠ 0 ∧ ¬ isLinearCombCols H j y := by
  by_contra hnot
  push Not at hnot
  have hle : coveringRadius (C : Set (ι → F)) ≤ j :=
    (IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols hH hsurj).mpr fun y ↦ by
      by_cases hy : y = 0
      · subst hy
        exact isLinearCombCols_zero_right H j
      · exact hnot y hy
  exact hj.not_ge hle

/-- When the syndrome space `ρ → F` is nonempty and `H.mulVecLin` is surjective, the covering
radius of `C` is strictly positive. -/
theorem IsParityCheckMatrix.coveringRadius_pos_of_nonempty {F ρ ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Nonempty ρ] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    0 < coveringRadius (C : Set (ι → F)) := by
  classical
  by_contra hzero
  have hcov : coveringRadius (C : Set (ι → F)) ≤ 0 := Nat.le_zero.mpr (by omega)
  obtain ⟨r₀⟩ := ‹Nonempty ρ›
  have hy := (IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols hH hsurj).mp hcov
    (Pi.single r₀ (1 : F))
  rw [isLinearCombCols_zero] at hy
  exact (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun hy r₀)

/-- When the syndrome space is nonempty, some nonzero syndrome requires `coveringRadius C`
columns of `H`. -/
theorem IsParityCheckMatrix.exists_requires_coveringRadius_cols {F ρ ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] [Nonempty ρ] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    ∃ y : ρ → F, y ≠ 0 ∧
      isLinearCombCols H (coveringRadius (C : Set (ι → F))) y ∧
      ¬ isLinearCombCols H (coveringRadius (C : Set (ι → F)) - 1) y := by
  have hpos := IsParityCheckMatrix.coveringRadius_pos_of_nonempty hH hsurj
  obtain ⟨y, hy0, hnot⟩ :=
    IsParityCheckMatrix.exists_not_isLinearCombCols_of_lt hH hsurj
      (Nat.sub_lt hpos Nat.zero_lt_one)
  refine ⟨y, hy0, ?_, hnot⟩
  exact (IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols hH hsurj).mp le_rfl y

/-- The zero codeword is the unique coset leader belonging to `C`. -/
theorem eq_zero_of_mem_of_isCosetLeader {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {c : ι → F} (hc : c ∈ C) (hlead : IsCosetLeader C c) : c = 0 := by
  have hle : hammingNorm c ≤ hammingNorm (c + (-c)) :=
    (isCosetLeader_iff.mp hlead) (-c) (C.neg_mem hc)
  rw [add_neg_cancel, hammingNorm_zero] at hle
  exact hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero hle)

/-- A linear code `C` has full length if and only if any generator matrix `G` of `C` has no zero
column. -/
theorem IsGeneratorMatrix.isFullLength_iff_forall_col_ne_zero {F ρ ι : Type*} [Field F]
    [Fintype ρ] {C : LinearCode F ι} {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) :
    C.IsFullLength ↔ ∀ i : ι, G.col i ≠ 0 := by
  rw [TauCeti.LinearCode.isFullLength_iff]
  constructor
  · intro hfull i hcol
    obtain ⟨c, hc, hci⟩ := hfull i
    obtain ⟨a, rfl⟩ := (isGeneratorMatrix_iff_forall.mp hG).1 c hc
    have hsum : (a ᵥ* G) i = 0 := by
      simp only [Matrix.vecMul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hri : G r i = 0 := congrFun hcol r
      simp [hri]
    exact hci hsum
  · intro hcol i
    have hne : ∃ r : ρ, G r i ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hcol i (funext hnot)
    obtain ⟨r, hri⟩ := hne
    have hmem : G.row r ∈ C := by
      rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
      exact Matrix.row_mem_generatedBy G r
    exact ⟨G.row r, hmem, hri⟩

end ParityCheckCoveringRadius

/-! ### Covering radius invariance, direct sums, and zero-coordinate padding -/

section ZeroPadCode

/-- Coordinate reindexing preserves the covering radius of a linear code. -/
theorem coveringRadius_reindex {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    coveringRadius (TauCeti.reindex C e : Set (κ → F)) = coveringRadius (C : Set (ι → F)) := by
  refine le_antisymm ?_ ?_
  · rw [coveringRadius_le_iff ⟨0, (TauCeti.reindex C e).zero_mem⟩]
    intro y
    obtain ⟨c, hcC, hcb⟩ := (coveringRadius_le_iff ⟨0, C.zero_mem⟩).mp le_rfl (y ∘ e.symm)
    refine ⟨c ∘ e, mem_reindex.mpr ⟨c, hcC, fun _ ↦ rfl⟩, mem_hammingBall.mpr ?_⟩
    have hdist : hammingDist (c ∘ e) y = hammingDist c (y ∘ e.symm) := by
      simpa [Function.comp_def] using Equiv.hammingDist_comp e c (y ∘ e.symm)
    exact hdist ▸ mem_hammingBall.mp hcb
  · rw [coveringRadius_le_iff ⟨0, C.zero_mem⟩]
    intro x
    obtain ⟨c', hc', hcb⟩ :=
      (coveringRadius_le_iff ⟨0, (TauCeti.reindex C e).zero_mem⟩).mp le_rfl (x ∘ e)
    obtain ⟨c, hcC, hce⟩ := mem_reindex.mp hc'
    refine ⟨c, hcC, mem_hammingBall.mpr ?_⟩
    have hceq : c' = c ∘ e := funext fun j ↦ (hce j).symm
    rw [mem_hammingBall, hceq, Equiv.hammingDist_comp] at hcb
    exact hcb

/-- The zero code of length `|ι|` has covering radius `|ι|`. -/
theorem coveringRadius_bot {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] :
    coveringRadius ((⊥ : LinearCode F ι) : Set (ι → F)) = Fintype.card ι := by
  refine le_antisymm (coveringRadius_le_card _) ?_
  have hle : hammingDistInf (Function.const ι (1 : F)) ((⊥ : LinearCode F ι) : Set (ι → F)) ≤
      coveringRadius ((⊥ : LinearCode F ι) : Set (ι → F)) :=
    hammingDistInf_le_coveringRadius ⟨0, (⊥ : LinearCode F ι).zero_mem⟩ _
  obtain ⟨c, hc, hdist⟩ :=
    exists_mem_hammingDist_eq_hammingDistInf (Function.const ι (1 : F))
      ⟨0, (⊥ : LinearCode F ι).zero_mem⟩
  rw [SetLike.mem_coe, Submodule.mem_bot] at hc
  subst hc
  rw [← hdist, hammingDist_zero_right, hammingNorm_const, ite_eq_right (by simp)] at hle
  exact hle

/-- The covering radius of a direct sum of two linear codes is the sum of their covering
radii. -/
theorem coveringRadius_directSum {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C : LinearCode F ι) (D : LinearCode F κ) :
    coveringRadius (Submodule.directSum C D : Set (ι ⊕ κ → F)) =
      coveringRadius (C : Set (ι → F)) + coveringRadius (D : Set (κ → F)) := by
  refine le_antisymm ?_ ?_
  · rw [coveringRadius_le_iff ⟨0, (Submodule.directSum C D).zero_mem⟩]
    intro y
    obtain ⟨c₁, hc₁, hb₁⟩ := (coveringRadius_le_iff ⟨0, C.zero_mem⟩).mp le_rfl (y ∘ Sum.inl)
    obtain ⟨c₂, hc₂, hb₂⟩ := (coveringRadius_le_iff ⟨0, D.zero_mem⟩).mp le_rfl (y ∘ Sum.inr)
    refine ⟨Sum.elim c₁ c₂, Submodule.mem_directSum_iff.mpr ⟨hc₁, hc₂⟩, mem_hammingBall.mpr ?_⟩
    rw [← Sum.elim_comp_inl_inr y, hammingDist_sumElim]
    exact Nat.add_le_add (mem_hammingBall.mp hb₁) (mem_hammingBall.mp hb₂)
  · set r : ℕ := coveringRadius (Submodule.directSum C D : Set (ι ⊕ κ → F))
    have hpair : ∀ (y₁ : ι → F) (y₂ : κ → F),
        hammingDistInf y₁ (C : Set (ι → F)) + hammingDistInf y₂ (D : Set (κ → F)) ≤ r := by
      intro y₁ y₂
      obtain ⟨c, hc, hcb⟩ :=
        (coveringRadius_le_iff ⟨0, (Submodule.directSum C D).zero_mem⟩).mp le_rfl
          (Sum.elim y₁ y₂)
      obtain ⟨hc₁, hc₂⟩ := Submodule.mem_directSum_iff.mp hc
      have hc_eq : c = Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) := (Sum.elim_comp_inl_inr c).symm
      have hdist := mem_hammingBall.mp hcb
      rw [hc_eq, hammingDist_sumElim] at hdist
      have hd₁ : hammingDistInf y₁ (C : Set (ι → F)) ≤ hammingDist (c ∘ Sum.inl) y₁ := by
        rw [hammingDist_comm]
        exact hammingDistInf_le hc₁
      have hd₂ : hammingDistInf y₂ (D : Set (κ → F)) ≤ hammingDist (c ∘ Sum.inr) y₂ := by
        rw [hammingDist_comm]
        exact hammingDistInf_le hc₂
      omega
    have hD_le_r : coveringRadius (D : Set (κ → F)) ≤ r := by
      rw [coveringRadius_le_iff ⟨0, D.zero_mem⟩]
      intro y₂
      have h0 := hpair 0 y₂
      rw [hammingDistInf_eq_zero_of_mem C.zero_mem, zero_add] at h0
      obtain ⟨c₂, hc₂, hdist⟩ := (hammingDistInf_le_iff ⟨0, D.zero_mem⟩).mp h0
      exact ⟨c₂, hc₂, mem_hammingBall.mpr (hammingDist_comm y₂ c₂ ▸ hdist)⟩
    have hC_le : coveringRadius (C : Set (ι → F)) ≤ r - coveringRadius (D : Set (κ → F)) := by
      rw [coveringRadius_le_iff ⟨0, C.zero_mem⟩]
      intro y₁
      have hy₁_le_r : hammingDistInf y₁ (C : Set (ι → F)) ≤ r := by
        have h0 := hpair y₁ 0
        rw [hammingDistInf_eq_zero_of_mem D.zero_mem, add_zero] at h0
        exact h0
      have hD_le_sub : coveringRadius (D : Set (κ → F)) ≤
          r - hammingDistInf y₁ (C : Set (ι → F)) := by
        rw [coveringRadius_le_iff ⟨0, D.zero_mem⟩]
        intro y₂
        have hp : hammingDistInf y₂ (D : Set (κ → F)) ≤
            r - hammingDistInf y₁ (C : Set (ι → F)) := by
          have := hpair y₁ y₂
          omega
        obtain ⟨c₂, hc₂, hdist⟩ := (hammingDistInf_le_iff ⟨0, D.zero_mem⟩).mp hp
        exact ⟨c₂, hc₂, mem_hammingBall.mpr (hammingDist_comm y₂ c₂ ▸ hdist)⟩
      have hle_sub : hammingDistInf y₁ (C : Set (ι → F)) ≤
          r - coveringRadius (D : Set (κ → F)) := by
        omega
      obtain ⟨c₁, hc₁, hdist⟩ := (hammingDistInf_le_iff ⟨0, C.zero_mem⟩).mp hle_sub
      exact ⟨c₁, hc₁, mem_hammingBall.mpr (hammingDist_comm y₁ c₁ ▸ hdist)⟩
    omega

/-- Zero-coordinate padding of a linear code `C ≤ Fin n → F` by `m` trailing zero coordinates. -/
noncomputable def zeroPadCode {F : Type*} [Field F] {n : ℕ} (C : LinearCode F (Fin n)) (m : ℕ) :
    LinearCode F (Fin (n + m)) :=
  TauCeti.reindex (Submodule.directSum C (⊥ : LinearCode F (Fin m))) finSumFinEquiv.symm

/-- Definitional expansion of `zeroPadCode`. -/
theorem zeroPadCode_def {F : Type*} [Field F] {n : ℕ} (C : LinearCode F (Fin n)) (m : ℕ) :
    zeroPadCode C m =
      TauCeti.reindex (Submodule.directSum C (⊥ : LinearCode F (Fin m))) finSumFinEquiv.symm := by
  rfl

/-- A word belongs to `zeroPadCode C m` if and only if its first `n` coordinates lie in `C` and
its last `m` coordinates vanish. -/
@[simp]
theorem mem_zeroPadCode {F : Type*} [Field F] {n m : ℕ} {C : LinearCode F (Fin n)}
    {y : Fin (n + m) → F} :
    y ∈ zeroPadCode C m ↔
      (fun i : Fin n ↦ y (Fin.castAdd m i)) ∈ C ∧ ∀ j : Fin m, y (Fin.natAdd n j) = 0 := by
  rw [zeroPadCode_def, mem_reindex]
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨hx₁, hx₂⟩ := Submodule.mem_directSum_iff.mp hx
    rw [Submodule.mem_bot] at hx₂
    refine ⟨?_, fun j ↦ ?_⟩
    · have heq : (fun i : Fin n ↦ y (Fin.castAdd m i)) = (fun i : Fin n ↦ x (.inl i)) := by
        funext i
        simpa using (hxy (Fin.castAdd m i)).symm
      rwa [heq]
    · have h0 : x (.inr j) = 0 := congrFun hx₂ j
      simpa [h0] using (hxy (Fin.natAdd n j)).symm
  · rintro ⟨hy₁, hy₂⟩
    refine ⟨y ∘ finSumFinEquiv, Submodule.mem_directSum_iff.mpr ⟨?_, ?_⟩, fun k ↦ by simp⟩
    · simpa [Function.comp_def] using hy₁
    · rw [Submodule.mem_bot]
      funext j
      simpa [Function.comp_def] using hy₂ j

/-- Zero-coordinate padding preserves the dimension of a linear code. -/
@[simp]
theorem finrank_zeroPadCode {F : Type*} [Field F] {n : ℕ} (C : LinearCode F (Fin n)) (m : ℕ) :
    Module.finrank F (zeroPadCode C m) = Module.finrank F C := by
  rw [zeroPadCode_def, TauCeti.finrank_reindex, Submodule.finrank_directSum, finrank_bot, add_zero]

/-- Zero-coordinate padding preserves the weight distribution of a linear code. -/
theorem weightDistribution_zeroPadCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (m i : ℕ) :
    (zeroPadCode C m : Set (Fin (n + m) → F)).weightDistribution i =
      (C : Set (Fin n → F)).weightDistribution i := by
  rw [Set.weightDistribution_def, Set.weightDistribution_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun y ↦ ⟨fun k ↦ y.1 (Fin.castAdd m k), (mem_zeroPadCode.mp y.2.1).1, ?_⟩
      invFun := fun x ↦ ⟨fun k ↦ Sum.elim x.1 (0 : Fin m → F) (finSumFinEquiv.symm k),
        mem_zeroPadCode.mpr ⟨by simpa using x.2.1, fun j ↦ by simp⟩, ?_⟩
      left_inv := fun y ↦ ?_
      right_inv := fun x ↦ ?_ }
  · have hy_pad := (mem_zeroPadCode.mp y.2.1).2
    have hcomp : y.1 ∘ finSumFinEquiv =
        Sum.elim (fun k ↦ y.1 (Fin.castAdd m k)) (0 : Fin m → F) := by
      funext z
      rcases z with k | j
      · simp
      · simpa using hy_pad j
    have hwt : hammingNorm (y.1 ∘ finSumFinEquiv) = hammingNorm y.1 :=
      Equiv.hammingNorm_comp finSumFinEquiv y.1
    rw [hcomp, TauCeti.hammingNorm_sumElim, hammingNorm_zero, add_zero] at hwt
    exact hwt.trans y.2.2
  · have hcomp : (fun k ↦ Sum.elim x.1 (0 : Fin m → F) (finSumFinEquiv.symm k)) =
        (Sum.elim x.1 (0 : Fin m → F)) ∘ finSumFinEquiv.symm := rfl
    rw [hcomp, Equiv.hammingNorm_comp, TauCeti.hammingNorm_sumElim, hammingNorm_zero, add_zero]
    exact x.2.2
  · apply Subtype.ext
    funext k
    have hy_pad := (mem_zeroPadCode.mp y.2.1).2
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simp
    · simpa using (hy_pad b).symm
  · apply Subtype.ext
    funext k
    simp

/-- Zero-coordinate padding by `m` coordinates increases the covering radius by `m`. -/
theorem coveringRadius_zeroPadCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (m : ℕ) :
    coveringRadius (zeroPadCode C m : Set (Fin (n + m) → F)) =
      coveringRadius (C : Set (Fin n → F)) + m := by
  rw [zeroPadCode_def, coveringRadius_reindex, coveringRadius_directSum, coveringRadius_bot,
    Fintype.card_fin]

/-- Parameters of a zero-padded full-length linear code: length `n + m`, unchanged dimension,
unchanged weight distribution, covering radius increased by `m`, and full-length status if and
only if `m = 0`. -/
theorem zeroPadCode_parameters_of_isFullLength {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {C : LinearCode F (Fin n)} (hfull : C.IsFullLength) (m : ℕ) :
    Module.finrank F (zeroPadCode C m) = Module.finrank F C ∧
      (∀ w : ℕ,
        (zeroPadCode C m : Set (Fin (n + m) → F)).weightDistribution w =
          (C : Set (Fin n → F)).weightDistribution w) ∧
      coveringRadius (zeroPadCode C m : Set (Fin (n + m) → F)) =
        coveringRadius (C : Set (Fin n → F)) + m ∧
      ((zeroPadCode C m).IsFullLength ↔ m = 0) := by
  refine ⟨finrank_zeroPadCode C m, weightDistribution_zeroPadCode C m,
    coveringRadius_zeroPadCode C m, ?_⟩
  constructor
  · intro hpad
    rw [TauCeti.LinearCode.isFullLength_iff] at hpad
    by_contra hm
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨c, hc, hne⟩ := hpad (Fin.natAdd n ⟨0, hm_pos⟩)
    exact hne ((mem_zeroPadCode.mp hc).2 ⟨0, hm_pos⟩)
  · rintro rfl
    rw [TauCeti.LinearCode.isFullLength_iff] at hfull ⊢
    intro k
    obtain ⟨c, hc, hci⟩ := hfull k
    exact ⟨c, mem_zeroPadCode.mpr ⟨hc, fun j ↦ Fin.elim0 j⟩, hci⟩

end ZeroPadCode

end Papers.arxiv_2202_12111
