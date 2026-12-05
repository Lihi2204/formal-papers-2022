/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellison, Bertrand Jouve, Lewi Stone,
   "Switching checkerboards in (0,1)-matrices", arXiv:2212.07706,
   https://arxiv.org/abs/2212.07706, DOI: https://doi.org/10.1016/j.laa.2023.10.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07706.Defs

/-!
# Zebras, Anti-Zebras, Forbidden Sub-Matrices, and Unique Sinks

Formalization of Section 2.1 (Example 1, Claims 1–2, Theorem 2, and Corollaries 2–3) and the
Appendix proof of Theorem 2 in Ellison, Jouve, and Stone, *Switching Checkerboards*
(`arXiv:2212.07706`): the concrete $6 \times 6$ benchmark matrices, forbidden `2 × 2` sub-matrix
characterizations of zebras and anti-zebras, length-3 sub-vector exclusions for split
zebras/anti-zebras and their complements, unique sinks in `G(R, C)` via alternating-cycle left-turn
elimination and spiral reduction, universal reachability, and concrete `6 × 6` joint non-vacuity
and sharpness witnesses.

## Main declarations

* Example 1: `Papers.arxiv_2212_07706.exampleZebraA`,
  `Papers.arxiv_2212_07706.exampleAntiZebraB`,
  `Papers.arxiv_2212_07706.exampleSplitZebraA'`,
  `Papers.arxiv_2212_07706.exampleSplitAntiZebraB'`,
  `Papers.arxiv_2212_07706.example_zebra_and_antiZebra`
* Claim 1: `Papers.arxiv_2212_07706.HasZebraForbiddenH`,
  `Papers.arxiv_2212_07706.HasZebraForbiddenV`,
  `Papers.arxiv_2212_07706.HasAntiZebraForbiddenH`,
  `Papers.arxiv_2212_07706.HasAntiZebraForbiddenV`,
  `Papers.arxiv_2212_07706.HasNoFullRowCol`, `Papers.arxiv_2212_07706.HasNoEmptyRowCol`,
  `Papers.arxiv_2212_07706.IsZebra.not_hasZebraForbidden`,
  `Papers.arxiv_2212_07706.IsAntiZebra.not_hasAntiZebraForbidden`,
  `Papers.arxiv_2212_07706.isZebra_iff_not_hasZebraForbidden`,
  `Papers.arxiv_2212_07706.isAntiZebra_iff_not_hasAntiZebraForbidden`,
  `Papers.arxiv_2212_07706.exists_not_hasZebraForbidden_and_not_isZebra`
* Claim 2: `Papers.arxiv_2212_07706.HasSubRow101`,
  `Papers.arxiv_2212_07706.HasSubRow010`, `Papers.arxiv_2212_07706.HasSubCol101`,
  `Papers.arxiv_2212_07706.HasSubCol010`,
  `Papers.arxiv_2212_07706.IsHorizSplitZebra.not_hasSubVectors`,
  `Papers.arxiv_2212_07706.at_most_one_subpattern_of_split`
* Theorem 2 & Corollaries 2–3: inside `Papers.arxiv_2212_07706`,
  `reflTransGen_posSwitchStep_of_isSplit`,
  `eq_of_not_hasNegCheckerboard_of_isSplitZebra_or_isSplitAntiZebra`,
  `isSink_orientedMatrixDigraph_of_isSplitZebra_or_isSplitAntiZebra`,
  `existsUnique_isSink_orientedMatrixDigraph_of_isSplitZebra_or_isSplitAntiZebra`,
  `reflTransGen_orientedMatrixDigraph_of_isSplit`,
  `existsUnique_isSource_orientedMatrixDigraph_of_binaryComplement_isSplit`,
  `reflTransGen_orientedMatrixDigraph_of_binaryComplement_isSplit`,
  `existsUnique_isSource_orientedMatrixDigraph_of_eq_binaryComplement_isSplit`,
  `reflTransGen_posSwitchStep_of_eq_binaryComplement_isSplit`

## Source correspondence

Corresponds to `Chb_Arxiv.tex`, Section 2.1 (lines 234–350) and
Appendix Section A.1 (lines 726–838): `\label{ex:Z&A}` (Example 1, lines 234–268),
`\label{geometry}` (Claim 1, lines 273–289), `\label{no sub}` (Claim 2, lines 297–320),
`\label{th:zebra}` (Theorem 2, lines 331–333 and 726–838), Corollary 2 (lines 339–341), and
Corollary 3 (lines 343–349).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_07706

open Finset Relation Matrix

/-! ### 1. Forbidden `2 × 2` sub-matrices and Claim 1 -/

section ForbiddenSubmatrices
variable {p q : ℕ}

/-- `A` contains the horizontal forbidden zebra pattern `(0, 1; *, 0)`. -/
def HasZebraForbiddenH (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ i j : Fin p, ∃ k l : Fin q, i < j ∧ k < l ∧ A i k = 0 ∧ A i l = 1 ∧ A j l = 0

/-- `A` contains the vertical forbidden zebra pattern `(0, *; 1, 0)`. -/
def HasZebraForbiddenV (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ i j : Fin p, ∃ k l : Fin q, i < j ∧ k < l ∧ A i k = 0 ∧ A j k = 1 ∧ A j l = 0

/-- `A` contains the horizontal forbidden anti-zebra pattern `(*, 1; 1, 0)`. -/
def HasAntiZebraForbiddenH (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ i j : Fin p, ∃ k l : Fin q, i < j ∧ k < l ∧ A i l = 1 ∧ A j k = 1 ∧ A j l = 0

/-- `A` contains the vertical forbidden anti-zebra pattern `(0, 1; 1, *)`. -/
def HasAntiZebraForbiddenV (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ i j : Fin p, ∃ k l : Fin q, i < j ∧ k < l ∧ A i k = 0 ∧ A i l = 1 ∧ A j k = 1

/-- `A` has no full rows and no full columns (every row and every column contains a `0`). -/
def HasNoFullRowCol (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  (∀ i : Fin p, ∃ k : Fin q, A i k = 0) ∧ (∀ k : Fin q, ∃ i : Fin p, A i k = 0)

/-- `A` has no empty rows and no empty columns (every row and every column contains a `1`). -/
def HasNoEmptyRowCol (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  (∀ i : Fin p, ∃ k : Fin q, A i k = 1) ∧ (∀ k : Fin q, ∃ i : Fin p, A i k = 1)

lemma hasZebraForbiddenH_def (A : Matrix (Fin p) (Fin q) ℕ) : HasZebraForbiddenH A ↔
    ∃ i j : Fin p, ∃ k l : Fin q, i < j ∧ k < l ∧ A i k = 0 ∧ A i l = 1 ∧ A j l = 0 := Iff.rfl
lemma hasZebraForbiddenV_def (A : Matrix (Fin p) (Fin q) ℕ) : HasZebraForbiddenV A ↔
    ∃ i j : Fin p, ∃ k l : Fin q, i < j ∧ k < l ∧ A i k = 0 ∧ A j k = 1 ∧ A j l = 0 := Iff.rfl
lemma hasAntiZebraForbiddenH_def (A : Matrix (Fin p) (Fin q) ℕ) : HasAntiZebraForbiddenH A ↔
    ∃ i j : Fin p, ∃ k l : Fin q, i < j ∧ k < l ∧ A i l = 1 ∧ A j k = 1 ∧ A j l = 0 := Iff.rfl
lemma hasAntiZebraForbiddenV_def (A : Matrix (Fin p) (Fin q) ℕ) : HasAntiZebraForbiddenV A ↔
    ∃ i j : Fin p, ∃ k l : Fin q, i < j ∧ k < l ∧ A i k = 0 ∧ A i l = 1 ∧ A j k = 1 := Iff.rfl
lemma hasNoFullRowCol_def (A : Matrix (Fin p) (Fin q) ℕ) : HasNoFullRowCol A ↔
    (∀ i : Fin p, ∃ k : Fin q, A i k = 0) ∧ (∀ k : Fin q, ∃ i : Fin p, A i k = 0) := Iff.rfl
lemma hasNoEmptyRowCol_def (A : Matrix (Fin p) (Fin q) ℕ) : HasNoEmptyRowCol A ↔
    (∀ i : Fin p, ∃ k : Fin q, A i k = 1) ∧ (∀ k : Fin q, ∃ i : Fin p, A i k = 1) := Iff.rfl

@[simp, grind =] lemma hasZebraForbiddenH_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    HasZebraForbiddenH A ↔ ∃ i j : Fin p, ∃ k l : Fin q,
      i < j ∧ k < l ∧ A i k = 0 ∧ A i l = 1 ∧ A j l = 0 := Iff.rfl
@[simp, grind =] lemma hasZebraForbiddenV_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    HasZebraForbiddenV A ↔ ∃ i j : Fin p, ∃ k l : Fin q,
      i < j ∧ k < l ∧ A i k = 0 ∧ A j k = 1 ∧ A j l = 0 := Iff.rfl
@[simp, grind =] lemma hasAntiZebraForbiddenH_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    HasAntiZebraForbiddenH A ↔ ∃ i j : Fin p, ∃ k l : Fin q,
      i < j ∧ k < l ∧ A i l = 1 ∧ A j k = 1 ∧ A j l = 0 := Iff.rfl
@[simp, grind =] lemma hasAntiZebraForbiddenV_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    HasAntiZebraForbiddenV A ↔ ∃ i j : Fin p, ∃ k l : Fin q,
      i < j ∧ k < l ∧ A i k = 0 ∧ A i l = 1 ∧ A j k = 1 := Iff.rfl
@[simp, grind =] lemma hasNoFullRowCol_iff {A : Matrix (Fin p) (Fin q) ℕ} : HasNoFullRowCol A ↔
    (∀ i : Fin p, ∃ k : Fin q, A i k = 0) ∧ (∀ k : Fin q, ∃ i : Fin p, A i k = 0) := Iff.rfl
@[simp, grind =] lemma hasNoEmptyRowCol_iff {A : Matrix (Fin p) (Fin q) ℕ} : HasNoEmptyRowCol A ↔
    (∀ i : Fin p, ∃ k : Fin q, A i k = 1) ∧ (∀ k : Fin q, ∃ i : Fin p, A i k = 1) := Iff.rfl

@[grind =] theorem hasZebraForbiddenH_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasZebraForbiddenH Aᵀ ↔ HasZebraForbiddenV A := by
  simp only [hasZebraForbiddenH_iff, hasZebraForbiddenV_iff, transpose_apply]
  exact ⟨fun ⟨k, l, i, j, h⟩ ↦ ⟨i, j, k, l, h.2.1, h.1, h.2.2⟩,
    fun ⟨i, j, k, l, h⟩ ↦ ⟨k, l, i, j, h.2.1, h.1, h.2.2⟩⟩
@[grind =] theorem hasZebraForbiddenV_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasZebraForbiddenV Aᵀ ↔ HasZebraForbiddenH A :=
  by simpa only [transpose_transpose] using (hasZebraForbiddenH_transpose_iff Aᵀ).symm
@[grind =] theorem hasAntiZebraForbiddenH_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasAntiZebraForbiddenH Aᵀ ↔ HasAntiZebraForbiddenH A := by
  simp only [hasAntiZebraForbiddenH_iff, transpose_apply]
  exact ⟨fun ⟨k, l, i, j, hkl, hij, h1, h2, h3⟩ ↦ ⟨i, j, k, l, hij, hkl, h2, h1, h3⟩,
    fun ⟨i, j, k, l, hij, hkl, h1, h2, h3⟩ ↦ ⟨k, l, i, j, hkl, hij, h2, h1, h3⟩⟩
@[grind =] theorem hasAntiZebraForbiddenV_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasAntiZebraForbiddenV Aᵀ ↔ HasAntiZebraForbiddenV A := by
  simp only [hasAntiZebraForbiddenV_iff, transpose_apply]
  exact ⟨fun ⟨k, l, i, j, hkl, hij, h1, h2, h3⟩ ↦ ⟨i, j, k, l, hij, hkl, h1, h3, h2⟩,
    fun ⟨i, j, k, l, hij, hkl, h1, h2, h3⟩ ↦ ⟨k, l, i, j, hkl, hij, h1, h3, h2⟩⟩
@[grind =] theorem hasNoFullRowCol_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasNoFullRowCol Aᵀ ↔ HasNoFullRowCol A := by simp [hasNoFullRowCol_iff, and_comm]
@[grind =] theorem hasNoEmptyRowCol_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasNoEmptyRowCol Aᵀ ↔ HasNoEmptyRowCol A := by simp [hasNoEmptyRowCol_iff, and_comm]

private lemma sub_eq_zero_iff {A : Matrix (Fin p) (Fin q) ℕ} (hA : A.IsZeroOneValued) (i : Fin p)
    (k : Fin q) : 1 - A i k = 0 ↔ A i k = 1 := by rcases hA i k with h | h <;> simp [h]
private lemma sub_eq_one_iff {A : Matrix (Fin p) (Fin q) ℕ} (hA : A.IsZeroOneValued) (i : Fin p)
    (k : Fin q) : 1 - A i k = 1 ↔ A i k = 0 := by rcases hA i k with h | h <;> simp [h]

theorem IsZeroOneValued.hasNoFullRowCol_verticalReflection_binaryComplement_iff
    {A : Matrix (Fin p) (Fin q) ℕ} (hA : A.IsZeroOneValued) :
    HasNoFullRowCol (verticalReflection (binaryComplement A)) ↔ HasNoEmptyRowCol A := by
  simp only [hasNoFullRowCol_iff, hasNoEmptyRowCol_iff, verticalReflection_apply,
    binaryComplement_apply, sub_eq_zero_iff hA]
  exact and_congr ⟨fun h i ↦ by simpa using h i.rev, fun h i ↦ h i.rev⟩
    ⟨fun h k ↦ ⟨(h k).choose.rev, by simpa using (h k).choose_spec⟩,
     fun h k ↦ ⟨(h k).choose.rev, by simpa using (h k).choose_spec⟩⟩

theorem IsZeroOneValued.hasZebraForbiddenH_verticalReflection_binaryComplement_iff
    {A : Matrix (Fin p) (Fin q) ℕ} (hA : A.IsZeroOneValued) :
    HasZebraForbiddenH (verticalReflection (binaryComplement A)) ↔ HasAntiZebraForbiddenH A := by
  simp only [hasZebraForbiddenH_iff, hasAntiZebraForbiddenH_iff, verticalReflection_apply,
    binaryComplement_apply, sub_eq_zero_iff hA, sub_eq_one_iff hA]
  exact ⟨fun ⟨i, j, k, l, hij, hkl, h1, h2, h3⟩ ↦
      ⟨j.rev, i.rev, k, l, Fin.rev_lt_rev.mpr hij, hkl, h3, h1, h2⟩,
    fun ⟨i, j, k, l, hij, hkl, h1, h2, h3⟩ ↦ ⟨j.rev, i.rev, k, l,
      Fin.rev_lt_rev.mpr hij, hkl, by simpa using h2, by simpa using h3, by simpa using h1⟩⟩

theorem IsZeroOneValued.hasZebraForbiddenV_verticalReflection_binaryComplement_iff
    {A : Matrix (Fin p) (Fin q) ℕ} (hA : A.IsZeroOneValued) :
    HasZebraForbiddenV (verticalReflection (binaryComplement A)) ↔ HasAntiZebraForbiddenV A := by
  simp only [hasZebraForbiddenV_iff, hasAntiZebraForbiddenV_iff, verticalReflection_apply,
    binaryComplement_apply, sub_eq_zero_iff hA, sub_eq_one_iff hA]
  exact ⟨fun ⟨i, j, k, l, hij, hkl, h1, h2, h3⟩ ↦
      ⟨j.rev, i.rev, k, l, Fin.rev_lt_rev.mpr hij, hkl, h2, h3, h1⟩,
    fun ⟨i, j, k, l, hij, hkl, h1, h2, h3⟩ ↦ ⟨j.rev, i.rev, k, l,
      Fin.rev_lt_rev.mpr hij, hkl, by simpa using h3, by simpa using h1, by simpa using h2⟩⟩

lemma HasNegCheckerboard.hasZebraForbiddenH {A : Matrix (Fin p) (Fin q) ℕ} :
    HasNegCheckerboard A → HasZebraForbiddenH A := fun ⟨i, j, k, l, hn⟩ ↦
  let h := isNegCheckerboardAt_iff.mp hn; ⟨i, j, k, l, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.1⟩
lemma HasNegCheckerboard.hasZebraForbiddenV {A : Matrix (Fin p) (Fin q) ℕ} :
    HasNegCheckerboard A → HasZebraForbiddenV A := fun ⟨i, j, k, l, hn⟩ ↦
  let h := isNegCheckerboardAt_iff.mp hn; ⟨i, j, k, l, h.1, h.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩
lemma HasNegCheckerboard.hasAntiZebraForbiddenH {A : Matrix (Fin p) (Fin q) ℕ} :
    HasNegCheckerboard A → HasAntiZebraForbiddenH A := fun ⟨i, j, k, l, hn⟩ ↦
  let h := isNegCheckerboardAt_iff.mp hn
  ⟨i, j, k, l, h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩
lemma HasNegCheckerboard.hasAntiZebraForbiddenV {A : Matrix (Fin p) (Fin q) ℕ} :
    HasNegCheckerboard A → HasAntiZebraForbiddenV A := fun ⟨i, j, k, l, hn⟩ ↦
  let h := isNegCheckerboardAt_iff.mp hn
  ⟨i, j, k, l, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Every zebra avoids both `(0, 1; *, 0)` and `(0, *; 1, 0)` sub-matrices unconditionally. -/
theorem IsZebra.not_hasZebraForbidden {A : Matrix (Fin p) (Fin q) ℕ} (h : IsZebra A) :
    ¬ HasZebraForbiddenH A ∧ ¬ HasZebraForbiddenV A := by
  have hnoH {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℕ} (hX : IsZebra X) :
      ¬ HasZebraForbiddenH X := fun ⟨i, j, k, l, hij, hkl, hik, hil, hjl⟩ ↦ by
    obtain ⟨_, N, M, hN, hM, rfl⟩ := isZebra_iff.mp hX; simp only [Matrix.add_apply] at hik hil hjl
    rcases (isNested_iff.mp hN).1 i l with hNil | hNil
    · exact (isAntiNested_iff.mp hM).2.2 i j l hij ⟨by omega, by omega⟩
    · exact (isNested_iff.mp hN).2.1 i k l hkl ⟨by omega, hNil⟩
  exact ⟨hnoH h, fun hV ↦
    hnoH ((isZebra_transpose_iff A).mpr h) ((hasZebraForbiddenH_transpose_iff A).mpr hV)⟩

/-- Every anti-zebra avoids both `(*, 1; 1, 0)` and `(0, 1; 1, *)` sub-matrices unconditionally. -/
theorem IsAntiZebra.not_hasAntiZebraForbidden {A : Matrix (Fin p) (Fin q) ℕ} (h : IsAntiZebra A) :
    ¬ HasAntiZebraForbiddenH A ∧ ¬ HasAntiZebraForbiddenV A := by
  rw [isAntiZebra_iff_verticalReflection_binaryComplement] at h
  simpa only [
    IsZeroOneValued.hasZebraForbiddenH_verticalReflection_binaryComplement_iff h.1,
    IsZeroOneValued.hasZebraForbiddenV_verticalReflection_binaryComplement_iff h.1]
    using h.2.not_hasZebraForbidden

private noncomputable def upperRightOnes (A : Matrix (Fin p) (Fin q) ℕ) :
    Matrix (Fin p) (Fin q) ℕ := by
  classical exact Matrix.of fun a b ↦
    if (∀ j : Fin p, a ≤ j → ∀ l : Fin q, b ≤ l → A j l = 1) then 1 else 0

private lemma upperRightOnes_eq_one_iff (A : Matrix (Fin p) (Fin q) ℕ) (a : Fin p) (b : Fin q) :
    upperRightOnes A a b = 1 ↔ ∀ j : Fin p, a ≤ j → ∀ l : Fin q, b ≤ l → A j l = 1 := by
  classical simp [upperRightOnes]
private lemma upperRightOnes_zero_or_one (A : Matrix (Fin p) (Fin q) ℕ) (a : Fin p) (b : Fin q) :
    upperRightOnes A a b = 0 ∨ upperRightOnes A a b = 1 := by
  classical simp only [upperRightOnes, of_apply]; split_ifs <;> simp
private lemma upperRightOnes_transpose (A : Matrix (Fin p) (Fin q) ℕ) :
    upperRightOnes Aᵀ = (upperRightOnes A)ᵀ := by
  ext b a; rw [transpose_apply]
  have heq : upperRightOnes Aᵀ b a = 1 ↔ upperRightOnes A a b = 1 := by
    simp only [upperRightOnes_eq_one_iff, transpose_apply]
    exact ⟨fun h j hj l hl ↦ h l hl j hj, fun h j hj l hl ↦ h l hl j hj⟩
  rcases upperRightOnes_zero_or_one Aᵀ b a with h1 | h1 <;>
    rcases upperRightOnes_zero_or_one A a b with h2 | h2 <;> simp_all
private lemma upperRightOnes_le (A : Matrix (Fin p) (Fin q) ℕ) (a : Fin p) (b : Fin q) :
    upperRightOnes A a b ≤ A a b := by
  rcases upperRightOnes_zero_or_one A a b with h | h <;>
    [simp [h]; rw [h, (upperRightOnes_eq_one_iff A a b).mp h a le_rfl b le_rfl]]

private lemma isAntiNested_upperRightOnes (A : Matrix (Fin p) (Fin q) ℕ) :
    IsAntiNested (upperRightOnes A) := isAntiNested_iff.mpr
  ⟨upperRightOnes_zero_or_one A, fun i k l hkl ⟨hk, hl⟩ ↦ by
    have := (upperRightOnes_eq_one_iff A i l).mpr fun a ha b hb ↦
      (upperRightOnes_eq_one_iff A i k).mp hk a ha b (le_trans (le_of_lt hkl) hb); omega,
   fun i j k hij ⟨hi, hj⟩ ↦ by
    have := (upperRightOnes_eq_one_iff A j k).mpr fun a ha b hb ↦
      (upperRightOnes_eq_one_iff A i k).mp hi a (le_trans (le_of_lt hij) ha) b hb; omega⟩

private lemma row_nested_diff_upperRightOnes {A : Matrix (Fin p) (Fin q) ℕ}
    (h01 : A.IsZeroOneValued) (hnofull_col : ∀ k : Fin q, ∃ i : Fin p, A i k = 0)
    (hnoH : ¬ HasZebraForbiddenH A) (hnoV : ¬ HasZebraForbiddenV A)
    (i : Fin p) (k l : Fin q) (hkl : k < l) :
    ¬ (A i k - upperRightOnes A i k = 0 ∧ A i l - upperRightOnes A i l = 1) := by
  rintro ⟨hNik, hNil⟩; have hMil : upperRightOnes A i l = 0 := by
    have := upperRightOnes_le A i l
    rcases upperRightOnes_zero_or_one A i l with h | h <;> rcases h01 i l with h0 | h1 <;> omega
  have hAil : A i l = 1 := by omega
  have hMik : upperRightOnes A i k = 0 := (upperRightOnes_zero_or_one A i k).resolve_right
    fun h ↦ (isAntiNested_iff.mp (isAntiNested_upperRightOnes A)).2.1 i k l hkl ⟨h, hMil⟩
  have hAik : A i k = 0 := by omega
  obtain ⟨r, hArl⟩ := hnofull_col l
  have hr_lt : r < i := (lt_or_gt_of_ne (by rintro rfl; omega)).resolve_right
    fun hgt ↦ hnoH ⟨i, r, k, l, hgt, hkl, hAik, hAil, hArl⟩
  obtain ⟨j, b, hij, hlb, hAjb⟩ : ∃ j : Fin p, ∃ b : Fin q, i ≤ j ∧ l ≤ b ∧ A j b = 0 := by
    by_contra hall; push Not at hall
    have := (upperRightOnes_eq_one_iff A i l).mpr fun j hij b hlb ↦
      (h01 j b).resolve_left (hall j b hij hlb); omega
  rcases h01 i b with hAib | hAib
  · exact hnoV ⟨r, i, l, b, hr_lt, lt_of_le_of_ne hlb (by rintro rfl; omega), hArl, hAil, hAib⟩
  · exact hnoH ⟨i, j, k, b, lt_of_le_of_ne hij (by rintro rfl; omega),
      lt_of_lt_of_le hkl hlb, hAik, hAib, hAjb⟩

private lemma isZebra_of_not_hasZebraForbidden {A : Matrix (Fin p) (Fin q) ℕ}
    (h01 : A.IsZeroOneValued) (hnofull : HasNoFullRowCol A)
    (hnoH : ¬ HasZebraForbiddenH A) (hnoV : ¬ HasZebraForbiddenV A) : IsZebra A := by
  let M := upperRightOnes A; let N : Matrix (Fin p) (Fin q) ℕ := Matrix.of fun a b ↦ A a b - M a b
  have hN_col : ∀ (i j : Fin p) (k : Fin q), i < j → ¬ (N i k = 0 ∧ N j k = 1) := by
    have hrowT := row_nested_diff_upperRightOnes (A := Aᵀ) (fun c r ↦ h01 r c)
      (hasNoFullRowCol_iff.mp hnofull).1 (fun h ↦ hnoV ((hasZebraForbiddenH_transpose_iff A).mp h))
      (fun h ↦ hnoH ((hasZebraForbiddenV_transpose_iff A).mp h))
    intro i j k hij ⟨hik, hjk⟩; refine hrowT k i j hij ⟨?_, ?_⟩ <;>
      simpa only [N, M, of_apply, upperRightOnes_transpose, transpose_apply]
  refine ⟨h01, N, M, isNested_iff.mpr ⟨fun a b ↦ by
      dsimp [N]; have := h01 a b; have := upperRightOnes_le A a b; omega,
    row_nested_diff_upperRightOnes h01 (hasNoFullRowCol_iff.mp hnofull).2 hnoH hnoV, hN_col⟩,
    isAntiNested_upperRightOnes A,
    ext fun a b ↦ (Nat.sub_add_cancel (upperRightOnes_le A a b)).symm⟩

/-- When `A` is `{0, 1}`-valued and has no full rows or columns, `A` is a zebra if and only if it
avoids both `(0, 1; *, 0)` and `(0, *; 1, 0)` sub-matrices. -/
theorem isZebra_iff_not_hasZebraForbidden {A : Matrix (Fin p) (Fin q) ℕ}
    (h01 : A.IsZeroOneValued) (hnofull : HasNoFullRowCol A) :
    IsZebra A ↔ ¬ HasZebraForbiddenH A ∧ ¬ HasZebraForbiddenV A :=
  ⟨IsZebra.not_hasZebraForbidden, fun ⟨hH, hV⟩ ↦ isZebra_of_not_hasZebraForbidden h01 hnofull hH hV⟩

/-- When `A` is `{0, 1}`-valued and has no empty rows or columns, `A` is an anti-zebra if and only
if it avoids both `(*, 1; 1, 0)` and `(0, 1; 1, *)` sub-matrices. -/
theorem isAntiZebra_iff_not_hasAntiZebraForbidden {A : Matrix (Fin p) (Fin q) ℕ}
    (h01 : A.IsZeroOneValued) (hnoempty : HasNoEmptyRowCol A) :
    IsAntiZebra A ↔ ¬ HasAntiZebraForbiddenH A ∧ ¬ HasAntiZebraForbiddenV A := by
  rw [isAntiZebra_iff_verticalReflection_binaryComplement, and_iff_right h01,
    ← IsZeroOneValued.hasZebraForbiddenH_verticalReflection_binaryComplement_iff h01,
    ← IsZeroOneValued.hasZebraForbiddenV_verticalReflection_binaryComplement_iff h01]
  exact isZebra_iff_not_hasZebraForbidden
    ((isZeroOneValued_verticalReflection_iff _).mpr (isZeroOneValued_binaryComplement A))
    ((IsZeroOneValued.hasNoFullRowCol_verticalReflection_binaryComplement_iff h01).mpr hnoempty)

/-- Sharpness witness for the non-full-row/column hypothesis in the forbidden-sub-matrix zebra
characterization: `Matrix.of ![![0, 1, 0], ![1, 1, 1]]` avoids both forbidden patterns yet is not
a zebra. -/
theorem exists_not_hasZebraForbidden_and_not_isZebra : ∃ A : Matrix (Fin 2) (Fin 3) ℕ,
    A = Matrix.of ![![0, 1, 0], ![1, 1, 1]] ∧ A.IsZeroOneValued ∧ ¬ HasNoFullRowCol A ∧
      ¬ HasZebraForbiddenH A ∧ ¬ HasZebraForbiddenV A ∧ ¬ IsZebra A := by
  let A : Matrix (Fin 2) (Fin 3) ℕ := Matrix.of ![![0, 1, 0], ![1, 1, 1]]
  refine ⟨A, rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A],
    fun h ↦ by obtain ⟨k, hk⟩ := (hasNoFullRowCol_iff.mp h).1 1; fin_cases k <;> simp [A] at hk,
    fun ⟨i, j, _, l, _⟩ ↦ by fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [A],
    fun ⟨i, j, _, l, _⟩ ↦ by fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [A],
    fun hZ ↦ ?_⟩
  rw [isZebra_iff] at hZ; rcases hZ with ⟨_, N, M, hN, hM, hEq⟩
  rw [isNested_iff] at hN; rw [isAntiNested_iff] at hM
  have hrow (c : Fin 3) (v : ℕ) (hv : A 0 c = v) : N 0 c + M 0 c = v :=
    hv ▸ (congr_fun (congr_fun hEq 0) c).symm
  have h00 := hrow 0 0 rfl; have h01' := hrow 1 1 rfl; have h02 := hrow 2 0 rfl
  rcases hN.1 0 1 with hN01 | hN01
  · exact hM.2.1 0 1 2 (by decide) ⟨by omega, by omega⟩
  · exact hN.2.1 0 0 1 (by decide) ⟨by omega, hN01⟩

/-- Sharpness witness for the non-empty-row/column hypothesis in the forbidden-sub-matrix
anti-zebra characterization: `Matrix.of ![![0, 0, 0], ![1, 0, 1]]` avoids both forbidden patterns
yet is not an anti-zebra. -/
theorem exists_not_hasAntiZebraForbidden_and_not_isAntiZebra : ∃ A : Matrix (Fin 2) (Fin 3) ℕ,
    A = Matrix.of ![![0, 0, 0], ![1, 0, 1]] ∧ A.IsZeroOneValued ∧ ¬ HasNoEmptyRowCol A ∧
      ¬ HasAntiZebraForbiddenH A ∧ ¬ HasAntiZebraForbiddenV A ∧ ¬ IsAntiZebra A := by
  obtain ⟨Z, hZeq, hZ01, hfull, hnoH, hnoV, hnZ⟩ := exists_not_hasZebraForbidden_and_not_isZebra
  let A : Matrix (Fin 2) (Fin 3) ℕ := Matrix.of ![![0, 0, 0], ![1, 0, 1]]
  have hAZ : A = binaryComplement (verticalReflection Z) := by
    rw [hZeq]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have h01 : A.IsZeroOneValued := hAZ ▸ isZeroOneValued_binaryComplement _
  have hZA : Z = verticalReflection (binaryComplement A) := by
    rw [hAZ,
      IsZeroOneValued.binaryComplement_binaryComplement
        ((isZeroOneValued_verticalReflection_iff _).mpr hZ01),
      verticalReflection_verticalReflection]
  refine ⟨A, rfl, h01, ?_, ?_, ?_, ?_⟩
  · rwa [← IsZeroOneValued.hasNoFullRowCol_verticalReflection_binaryComplement_iff h01, ← hZA]
  · rwa [← IsZeroOneValued.hasZebraForbiddenH_verticalReflection_binaryComplement_iff h01, ← hZA]
  · rwa [← IsZeroOneValued.hasZebraForbiddenV_verticalReflection_binaryComplement_iff h01, ← hZA]
  · rw [isAntiZebra_iff_verticalReflection_binaryComplement, ← hZA]; exact fun h ↦ hnZ h.2

end ForbiddenSubmatrices

/-! ### 2. Length-3 sub-vector exclusions and Claim 2 -/

section Subvectors
variable {p q : ℕ}

/-- `A` contains a `(1, 0, 1)` row sub-vector (`k₁ < k₂ < k₃`). -/
def HasSubRow101 (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ (i : Fin p) (k₁ k₂ k₃ : Fin q), k₁ < k₂ ∧ k₂ < k₃ ∧ A i k₁ = 1 ∧ A i k₂ = 0 ∧ A i k₃ = 1

/-- `A` contains a `(0, 1, 0)` row sub-vector (`k₁ < k₂ < k₃`). -/
def HasSubRow010 (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ (i : Fin p) (k₁ k₂ k₃ : Fin q), k₁ < k₂ ∧ k₂ < k₃ ∧ A i k₁ = 0 ∧ A i k₂ = 1 ∧ A i k₃ = 0

/-- `A` contains a `(1, 0, 1)` column sub-vector (`i₁ < i₂ < i₃`). -/
def HasSubCol101 (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ (i₁ i₂ i₃ : Fin p) (k : Fin q), i₁ < i₂ ∧ i₂ < i₃ ∧ A i₁ k = 1 ∧ A i₂ k = 0 ∧ A i₃ k = 1

/-- `A` contains a `(0, 1, 0)` column sub-vector (`i₁ < i₂ < i₃`). -/
def HasSubCol010 (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ (i₁ i₂ i₃ : Fin p) (k : Fin q), i₁ < i₂ ∧ i₂ < i₃ ∧ A i₁ k = 0 ∧ A i₂ k = 1 ∧ A i₃ k = 0

lemma hasSubRow101_def (A : Matrix (Fin p) (Fin q) ℕ) : HasSubRow101 A ↔
    ∃ (i : Fin p) (k₁ k₂ k₃ : Fin q),
      k₁ < k₂ ∧ k₂ < k₃ ∧ A i k₁ = 1 ∧ A i k₂ = 0 ∧ A i k₃ = 1 := Iff.rfl
lemma hasSubRow010_def (A : Matrix (Fin p) (Fin q) ℕ) : HasSubRow010 A ↔
    ∃ (i : Fin p) (k₁ k₂ k₃ : Fin q),
      k₁ < k₂ ∧ k₂ < k₃ ∧ A i k₁ = 0 ∧ A i k₂ = 1 ∧ A i k₃ = 0 := Iff.rfl
lemma hasSubCol101_def (A : Matrix (Fin p) (Fin q) ℕ) : HasSubCol101 A ↔
    ∃ (i₁ i₂ i₃ : Fin p) (k : Fin q),
      i₁ < i₂ ∧ i₂ < i₃ ∧ A i₁ k = 1 ∧ A i₂ k = 0 ∧ A i₃ k = 1 := Iff.rfl
lemma hasSubCol010_def (A : Matrix (Fin p) (Fin q) ℕ) : HasSubCol010 A ↔
    ∃ (i₁ i₂ i₃ : Fin p) (k : Fin q),
      i₁ < i₂ ∧ i₂ < i₃ ∧ A i₁ k = 0 ∧ A i₂ k = 1 ∧ A i₃ k = 0 := Iff.rfl

@[simp, grind =] lemma hasSubRow101_iff {A : Matrix (Fin p) (Fin q) ℕ} : HasSubRow101 A ↔
    ∃ (i : Fin p) (k₁ k₂ k₃ : Fin q),
      k₁ < k₂ ∧ k₂ < k₃ ∧ A i k₁ = 1 ∧ A i k₂ = 0 ∧ A i k₃ = 1 := Iff.rfl
@[simp, grind =] lemma hasSubRow010_iff {A : Matrix (Fin p) (Fin q) ℕ} : HasSubRow010 A ↔
    ∃ (i : Fin p) (k₁ k₂ k₃ : Fin q),
      k₁ < k₂ ∧ k₂ < k₃ ∧ A i k₁ = 0 ∧ A i k₂ = 1 ∧ A i k₃ = 0 := Iff.rfl
@[simp, grind =] lemma hasSubCol101_iff {A : Matrix (Fin p) (Fin q) ℕ} : HasSubCol101 A ↔
    ∃ (i₁ i₂ i₃ : Fin p) (k : Fin q),
      i₁ < i₂ ∧ i₂ < i₃ ∧ A i₁ k = 1 ∧ A i₂ k = 0 ∧ A i₃ k = 1 := Iff.rfl
@[simp, grind =] lemma hasSubCol010_iff {A : Matrix (Fin p) (Fin q) ℕ} : HasSubCol010 A ↔
    ∃ (i₁ i₂ i₃ : Fin p) (k : Fin q),
      i₁ < i₂ ∧ i₂ < i₃ ∧ A i₁ k = 0 ∧ A i₂ k = 1 ∧ A i₃ k = 0 := Iff.rfl

@[grind =] theorem hasSubRow101_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasSubRow101 Aᵀ ↔ HasSubCol101 A := by
  simp only [hasSubRow101_iff, hasSubCol101_iff, transpose_apply]
  exact ⟨fun ⟨k, i₁, i₂, i₃, h⟩ ↦ ⟨i₁, i₂, i₃, k, h⟩, fun ⟨i₁, i₂, i₃, k, h⟩ ↦ ⟨k, i₁, i₂, i₃, h⟩⟩
@[grind =] theorem hasSubRow010_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasSubRow010 Aᵀ ↔ HasSubCol010 A := by
  simp only [hasSubRow010_iff, hasSubCol010_iff, transpose_apply]
  exact ⟨fun ⟨k, i₁, i₂, i₃, h⟩ ↦ ⟨i₁, i₂, i₃, k, h⟩, fun ⟨i₁, i₂, i₃, k, h⟩ ↦ ⟨k, i₁, i₂, i₃, h⟩⟩
@[grind =] theorem hasSubCol101_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasSubCol101 Aᵀ ↔ HasSubRow101 A :=
  by simpa only [transpose_transpose] using (hasSubRow101_transpose_iff Aᵀ).symm
@[grind =] theorem hasSubCol010_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasSubCol010 Aᵀ ↔ HasSubRow010 A :=
  by simpa only [transpose_transpose] using (hasSubRow010_transpose_iff Aᵀ).symm

@[grind =] theorem hasSubRow101_verticalReflection_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasSubRow101 (verticalReflection A) ↔ HasSubRow101 A := by
  simp only [hasSubRow101_iff, verticalReflection_apply]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i.rev, h⟩, fun ⟨i, h⟩ ↦ ⟨i.rev, by simpa [Fin.rev_rev] using h⟩⟩
@[grind =] theorem hasSubRow010_verticalReflection_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasSubRow010 (verticalReflection A) ↔ HasSubRow010 A := by
  simp only [hasSubRow010_iff, verticalReflection_apply]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i.rev, h⟩, fun ⟨i, h⟩ ↦ ⟨i.rev, by simpa [Fin.rev_rev] using h⟩⟩
@[grind =] theorem hasSubCol101_verticalReflection_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasSubCol101 (verticalReflection A) ↔ HasSubCol101 A := by
  simp only [hasSubCol101_iff, verticalReflection_apply]
  exact ⟨fun ⟨a, b, c, k, h1, h2, ha, hb, hc⟩ ↦
      ⟨c.rev, b.rev, a.rev, k, Fin.rev_lt_rev.mpr h2, Fin.rev_lt_rev.mpr h1, hc, hb, ha⟩,
    fun ⟨a, b, c, k, h1, h2, ha, hb, hc⟩ ↦ ⟨c.rev, b.rev, a.rev, k, Fin.rev_lt_rev.mpr h2,
      Fin.rev_lt_rev.mpr h1, by simpa using hc, by simpa using hb, by simpa using ha⟩⟩
@[grind =] theorem hasSubCol010_verticalReflection_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasSubCol010 (verticalReflection A) ↔ HasSubCol010 A := by
  simp only [hasSubCol010_iff, verticalReflection_apply]
  exact ⟨fun ⟨a, b, c, k, h1, h2, ha, hb, hc⟩ ↦
      ⟨c.rev, b.rev, a.rev, k, Fin.rev_lt_rev.mpr h2, Fin.rev_lt_rev.mpr h1, hc, hb, ha⟩,
    fun ⟨a, b, c, k, h1, h2, ha, hb, hc⟩ ↦ ⟨c.rev, b.rev, a.rev, k, Fin.rev_lt_rev.mpr h2,
      Fin.rev_lt_rev.mpr h1, by simpa using hc, by simpa using hb, by simpa using ha⟩⟩

lemma HasSubRow101.binaryComplement_hasSubRow010 {A : Matrix (Fin p) (Fin q) ℕ} :
    HasSubRow101 A → HasSubRow010 (binaryComplement A) := fun ⟨i, a, b, c, h1, h2, ha, hb, hc⟩ ↦
  ⟨i, a, b, c, h1, h2, by simp [ha], by simp [hb], by simp [hc]⟩
lemma HasSubRow010.binaryComplement_hasSubRow101 {A : Matrix (Fin p) (Fin q) ℕ} :
    HasSubRow010 A → HasSubRow101 (binaryComplement A) := fun ⟨i, a, b, c, h1, h2, ha, hb, hc⟩ ↦
  ⟨i, a, b, c, h1, h2, by simp [ha], by simp [hb], by simp [hc]⟩
lemma HasSubCol101.binaryComplement_hasSubCol010 {A : Matrix (Fin p) (Fin q) ℕ} :
    HasSubCol101 A → HasSubCol010 (binaryComplement A) := fun ⟨a, b, c, k, h1, h2, ha, hb, hc⟩ ↦
  ⟨a, b, c, k, h1, h2, by simp [ha], by simp [hb], by simp [hc]⟩
lemma HasSubCol010.binaryComplement_hasSubCol101 {A : Matrix (Fin p) (Fin q) ℕ} :
    HasSubCol010 A → HasSubCol101 (binaryComplement A) := fun ⟨a, b, c, k, h1, h2, ha, hb, hc⟩ ↦
  ⟨a, b, c, k, h1, h2, by simp [ha], by simp [hb], by simp [hc]⟩

theorem IsZeroOneValued.hasSubRow101_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) : HasSubRow101 (binaryComplement A) ↔ HasSubRow010 A :=
  ⟨(IsZeroOneValued.binaryComplement_binaryComplement hA ▸ ·.binaryComplement_hasSubRow010),
    HasSubRow010.binaryComplement_hasSubRow101⟩
theorem IsZeroOneValued.hasSubRow010_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) : HasSubRow010 (binaryComplement A) ↔ HasSubRow101 A :=
  ⟨(IsZeroOneValued.binaryComplement_binaryComplement hA ▸ ·.binaryComplement_hasSubRow101),
    HasSubRow101.binaryComplement_hasSubRow010⟩
theorem IsZeroOneValued.hasSubCol101_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) : HasSubCol101 (binaryComplement A) ↔ HasSubCol010 A :=
  ⟨(IsZeroOneValued.binaryComplement_binaryComplement hA ▸ ·.binaryComplement_hasSubCol010),
    HasSubCol010.binaryComplement_hasSubCol101⟩
theorem IsZeroOneValued.hasSubCol010_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) : HasSubCol010 (binaryComplement A) ↔ HasSubCol101 A :=
  ⟨(IsZeroOneValued.binaryComplement_binaryComplement hA ▸ ·.binaryComplement_hasSubCol101),
    HasSubCol101.binaryComplement_hasSubCol010⟩

/-- A horizontally split zebra cannot contain a `(1, 0, 1)` row sub-vector, a `(0, 1, 0)` row
sub-vector, or a `(0, 1, 0)` column sub-vector. -/
theorem IsHorizSplitZebra.not_hasSubVectors {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsHorizSplitZebra A) : ¬ HasSubRow101 A ∧ ¬ HasSubRow010 A ∧ ¬ HasSubCol010 A := by
  obtain ⟨_, s, _, htop_row, htop_col, hbot_row, hbot_col⟩ :=
    isHorizSplitZebra_iff_exists_threshold.mp h; refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, _, _, _, h12, h23, h1, h2, h3⟩; rcases lt_or_ge i.1 s with hi | hi <;>
      [have := htop_row i hi (le_of_lt h23); have := hbot_row i hi (le_of_lt h12)] <;> omega
  · rintro ⟨i, _, _, _, h12, h23, h1, h2, h3⟩; rcases lt_or_ge i.1 s with hi | hi <;>
      [have := htop_row i hi (le_of_lt h12); have := hbot_row i hi (le_of_lt h23)] <;> omega
  · rintro ⟨i₁, i₂, i₃, k, h12, h23, h1, h2, h3⟩; rcases lt_or_ge i₂.1 s with hi₂ | hi₂ <;>
      [have := htop_col i₁ i₂ (le_of_lt h12) hi₂ k;
       have := hbot_col i₂ i₃ hi₂ (le_of_lt h23) k] <;> omega

/-- A vertically split zebra avoids `(1, 0, 1)` columns, `(0, 1, 0)` columns, and `(0, 1, 0)`
rows. -/
theorem IsVertSplitZebra.not_hasSubVectors {A : Matrix (Fin p) (Fin q) ℕ} (h : IsVertSplitZebra A) :
    ¬ HasSubCol101 A ∧ ¬ HasSubCol010 A ∧ ¬ HasSubRow010 A := by
  simpa only [hasSubRow101_transpose_iff, hasSubRow010_transpose_iff, hasSubCol010_transpose_iff]
    using ((isVertSplitZebra_iff_transpose A).mp h).not_hasSubVectors

/-- A horizontally split anti-zebra avoids `(0, 1, 0)` rows, `(1, 0, 1)` rows, and `(1, 0, 1)`
columns. -/
theorem IsHorizSplitAntiZebra.not_hasSubVectors {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsHorizSplitAntiZebra A) : ¬ HasSubRow010 A ∧ ¬ HasSubRow101 A ∧ ¬ HasSubCol101 A := by
  obtain ⟨h01, hZ⟩ := isHorizSplitAntiZebra_iff_verticalReflection_binaryComplement.mp h
  simpa only [hasSubRow101_verticalReflection_iff, hasSubRow010_verticalReflection_iff,
    hasSubCol010_verticalReflection_iff, IsZeroOneValued.hasSubRow101_binaryComplement_iff h01,
    IsZeroOneValued.hasSubRow010_binaryComplement_iff h01,
    IsZeroOneValued.hasSubCol010_binaryComplement_iff h01]
    using hZ.not_hasSubVectors

/-- A vertically split anti-zebra avoids `(0, 1, 0)` columns, `(1, 0, 1)` columns, and `(1, 0, 1)`
rows. -/
theorem IsVertSplitAntiZebra.not_hasSubVectors {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsVertSplitAntiZebra A) : ¬ HasSubCol010 A ∧ ¬ HasSubCol101 A ∧ ¬ HasSubRow101 A := by
  obtain ⟨h01, hZ⟩ := isVertSplitAntiZebra_iff_verticalReflection_binaryComplement.mp h
  simpa only [hasSubCol101_verticalReflection_iff, hasSubCol010_verticalReflection_iff,
    hasSubRow010_verticalReflection_iff, IsZeroOneValued.hasSubCol101_binaryComplement_iff h01,
    IsZeroOneValued.hasSubCol010_binaryComplement_iff h01,
    IsZeroOneValued.hasSubRow010_binaryComplement_iff h01]
    using hZ.not_hasSubVectors

/-- Any split zebra, split anti-zebra, or complement thereof contains at most one of `(1, 0, 1)`
row, `(0, 1, 0)` row, `(1, 0, 1)` column, and `(0, 1, 0)` column sub-vectors. -/
theorem at_most_one_subpattern_of_split {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsSplitZebra A ∨ IsSplitAntiZebra A ∨
      IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A)) :
    ¬ (HasSubRow101 A ∧ HasSubRow010 A) ∧ ¬ (HasSubRow101 A ∧ HasSubCol101 A) ∧
    ¬ (HasSubRow101 A ∧ HasSubCol010 A) ∧ ¬ (HasSubRow010 A ∧ HasSubCol101 A) ∧
    ¬ (HasSubRow010 A ∧ HasSubCol010 A) ∧ ¬ (HasSubCol101 A ∧ HasSubCol010 A) := by
  have hcases : (¬ HasSubRow101 A ∧ ¬ HasSubRow010 A ∧ ¬ HasSubCol010 A) ∨
      (¬ HasSubCol101 A ∧ ¬ HasSubCol010 A ∧ ¬ HasSubRow010 A) ∨
      (¬ HasSubRow010 A ∧ ¬ HasSubRow101 A ∧ ¬ HasSubCol101 A) ∨
      (¬ HasSubCol010 A ∧ ¬ HasSubCol101 A ∧ ¬ HasSubRow101 A) := by
    rcases h with (h | h) | (h | h) | (h | h) | (h | h)
    · exact .inl h.not_hasSubVectors
    · exact .inr (.inl h.not_hasSubVectors)
    · exact .inr (.inr (.inl h.not_hasSubVectors))
    · exact .inr (.inr (.inr h.not_hasSubVectors))
    · have c := h.not_hasSubVectors; exact .inr (.inr (.inl ⟨(c.1 ·.binaryComplement_hasSubRow101),
        (c.2.1 ·.binaryComplement_hasSubRow010), (c.2.2 ·.binaryComplement_hasSubCol010)⟩))
    · have c := h.not_hasSubVectors; exact .inr (.inr (.inr ⟨(c.1 ·.binaryComplement_hasSubCol101),
        (c.2.1 ·.binaryComplement_hasSubCol010), (c.2.2 ·.binaryComplement_hasSubRow010)⟩))
    · have c := h.not_hasSubVectors; exact .inl ⟨(c.1 ·.binaryComplement_hasSubRow010),
        (c.2.1 ·.binaryComplement_hasSubRow101), (c.2.2 ·.binaryComplement_hasSubCol101)⟩
    · have c := h.not_hasSubVectors; exact .inr (.inl ⟨(c.1 ·.binaryComplement_hasSubCol010),
        (c.2.1 ·.binaryComplement_hasSubCol101), (c.2.2 ·.binaryComplement_hasSubRow101)⟩)
  rcases hcases with c | c | c | c <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> tauto

/-- A split zebra, split anti-zebra, or complement avoids `(1, 0, 1)` and `(0, 1, 0)` rows. -/
theorem not_hasSubRow101_and_hasSubRow010_of_split {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsSplitZebra A ∨ IsSplitAntiZebra A ∨
      IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A)) :
    ¬ (HasSubRow101 A ∧ HasSubRow010 A) := (at_most_one_subpattern_of_split h).1
/-- A split zebra, split anti-zebra, or complement avoids `(1, 0, 1)` row and column. -/
theorem not_hasSubRow101_and_hasSubCol101_of_split {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsSplitZebra A ∨ IsSplitAntiZebra A ∨
      IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A)) :
    ¬ (HasSubRow101 A ∧ HasSubCol101 A) := (at_most_one_subpattern_of_split h).2.1
/-- A split zebra, split anti-zebra, or complement avoids `(1, 0, 1)` row and `(0, 1, 0)` col. -/
theorem not_hasSubRow101_and_hasSubCol010_of_split {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsSplitZebra A ∨ IsSplitAntiZebra A ∨
      IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A)) :
    ¬ (HasSubRow101 A ∧ HasSubCol010 A) := (at_most_one_subpattern_of_split h).2.2.1
/-- A split zebra, split anti-zebra, or complement avoids `(0, 1, 0)` row and `(1, 0, 1)` col. -/
theorem not_hasSubRow010_and_hasSubCol101_of_split {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsSplitZebra A ∨ IsSplitAntiZebra A ∨
      IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A)) :
    ¬ (HasSubRow010 A ∧ HasSubCol101 A) := (at_most_one_subpattern_of_split h).2.2.2.1
/-- A split zebra, split anti-zebra, or complement avoids `(0, 1, 0)` row and column. -/
theorem not_hasSubRow010_and_hasSubCol010_of_split {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsSplitZebra A ∨ IsSplitAntiZebra A ∨
      IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A)) :
    ¬ (HasSubRow010 A ∧ HasSubCol010 A) := (at_most_one_subpattern_of_split h).2.2.2.2.1
/-- A split zebra, split anti-zebra, or complement avoids `(1, 0, 1)` and `(0, 1, 0)` columns. -/
theorem not_hasSubCol101_and_hasSubCol010_of_split {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsSplitZebra A ∨ IsSplitAntiZebra A ∨
      IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A)) :
    ¬ (HasSubCol101 A ∧ HasSubCol010 A) := (at_most_one_subpattern_of_split h).2.2.2.2.2

end Subvectors

/-! ### 3. Uniqueness of sinks for split zebras and anti-zebras -/

section UniqueSinks

private def finNext {m : ℕ} (t : Fin m) : Fin m := ⟨(t.1 + 1) % m, Nat.mod_lt _ (Fin.pos t)⟩
private def finPrev {m : ℕ} (t : Fin m) : Fin m := ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (Fin.pos t)⟩
private def finRot {m : ℕ} (off t : Fin m) : Fin m :=
  ⟨(off.1 + t.1) % m, Nat.mod_lt _ (Fin.pos off)⟩
private def finDel1 {m : ℕ} (hm : 2 ≤ m) (t : Fin (m - 1)) : Fin m :=
  if t.1 = 0 then ⟨0, by omega⟩ else ⟨t.1 + 1, by omega⟩
private def finSkip0 {m : ℕ} (t : Fin (m - 1)) : Fin m := ⟨t.1 + 1, by omega⟩

private lemma finNext_finPrev {m : ℕ} (t : Fin m) : finNext (finPrev t) = t := by
  ext; dsimp [finNext, finPrev]; have := Fin.pos t
  rw [Nat.mod_add_mod, show t.1 + m - 1 + 1 = t.1 + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt t.2]
private lemma finPrev_finNext {m : ℕ} (t : Fin m) : finPrev (finNext t) = t := by
  ext; dsimp [finPrev, finNext]; rw [Nat.add_sub_assoc (Fin.pos t), Nat.mod_add_mod,
    show t.1 + 1 + (m - 1) = t.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
private lemma finNext_finRot {m : ℕ} (off t : Fin m) :
    finNext (finRot off t) = finRot off (finNext t) :=
  Fin.ext (by dsimp [finNext, finRot]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
private lemma finRot_zero {m : ℕ} (off : Fin m) : finRot off ⟨0, Fin.pos off⟩ = off :=
  Fin.ext (by simp [finRot, Nat.mod_eq_of_lt off.2])
private lemma finRot_one {m : ℕ} (hm : 2 ≤ m) (off : Fin m) :
    finRot off ⟨1, by omega⟩ = finNext off := Fin.ext (by simp [finRot, finNext])
private lemma finDel1_ind {m : ℕ} (hm : 2 ≤ m) {P : Fin (m - 1) → Fin m → Prop}
    (h0 : ∀ i : Fin (m - 1), i.1 = 0 → P i ⟨0, by omega⟩)
    (hpos : ∀ i : Fin (m - 1), i.1 ≠ 0 → P i (finSkip0 i)) (i : Fin (m - 1)) :
    P i (finDel1 hm i) := by
  by_cases hi : i.1 = 0 <;>
    [simpa [finDel1, hi] using h0 i hi; simpa [finDel1, finSkip0, hi] using hpos i hi]
private lemma finSkip0_eq_one {m : ℕ} (hm : 2 ≤ m) {i : Fin (m - 1)} (hi : i.1 = 0) :
    finSkip0 i = ⟨1, by omega⟩ := Fin.ext (by simp [finSkip0, hi])
private lemma finDel1_finNext_eq_finNext_finSkip0 {m : ℕ} (hm : 2 ≤ m) (t : Fin (m - 1)) :
    finDel1 hm (finNext t) = finNext (finSkip0 t) := by
  ext; simp only [finDel1, finNext, finSkip0]; by_cases hlast : t.1 + 1 < m - 1
  · simp [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega : t.1 + 1 + 1 < m)]
  · simp [show t.1 + 1 = m - 1 by omega, show m - 1 + 1 = m by omega]
private lemma finDel1_finNext_of_pos {m : ℕ} (hm : 2 ≤ m) {t : Fin (m - 1)} (ht : 0 < t.1) :
    finDel1 hm (finNext t) = finNext (finDel1 hm t) := by rw [finDel1_finNext_eq_finNext_finSkip0,
  show finDel1 hm t = finSkip0 t from Fin.ext (by simp [finDel1, finSkip0, Nat.ne_of_gt ht])]
private lemma finMod_succ {m : ℕ} (hm : 0 < m) (d : ℕ) : (⟨(d + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
    finNext ⟨d % m, Nat.mod_lt _ hm⟩ := Fin.ext (by dsimp [finNext]; rw [Nat.mod_add_mod])

private lemma alt_bool_parity {m : ℕ} (hm : 0 < m) (P : Fin m → Prop)
    (hopp : ∀ t : Fin m, ¬ (P t ↔ P (finNext t))) :
    ∀ d : ℕ, (P ⟨d % m, Nat.mod_lt _ hm⟩ ↔ P ⟨0, hm⟩) ↔ d % 2 = 0 := by
  intro d; induction d with
  | zero => simp
  | succ d ih =>
    rw [finMod_succ hm d]; have := hopp ⟨d % m, Nat.mod_lt _ hm⟩
    rw [show (d + 1) % 2 = 0 ↔ ¬ d % 2 = 0 by omega, ← ih]; tauto

private lemma no_strict_fin_cycle {q m : ℕ} (hm : 2 ≤ m) (f : Fin m → Fin q)
    (hf : ∀ t : Fin m, f t < f (finNext t)) : False :=
  let ⟨t, _, ht⟩ := Finset.univ.exists_max_image f ⟨⟨0, by omega⟩, mem_univ _⟩
  lt_irrefl _ (lt_of_lt_of_le (hf t) (ht (finNext t) (mem_univ _)))

private lemma col_lt_of_antitone_row {p q : ℕ} {B : Matrix (Fin p) (Fin q) ℕ} {s : ℕ}
    (htop : ∀ i : Fin p, i.1 < s → Antitone (B i)) {r : Fin p} {c₁ c₂ : Fin q} (hr : r.1 < s)
    (hb1 : B r c₁ = 1) (hb0 : B r c₂ = 0) : c₁ < c₂ :=
  by_contra fun hle ↦ by have := htop r hr (not_lt.mp hle); omega

private lemma col_lt_of_monotone_row {p q : ℕ} {B : Matrix (Fin p) (Fin q) ℕ} {s : ℕ}
    (hbot : ∀ i : Fin p, s ≤ i.1 → Monotone (B i)) {r : Fin p} {c₁ c₂ : Fin q} (hr : s ≤ r.1)
    (hb0 : B r c₁ = 0) (hb1 : B r c₂ = 1) : c₁ < c₂ :=
  by_contra fun hle ↦ by have := hbot r hr (not_lt.mp hle); omega

private lemma allRightCycle_hasNegCheckerboard {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℕ}
    (hA01 : A.IsZeroOneValued) (hB01 : B.IsZeroOneValued) {s : ℕ}
    (htop_row : ∀ i : Fin p, i.1 < s → Antitone (B i))
    (htop_col : ∀ i j : Fin p, i ≤ j → j.1 < s → ∀ c : Fin q, B j c ≤ B i c)
    (hbot_row : ∀ i : Fin p, s ≤ i.1 → Monotone (B i)) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (rt rb : Fin k → Fin p) (ca cb : Fin k → Fin q),
        (∀ i : Fin k, (rt i).1 < s ∧ s ≤ (rb i).1) →
        (∀ i : Fin k, A (rt i) (ca i) = 0 ∧ B (rt i) (ca i) = 1) →
        (∀ i : Fin k, A (rt i) (cb i) = 1 ∧ B (rt i) (cb i) = 0) →
        (∀ i : Fin k, A (rb i) (cb i) = 0 ∧ B (rb i) (cb i) = 1) →
        (∀ i : Fin k, A (rb i) (ca (finNext i)) = 1 ∧ B (rb i) (ca (finNext i)) = 0) →
        HasNegCheckerboard A := by
  have mkNeg {r₁ r₂ : Fin p} {c₁ c₂ : Fin q} (h1 : r₁ < r₂) (h2 : c₁ < c₂) (h3 : A r₁ c₁ = 0)
      (h4 : A r₂ c₂ = 0) (h5 : A r₁ c₂ = 1) (h6 : A r₂ c₁ = 1) : HasNegCheckerboard A :=
    ⟨r₁, r₂, c₁, c₂, isNegCheckerboardAt_iff.mpr ⟨h1, h2, h3, h4, h5, h6⟩⟩
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk rt rb ca cb hsp h1 h2 h3 h4
    rcases eq_or_lt_of_le hk with rfl | hk2
    · let z : Fin 1 := ⟨0, by omega⟩
      have h4' := h4 z; rw [show finNext z = z from Fin.ext (by simp [z, finNext])] at h4'
      exact mkNeg (Fin.lt_def.mpr (by have := (hsp z).1; have := (hsp z).2; omega))
        (col_lt_of_antitone_row htop_row (hsp z).1 (h1 z).2 (h2 z).2)
        (h1 z).1 (h3 z).1 (h2 z).1 h4'.1
    · obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image ca ⟨⟨0, by omega⟩, mem_univ _⟩
      let rt' := fun i ↦ rt (finRot i₀ i); let rb' := fun i ↦ rb (finRot i₀ i)
      let ca' := fun i ↦ ca (finRot i₀ i); let cb' := fun i ↦ cb (finRot i₀ i)
      have hsp' : ∀ i, (rt' i).1 < s ∧ s ≤ (rb' i).1 := fun i ↦ hsp (finRot i₀ i)
      have h1' : ∀ i, A (rt' i) (ca' i) = 0 ∧ B (rt' i) (ca' i) = 1 := fun i ↦ h1 (finRot i₀ i)
      have h2' : ∀ i, A (rt' i) (cb' i) = 1 ∧ B (rt' i) (cb' i) = 0 := fun i ↦ h2 (finRot i₀ i)
      have h3' : ∀ i, A (rb' i) (cb' i) = 0 ∧ B (rb' i) (cb' i) = 1 := fun i ↦ h3 (finRot i₀ i)
      have h4' : ∀ i, A (rb' i) (ca' (finNext i)) = 1 ∧ B (rb' i) (ca' (finNext i)) = 0 :=
        fun i ↦ by simpa [rt', rb', ca', cb', finNext_finRot] using h4 (finRot i₀ i)
      let i_zero : Fin k := ⟨0, by omega⟩; let i_one : Fin k := ⟨1, by omega⟩
      have hmin : ca' i_zero ≤ ca' i_one := by
        simpa only [ca', i_zero, finRot_zero i₀] using hi₀ (finRot i₀ i_one) (mem_univ _)
      have h4_0 := h4' i_zero
      rw [show finNext i_zero = i_one from Fin.ext (Nat.mod_eq_of_lt hk2)] at h4_0
      have hrtb : rt' i_zero < rb' i_zero :=
        Fin.lt_def.mpr (by have := (hsp' i_zero).1; have := (hsp' i_zero).2; omega)
      have hca0_cb0 := col_lt_of_antitone_row htop_row (hsp' i_zero).1 (h1' i_zero).2 (h2' i_zero).2
      have hca1_cb0 := col_lt_of_monotone_row hbot_row (hsp' i_zero).2 h4_0.2 (h3' i_zero).2
      rcases eq_or_lt_of_le hmin with hca_eq | hca_lt
      · exact mkNeg hrtb hca0_cb0 (h1' i_zero).1 (h3' i_zero).1 (h2' i_zero).1
          (hca_eq.symm ▸ h4_0.1)
      · rcases lt_trichotomy (rt' i_zero) (rt' i_one) with hrt_lt | hrt_eq | hrt_gt
        · rcases hA01 (rt' i_one) (cb' i_zero) with hA10 | hA10
          · rcases hA01 (rt' i_one) (ca' i_zero) with hA00 | hA00
            · have hB00 : B (rt' i_one) (ca' i_zero) = 1 := by
                have := htop_row (rt' i_one) (hsp' i_one).1 (le_of_lt hca_lt)
                have := (h1' i_one).2; rcases hB01 (rt' i_one) (ca' i_zero) with h0 | h1 <;> omega
              exact ih (k - 1) (by omega) (by omega) (rt' ∘ finSkip0) (rb' ∘ finSkip0)
                (ca' ∘ finDel1 hk2) (cb' ∘ finSkip0) (fun i ↦ hsp' (finSkip0 i))
                (finDel1_ind hk2 (P := fun i x ↦ A (rt' (finSkip0 i)) (ca' x) = 0 ∧
                    B (rt' (finSkip0 i)) (ca' x) = 1)
                  (fun i hi ↦ by rw [finSkip0_eq_one hk2 hi]; exact ⟨hA00, hB00⟩)
                  (fun i _ ↦ h1' (finSkip0 i)))
                (fun i ↦ h2' (finSkip0 i)) (fun i ↦ h3' (finSkip0 i))
                (fun i ↦ by dsimp; rw [finDel1_finNext_eq_finNext_finSkip0]; exact h4' (finSkip0 i))
            · exact mkNeg hrt_lt hca0_cb0 (h1' i_zero).1 hA10 (h2' i_zero).1 hA00
          · exact mkNeg (Fin.lt_def.mpr (by have := (hsp' i_one).1; have := (hsp' i_zero).2; omega))
              hca1_cb0 (h1' i_one).1 (h3' i_zero).1 hA10 h4_0.1
        · exact mkNeg hrtb hca1_cb0 (hrt_eq ▸ (h1' i_one).1) (h3' i_zero).1 (h2' i_zero).1 h4_0.1
        · rcases hA01 (rt' i_zero) (ca' i_one) with hA01' | hA01'
          · exact mkNeg hrtb hca1_cb0 hA01' (h3' i_zero).1 (h2' i_zero).1 h4_0.1
          · rcases hA01 (rt' i_zero) (cb' i_one) with hA0b1 | hA0b1
            · exact mkNeg hrt_gt (col_lt_of_antitone_row htop_row (hsp' i_one).1
                (h1' i_one).2 (h2' i_one).2) (h1' i_one).1 hA0b1 (h2' i_one).1 hA01'
            · have hB0b1 : B (rt' i_zero) (cb' i_one) = 0 := by
                have := htop_col (rt' i_one) (rt' i_zero) (le_of_lt hrt_gt)
                  (hsp' i_zero).1 (cb' i_one); have := (h2' i_one).2; omega
              exact ih (k - 1) (by omega) (by omega) (rt' ∘ finDel1 hk2) (rb' ∘ finSkip0)
                (ca' ∘ finDel1 hk2) (cb' ∘ finSkip0)
                (finDel1_ind hk2 (P := fun i x ↦ (rt' x).1 < s ∧ s ≤ (rb' (finSkip0 i)).1)
                  (fun i hi ↦ by
                    rw [finSkip0_eq_one hk2 hi]; exact ⟨(hsp' i_zero).1, (hsp' i_one).2⟩)
                  (fun i _ ↦ hsp' (finSkip0 i))) (fun i ↦ h1' (finDel1 hk2 i))
                (finDel1_ind hk2 (P := fun i x ↦ A (rt' x) (cb' (finSkip0 i)) = 1 ∧
                    B (rt' x) (cb' (finSkip0 i)) = 0)
                  (fun i hi ↦ by rw [finSkip0_eq_one hk2 hi]; exact ⟨hA0b1, hB0b1⟩)
                  (fun i _ ↦ h2' (finSkip0 i))) (fun i ↦ h3' (finSkip0 i))
                (fun i ↦ by dsimp; rw [finDel1_finNext_eq_finNext_finSkip0]; exact h4' (finSkip0 i))

private lemma not_forall_same_side_cycle {p q s m : ℕ} (hm : 2 ≤ m)
    {B : Matrix (Fin p) (Fin q) ℕ} (htop_row : ∀ i : Fin p, i.1 < s → Antitone (B i))
    (hbot_row : ∀ i : Fin p, s ≤ i.1 → Monotone (B i)) (rows : Fin m → Fin p) (cols : Fin m → Fin q)
    (hB1 : ∀ t : Fin m, B (rows t) (cols t) = 1)
    (hB0 : ∀ t : Fin m, B (rows t) (cols (finNext t)) = 0) :
    ¬ ∀ t : Fin m, ((rows t).1 < s ↔ (rows (finNext t)).1 < s) := by
  intro hall; let t₀ : Fin m := ⟨0, by omega⟩
  have hconst (d : ℕ) : (rows ⟨d % m, Nat.mod_lt _ (by omega)⟩).1 < s ↔ (rows t₀).1 < s := by
    induction d with
    | zero => simp [t₀]
    | succ d ih => rw [finMod_succ (by omega) d]; exact (hall _).symm.trans ih
  have hsame (t : Fin m) : (rows t).1 < s ↔ (rows t₀).1 < s := by
    simpa [Nat.mod_eq_of_lt t.2] using hconst t.1
  by_cases htop0 : (rows t₀).1 < s
  · exact no_strict_fin_cycle hm cols
      (fun t ↦ col_lt_of_antitone_row htop_row ((hsame t).mpr htop0) (hB1 t) (hB0 t))
  · exact no_strict_fin_cycle hm (Fin.rev ∘ cols) fun t ↦ Fin.rev_lt_rev.mpr
      (col_lt_of_monotone_row hbot_row
        (Nat.le_of_not_lt fun h ↦ htop0 ((hsame t).mp h)) (hB0 t) (hB1 t))

private lemma altCycle_to_allRightCycle {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℕ}
    (hA01 : A.IsZeroOneValued) (hB01 : B.IsZeroOneValued) {s : ℕ}
    (htop_row : ∀ i : Fin p, i.1 < s → Antitone (B i))
    (htop_col : ∀ i j : Fin p, i ≤ j → j.1 < s → ∀ c : Fin q, B j c ≤ B i c)
    (hbot_row : ∀ i : Fin p, s ≤ i.1 → Monotone (B i))
    {m : ℕ} (hm : 2 ≤ m) (rows : Fin m → Fin p) (cols : Fin m → Fin q)
    (hneg : ∀ t : Fin m, A (rows t) (cols t) = 0 ∧ B (rows t) (cols t) = 1)
    (hpos : ∀ t : Fin m, A (rows t) (cols (finNext t)) = 1 ∧ B (rows t) (cols (finNext t)) = 0)
    (hopp : ∀ t : Fin m, ¬ ((rows t).1 < s ↔ (rows (finNext t)).1 < s)) :
    HasNegCheckerboard A := by
  let t₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨k, hk_eq⟩ := Nat.dvd_of_mod_eq_zero <| by
    simpa only [Nat.mod_self, iff_self, true_iff] using
      alt_bool_parity (by omega : 0 < m) (fun t ↦ (rows t).1 < s) hopp m
  let off : Fin m := if (rows t₀).1 < s then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let rows' := fun t ↦ rows (finRot off t); let cols' := fun t ↦ cols (finRot off t)
  have hneg' : ∀ t, A (rows' t) (cols' t) = 0 ∧ B (rows' t) (cols' t) = 1 :=
    fun t ↦ hneg (finRot off t)
  have hpos' : ∀ t, A (rows' t) (cols' (finNext t)) = 1 ∧ B (rows' t) (cols' (finNext t)) = 0 :=
    fun t ↦ by simpa [rows', cols', finNext_finRot] using hpos (finRot off t)
  have htop_init : (rows' ⟨0, by omega⟩).1 < s := by
    dsimp [rows', off]; split_ifs with h0
    · rw [finRot_zero]; exact h0
    · rw [finRot_zero, show (⟨1, by omega⟩ : Fin m) = finNext t₀ from
        Fin.ext (Nat.mod_eq_of_lt hm).symm]; have := hopp t₀; tauto
  have hparity' (d : ℕ) : (rows' ⟨d % m, Nat.mod_lt _ (by omega)⟩).1 < s ↔ d % 2 = 0 := by
    simpa [htop_init] using alt_bool_parity (by omega : 0 < m) (fun t ↦ (rows' t).1 < s)
      (fun t ↦ by simpa [rows', finNext_finRot] using hopp (finRot off t)) d
  have hnext_even (i : Fin k) : finNext (⟨2 * i.1, by omega⟩ : Fin m) = ⟨2 * i.1 + 1, by omega⟩ :=
    Fin.ext (by dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega))
  have hnext_odd (i : Fin k) :
      finNext (⟨2 * i.1 + 1, by omega⟩ : Fin m) = ⟨2 * (finNext i).1, by omega⟩ := by
    ext; dsimp [finNext]; by_cases hi : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show i.1 + 1 = k by omega, Nat.mod_self, show 2 * i.1 + 1 + 1 = m by omega,
        Nat.mod_self, mul_zero]
  refine allRightCycle_hasNegCheckerboard hA01 hB01 htop_row htop_col hbot_row k (by omega)
    (fun i ↦ rows' ⟨2 * i.1, by omega⟩) (fun i ↦ rows' ⟨2 * i.1 + 1, by omega⟩)
    (fun i ↦ cols' ⟨2 * i.1, by omega⟩) (fun i ↦ cols' ⟨2 * i.1 + 1, by omega⟩)
    (fun i ↦ ⟨by simpa [Nat.mod_eq_of_lt (by omega : 2 * i.1 < m)] using
        (hparity' (2 * i.1)).mpr (by omega),
      Nat.le_of_not_lt <| by simpa [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 < m)] using
        (hparity' (2 * i.1 + 1)).not.mpr (by omega)⟩)
    (fun i ↦ hneg' ⟨2 * i.1, by omega⟩)
    (fun i ↦ by simpa only [hnext_even i] using hpos' ⟨2 * i.1, by omega⟩)
    (fun i ↦ hneg' ⟨2 * i.1 + 1, by omega⟩)
    (fun i ↦ by simpa only [hnext_odd i] using hpos' ⟨2 * i.1 + 1, by omega⟩)

private lemma altCycle_hasNegCheckerboard {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℕ}
    (hA01 : A.IsZeroOneValued) (hB01 : B.IsZeroOneValued) {s : ℕ}
    (htop_row : ∀ i : Fin p, i.1 < s → Antitone (B i))
    (htop_col : ∀ i j : Fin p, i ≤ j → j.1 < s → ∀ c : Fin q, B j c ≤ B i c)
    (hbot_row : ∀ i : Fin p, s ≤ i.1 → Monotone (B i))
    (hbot_col : ∀ i j : Fin p, s ≤ i.1 → i ≤ j → ∀ c : Fin q, B i c ≤ B j c) :
    ∀ (m : ℕ), 2 ≤ m → ∀ (rows : Fin m → Fin p) (cols : Fin m → Fin q),
      (∀ t : Fin m, A (rows t) (cols t) = 0 ∧ B (rows t) (cols t) = 1) →
      (∀ t : Fin m, A (rows t) (cols (finNext t)) = 1 ∧ B (rows t) (cols (finNext t)) = 0) →
      HasNegCheckerboard A := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm rows cols hneg hpos
    by_cases hall_opp : ∀ t : Fin m, ¬ ((rows t).1 < s ↔ (rows (finNext t)).1 < s)
    · exact altCycle_to_allRightCycle hA01 hB01 htop_row htop_col hbot_row hm rows cols
        hneg hpos hall_opp
    · push Not at hall_opp; obtain ⟨t_sw, hsame⟩ := hall_opp
      have hm3 : 3 ≤ m := by
        by_contra hm_lt; have hm2 : m = 2 := by omega
        subst hm2; refine not_forall_same_side_cycle (le_refl 2) htop_row hbot_row rows cols
          (fun t ↦ (hneg t).2) (fun t ↦ (hpos t).2) fun t ↦ ?_
        fin_cases t_sw <;> fin_cases t <;> dsimp only [finNext] at hsame ⊢ <;>
          first | exact hsame | exact hsame.symm
      let rows' := fun t ↦ rows (finRot t_sw t); let cols' := fun t ↦ cols (finRot t_sw t)
      have hneg' : ∀ t, A (rows' t) (cols' t) = 0 ∧ B (rows' t) (cols' t) = 1 :=
        fun t ↦ hneg (finRot t_sw t)
      have hpos' : ∀ t, A (rows' t) (cols' (finNext t)) = 1 ∧ B (rows' t) (cols' (finNext t)) = 0 :=
        fun t ↦ by simpa [rows', cols', finNext_finRot] using hpos (finRot t_sw t)
      let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
      let i2 : Fin m := ⟨2, by omega⟩
      have hn0 : finNext i0 = i1 := Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m))
      have hn1 : finNext i1 = i2 := Fin.ext (Nat.mod_eq_of_lt (by omega : 2 < m))
      have hsame0 : (rows' i0).1 < s ↔ (rows' i1).1 < s := by
        simpa only [rows', i0, i1, finRot_zero, finRot_one hm] using hsame
      have hr01_ne : rows' i0 ≠ rows' i1 := fun heq ↦ by
        have hp0 := (hpos' i0).2; have hn1' := (hneg' i1).2; rw [hn0, heq] at hp0; omega
      have hshorten (hA02 : A (rows' i0) (cols' i2) = 1) (hB02 : B (rows' i0) (cols' i2) = 0) :
          HasNegCheckerboard A := by
        refine ih (m - 1) (by omega) (by omega)
          (rows' ∘ finDel1 hm) (cols' ∘ finDel1 hm) (fun t ↦ hneg' (finDel1 hm t)) fun t ↦ ?_
        by_cases ht0 : t.1 = 0
        · rw [Function.comp_apply, Function.comp_apply,
            show finDel1 hm t = i0 from Fin.ext (by simp [finDel1, ht0, i0]),
            finDel1_finNext_eq_finNext_finSkip0, finSkip0_eq_one hm ht0, hn1]; exact ⟨hA02, hB02⟩
        · simpa only [Function.comp_apply, finDel1_finNext_of_pos hm (Nat.pos_of_ne_zero ht0)] using
            hpos' (finDel1 hm t)
      have hpos0 := hpos' i0; rw [hn0] at hpos0; have hpos1 := hpos' i1; rw [hn1] at hpos1
      by_cases htop0 : (rows' i0).1 < s
      · have htop1 : (rows' i1).1 < s := hsame0.mp htop0
        have hc12 := col_lt_of_antitone_row htop_row htop1 (hneg' i1).2 hpos1.2
        have hr10 : rows' i1 < rows' i0 := (lt_or_gt_of_ne hr01_ne).resolve_left fun hlt ↦ by
          have := htop_col (rows' i0) (rows' i1) (le_of_lt hlt) htop1 (cols' i1)
          have := hpos0.2; have := (hneg' i1).2; omega
        rcases hA01 (rows' i0) (cols' i2) with hA02 | hA02
        · exact ⟨rows' i1, rows' i0, cols' i1, cols' i2,
            isNegCheckerboardAt_iff.mpr ⟨hr10, hc12, (hneg' i1).1, hA02, hpos1.1, hpos0.1⟩⟩
        · have := htop_row (rows' i0) htop0 (le_of_lt hc12); have := hpos0.2
          exact hshorten hA02 (by omega)
      · have hbot0 : s ≤ (rows' i0).1 := Nat.le_of_not_lt htop0
        have hbot1 : s ≤ (rows' i1).1 := Nat.le_of_not_lt fun h ↦ htop0 (hsame0.mpr h)
        have hc21 := col_lt_of_monotone_row hbot_row hbot1 hpos1.2 (hneg' i1).2
        have hr01 : rows' i0 < rows' i1 := (lt_or_gt_of_ne hr01_ne).resolve_right fun hgt ↦ by
          have := hbot_col (rows' i1) (rows' i0) hbot1 (le_of_lt hgt) (cols' i1)
          have := hpos0.2; have := (hneg' i1).2; omega
        rcases hA01 (rows' i0) (cols' i2) with hA02 | hA02
        · exact ⟨rows' i0, rows' i1, cols' i2, cols' i1,
            isNegCheckerboardAt_iff.mpr ⟨hr01, hc21, hA02, (hneg' i1).1, hpos0.1, hpos1.1⟩⟩
        · have := hbot_row (rows' i0) hbot0 (le_of_lt hc21); have := hpos0.2
          exact hshorten hA02 (by omega)

private lemma exists_pos_of_sum_eq_zero_of_exists_neg' {ι : Type*} [Fintype ι] {f : ι → ℤ}
    (hsum : ∑ i, f i = 0) {i₀ : ι} (hi₀ : f i₀ < 0) : ∃ i₁, 0 < f i₁ := by
  by_contra h; push Not at h; have hneg : 0 < ∑ i, (-f i) := lt_of_lt_of_le (by omega)
    (Finset.single_le_sum (fun i _ ↦ by have := h i; omega) (Finset.mem_univ i₀))
  simp only [Finset.sum_neg_distrib, hsum, neg_zero, lt_self_iff_false] at hneg

private lemma exists_altCycle_of_ne_binaryMatrixSet {p q : ℕ} {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A B : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C)
    (hB : B ∈ binaryMatrixSet R C) (hne : A ≠ B) :
    ∃ (m : ℕ), 2 ≤ m ∧ ∃ (rows : Fin m → Fin p) (cols : Fin m → Fin q),
      (∀ t : Fin m, A (rows t) (cols t) = 0 ∧ B (rows t) (cols t) = 1) ∧
      (∀ t : Fin m, A (rows t) (cols (finNext t)) = 1 ∧ B (rows t) (cols (finNext t)) = 0) := by
  let M : Matrix (Fin p) (Fin q) ℤ := A.map Int.ofNat - B.map Int.ofNat
  have hM_def (r : Fin p) (c : Fin q) : M r c = (A r c : ℤ) - (B r c : ℤ) := rfl
  have hM_vals (r : Fin p) (c : Fin q) : M r c = -1 ∨ M r c = 0 ∨ M r c = 1 := by
    rcases hA.1 r c with ha | ha <;> rcases hB.1 r c with hb | hb <;> simp [hM_def, ha, hb]
  have hM_mem := mem_zeroRowColSumSubmodule_iff.mp
    (sub_mem_zeroRowColSumSubmodule_of_mem_binaryMatrixSet hB hA)
  have hneg_col (c : Fin q) {r : Fin p} (hr : 0 < M r c) : ∃ r', M r' c = -1 := by
    have hcsum : ∑ r', (-M r' c) = 0 := by
      simpa only [Finset.sum_neg_distrib, colSum_apply, Pi.zero_apply, neg_zero] using
        congrArg Neg.neg (congr_fun hM_mem.2 c)
    obtain ⟨r', hr'⟩ := exists_pos_of_sum_eq_zero_of_exists_neg' hcsum (i₀ := r) (by omega)
    rcases hM_vals r' c with h | h | h <;> [exact ⟨r', h⟩; omega; omega]
  obtain ⟨r₀, c₀, hstart⟩ : ∃ r₀ c₀, M r₀ c₀ = -1 := by
    obtain ⟨r, c, hrc⟩ : ∃ r c, M r c ≠ 0 := by
      by_contra hz; push Not at hz
      exact hne (by ext r c; have := hz r c; rw [hM_def] at this; omega)
    rcases hM_vals r c with h | h | h
    · exact ⟨r, c, h⟩
    · exact (hrc h).elim
    · exact let ⟨r', hr'⟩ := hneg_col c (r := r) (by omega); ⟨r', c, hr'⟩
  let State := {rc : Fin p × Fin q // M rc.1 rc.2 = -1}
  have hnext_col (x : State) : ∃ c : Fin q, M x.1.1 c = 1 := by
    have hrsum : ∑ c : Fin q, M x.1.1 c = 0 := by
      simpa only [rowSum_apply, Pi.zero_apply] using congr_fun hM_mem.1 x.1.1
    obtain ⟨c, hc⟩ := exists_pos_of_sum_eq_zero_of_exists_neg' hrsum (by rw [x.2]; omega)
    rcases hM_vals x.1.1 c with h | h | h <;> [omega; omega; exact ⟨c, h⟩]
  let midColOf (x : State) : Fin q := Classical.choose (hnext_col x)
  have hmidColOf (x : State) : M x.1.1 (midColOf x) = 1 := Classical.choose_spec (hnext_col x)
  have hnext_row (x : State) : ∃ r : Fin p, M r (midColOf x) = -1 :=
    hneg_col (midColOf x) (by rw [hmidColOf x]; omega)
  let step (x : State) : State :=
    ⟨(Classical.choose (hnext_row x), midColOf x), Classical.choose_spec (hnext_row x)⟩
  let seq (n : ℕ) : State := step^[n] ⟨(r₀, c₀), hstart⟩
  have hseq_neg (n : ℕ) : M (seq (n + 1)).1.1 (midColOf (seq n)) = -1 := by
    simpa only [seq, Function.iterate_succ_apply'] using (step (seq n)).2
  obtain ⟨u, v, huv, hrow_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (p + 1) ↦ (seq i.1).1.1) (by simp); wlog hlt : u.1 < v.1 generalizing u v with H
  · exact H v u huv.symm hrow_eq.symm
      (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ huv (Fin.ext h.symm))
  set m := v.1 - u.1; have hm_pos : 0 < m := by omega
  let rows := fun t : Fin m ↦ (seq (u.1 + t.1)).1.1
  let cols_pos := fun t : Fin m ↦ midColOf (seq (u.1 + t.1))
  have hpos_m : ∀ t : Fin m, M (rows t) (cols_pos t) = 1 := fun t ↦ hmidColOf (seq (u.1 + t.1))
  have hneg_m : ∀ t : Fin m, M (rows (finNext t)) (cols_pos t) = -1 := fun t ↦ by
    by_cases hlast : t.1 + 1 < m
    · simpa only [rows, cols_pos, show finNext t = ⟨t.1 + 1, hlast⟩ from
        Fin.ext (Nat.mod_eq_of_lt hlast), Nat.add_assoc] using hseq_neg (u.1 + t.1)
    · rw [show finNext t = ⟨0, hm_pos⟩ from
        Fin.ext (by simp [finNext, show t.1 + 1 = m by omega])]
      simpa only [rows, cols_pos, add_zero, hrow_eq,
        show v.1 = u.1 + t.1 + 1 by omega] using hseq_neg (u.1 + t.1)
  have hm2 : 2 ≤ m := Nat.succ_le_of_lt <| lt_of_le_of_ne hm_pos fun hm1 ↦ by
    have := hpos_m ⟨0, hm_pos⟩; have h2 := hneg_m ⟨0, hm_pos⟩
    rw [show finNext (⟨0, hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ from
      Fin.ext (by dsimp [finNext]; rw [← hm1])] at h2; omega
  let cols := fun t : Fin m ↦ cols_pos (finPrev t)
  refine ⟨m, hm2, rows, cols, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hm := hneg_m (finPrev t); rw [finNext_finPrev] at hm
    have := hA.1 (rows t) (cols t); have := hB.1 (rows t) (cols t)
    change M (rows t) (cols t) = -1 at hm; rw [hM_def] at hm; omega
  · have hm : M (rows t) (cols (finNext t)) = 1 := by
      dsimp only [cols]; rw [finPrev_finNext]; exact hpos_m t
    have := hA.1 (rows t) (cols (finNext t)); have := hB.1 (rows t) (cols (finNext t))
    rw [hM_def] at hm; omega

private lemma exists_negCheckerboard_of_ne_of_isSplitZebra {p q : ℕ}
    {R : Fin p → ℕ} {C : Fin q → ℕ} {A B : Matrix (Fin p) (Fin q) ℕ}
    (hA : A ∈ binaryMatrixSet R C) (hB : B ∈ binaryMatrixSet R C)
    (hsplit : IsSplitZebra B) (hne : A ≠ B) : HasNegCheckerboard A := by
  have hhoriz {m n : ℕ} {R' : Fin m → ℕ} {C' : Fin n → ℕ} {X Y : Matrix (Fin m) (Fin n) ℕ}
      (hX : X ∈ binaryMatrixSet R' C') (hY : Y ∈ binaryMatrixSet R' C')
      (hYsplit : IsHorizSplitZebra Y) (hXYne : X ≠ Y) : HasNegCheckerboard X := by
    obtain ⟨hY01, s, _, htop_row, htop_col, hbot_row, hbot_col⟩ :=
      isHorizSplitZebra_iff_exists_threshold.mp hYsplit
    obtain ⟨m', hm2, rows, cols, hneg, hpos⟩ := exists_altCycle_of_ne_binaryMatrixSet hX hY hXYne
    exact altCycle_hasNegCheckerboard hX.1 hY01 htop_row htop_col hbot_row hbot_col
      m' hm2 rows cols hneg hpos
  rcases hsplit with hBh | hBv
  · exact hhoriz hA hB hBh hne
  · rw [← hasNegCheckerboard_transpose_iff]
    exact hhoriz (transpose_mem_binaryMatrixSet_iff.mpr hA)
      (transpose_mem_binaryMatrixSet_iff.mpr hB) ((isVertSplitZebra_iff_transpose B).mp hBv)
      (transpose_inj.ne.mpr hne)

/-- If `B ∈ binaryMatrixSet R C` is a split zebra or a split anti-zebra, then any
`A ∈ binaryMatrixSet R C` with no negative checkerboards equals `B`. -/
theorem eq_of_not_hasNegCheckerboard_of_isSplitZebra_or_isSplitAntiZebra {p q : ℕ}
    {R : Fin p → ℕ} {C : Fin q → ℕ} {A B : Matrix (Fin p) (Fin q) ℕ}
    (hB : B ∈ binaryMatrixSet R C) (hsplit : IsSplitZebra B ∨ IsSplitAntiZebra B)
    (hA : A ∈ binaryMatrixSet R C) (hno : ¬ HasNegCheckerboard A) : A = B := by
  by_contra hne; apply hno; rcases hsplit with hZ | hAZ
  · exact exists_negCheckerboard_of_ne_of_isSplitZebra hA hB hZ hne
  · obtain ⟨_, hZ⟩ := isSplitAntiZebra_iff_verticalReflection_binaryComplement.mp hAZ
    have hne' : verticalReflection (binaryComplement A) ≠
        verticalReflection (binaryComplement B) := fun heq ↦ hne <| by
      have h1 := congrArg (fun X ↦ binaryComplement (verticalReflection X)) heq
      rwa [verticalReflection_verticalReflection, verticalReflection_verticalReflection,
        IsZeroOneValued.binaryComplement_binaryComplement hA.1,
        IsZeroOneValued.binaryComplement_binaryComplement hB.1] at h1
    have hneg' := exists_negCheckerboard_of_ne_of_isSplitZebra
      (verticalReflection_mem_binaryMatrixSet_iff.mpr
        (binaryComplement_mem_binaryMatrixSet_of_mem hA))
      (verticalReflection_mem_binaryMatrixSet_iff.mpr
        (binaryComplement_mem_binaryMatrixSet_of_mem hB)) hZ hne'
    exact (IsZeroOneValued.hasNegCheckerboard_binaryComplement_verticalReflection_iff hA.1).mp
      (binaryComplement_verticalReflection A ▸ hneg')

/-- A split zebra or split anti-zebra `B ∈ binaryMatrixSet R C` is a sink in
`orientedMatrixDigraph R C`. -/
theorem isSink_orientedMatrixDigraph_of_isSplitZebra_or_isSplitAntiZebra {p q : ℕ}
    {R : Fin p → ℕ} {C : Fin q → ℕ} {B : Matrix (Fin p) (Fin q) ℕ}
    (hB : B ∈ binaryMatrixSet R C) (hsplit : IsSplitZebra B ∨ IsSplitAntiZebra B) :
    (orientedMatrixDigraph R C).IsSink ⟨B, hB⟩ := isSink_orientedMatrixDigraph_iff.mpr
  (hsplit.elim (·.isZebra.not_hasNegCheckerboard) (·.isAntiZebra.not_hasNegCheckerboard))

/-- If `B ∈ binaryMatrixSet R C` is a split zebra or a split anti-zebra, then `⟨B, hB⟩` is the
unique sink in `orientedMatrixDigraph R C`. -/
theorem existsUnique_isSink_orientedMatrixDigraph_of_isSplitZebra_or_isSplitAntiZebra {p q : ℕ}
    {R : Fin p → ℕ} {C : Fin q → ℕ} {B : Matrix (Fin p) (Fin q) ℕ}
    (hB : B ∈ binaryMatrixSet R C) (hsplit : IsSplitZebra B ∨ IsSplitAntiZebra B) :
    ∃! S : binaryMatrixSet R C, (orientedMatrixDigraph R C).IsSink S :=
  ⟨⟨B, hB⟩, isSink_orientedMatrixDigraph_of_isSplitZebra_or_isSplitAntiZebra hB hsplit,
    fun S hS ↦ Subtype.ext (eq_of_not_hasNegCheckerboard_of_isSplitZebra_or_isSplitAntiZebra
      hB hsplit S.2 (isSink_orientedMatrixDigraph_iff.mp hS))⟩

end UniqueSinks

/-! ### 4. Corollaries 2–3 and joint intended-domain non-vacuity witnesses -/

section Corollaries
variable {p q : ℕ}

/-- If `B ∈ binaryMatrixSet R C` is a split zebra or a split anti-zebra, then `⟨B, hB⟩` is
reachable in `orientedMatrixDigraph R C` from every matrix `⟨A, hA⟩`. -/
theorem reflTransGen_orientedMatrixDigraph_of_isSplit {R : Fin p → ℕ} {C : Fin q → ℕ}
    {B : Matrix (Fin p) (Fin q) ℕ} (hB : B ∈ binaryMatrixSet R C)
    (hsplit : IsSplitZebra B ∨ IsSplitAntiZebra B) {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A ∈ binaryMatrixSet R C) :
    ReflTransGen (orientedMatrixDigraph R C).Adj ⟨A, hA⟩ ⟨B, hB⟩ := by
  obtain ⟨S, hS, hAS⟩ := exists_isSink_reflTransGen_orientedMatrixDigraph ⟨A, hA⟩
  have hSB : S = ⟨B, hB⟩ := Subtype.ext
    (eq_of_not_hasNegCheckerboard_of_isSplitZebra_or_isSplitAntiZebra
      hB hsplit S.2 (isSink_orientedMatrixDigraph_iff.mp hS))
  exact hSB ▸ hAS

/-- A split zebra or split anti-zebra `B ∈ binaryMatrixSet R C` can be reached from every
`A ∈ binaryMatrixSet R C` by a finite sequence of positive checkerboard switches. -/
theorem reflTransGen_posSwitchStep_of_isSplit {R : Fin p → ℕ} {C : Fin q → ℕ}
    {B : Matrix (Fin p) (Fin q) ℕ} (hB : B ∈ binaryMatrixSet R C)
    (hsplit : IsSplitZebra B ∨ IsSplitAntiZebra B) {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A ∈ binaryMatrixSet R C) : ReflTransGen PosSwitchStep A B :=
  reflTransGen_orientedMatrixDigraph_adj_iff.mp
    (reflTransGen_orientedMatrixDigraph_of_isSplit hB hsplit hA)

/-- A matrix `A ∈ binaryMatrixSet R C` whose complement `binaryComplement A` is a split zebra or
split anti-zebra is a source in `orientedMatrixDigraph R C`. -/
theorem isSource_orientedMatrixDigraph_of_binaryComplement_isSplit {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C)
    (hsplit : IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A)) :
    (orientedMatrixDigraph R C).IsSource ⟨A, hA⟩ := by
  simpa only [isSource_orientedMatrixDigraph_iff,
    ← IsZeroOneValued.hasNegCheckerboard_binaryComplement_iff hA.1]
    using hsplit.elim (·.isZebra.not_hasNegCheckerboard) (·.isAntiZebra.not_hasNegCheckerboard)

/-- If `A ∈ binaryMatrixSet R C` has complement `binaryComplement A` that is a split zebra or split
anti-zebra, then any `A' ∈ binaryMatrixSet R C` without positive checkerboards equals `A`. -/
theorem eq_of_not_hasPosCheckerboard_of_binaryComplement_isSplit {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C)
    (hsplit : IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A))
    {A' : Matrix (Fin p) (Fin q) ℕ} (hA' : A' ∈ binaryMatrixSet R C)
    (hno : ¬ HasPosCheckerboard A') : A' = A := by
  have hinv := congrArg binaryComplement <|
    eq_of_not_hasNegCheckerboard_of_isSplitZebra_or_isSplitAntiZebra
      (binaryComplement_mem_binaryMatrixSet_of_mem hA) hsplit
      (binaryComplement_mem_binaryMatrixSet_of_mem hA')
      ((IsZeroOneValued.hasNegCheckerboard_binaryComplement_iff hA'.1).not.mpr hno)
  rwa [IsZeroOneValued.binaryComplement_binaryComplement hA'.1,
    IsZeroOneValued.binaryComplement_binaryComplement hA.1] at hinv

/-- If `A ∈ binaryMatrixSet R C` has complement `binaryComplement A` that is a split zebra or split
anti-zebra, then `⟨A, hA⟩` is the unique source in `orientedMatrixDigraph R C`. -/
theorem existsUnique_isSource_orientedMatrixDigraph_of_binaryComplement_isSplit
    {R : Fin p → ℕ} {C : Fin q → ℕ} {A : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C)
    (hsplit : IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A)) :
    ∃! S : binaryMatrixSet R C, (orientedMatrixDigraph R C).IsSource S :=
  ⟨⟨A, hA⟩, isSource_orientedMatrixDigraph_of_binaryComplement_isSplit hA hsplit,
    fun S hS ↦ Subtype.ext (eq_of_not_hasPosCheckerboard_of_binaryComplement_isSplit
      hA hsplit S.2 (isSource_orientedMatrixDigraph_iff.mp hS))⟩

/-- If `A ∈ binaryMatrixSet R C` has complement `binaryComplement A` that is a split zebra or split
anti-zebra, then `⟨A, hA⟩` reaches every `⟨A', hA'⟩` in `orientedMatrixDigraph R C`. -/
theorem reflTransGen_orientedMatrixDigraph_of_binaryComplement_isSplit
    {R : Fin p → ℕ} {C : Fin q → ℕ} {A : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C)
    (hsplit : IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A))
    {A' : Matrix (Fin p) (Fin q) ℕ} (hA' : A' ∈ binaryMatrixSet R C) :
    ReflTransGen (orientedMatrixDigraph R C).Adj ⟨A, hA⟩ ⟨A', hA'⟩ := by
  obtain ⟨S, hS, hSA'⟩ := exists_isSource_reflTransGen_orientedMatrixDigraph ⟨A', hA'⟩
  have hSA : S = ⟨A, hA⟩ := Subtype.ext (eq_of_not_hasPosCheckerboard_of_binaryComplement_isSplit
    hA hsplit S.2 (isSource_orientedMatrixDigraph_iff.mp hS))
  exact hSA ▸ hSA'

private lemma binaryComplement_isSplit_of_eq {A : Matrix (Fin p) (Fin q) ℕ}
    (h : ∃ Z : Matrix (Fin p) (Fin q) ℕ,
      (IsSplitZebra Z ∨ IsSplitAntiZebra Z) ∧ A = binaryComplement Z) :
    IsSplitZebra (binaryComplement A) ∨ IsSplitAntiZebra (binaryComplement A) := by
  obtain ⟨Z, hZ, rfl⟩ := h
  rwa [IsZeroOneValued.binaryComplement_binaryComplement
    (hZ.elim (·.isZebra.1) (·.isAntiZebra.isZeroOneValued))]

/-- If `A ∈ binaryMatrixSet R C` equals `binaryComplement Z` for a split zebra or split anti-zebra
`Z`, then `⟨A, hA⟩` is the unique source in `orientedMatrixDigraph R C`. -/
theorem existsUnique_isSource_orientedMatrixDigraph_of_eq_binaryComplement_isSplit
    {R : Fin p → ℕ} {C : Fin q → ℕ} {A : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C)
    (hcomp : ∃ Z : Matrix (Fin p) (Fin q) ℕ,
      (IsSplitZebra Z ∨ IsSplitAntiZebra Z) ∧ A = binaryComplement Z) :
    ∃! S : binaryMatrixSet R C, (orientedMatrixDigraph R C).IsSource S :=
  existsUnique_isSource_orientedMatrixDigraph_of_binaryComplement_isSplit hA
    (binaryComplement_isSplit_of_eq hcomp)

/-- If `A ∈ binaryMatrixSet R C` equals `binaryComplement Z` for a split zebra or split anti-zebra
`Z`, then every `A' ∈ binaryMatrixSet R C` is reachable from `A` by positive checkerboard
switches. -/
theorem reflTransGen_posSwitchStep_of_eq_binaryComplement_isSplit
    {R : Fin p → ℕ} {C : Fin q → ℕ} {A : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C)
    (hcomp : ∃ Z : Matrix (Fin p) (Fin q) ℕ,
      (IsSplitZebra Z ∨ IsSplitAntiZebra Z) ∧ A = binaryComplement Z)
    {A' : Matrix (Fin p) (Fin q) ℕ} (hA' : A' ∈ binaryMatrixSet R C) :
    ReflTransGen PosSwitchStep A A' :=
  reflTransGen_orientedMatrixDigraph_adj_iff.mp
    (reflTransGen_orientedMatrixDigraph_of_binaryComplement_isSplit
      hA (binaryComplement_isSplit_of_eq hcomp) hA')

end Corollaries

/-! ### 4. Concrete `6 × 6` zebra and anti-zebra benchmark matrices -/

section ExampleZebrasAndAntiZebras

/-- Concrete `6 × 6` non-split zebra matrix whose nested and anti-nested parts overlap both
horizontally and vertically. -/
def exampleZebraA : Matrix (Fin 6) (Fin 6) ℕ :=
  Matrix.of ![![1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 0, 0], ![1, 1, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1]]

/-- Concrete `6 × 6` non-split anti-zebra matrix equal to the `{0, 1}` complement of the vertical
reflection of `exampleZebraA`. -/
def exampleAntiZebraB : Matrix (Fin 6) (Fin 6) ℕ :=
  Matrix.of ![![1, 1, 0, 0, 0, 0], ![0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 0],
    ![0, 0, 1, 1, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1]]

/-- Concrete `6 × 6` horizontally split zebra matrix whose top three rows are nested and bottom
three rows are anti-nested. -/
def exampleSplitZebraA' : Matrix (Fin 6) (Fin 6) ℕ :=
  Matrix.of ![![1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 0, 0], ![1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1]]

/-- Concrete `6 × 6` horizontally split anti-zebra matrix equal to the `{0, 1}` complement of the
vertical reflection of `exampleSplitZebraA'`. -/
def exampleSplitAntiZebraB' : Matrix (Fin 6) (Fin 6) ℕ :=
  Matrix.of ![![1, 1, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 1, 0],
    ![0, 0, 1, 1, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1]]

lemma exampleZebraA_def : exampleZebraA =
    Matrix.of ![![1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 0, 0], ![1, 1, 0, 0, 0, 1],
      ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1]] := rfl
lemma exampleAntiZebraB_def : exampleAntiZebraB =
    Matrix.of ![![1, 1, 0, 0, 0, 0], ![0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 0],
      ![0, 0, 1, 1, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1]] := rfl
lemma exampleSplitZebraA'_def : exampleSplitZebraA' =
    Matrix.of ![![1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 0, 0], ![1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1]] := rfl
lemma exampleSplitAntiZebraB'_def : exampleSplitAntiZebraB' =
    Matrix.of ![![1, 1, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 1, 0],
      ![0, 0, 1, 1, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1]] := rfl

private lemma isNested_of_lt_antitone {p q : ℕ} {f : Fin p → ℕ} (hf : Antitone f) :
    IsNested (Matrix.of fun (i : Fin p) (j : Fin q) ↦ if j.1 < f i then 1 else 0) := by
  rw [isNested_iff]
  refine ⟨fun i j ↦ by simp only [of_apply]; split_ifs <;> simp,
    fun i k l hkl ⟨hk, hl⟩ ↦ ?_, fun i j k hij ⟨hi, hj⟩ ↦ ?_⟩
  · have hkl' : k.1 < l.1 := hkl
    simp only [of_apply] at hk hl; split_ifs at hk hl; omega
  · have hle : f j ≤ f i := hf (le_of_lt hij)
    simp only [of_apply] at hi hj; split_ifs at hi hj; omega

private lemma isAntiNested_of_le_antitone {p q : ℕ} {g : Fin p → ℕ} (hg : Antitone g) :
    IsAntiNested (Matrix.of fun (i : Fin p) (j : Fin q) ↦ if g i ≤ j.1 then 1 else 0) := by
  rw [isAntiNested_iff]
  refine ⟨fun i j ↦ by simp only [of_apply]; split_ifs <;> simp,
    fun i k l hkl ⟨hk, hl⟩ ↦ ?_, fun i j k hij ⟨hi, hj⟩ ↦ ?_⟩
  · have hkl' : k.1 < l.1 := hkl
    simp only [of_apply] at hk hl; split_ifs at hk hl; omega
  · have hle : g j ≤ g i := hg (le_of_lt hij)
    simp only [of_apply] at hi hj; split_ifs at hi hj; omega

private lemma not_isHorizSplitZebra_of_row_mixed {A : Matrix (Fin 6) (Fin 6) ℕ} (i : Fin 6)
    (h1 : A i 1 = 1) (h2 : A i 2 = 0) (h4 : A i 4 = 0) (h5 : A i 5 = 1) :
    ¬ IsHorizSplitZebra A := by
  intro hhoriz
  obtain ⟨-, s, _, htop, _, hbot, _⟩ := isHorizSplitZebra_iff_exists_threshold.mp hhoriz
  rcases lt_or_ge i.1 s with hs | hs
  · have hle := htop i hs (show (4 : Fin 6) ≤ 5 by decide); omega
  · have hle := hbot i hs (show (1 : Fin 6) ≤ 2 by decide); omega

/-- `exampleZebraA` is a zebra matrix. -/
theorem isZebra_exampleZebraA : IsZebra exampleZebraA := by
  have h01 : exampleZebraA.IsZeroOneValued := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [exampleZebraA]
  let f : Fin 6 → ℕ := ![5, 4, 2, 1, 1, 0]
  let g : Fin 6 → ℕ := ![6, 6, 5, 5, 4, 2]
  have hf : Antitone f := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
  have hg : Antitone g := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
  refine ⟨h01, Matrix.of (fun i j ↦ if j.1 < f i then 1 else 0),
    Matrix.of (fun i j ↦ if g i ≤ j.1 then 1 else 0),
    isNested_of_lt_antitone hf, isAntiNested_of_le_antitone hg, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `exampleZebraA` is neither horizontally nor vertically split. -/
theorem not_isSplitZebra_exampleZebraA : ¬ IsSplitZebra exampleZebraA := by
  rintro (hhoriz | hvert)
  · exact not_isHorizSplitZebra_of_row_mixed 2 rfl rfl rfl rfl hhoriz
  · exact not_isHorizSplitZebra_of_row_mixed 2 rfl rfl rfl rfl
      ((isVertSplitZebra_iff_transpose exampleZebraA).mp hvert)

/-- `exampleSplitZebraA'` is a horizontally split zebra matrix. -/
theorem isHorizSplitZebra_exampleSplitZebraA' : IsHorizSplitZebra exampleSplitZebraA' := by
  have h01 : exampleSplitZebraA'.IsZeroOneValued := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [exampleSplitZebraA']
  let f : Fin 6 → ℕ := ![5, 4, 2, 0, 0, 0]
  let g : Fin 6 → ℕ := ![6, 6, 6, 5, 4, 2]
  have hf : Antitone f := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
  have hg : Antitone g := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
  refine ⟨h01, Matrix.of (fun i j ↦ if j.1 < f i then 1 else 0),
    Matrix.of (fun i j ↦ if g i ≤ j.1 then 1 else 0),
    isNested_of_lt_antitone hf, isAntiNested_of_le_antitone hg, ?_, fun i ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rcases lt_or_ge i.1 3 with hi | hi
    · right; intro k
      have hgi : g i = 6 := by fin_cases i <;> simp_all [g]
      simp [hgi, not_le_of_gt k.2]
    · left; intro k
      have hfi : f i = 0 := by fin_cases i <;> simp_all [f]
      simp [hfi]

/-- `exampleAntiZebraB` equals the `{0, 1}` complement of the vertical reflection of
`exampleZebraA`. -/
theorem exampleAntiZebraB_eq :
    exampleAntiZebraB = binaryComplement (verticalReflection exampleZebraA) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `exampleSplitAntiZebraB'` equals the `{0, 1}` complement of the vertical reflection of
`exampleSplitZebraA'`. -/
theorem exampleSplitAntiZebraB'_eq :
    exampleSplitAntiZebraB' = binaryComplement (verticalReflection exampleSplitZebraA') := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Complete verification of the four `6 × 6` zebra and anti-zebra benchmark matrices:
* `exampleZebraA` is a zebra that is neither horizontally nor vertically split;
* `exampleSplitZebraA'` is a horizontally split zebra;
* `exampleAntiZebraB` is the `{0, 1}` complement of the vertical reflection of `exampleZebraA`,
  and is a non-split anti-zebra;
* `exampleSplitAntiZebraB'` is the `{0, 1}` complement of the vertical reflection of
  `exampleSplitZebraA'`, and is a horizontally split anti-zebra. -/
theorem example_zebra_and_antiZebra :
    (IsZebra exampleZebraA ∧ ¬ IsSplitZebra exampleZebraA) ∧
    (IsHorizSplitZebra exampleSplitZebraA' ∧ IsSplitZebra exampleSplitZebraA') ∧
    (exampleAntiZebraB = binaryComplement (verticalReflection exampleZebraA) ∧
      IsAntiZebra exampleAntiZebraB ∧ ¬ IsSplitAntiZebra exampleAntiZebraB) ∧
    (exampleSplitAntiZebraB' = binaryComplement (verticalReflection exampleSplitZebraA') ∧
      IsHorizSplitAntiZebra exampleSplitAntiZebraB' ∧
      IsSplitAntiZebra exampleSplitAntiZebraB') := by
  have hZ : IsZebra exampleZebraA := isZebra_exampleZebraA
  have hnS : ¬ IsSplitZebra exampleZebraA := not_isSplitZebra_exampleZebraA
  have hS' : IsHorizSplitZebra exampleSplitZebraA' := isHorizSplitZebra_exampleSplitZebraA'
  have hB_anti : IsAntiZebra exampleAntiZebraB := ⟨exampleZebraA, hZ, exampleAntiZebraB_eq⟩
  have hnB_split : ¬ IsSplitAntiZebra exampleAntiZebraB := by
    rw [exampleAntiZebraB_eq,
      IsZeroOneValued.isSplitAntiZebra_binaryComplement_verticalReflection_iff hZ.1]
    exact hnS
  have hB'_hsplit : IsHorizSplitAntiZebra exampleSplitAntiZebraB' :=
    ⟨exampleSplitZebraA', hS', exampleSplitAntiZebraB'_eq⟩
  exact ⟨⟨hZ, hnS⟩, ⟨hS', hS'.isSplitZebra⟩, ⟨exampleAntiZebraB_eq, hB_anti, hnB_split⟩,
    ⟨exampleSplitAntiZebraB'_eq, hB'_hsplit, hB'_hsplit.isSplitAntiZebra⟩⟩

end ExampleZebrasAndAntiZebras

/-! ### 5. Corollaries 2–3 and joint intended-domain non-vacuity witnesses -/

section Witnesses

private lemma negSwitch_mem_of_isPosCheckerboard {p q : ℕ} {B : Matrix (Fin p) (Fin q) ℕ}
    (hB : B ∈ binaryMatrixSet B.rowSum B.colSum) {i j : Fin p} {k l : Fin q}
    (hpos : IsPosCheckerboardAt B i j k l) :
    negSwitch B i j k l ∈ binaryMatrixSet B.rowSum B.colSum :=
  AdjCheckerboardSwitch.mem_binaryMatrixSet hB
    (.inr ⟨i, j, k, l, isPosCheckerboardAt_iff.mp hpos, rfl⟩)

private lemma switch_ne_at {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℕ} (i : Fin p) (k : Fin q)
    (h : A i k ≠ B i k) : A ≠ B := fun heq ↦ h (congr_fun (congr_fun heq i) k)

/-- Joint non-vacuity witness on `exampleSplitZebraA'`: its `binaryMatrixSet R C` is non-singleton
(via `negSwitch` at `(2, 3, 0, 5)`), avoids forbidden patterns/sub-vectors, and has unique sink. -/
theorem exampleSplitZebraA'_joint_witness :
    let B := exampleSplitZebraA'; let A₀ := negSwitch B 2 3 0 5
    ∃ (hB : B ∈ binaryMatrixSet B.rowSum B.colSum) (hA₀ : A₀ ∈ binaryMatrixSet B.rowSum B.colSum),
      A₀ ≠ B ∧ HasNegCheckerboard A₀ ∧ HasNoFullRowCol B ∧
      ¬ HasZebraForbiddenH B ∧ ¬ HasZebraForbiddenV B ∧
      HasSubCol101 B ∧ ¬ HasSubRow101 B ∧ ¬ HasSubRow010 B ∧ ¬ HasSubCol010 B ∧
      (orientedMatrixDigraph B.rowSum B.colSum).IsSink ⟨B, hB⟩ ∧
      (∀ S : binaryMatrixSet B.rowSum B.colSum,
        (orientedMatrixDigraph B.rowSum B.colSum).IsSink S → S = ⟨B, hB⟩) ∧
      (orientedMatrixDigraph B.rowSum B.colSum).Adj ⟨A₀, hA₀⟩ ⟨B, hB⟩ ∧
      ReflTransGen (orientedMatrixDigraph B.rowSum B.colSum).Adj ⟨A₀, hA₀⟩ ⟨B, hB⟩ := by
  have hB_split := isHorizSplitZebra_exampleSplitZebraA'
  have hB := mem_binaryMatrixSet_iff.mpr ⟨hB_split.isZebra.1, rfl, rfl⟩
  have hpos : IsPosCheckerboardAt exampleSplitZebraA' 2 3 0 5 := by
    rw [isPosCheckerboardAt_iff, exampleSplitZebraA'_def]; decide
  have hA₀ := negSwitch_mem_of_isPosCheckerboard hB hpos
  refine ⟨hB, hA₀,
    switch_ne_at 2 0 (by rw [negSwitch_apply_ik, exampleSplitZebraA'_def]; decide),
    ⟨2, 3, 0, 5, isNegCheckerboardAt_negSwitch (by decide) (by decide)⟩,
    ⟨fun i ↦ by rw [exampleSplitZebraA'_def]; fin_cases i <;> decide,
     fun k ↦ by rw [exampleSplitZebraA'_def]; fin_cases k <;> decide⟩,
    hB_split.isZebra.not_hasZebraForbidden.1, hB_split.isZebra.not_hasZebraForbidden.2,
    ⟨1, 2, 5, 2, by rw [exampleSplitZebraA'_def]; decide⟩,
    hB_split.not_hasSubVectors.1, hB_split.not_hasSubVectors.2.1, hB_split.not_hasSubVectors.2.2,
    isSink_orientedMatrixDigraph_of_isSplitZebra_or_isSplitAntiZebra
      hB (.inl hB_split.isSplitZebra),
    fun S hS ↦ Subtype.ext (eq_of_not_hasNegCheckerboard_of_isSplitZebra_or_isSplitAntiZebra hB
      (.inl hB_split.isSplitZebra) S.2 ((isSink_orientedMatrixDigraph_iff).mp hS)),
    by rw [orientedMatrixDigraph_adj, posSwitchStep_iff]; rw [isPosCheckerboardAt_iff] at hpos
       exact ⟨2, 3, 0, 5, isNegCheckerboardAt_negSwitch (by decide) (by decide),
         (posSwitch_negSwitch
           (by decide) (by decide) hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2).symm⟩,
    reflTransGen_orientedMatrixDigraph_of_isSplit hB (.inl hB_split.isSplitZebra) hA₀⟩

/-- Joint non-vacuity witness on `exampleSplitAntiZebraB'` (unique sink) and
`binaryComplement exampleSplitZebraA'` (unique source) in their respective `6 × 6` classes. -/
theorem exampleSplitAntiZebraB'_and_complement_joint_witness :
    let B' := exampleSplitAntiZebraB'; let B₀ := negSwitch B' 2 3 0 5
    let S := binaryComplement exampleSplitZebraA'; let S₁ := posSwitch S 2 3 0 5
    (∃ (hB' : B' ∈ binaryMatrixSet B'.rowSum B'.colSum)
        (hB₀ : B₀ ∈ binaryMatrixSet B'.rowSum B'.colSum), B₀ ≠ B' ∧ HasNoEmptyRowCol B' ∧
      ¬ HasAntiZebraForbiddenH B' ∧ ¬ HasAntiZebraForbiddenV B' ∧
      HasSubCol010 B' ∧ ¬ HasSubRow010 B' ∧ ¬ HasSubRow101 B' ∧ ¬ HasSubCol101 B' ∧
      (∀ X : binaryMatrixSet B'.rowSum B'.colSum,
        (orientedMatrixDigraph B'.rowSum B'.colSum).IsSink X → X = ⟨B', hB'⟩) ∧
      ReflTransGen (orientedMatrixDigraph B'.rowSum B'.colSum).Adj ⟨B₀, hB₀⟩ ⟨B', hB'⟩) ∧
    (∃ (hS : S ∈ binaryMatrixSet S.rowSum S.colSum)
        (hS₁ : S₁ ∈ binaryMatrixSet S.rowSum S.colSum), S₁ ≠ S ∧
      (∀ X : binaryMatrixSet S.rowSum S.colSum,
        (orientedMatrixDigraph S.rowSum S.colSum).IsSource X → X = ⟨S, hS⟩) ∧
      ReflTransGen (orientedMatrixDigraph S.rowSum S.colSum).Adj ⟨S, hS⟩ ⟨S₁, hS₁⟩) := by
  have hB'_hsplit := example_zebra_and_antiZebra.2.2.2.2.1
  have hB' := mem_binaryMatrixSet_iff.mpr ⟨hB'_hsplit.isAntiZebra.isZeroOneValued, rfl, rfl⟩
  have hB₀ := negSwitch_mem_of_isPosCheckerboard hB' (i := 2) (j := 3) (k := 0) (l := 5)
    (by rw [isPosCheckerboardAt_iff, exampleSplitAntiZebraB'_def]; decide)
  let S := binaryComplement exampleSplitZebraA'; have hA' := isHorizSplitZebra_exampleSplitZebraA'
  have hS := mem_binaryMatrixSet_iff.mpr
    ⟨isZeroOneValued_binaryComplement exampleSplitZebraA', rfl, rfl⟩
  have hS_split : IsSplitZebra (binaryComplement S) :=
    (show binaryComplement S = exampleSplitZebraA' from
      IsZeroOneValued.binaryComplement_binaryComplement hA'.isZebra.1) ▸ hA'.isSplitZebra
  have hS₁ : posSwitch S 2 3 0 5 ∈ binaryMatrixSet S.rowSum S.colSum :=
    AdjCheckerboardSwitch.mem_binaryMatrixSet hS (.inl ⟨2, 3, 0, 5, by
      rw [isNegCheckerboardAt_iff]; simp only [binaryComplement_apply]
      rw [exampleSplitZebraA'_def]; decide, rfl⟩)
  refine ⟨⟨hB', hB₀,
      switch_ne_at 2 0 (by rw [negSwitch_apply_ik, exampleSplitAntiZebraB'_def]; decide),
      ⟨fun i ↦ by rw [exampleSplitAntiZebraB'_def]; fin_cases i <;> decide,
       fun k ↦ by rw [exampleSplitAntiZebraB'_def]; fin_cases k <;> decide⟩,
      hB'_hsplit.isAntiZebra.not_hasAntiZebraForbidden.1,
      hB'_hsplit.isAntiZebra.not_hasAntiZebraForbidden.2,
      ⟨0, 1, 4, 2, by rw [exampleSplitAntiZebraB'_def]; decide⟩,
      hB'_hsplit.not_hasSubVectors.1, hB'_hsplit.not_hasSubVectors.2.1,
      hB'_hsplit.not_hasSubVectors.2.2,
      fun X hX ↦ Subtype.ext (eq_of_not_hasNegCheckerboard_of_isSplitZebra_or_isSplitAntiZebra hB'
        (.inr hB'_hsplit.isSplitAntiZebra) X.2 ((isSink_orientedMatrixDigraph_iff).mp hX)),
      reflTransGen_orientedMatrixDigraph_of_isSplit hB' (.inr hB'_hsplit.isSplitAntiZebra) hB₀⟩,
    ⟨hS, hS₁, switch_ne_at 2 0
        (by rw [posSwitch_apply_ik, binaryComplement_apply, exampleSplitZebraA'_def]; decide),
      fun X hX ↦ Subtype.ext (eq_of_not_hasPosCheckerboard_of_binaryComplement_isSplit hS
        (.inl hS_split) X.2 ((isSource_orientedMatrixDigraph_iff).mp hX)),
      reflTransGen_orientedMatrixDigraph_of_binaryComplement_isSplit hS (.inl hS_split) hS₁⟩⟩

/-- Sharpness witness for length-3 sub-vector exclusions: `exampleZebraA` has no full rows or
columns and avoids zebra forbidden patterns, yet has `(1, 0, 1)` row and column sub-vectors. -/
theorem exampleZebraA_claim1_and_non_split_witness :
    HasNoFullRowCol exampleZebraA ∧ ¬ HasZebraForbiddenH exampleZebraA ∧
      ¬ HasZebraForbiddenV exampleZebraA ∧
      HasSubRow101 exampleZebraA ∧ HasSubCol101 exampleZebraA :=
  ⟨⟨fun i ↦ by rw [exampleZebraA_def]; fin_cases i <;> decide,
    fun k ↦ by rw [exampleZebraA_def]; fin_cases k <;> decide⟩,
    isZebra_exampleZebraA.not_hasZebraForbidden.1, isZebra_exampleZebraA.not_hasZebraForbidden.2,
    ⟨2, 1, 2, 5, by rw [exampleZebraA_def]; decide⟩,
    ⟨1, 2, 5, 2, by rw [exampleZebraA_def]; decide⟩⟩

end Witnesses

end Papers.arxiv_2212_07706
