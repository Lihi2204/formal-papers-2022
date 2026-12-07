module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ghorbani, Mathieu Huot, Shideh
   Hashemian, Amir Shaikhha, "Compiling Structured Tensor Algebra", arXiv:2211.10482,
   https://arxiv.org/abs/2211.10482. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Structured Tensor Algebra (`arXiv:2211.10482`)

This module defines the mathematical objects of Section 6 of *Compiling Structured Tensor Algebra*
by Mahdi Ghorbani, Mathieu Huot, Shideh Hashemian, and Amir Shaikhha (`arXiv:2211.10482`):

- Real tensors `ι → ℝ` over a finite index type `ι` (including multi-index shapes `MultiIdx dims`),
  Hadamard product (`tensorHadamard`), outer/Kronecker product (`tensorOuter`), and direct sum
  (`tensorDirectSum`).
- Partial injective relations (`IsPartialInjRel`, with row-zero helper `mulVec_apply_of_row_zero`),
  orthogonal projections (`IsOrthogonalProj`), and coordinate projections (`IsCoordProj`).
- The support/forget map `forget` ($\lfloor - \rfloor$).
- Solutions to the lossless tensor reduction problem (`RawReductionSolution` and the compatible
  retraction version `ReductionSolution`) and their implementations `TensorStructure`
  (`exactImpl` and `projImpl`), together with the five structural properties of Section 6.1
  (`HasReductionProps`).
-/

public section

namespace Papers.arxiv_2211_10482

open scoped Matrix Kronecker

section TensorOps

/-- Multi-index type `Fin (dims 0) × ... × Fin (dims (k - 1))` for a `k`-way tensor of shape
`dims`. -/
public abbrev MultiIdx {k : ℕ} (dims : Fin k → ℕ) : Type :=
  (j : Fin k) → Fin (dims j)

/-- Pointwise (Hadamard) product of real tensors `A, B : ι → ℝ`. -/
@[expose] public def tensorHadamard {ι : Type*} (A B : ι → ℝ) : ι → ℝ :=
  fun i ↦ A i * B i

/-- Tensor outer (Kronecker) product of `A : ι → ℝ` and `B : κ → ℝ`. -/
@[expose] public def tensorOuter {ι κ : Type*} (A : ι → ℝ) (B : κ → ℝ) : ι × κ → ℝ :=
  fun p ↦ A p.1 * B p.2

/-- Direct sum of two real tensors `A : ι → ℝ` and `B : κ → ℝ` indexed by `ι ⊕ κ`. -/
@[expose] public def tensorDirectSum {ι κ : Type*} (A : ι → ℝ) (B : κ → ℝ) : ι ⊕ κ → ℝ :=
  Sum.elim A B

public theorem tensorHadamard_apply {ι : Type*} (A B : ι → ℝ) (i : ι) :
    tensorHadamard A B i = A i * B i := by
  rfl

public theorem tensorOuter_apply {ι κ : Type*} (A : ι → ℝ) (B : κ → ℝ) (i : ι) (j : κ) :
    tensorOuter A B (i, j) = A i * B j := by
  rfl

public theorem tensorDirectSum_apply {ι κ : Type*} (A : ι → ℝ) (B : κ → ℝ) (x : ι ⊕ κ) :
    tensorDirectSum A B x = Sum.elim A B x := by
  rfl

@[simp]
public theorem tensorDirectSum_inl {ι κ : Type*} (A : ι → ℝ) (B : κ → ℝ) (i : ι) :
    tensorDirectSum A B (Sum.inl i) = A i := by
  rfl

@[simp]
public theorem tensorDirectSum_inr {ι κ : Type*} (A : ι → ℝ) (B : κ → ℝ) (j : κ) :
    tensorDirectSum A B (Sum.inr j) = B j := by
  rfl

public theorem tensorHadamard_comm {ι : Type*} (A B : ι → ℝ) :
    tensorHadamard A B = tensorHadamard B A := by
  ext i
  exact mul_comm (A i) (B i)

public theorem tensorHadamard_assoc {ι : Type*} (A B C : ι → ℝ) :
    tensorHadamard (tensorHadamard A B) C = tensorHadamard A (tensorHadamard B C) := by
  ext i
  exact mul_assoc (A i) (B i) (C i)

public theorem tensorHadamard_add_left {ι : Type*} (A B C : ι → ℝ) :
    tensorHadamard (A + B) C = tensorHadamard A C + tensorHadamard B C := by
  ext i
  exact add_mul (A i) (B i) (C i)

public theorem tensorHadamard_add_right {ι : Type*} (A B C : ι → ℝ) :
    tensorHadamard A (B + C) = tensorHadamard A B + tensorHadamard A C := by
  ext i
  exact mul_add (A i) (B i) (C i)

@[simp]
public theorem tensorHadamard_zero_left {ι : Type*} (A : ι → ℝ) :
    tensorHadamard 0 A = 0 := by
  ext i
  exact zero_mul (A i)

@[simp]
public theorem tensorHadamard_zero_right {ι : Type*} (A : ι → ℝ) :
    tensorHadamard A 0 = 0 := by
  ext i
  exact mul_zero (A i)

/-- Matrix-vector action of a Kronecker product on a tensor outer product. -/
public theorem kronecker_mulVec_tensorOuter {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂]
    (F : Matrix ι₁ κ₁ ℝ) (G : Matrix ι₂ κ₂ ℝ) (A : κ₁ → ℝ) (B : κ₂ → ℝ) :
    (F ⊗ₖ G) *ᵥ tensorOuter A B = tensorOuter (F *ᵥ A) (G *ᵥ B) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, tensorOuter_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [tensorOuter_apply]
  ring

/-- Matrix-vector action of a block-diagonal matrix on a tensor direct sum. -/
public theorem fromBlocks_mulVec_tensorDirectSum {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂]
    (F : Matrix ι₁ κ₁ ℝ) (G : Matrix ι₂ κ₂ ℝ) (A : κ₁ → ℝ) (B : κ₂ → ℝ) :
    Matrix.fromBlocks F 0 0 G *ᵥ tensorDirectSum A B =
      tensorDirectSum (F *ᵥ A) (G *ᵥ B) := by
  ext x
  cases x with
  | inl i =>
    simp [Matrix.mulVec, dotProduct, tensorDirectSum]
  | inr j =>
    simp [Matrix.mulVec, dotProduct, tensorDirectSum]

/-- Action of a diagonal matrix on a tensor equals the Hadamard product with its diagonal. -/
public theorem diagonal_mulVec_eq_tensorHadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u T : ι → ℝ) :
    Matrix.diagonal u *ᵥ T = tensorHadamard u T := by
  ext i
  simp [Matrix.mulVec_diagonal, tensorHadamard_apply]

end TensorOps

section Forget

/-- Indicator of a proposition `p : Prop` valued in `{0, 1} ⊆ ℝ`. -/
@[expose] public noncomputable def propInd (p : Prop) : ℝ :=
  @ite ℝ p (Classical.propDecidable _) 1 0

public theorem propInd_of_pos {p : Prop} (h : p) : propInd p = 1 := by
  simp [propInd, h]

public theorem propInd_of_neg {p : Prop} (h : ¬ p) : propInd p = 0 := by
  simp [propInd, h]

public theorem propInd_eq_zero_or_one (p : Prop) : propInd p = 0 ∨ propInd p = 1 := by
  by_cases h : p
  · exact Or.inr (propInd_of_pos h)
  · exact Or.inl (propInd_of_neg h)

public theorem propInd_eq_one_iff {p : Prop} : propInd p = 1 ↔ p := by
  by_cases h : p
  · rw [propInd_of_pos h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [propInd_of_neg h]
    exact ⟨fun h0 ↦ by norm_num at h0, fun hp ↦ absurd hp h⟩

public theorem propInd_eq_zero_iff {p : Prop} : propInd p = 0 ↔ ¬ p := by
  by_cases h : p
  · rw [propInd_of_pos h]
    exact ⟨fun h0 ↦ by norm_num at h0, fun hnp ↦ absurd h hnp⟩
  · rw [propInd_of_neg h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

public theorem propInd_congr {p q : Prop} (h : p ↔ q) : propInd p = propInd q := by
  by_cases hp : p
  · rw [propInd_of_pos hp, propInd_of_pos (h.mp hp)]
  · rw [propInd_of_neg hp, propInd_of_neg (fun hq ↦ hp (h.mpr hq))]

/-- The support/forget function $\lfloor - \rfloor$ of Section 6.1 (`main.tex:1060`), mapping
nonzero entries to `1` and zero entries to `0`. -/
@[expose] public noncomputable def forget {ι : Type*} (T : ι → ℝ) : ι → ℝ :=
  fun i ↦ @ite ℝ (T i ≠ 0) (Classical.propDecidable _) 1 0

public theorem forget_apply_of_ne_zero {ι : Type*} {T : ι → ℝ} {i : ι} (h : T i ≠ 0) :
    forget T i = 1 := by
  simp [forget, h]

public theorem forget_apply_of_eq_zero {ι : Type*} {T : ι → ℝ} {i : ι} (h : T i = 0) :
    forget T i = 0 := by
  simp [forget, h]

public theorem forget_eq_zero_or_one {ι : Type*} (T : ι → ℝ) (i : ι) :
    forget T i = 0 ∨ forget T i = 1 := by
  by_cases h : T i = 0
  · exact Or.inl (forget_apply_of_eq_zero h)
  · exact Or.inr (forget_apply_of_ne_zero h)

public theorem forget_eq_one_iff {ι : Type*} {T : ι → ℝ} {i : ι} :
    forget T i = 1 ↔ T i ≠ 0 := by
  constructor
  · intro h h0
    rw [forget_apply_of_eq_zero h0] at h
    norm_num at h
  · exact forget_apply_of_ne_zero

public theorem forget_eq_zero_iff {ι : Type*} {T : ι → ℝ} {i : ι} :
    forget T i = 0 ↔ T i = 0 := by
  constructor
  · intro h
    by_contra hne
    rw [forget_apply_of_ne_zero hne] at h
    norm_num at h
  · exact forget_apply_of_eq_zero

@[simp]
public theorem forget_zero {ι : Type*} : forget (0 : ι → ℝ) = 0 := by
  ext i
  exact forget_apply_of_eq_zero rfl

public theorem tensorHadamard_forget {ι : Type*} (A : ι → ℝ) :
    tensorHadamard A (forget A) = A := by
  ext i
  rw [tensorHadamard_apply]
  by_cases h : A i = 0
  · simp [h]
  · simp [forget_apply_of_ne_zero h]

public theorem forget_tensorHadamard_self {ι : Type*} (A : ι → ℝ) :
    tensorHadamard (forget A) (forget A) = forget A := by
  ext i
  rw [tensorHadamard_apply]
  rcases forget_eq_zero_or_one A i with h | h <;> simp [h]

public theorem forget_tensorHadamard {ι : Type*} (A B : ι → ℝ) :
    forget (tensorHadamard A B) = tensorHadamard (forget A) (forget B) := by
  ext i
  rw [tensorHadamard_apply]
  by_cases hA : A i = 0 <;> by_cases hB : B i = 0
  · rw [forget_apply_of_eq_zero hA, forget_apply_of_eq_zero hB,
      forget_apply_of_eq_zero (show tensorHadamard A B i = 0 by simp [tensorHadamard_apply, hA])]
    ring
  · rw [forget_apply_of_eq_zero hA, forget_apply_of_ne_zero hB,
      forget_apply_of_eq_zero (show tensorHadamard A B i = 0 by simp [tensorHadamard_apply, hA])]
    ring
  · rw [forget_apply_of_ne_zero hA, forget_apply_of_eq_zero hB,
      forget_apply_of_eq_zero (show tensorHadamard A B i = 0 by simp [tensorHadamard_apply, hB])]
    ring
  · rw [forget_apply_of_ne_zero hA, forget_apply_of_ne_zero hB,
      forget_apply_of_ne_zero (show tensorHadamard A B i ≠ 0 from mul_ne_zero hA hB)]
    ring

public theorem forget_tensorOuter {ι κ : Type*} (A : ι → ℝ) (B : κ → ℝ) :
    forget (tensorOuter A B) = tensorOuter (forget A) (forget B) := by
  ext ⟨i, j⟩
  rw [tensorOuter_apply]
  by_cases hA : A i = 0 <;> by_cases hB : B j = 0
  · rw [forget_apply_of_eq_zero hA, forget_apply_of_eq_zero hB,
      forget_apply_of_eq_zero (show tensorOuter A B (i, j) = 0 by simp [tensorOuter_apply, hA])]
    ring
  · rw [forget_apply_of_eq_zero hA, forget_apply_of_ne_zero hB,
      forget_apply_of_eq_zero (show tensorOuter A B (i, j) = 0 by simp [tensorOuter_apply, hA])]
    ring
  · rw [forget_apply_of_ne_zero hA, forget_apply_of_eq_zero hB,
      forget_apply_of_eq_zero (show tensorOuter A B (i, j) = 0 by simp [tensorOuter_apply, hB])]
    ring
  · rw [forget_apply_of_ne_zero hA, forget_apply_of_ne_zero hB,
      forget_apply_of_ne_zero (show tensorOuter A B (i, j) ≠ 0 from mul_ne_zero hA hB)]
    ring

public theorem forget_tensorDirectSum {ι κ : Type*} (A : ι → ℝ) (B : κ → ℝ) :
    forget (tensorDirectSum A B) = tensorDirectSum (forget A) (forget B) := by
  ext x
  cases x with
  | inl i =>
    by_cases h : A i = 0
    · simp [forget_apply_of_eq_zero h,
        forget_apply_of_eq_zero (show tensorDirectSum A B (Sum.inl i) = 0 from h)]
    · simp [forget_apply_of_ne_zero h,
        forget_apply_of_ne_zero (show tensorDirectSum A B (Sum.inl i) ≠ 0 from h)]
  | inr j =>
    by_cases h : B j = 0
    · simp [forget_apply_of_eq_zero h,
        forget_apply_of_eq_zero (show tensorDirectSum A B (Sum.inr j) = 0 from h)]
    · simp [forget_apply_of_ne_zero h,
        forget_apply_of_ne_zero (show tensorDirectSum A B (Sum.inr j) ≠ 0 from h)]

end Forget

section RelationsAndProjections

/-- A matrix `F : Matrix ι κ ℝ` is a *partial injective relation* in the sense of Section 6.1
(`main.tex:1055-1056`) if every entry lies in `{0, 1}` and every row sum is at most `1`. -/
public structure IsPartialInjRel {ι κ : Type*} [Fintype κ] (F : Matrix ι κ ℝ) : Prop where
  /-- Every entry of `F` is `0` or `1`. -/
  entry_zero_or_one : ∀ i j, F i j = 0 ∨ F i j = 1
  /-- Every row sum of `F` is at most `1`. -/
  row_sum_le_one : ∀ i, ∑ j : κ, F i j ≤ 1

/-- A square matrix `P : Matrix ι ι ℝ` is an *orthogonal projection* (with respect to the standard
Euclidean inner product) if `P * P = P` and `Pᵀ = P`. -/
public structure IsOrthogonalProj {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) : Prop where
  /-- Idempotence `P * P = P`. -/
  idem : P * P = P
  /-- Symmetry `Pᵀ = P`. -/
  symm : Pᵀ = P

/-- A square matrix `P : Matrix ι ι ℝ` is a *coordinate projection* if it is a diagonal
`{0, 1}`-matrix `Matrix.diagonal u`. -/
@[expose] public def IsCoordProj {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℝ) : Prop :=
  ∃ u : ι → ℝ, (∀ i, u i = 0 ∨ u i = 1) ∧ P = Matrix.diagonal u

public theorem isCoordProj_iff {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℝ) :
    IsCoordProj P ↔ ∃ u : ι → ℝ, (∀ i, u i = 0 ∨ u i = 1) ∧ P = Matrix.diagonal u := by
  rfl

public theorem IsPartialInjRel.entry_nonneg {ι κ : Type*} [Fintype κ] {F : Matrix ι κ ℝ}
    (hF : IsPartialInjRel F) (i : ι) (j : κ) : 0 ≤ F i j := by
  rcases hF.entry_zero_or_one i j with h | h <;> linarith

public theorem IsPartialInjRel.eq_zero_of_ne {ι κ : Type*} [Fintype κ] {F : Matrix ι κ ℝ}
    (hF : IsPartialInjRel F) {i : ι} {j k : κ} (hj : F i j = 1) (hjk : k ≠ j) :
    F i k = 0 := by
  classical
  rcases hF.entry_zero_or_one i k with hk | hk
  · exact hk
  · exfalso
    have hpair : F i j + F i k ≤ ∑ l : κ, F i l := by
      have hsub : ({j, k} : Finset κ) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ hF.entry_nonneg i l
      rw [Finset.sum_pair hjk.symm] at hle
      exact hle
    have hrow := hF.row_sum_le_one i
    linarith

public theorem IsPartialInjRel.exists_unique_or_zero {ι κ : Type*} [Fintype κ] {F : Matrix ι κ ℝ}
    (hF : IsPartialInjRel F) (i : ι) :
    (∀ j, F i j = 0) ∨ ∃ j, F i j = 1 ∧ ∀ k, k ≠ j → F i k = 0 := by
  by_cases h : ∀ j, F i j = 0
  · exact Or.inl h
  · push Not at h
    rcases h with ⟨j, hj⟩
    have hj1 : F i j = 1 := (hF.entry_zero_or_one i j).resolve_left hj
    exact Or.inr ⟨j, hj1, fun k hk ↦ hF.eq_zero_of_ne hj1 hk⟩

public theorem IsPartialInjRel.mulVec_apply_of_eq_one {ι κ : Type*} [Fintype κ] {F : Matrix ι κ ℝ}
    (hF : IsPartialInjRel F) {i : ι} {j : κ} (hj : F i j = 1) (A : κ → ℝ) :
    (F *ᵥ A) i = A j := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro k _ hkj
    simp [hF.eq_zero_of_ne hj hkj]
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'

/-- If row `i` of a matrix `F` is identically zero, then `(F *ᵥ A) i = 0`. -/
public theorem mulVec_apply_of_row_zero {ι κ : Type*} [Fintype κ] {F : Matrix ι κ ℝ}
    {i : ι} (hrow : ∀ j, F i j = 0) (A : κ → ℝ) :
    (F *ᵥ A) i = 0 := by
  simp [Matrix.mulVec, dotProduct, hrow]

public theorem IsPartialInjRel.comp {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    {F : Matrix ι κ ℝ} {G : Matrix κ μ ℝ}
    (hF : IsPartialInjRel F) (hG : IsPartialInjRel G) :
    IsPartialInjRel (F * G) := by
  classical
  constructor
  · intro i l
    rcases hF.exists_unique_or_zero i with h0 | ⟨j, hj1, hj0⟩
    · left
      simp [Matrix.mul_apply, h0]
    · have hmul : (F * G) i l = G j l := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [hj1]
        · intro k _ hkj
          simp [hj0 k hkj]
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      rw [hmul]
      exact hG.entry_zero_or_one j l
  · intro i
    rcases hF.exists_unique_or_zero i with h0 | ⟨j, hj1, hj0⟩
    · have : ∀ l, (F * G) i l = 0 := fun l ↦ by simp [Matrix.mul_apply, h0]
      simp [this]
    · have hrow : ∀ l, (F * G) i l = G j l := fun l ↦ by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [hj1]
        · intro k _ hkj
          simp [hj0 k hkj]
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      simp_rw [hrow]
      exact hG.row_sum_le_one j

public theorem IsPartialInjRel.kronecker {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂]
    {F : Matrix ι₁ κ₁ ℝ} {G : Matrix ι₂ κ₂ ℝ}
    (hF : IsPartialInjRel F) (hG : IsPartialInjRel G) :
    IsPartialInjRel (F ⊗ₖ G) := by
  constructor
  · intro i j
    rcases hF.entry_zero_or_one i.1 j.1 with h1 | h1 <;>
      rcases hG.entry_zero_or_one i.2 j.2 with h2 | h2 <;>
      simp [Matrix.kroneckerMap_apply, h1, h2]
  · intro i
    rw [Fintype.sum_prod_type]
    have hfactor :
        ∑ k₁ : κ₁, ∑ k₂ : κ₂, (F ⊗ₖ G) i (k₁, k₂) =
          (∑ k₁ : κ₁, F i.1 k₁) * (∑ k₂ : κ₂, G i.2 k₂) := by
      simp_rw [Matrix.kroneckerMap_apply]
      rw [Finset.sum_mul_sum]
    rw [hfactor]
    have hF0 : 0 ≤ ∑ k₁ : κ₁, F i.1 k₁ :=
      Finset.sum_nonneg fun k₁ _ ↦ hF.entry_nonneg i.1 k₁
    have hG0 : 0 ≤ ∑ k₂ : κ₂, G i.2 k₂ :=
      Finset.sum_nonneg fun k₂ _ ↦ hG.entry_nonneg i.2 k₂
    nlinarith [hF.row_sum_le_one i.1, hG.row_sum_le_one i.2]

public theorem IsPartialInjRel.fromBlocks_diag {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂]
    {F : Matrix ι₁ κ₁ ℝ} {G : Matrix ι₂ κ₂ ℝ}
    (hF : IsPartialInjRel F) (hG : IsPartialInjRel G) :
    IsPartialInjRel (Matrix.fromBlocks F 0 0 G) := by
  constructor
  · intro i j
    cases i <;> cases j <;> simp [hF.entry_zero_or_one, hG.entry_zero_or_one]
  · intro i
    cases i with
    | inl i₁ =>
      rw [Fintype.sum_sum_type]
      simp [hF.row_sum_le_one i₁]
    | inr i₂ =>
      rw [Fintype.sum_sum_type]
      simp [hG.row_sum_le_one i₂]

public theorem isCoordProj_diagonal {ι : Type*} [DecidableEq ι] {u : ι → ℝ}
    (hu : ∀ i, u i = 0 ∨ u i = 1) :
    IsCoordProj (Matrix.diagonal u) :=
  ⟨u, hu, rfl⟩

public theorem IsCoordProj.eq_diagonal_diag {ι : Type*} [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : IsCoordProj P) : P = Matrix.diagonal P.diag := by
  rcases hP with ⟨u, _, rfl⟩
  simp

public theorem IsCoordProj.diag_eq_zero_or_one {ι : Type*} [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : IsCoordProj P) (i : ι) : P.diag i = 0 ∨ P.diag i = 1 := by
  rcases hP with ⟨u, hu, rfl⟩
  simpa using hu i

public theorem IsCoordProj.isPartialInjRel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsCoordProj P) : IsPartialInjRel P := by
  rcases hP with ⟨u, hu, rfl⟩
  constructor
  · intro i j
    by_cases h : i = j
    · subst h
      simpa using hu i
    · simp [Matrix.diagonal_apply_ne _ h]
  · intro i
    rw [Finset.sum_eq_single i]
    · rcases hu i with h | h <;> simp [h]
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

public theorem IsCoordProj.isOrthogonalProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsCoordProj P) : IsOrthogonalProj P := by
  rcases hP with ⟨u, hu, rfl⟩
  constructor
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rcases hu i with h | h <;> simp [h]
  · simp

public theorem IsCoordProj.kronecker {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ} (hP : IsCoordProj P) (hQ : IsCoordProj Q) :
    IsCoordProj (P ⊗ₖ Q) := by
  rcases hP with ⟨u, hu, rfl⟩
  rcases hQ with ⟨v, hv, rfl⟩
  refine ⟨tensorOuter u v, ?_, ?_⟩
  · intro ⟨i, j⟩
    rw [tensorOuter_apply]
    rcases hu i with h1 | h1 <;> rcases hv j with h2 | h2 <;> simp [h1, h2]
  · rw [Matrix.diagonal_kronecker_diagonal]
    rfl

public theorem IsCoordProj.fromBlocks_diag {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ} (hP : IsCoordProj P) (hQ : IsCoordProj Q) :
    IsCoordProj (Matrix.fromBlocks P 0 0 Q) := by
  rcases hP with ⟨u, hu, rfl⟩
  rcases hQ with ⟨v, hv, rfl⟩
  refine ⟨tensorDirectSum u v, ?_, ?_⟩
  · intro x
    cases x with
    | inl i => exact hu i
    | inr j => exact hv j
  · ext x y
    cases x <;> cases y <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]

end RelationsAndProjections

section ReductionProblem

/-- A raw solution `(R, P)` to the reduction problem `R (P T) = T` (`main.tex:1045-1057`,
Equation `eqn:problem-statement`), with `R` a partial injective relation and `P` a coordinate
projection. -/
@[ext]
public structure RawReductionSolution {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ℝ) where
  /-- Reconstruction partial injective relation `R_T`. -/
  R : Matrix ι ι ℝ
  /-- Compression coordinate projection `P_T`. -/
  P : Matrix ι ι ℝ
  /-- `R` is a partial injective relation. -/
  isPartialInj_R : IsPartialInjRel R
  /-- `P` is a coordinate (orthogonal partial injective) projection. -/
  isCoordProj_P : IsCoordProj P
  /-- Lossless reconstruction equation `R (P T) = T` (Equation `eqn:problem-statement`). -/
  reconstruct : R *ᵥ (P *ᵥ T) = T

/-- A compatible solution `(R, P)` to the lossless reduction problem `R (P T) = T` for a tensor
`T : ι → ℝ`. In addition to `R (P T) = T`, it satisfies the two retraction invariants
`P * R = P` (unique entries are fixed by `R`, ensuring `T_R = R - P` is disjoint from `T_U` and
`{0, 1}`-valued) and `R * P = R` (all targets of `R` lie in the support of `P`, matching
`main.tex:288, 504`). -/
@[ext]
public structure ReductionSolution {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ℝ)
    extends RawReductionSolution T where
  /-- Unique coordinates are fixed by `R`: `P * R = P`. -/
  proj_comp_recon : P * R = P
  /-- All targets of `R` lie inside the compressed coordinates: `R * P = R`. -/
  recon_comp_proj : R * P = R

/-- A `ReductionSolution` is *tight* if `P` keeps only nonzero entries of `T`, so that
`P.diag = forget (P *ᵥ T)` (matching `main.tex:1137`). -/
@[expose] public def ReductionSolution.IsTight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} (sol : ReductionSolution T) : Prop :=
  sol.P.diag = forget (sol.P *ᵥ T)

public theorem ReductionSolution.isTight_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : ReductionSolution T) :
    sol.IsTight ↔ sol.P.diag = forget (sol.P *ᵥ T) := by rfl

/-- A concrete tensor structure triple `(T_U, T_R, T_C)` consisting of a unique-set indicator `U`,
a redundancy map `R`, and a compressed tensor `C` (`main.tex:1066-1070`). -/
@[ext]
public structure TensorStructure (ι : Type*) where
  /-- Unique set indicator tensor `T_U`. -/
  U : ι → ℝ
  /-- Redundancy map matrix `T_R`. -/
  R : Matrix ι ι ℝ
  /-- Compressed tensor `T_C`. -/
  C : ι → ℝ

/-- Exact-support implementation `I_T(R_T, P_T) = (⌊P_T(T)⌋, R_T - P_T, P_T(T))`
(`main.tex:1066-1070`, Equation `eqn:tensors-from-abstract`). -/
@[expose] public noncomputable def exactImpl {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : RawReductionSolution T) : TensorStructure ι where
  U := forget (sol.P *ᵥ T)
  R := sol.R - sol.P
  C := sol.P *ᵥ T

@[simp]
public theorem exactImpl_U {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : RawReductionSolution T) : (exactImpl sol).U = forget (sol.P *ᵥ T) := by rfl

@[simp]
public theorem exactImpl_R {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : RawReductionSolution T) : (exactImpl sol).R = sol.R - sol.P := by rfl

@[simp]
public theorem exactImpl_C {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : RawReductionSolution T) : (exactImpl sol).C = sol.P *ᵥ T := by rfl

/-- Projection-support implementation `(diag(P_T), R_T - P_T, P_T(T))`, where `T_U` records the
symbolic support of `P_T` (`P_T = diag(T_U)` as in `main.tex:1137`). This coincides with
`exactImpl` whenever `sol.IsTight` holds, and remains sound under additive cancellation. -/
@[expose] public def projImpl {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : ReductionSolution T) : TensorStructure ι where
  U := sol.P.diag
  R := sol.R - sol.P
  C := sol.P *ᵥ T

@[simp]
public theorem projImpl_U {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : ReductionSolution T) : (projImpl sol).U = sol.P.diag := by rfl

@[simp]
public theorem projImpl_R {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : ReductionSolution T) : (projImpl sol).R = sol.R - sol.P := by rfl

@[simp]
public theorem projImpl_C {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : ReductionSolution T) : (projImpl sol).C = sol.P *ᵥ T := by rfl

public theorem projImpl_eq_exactImpl {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    {sol : ReductionSolution T} (ht : sol.IsTight) :
    projImpl sol = exactImpl sol.toRawReductionSolution := by
  ext i <;> [exact congrFun ht i; rfl; rfl]

/-- The five validity properties of the Proposition in Section 6.1 (`main.tex:1073-1081`) for a
tensor structure `(T_U, T_R, T_C)` of a tensor `T`. -/
public structure HasReductionProps {ι : Type*} [Fintype ι] (T : ι → ℝ)
    (s : TensorStructure ι) : Prop where
  /-- Property (1): `T_U(x) * T_R(x, x') = 0`. -/
  unique_disjoint_redundancy : ∀ x x', s.U x * s.R x x' = 0
  /-- Property (2): `T_C = T_U ⊙ T`. -/
  compressed_eq : s.C = tensorHadamard s.U T
  /-- Property (3): `T_C(x) * T_R(x, x') = 0`. -/
  compressed_disjoint_redundancy : ∀ x x', s.C x * s.R x x' = 0
  /-- Property (4): `T_U ⊙ T_U = T_U`. -/
  unique_idempotent : tensorHadamard s.U s.U = s.U
  /-- Property (5): `T = T_C + T_R(T_C)` (lossless reconstruction). -/
  reconstruct : T = s.C + s.R *ᵥ s.C

/-- Complete soundness invariant for a standalone symbolic structure `(T_U, T_R, T_C)` of `T`:
in addition to the five properties of `HasReductionProps`, `T_U` is `{0, 1}`-valued, `T_R` is a
partial injective relation, and all targets of `T_R` lie in `T_U`. -/
public structure ValidTensorStructure {ι : Type*} [Fintype ι] (T : ι → ℝ)
    (s : TensorStructure ι) : Prop extends HasReductionProps T s where
  /-- Every entry of `T_U` is `0` or `1`. -/
  unique_zero_or_one : ∀ x, s.U x = 0 ∨ s.U x = 1
  /-- `T_R` is a partial injective relation. -/
  redundancy_partialInj : IsPartialInjRel s.R
  /-- Every target of `T_R` lies in `T_U`. -/
  redundancy_target_unique : ∀ x x', s.R x x' = 1 → s.U x' = 1

end ReductionProblem

end Papers.arxiv_2211_10482
