/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. S. Hamilton, "The Supergeometric
   Algebra", arXiv:2212.11998, https://arxiv.org/abs/2212.11998, DOI:
   https://doi.org/10.1007/s00006-022-01256-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic

import Mathlib.Tactic.Ring

/-!
# Euclidean Forms, Bitcodes, and Inductive Block Matrices

This module provides the Euclidean complex quadratic form and inductive $2^n \times 2^n$
block-matrix, bitcode, and chiral basis spinor infrastructure used to construct the chiral
representation of Hamilton (*The Supergeometric Algebra*, arXiv:2212.11998, Sections 2--3).

## Main declarations

- `Papers.arxiv_2212_11998.euclidComplexForm`,
  `Papers.arxiv_2212_11998.euclidRealToComplexIsometry`:
  canonical Euclidean quadratic form on `Fin N → ℂ` and isometry from `TauCeti.realCliffordForm`.
- `Papers.arxiv_2212_11998.finSplit`, `Papers.arxiv_2212_11998.bitcodeEquiv`,
  `Papers.arxiv_2212_11998.bitFlip`: inductive bitcode indexing `(Fin n → Bool) ≃ Fin (2 ^ n)`.
- `Papers.arxiv_2212_11998.stackVec`, `Papers.arxiv_2212_11998.blockMat`,
  `Papers.arxiv_2212_11998.liftSignedMat`, `Papers.arxiv_2212_11998.liftEvenMat`,
  `Papers.arxiv_2212_11998.liftOddMat`: inductive $2^n \times 2^n$ block-matrix primitives.
- `Papers.arxiv_2212_11998.basisSpinor`: chiral basis spinors $\bepsilon_a$ indexed by bitcodes.

## Source correspondence

- `\label{spinoraxesN}`, `\label{bepsilonrep}`: `bitcodeEquiv`, `basisSpinor`,
  `basisSpinor_succ_true`, `basisSpinor_succ_false`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_11998

open Complex Matrix
open scoped Matrix ComplexConjugate TensorProduct

/-! ### 1. Euclidean Quadratic Forms -/

/-- The standard Euclidean complex quadratic form `∑ a, v a ^ 2` on `Fin N → ℂ`. -/
def euclidComplexForm (N : ℕ) : QuadraticForm ℂ (Fin N → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (1 : Fin N → ℂ)

/-- Unfolding lemma for `euclidComplexForm`. -/
theorem euclidComplexForm_def (N : ℕ) :
    euclidComplexForm N = QuadraticMap.weightedSumSquares ℂ (1 : Fin N → ℂ) := rfl

/-- Evaluation of `euclidComplexForm` as a sum of squares. -/
theorem euclidComplexForm_apply (N : ℕ) (v : Fin N → ℂ) :
    euclidComplexForm N v = ∑ i, v i * v i := by
  simp [euclidComplexForm_def]

@[simp]
theorem euclidComplexForm_single (N : ℕ) (i : Fin N) (c : ℂ) :
    euclidComplexForm N (Pi.single i c) = c ^ 2 := by
  simp [euclidComplexForm_def, Pi.single_apply, sq]

/-- The base-change isometry identifying `(TauCeti.realCliffordForm N 0).baseChange ℂ` with
`euclidComplexForm N`. -/
noncomputable def euclidRealToComplexIsometry (N : ℕ) :
    ((TauCeti.realCliffordForm N 0).baseChange ℂ).IsometryEquiv (euclidComplexForm N) where
  __ := ((Pi.basisFun ℝ (Fin N)).baseChange ℂ).equivFun
  map_app' := by
    let e : ℂ ⊗[ℝ] (Fin N → ℝ) ≃ₗ[ℂ] (Fin N → ℂ) :=
      ((Pi.basisFun ℝ (Fin N)).baseChange ℂ).equivFun
    have h : (euclidComplexForm N).comp e.toLinearMap =
        (TauCeti.realCliffordForm N 0).baseChange ℂ := by
      apply _root_.baseChange_ext
      intro m
      simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe, e,
        Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, one_mul,
        Pi.basisFun_repr, QuadraticForm.baseChange_tmul,
        TauCeti.realCliffordForm_zero_eq_weightedSumSquares_one,
        QuadraticMap.weightedSumSquares_apply, Pi.one_apply, smul_eq_mul, mul_one,
        euclidComplexForm_apply, Complex.real_smul]
      push_cast
      rfl
    intro x
    exact DFunLike.congr_fun h x

@[simp]
theorem euclidRealToComplexIsometry_tmul (N : ℕ) (z : ℂ) (v : Fin N → ℝ) :
    euclidRealToComplexIsometry N (z ⊗ₜ[ℝ] v) = fun i ↦ z * (v i : ℂ) := by
  ext i
  change (((Pi.basisFun ℝ (Fin N)).baseChange ℂ).equivFun (z ⊗ₜ[ℝ] v)) i = _
  simp [Module.Basis.equivFun_apply, Complex.real_smul, mul_comm]

/-! ### 2. Index Splitting, Bitcodes, and Block Matrices -/

/-- Equivalence splitting `Fin (2 ^ (n + 1))` into upper (`inl`) and lower (`inr`) halves of size
`2 ^ n`. -/
def finSplit (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Unfolding lemma for `finSplit`. -/
theorem finSplit_def (n : ℕ) :
    finSplit n = finSumFinEquiv.trans (finCongr (by ring)) := rfl

@[simp]
theorem finSplit_inl_val (n : ℕ) (i : Fin (2 ^ n)) : (finSplit n (.inl i)).val = i.val := by
  simp [finSplit_def]

@[simp]
theorem finSplit_inr_val (n : ℕ) (i : Fin (2 ^ n)) :
    (finSplit n (.inr i)).val = 2 ^ n + i.val := by
  simp [finSplit_def, Nat.add_comm]

/-- Inductive bitcode equivalence `(Fin n → Bool) ≃ Fin (2 ^ n)` matching `\label{bepsilonrep}`:
the `n`-th bit splits top (`true` = `↑`) from bottom (`false` = `↓`). -/
def bitcodeEquiv : (n : ℕ) → (Fin n → Bool) ≃ Fin (2 ^ n)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by decide⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun a ↦ funext fun i ↦ i.elim0
      right_inv := fun i ↦ Fin.ext (by omega) }
  | n + 1 =>
    let headTail : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
      { toFun := fun a ↦ (fun k ↦ a k.castSucc, a (Fin.last n))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun a ↦ by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_castSucc]
        right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp [Fin.snoc_castSucc] }
    let toSum : (Fin n → Bool) × Bool ≃ Fin (2 ^ n) ⊕ Fin (2 ^ n) :=
      { toFun := fun ⟨a, b⟩ ↦ if b then .inl (bitcodeEquiv n a) else .inr (bitcodeEquiv n a)
        invFun := fun x ↦ match x with
          | .inl i => ((bitcodeEquiv n).symm i, true)
          | .inr i => ((bitcodeEquiv n).symm i, false)
        left_inv := fun ⟨a, b⟩ ↦ by cases b <;> simp
        right_inv := fun x ↦ by cases x <;> simp }
    (headTail.trans toSum).trans (finSplit n)

/-- Base case of `bitcodeEquiv` at `n = 0`. -/
theorem bitcodeEquiv_zero (a : Fin 0 → Bool) : bitcodeEquiv 0 a = ⟨0, by decide⟩ := rfl

@[simp]
theorem bitcodeEquiv_succ_true {n : ℕ} (a : Fin (n + 1) → Bool) (ha : a (Fin.last n) = true) :
    bitcodeEquiv (n + 1) a = finSplit n (.inl (bitcodeEquiv n (fun k ↦ a k.castSucc))) := by
  change (finSplit n) (if a (Fin.last n) then _ else _) = _; simp [ha]

@[simp]
theorem bitcodeEquiv_succ_false {n : ℕ} (a : Fin (n + 1) → Bool) (ha : a (Fin.last n) = false) :
    bitcodeEquiv (n + 1) a = finSplit n (.inr (bitcodeEquiv n (fun k ↦ a k.castSucc))) := by
  change (finSplit n) (if a (Fin.last n) then _ else _) = _; simp [ha]

@[simp]
theorem bitcodeEquiv_symm_finSplit_inl {n : ℕ} (i : Fin (2 ^ n)) :
    (bitcodeEquiv (n + 1)).symm (finSplit n (.inl i)) =
      Fin.snoc ((bitcodeEquiv n).symm i) true := by
  apply (bitcodeEquiv (n + 1)).injective
  rw [Equiv.apply_symm_apply, bitcodeEquiv_succ_true _ (by simp)]; simp [Fin.snoc_castSucc]

@[simp]
theorem bitcodeEquiv_symm_finSplit_inr {n : ℕ} (i : Fin (2 ^ n)) :
    (bitcodeEquiv (n + 1)).symm (finSplit n (.inr i)) =
      Fin.snoc ((bitcodeEquiv n).symm i) false := by
  apply (bitcodeEquiv (n + 1)).injective
  rw [Equiv.apply_symm_apply, bitcodeEquiv_succ_false _ (by simp)]; simp [Fin.snoc_castSucc]

/-- Bitwise complement of a spinor bitcode, swapping up (`true`) and down (`false`). -/
def bitFlip {n : ℕ} (a : Fin n → Bool) : Fin n → Bool := fun k ↦ !(a k)

/-- Unfolding lemma for `bitFlip`. -/
theorem bitFlip_def {n : ℕ} (a : Fin n → Bool) : bitFlip a = fun k ↦ !(a k) := rfl

@[simp]
theorem bitFlip_apply {n : ℕ} (a : Fin n → Bool) (k : Fin n) : bitFlip a k = !(a k) := rfl

@[simp]
theorem bitFlip_bitFlip {n : ℕ} (a : Fin n → Bool) : bitFlip (bitFlip a) = a := by
  ext k; simp

/-- `bitFlip` is injective. -/
theorem bitFlip_injective (n : ℕ) : Function.Injective (@bitFlip n) :=
  Function.LeftInverse.injective bitFlip_bitFlip

@[simp]
theorem bitFlip_snoc {n : ℕ} (a : Fin n → Bool) (b : Bool) :
    bitFlip (Fin.snoc a b) = Fin.snoc (bitFlip a) (!b) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_castSucc]

/-- Stacks two length-`2 ^ n` complex column vectors into a length-`2 ^ (n + 1)` vector. -/
def stackVec {n : ℕ} (u v : Fin (2 ^ n) → ℂ) : Fin (2 ^ (n + 1)) → ℂ :=
  Sum.elim u v ∘ (finSplit n).symm

/-- Unfolding lemma for `stackVec`. -/
theorem stackVec_def {n : ℕ} (u v : Fin (2 ^ n) → ℂ) :
    stackVec u v = Sum.elim u v ∘ (finSplit n).symm := rfl

@[simp]
theorem stackVec_finSplit_inl {n : ℕ} (u v : Fin (2 ^ n) → ℂ) (i : Fin (2 ^ n)) :
    stackVec u v (finSplit n (.inl i)) = u i := by simp [stackVec_def]

@[simp]
theorem stackVec_finSplit_inr {n : ℕ} (u v : Fin (2 ^ n) → ℂ) (i : Fin (2 ^ n)) :
    stackVec u v (finSplit n (.inr i)) = v i := by simp [stackVec_def]

@[simp]
theorem stackVec_add {n : ℕ} (u₁ u₂ v₁ v₂ : Fin (2 ^ n) → ℂ) :
    stackVec (u₁ + u₂) (v₁ + v₂) = stackVec u₁ v₁ + stackVec u₂ v₂ := by
  ext i; obtain ⟨x, rfl⟩ := (finSplit n).surjective i; cases x <;> simp

@[simp]
theorem stackVec_smul {n : ℕ} (c : ℂ) (u v : Fin (2 ^ n) → ℂ) :
    stackVec (c • u) (c • v) = c • stackVec u v := by
  ext i; obtain ⟨x, rfl⟩ := (finSplit n).surjective i; cases x <;> simp

@[simp]
theorem stackVec_zero {n : ℕ} : stackVec (0 : Fin (2 ^ n) → ℂ) 0 = 0 := by
  ext i; obtain ⟨x, rfl⟩ := (finSplit n).surjective i; cases x <;> simp

@[simp]
theorem dotProduct_stackVec {n : ℕ} (u₁ v₁ u₂ v₂ : Fin (2 ^ n) → ℂ) :
    stackVec u₁ v₁ ⬝ᵥ stackVec u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp only [dotProduct]
  rw [← (finSplit n).sum_comp, Fintype.sum_sum_type]
  simp

/-- Assembles four `2 ^ n × 2 ^ n` matrices into a `2 ^ (n + 1) × 2 ^ (n + 1)` block matrix. -/
def blockMat {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Matrix.reindex (finSplit n) (finSplit n) (Matrix.fromBlocks A B C D)

/-- Unfolding lemma for `blockMat`. -/
theorem blockMat_def {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    blockMat A B C D = Matrix.reindex (finSplit n) (finSplit n) (Matrix.fromBlocks A B C D) :=
  rfl

/-- Block-wise extensionality for `2 ^ (n + 1) × 2 ^ (n + 1)` matrices. -/
theorem blockMat_ext {n : ℕ} {M N : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ}
    (h : ∀ x y : Fin (2 ^ n) ⊕ Fin (2 ^ n),
      M (finSplit n x) (finSplit n y) = N (finSplit n x) (finSplit n y)) :
    M = N := by
  ext i j
  obtain ⟨x, rfl⟩ := (finSplit n).surjective i
  obtain ⟨y, rfl⟩ := (finSplit n).surjective j
  exact h x y

@[simp]
theorem blockMat_inl_inl {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (i j : Fin (2 ^ n)) :
    blockMat A B C D (finSplit n (.inl i)) (finSplit n (.inl j)) = A i j := by
  simp [blockMat_def]

@[simp]
theorem blockMat_inl_inr {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (i j : Fin (2 ^ n)) :
    blockMat A B C D (finSplit n (.inl i)) (finSplit n (.inr j)) = B i j := by
  simp [blockMat_def]

@[simp]
theorem blockMat_inr_inl {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (i j : Fin (2 ^ n)) :
    blockMat A B C D (finSplit n (.inr i)) (finSplit n (.inl j)) = C i j := by
  simp [blockMat_def]

@[simp]
theorem blockMat_inr_inr {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (i j : Fin (2 ^ n)) :
    blockMat A B C D (finSplit n (.inr i)) (finSplit n (.inr j)) = D i j := by
  simp [blockMat_def]

@[simp]
theorem blockMat_zero {n : ℕ} :
    blockMat (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 0 0 0 = 0 := by
  refine blockMat_ext fun x y ↦ ?_; cases x <;> cases y <;> simp

@[simp]
theorem blockMat_one {n : ℕ} :
    blockMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 0 0 1 = 1 := by
  refine blockMat_ext fun x y ↦ ?_; cases x <;> cases y <;> simp [Matrix.one_apply]

@[simp]
theorem blockMat_add {n : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    blockMat A₁ B₁ C₁ D₁ + blockMat A₂ B₂ C₂ D₂ =
      blockMat (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  refine blockMat_ext fun x y ↦ ?_; cases x <;> cases y <;> simp

@[simp]
theorem blockMat_sub {n : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    blockMat A₁ B₁ C₁ D₁ - blockMat A₂ B₂ C₂ D₂ =
      blockMat (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  refine blockMat_ext fun x y ↦ ?_; cases x <;> cases y <;> simp

@[simp]
theorem blockMat_neg {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    -blockMat A B C D = blockMat (-A) (-B) (-C) (-D) := by
  refine blockMat_ext fun x y ↦ ?_; cases x <;> cases y <;> simp

@[simp]
theorem blockMat_smul {n : ℕ} (c : ℂ) (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    c • blockMat A B C D = blockMat (c • A) (c • B) (c • C) (c • D) := by
  refine blockMat_ext fun x y ↦ ?_; cases x <;> cases y <;> simp

@[simp]
theorem blockMat_mul {n : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    blockMat A₁ B₁ C₁ D₁ * blockMat A₂ B₂ C₂ D₂ =
      blockMat (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  rw [blockMat_def, blockMat_def, blockMat_def, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, fromBlocks_multiply]

@[simp]
theorem blockMat_transpose {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (blockMat A B C D)ᵀ = blockMat Aᵀ Cᵀ Bᵀ Dᵀ := by
  simp [blockMat_def, fromBlocks_transpose]

@[simp]
theorem blockMat_conjTranspose {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (blockMat A B C D)ᴴ = blockMat Aᴴ Cᴴ Bᴴ Dᴴ := by
  simp [blockMat_def, fromBlocks_conjTranspose]

@[simp]
theorem blockMat_map_conj {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (blockMat A B C D).map (starRingEnd ℂ) =
      blockMat (A.map (starRingEnd ℂ)) (B.map (starRingEnd ℂ))
        (C.map (starRingEnd ℂ)) (D.map (starRingEnd ℂ)) := by
  refine blockMat_ext fun x y ↦ ?_; cases x <;> cases y <;> simp

@[simp]
theorem blockMat_trace {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (blockMat A B C D).trace = A.trace + D.trace := by
  simp only [blockMat_def, Matrix.trace, Matrix.diag]
  rw [← (finSplit n).sum_comp, Fintype.sum_sum_type]
  simp

@[simp]
theorem blockMat_mulVec_stackVec {n : ℕ} (A B C D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (u v : Fin (2 ^ n) → ℂ) :
    blockMat A B C D *ᵥ stackVec u v = stackVec (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  ext i
  obtain ⟨x, rfl⟩ := (finSplit n).surjective i
  simp only [Matrix.mulVec, dotProduct]
  rw [← (finSplit n).sum_comp, Fintype.sum_sum_type]
  cases x <;> simp [Matrix.mulVec, dotProduct]

/-- Determinant of a block-diagonal `blockMat A 0 0 D`. -/
theorem blockMat_det_diag {n : ℕ} (A D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (blockMat A 0 0 D).det = A.det * D.det := by
  rw [blockMat_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

/-- Determinant of a block-antidiagonal `blockMat 0 B C 0`. -/
theorem blockMat_det_antiDiag {n : ℕ} (B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (blockMat 0 B C 0).det = (-1 : ℂ) ^ (2 ^ n) * (B.det * C.det) := by
  have hmul : blockMat 0 B C 0 =
      blockMat (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 1 1 0 * blockMat C 0 0 B := by simp
  have hswap : blockMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 0 1 1 *
      blockMat 0 1 1 0 * blockMat 1 0 (-1) 1 = blockMat (-1) 1 0 1 := by simp
  have hdet1 : (blockMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 0 1 1).det = 1 := by
    rw [blockMat_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      mul_one]
  have hdet2 : (blockMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 0 (-1) 1).det = 1 := by
    rw [blockMat_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      mul_one]
  have hdetRhs : (blockMat (-1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 1 0 1).det =
      (-1 : ℂ) ^ (2 ^ n) := by
    rw [blockMat_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      mul_one, ← neg_one_smul ℂ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), Matrix.det_smul,
      Matrix.det_one, mul_one, Fintype.card_fin]
  have hdetSwap : (blockMat (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 1 1 0).det =
      (-1 : ℂ) ^ (2 ^ n) := by
    have h := congrArg Matrix.det hswap
    rw [Matrix.det_mul, Matrix.det_mul, hdet1, hdet2, one_mul, mul_one, hdetRhs] at h
    exact h
  rw [hmul, Matrix.det_mul, hdetSwap, blockMat_det_diag, mul_comm C.det B.det]

/-- Lifts a `2 ^ n × 2 ^ n` matrix to `2 ^ (n + 1) × 2 ^ (n + 1)` as `diag(M, s • M)`. -/
def liftSignedMat {n : ℕ} (s : ℂ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  blockMat M 0 0 (s • M)

/-- Unfolding lemma for `liftSignedMat`. -/
theorem liftSignedMat_def {n : ℕ} (s : ℂ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    liftSignedMat s M = blockMat M 0 0 (s • M) := rfl

/-- Lifts an even multivector matrix from `n` to `n + 1` via `diag(M, M)`. -/
abbrev liftEvenMat {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  liftSignedMat 1 M

/-- Lifts an odd multivector matrix from `n` to `n + 1` via `diag(M, -M)`. -/
abbrev liftOddMat {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  liftSignedMat (-1) M

private theorem map_conj_zero {m : Type*} :
    (0 : Matrix m m ℂ).map (starRingEnd ℂ) = 0 := by ext i j; simp

private theorem map_conj_smul {m : Type*} (c : ℂ) (A : Matrix m m ℂ) :
    (c • A).map (starRingEnd ℂ) = conj c • A.map (starRingEnd ℂ) := by ext i j; simp

@[simp]
theorem liftSignedMat_zero {n : ℕ} (s : ℂ) :
    liftSignedMat s (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 0 := by
  simp [liftSignedMat_def]

@[simp]
theorem liftEvenMat_one {n : ℕ} :
    liftEvenMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
  simp [liftSignedMat_def]

@[simp]
theorem liftSignedMat_add {n : ℕ} (s : ℂ) (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    liftSignedMat s (A + B) = liftSignedMat s A + liftSignedMat s B := by
  simp [liftSignedMat_def, smul_add]

@[simp]
theorem liftSignedMat_sub {n : ℕ} (s : ℂ) (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    liftSignedMat s (A - B) = liftSignedMat s A - liftSignedMat s B := by
  simp [liftSignedMat_def, smul_sub]

@[simp]
theorem liftSignedMat_smul {n : ℕ} (s c : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    liftSignedMat s (c • A) = c • liftSignedMat s A := by
  simp [liftSignedMat_def, smul_comm s c A]

@[simp]
theorem liftSignedMat_neg {n : ℕ} (s : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    liftSignedMat s (-A) = -liftSignedMat s A := by
  simp [liftSignedMat_def]

@[simp]
theorem liftSignedMat_mul {n : ℕ} (s₁ s₂ : ℂ) (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    liftSignedMat s₁ A * liftSignedMat s₂ B = liftSignedMat (s₁ * s₂) (A * B) := by
  simp [liftSignedMat_def, mul_smul, smul_comm s₂ s₁]

@[simp]
theorem liftSignedMat_transpose {n : ℕ} (s : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (liftSignedMat s A)ᵀ = liftSignedMat s Aᵀ := by
  simp [liftSignedMat_def]

@[simp]
theorem liftSignedMat_conjTranspose {n : ℕ} (s : ℂ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (liftSignedMat s A)ᴴ = liftSignedMat (conj s) Aᴴ := by
  simp [liftSignedMat_def]

/-- Entrywise conjugation of `liftSignedMat` commutes when the sign `s` is real. -/
theorem liftSignedMat_map_conj {n : ℕ} {s : ℂ} (hs : conj s = s)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (liftSignedMat s A).map (starRingEnd ℂ) = liftSignedMat s (A.map (starRingEnd ℂ)) := by
  rw [liftSignedMat_def, liftSignedMat_def, blockMat_map_conj, map_conj_zero, map_conj_smul, hs]

@[simp]
theorem liftSignedMat_trace {n : ℕ} (s : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (liftSignedMat s A).trace = (1 + s) * A.trace := by
  simp [liftSignedMat_def, add_mul]

/-- Determinant of `liftSignedMat s A` is `s ^ (2 ^ n) * A.det ^ 2`. -/
theorem liftSignedMat_det {n : ℕ} (s : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (liftSignedMat s A).det = s ^ (2 ^ n) * A.det ^ 2 := by
  rw [liftSignedMat_def, blockMat_det_diag, Matrix.det_smul, Fintype.card_fin]; ring

@[simp]
theorem liftSignedMat_mulVec_stackVec {n : ℕ} (s : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (u v : Fin (2 ^ n) → ℂ) :
    liftSignedMat s A *ᵥ stackVec u v = stackVec (A *ᵥ u) (s • (A *ᵥ v)) := by
  simp [liftSignedMat_def, Matrix.smul_mulVec]

/-! ### 3. Chiral Basis Spinors -/

/-- Chiral basis column spinor `\bepsilon_a` in `Fin (2 ^ n) → ℂ`, indexed by bitcode `a`. -/
def basisSpinor (n : ℕ) (a : Fin n → Bool) : Fin (2 ^ n) → ℂ :=
  Pi.single (bitcodeEquiv n a) 1

/-- Unfolding lemma for `basisSpinor`. -/
theorem basisSpinor_def (n : ℕ) (a : Fin n → Bool) :
    basisSpinor n a = Pi.single (bitcodeEquiv n a) 1 := rfl

@[simp]
theorem basisSpinor_zero (a : Fin 0 → Bool) : basisSpinor 0 a = fun _ ↦ 1 := by
  ext i
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
  rw [hi, basisSpinor_def, bitcodeEquiv_zero, Pi.single_eq_same]

@[simp]
theorem basisSpinor_succ_true {n : ℕ} (a : Fin (n + 1) → Bool) (ha : a (Fin.last n) = true) :
    basisSpinor (n + 1) a = stackVec (basisSpinor n (fun k ↦ a k.castSucc)) 0 := by
  ext i; obtain ⟨x, rfl⟩ := (finSplit n).surjective i
  cases x <;> simp [basisSpinor_def, ha, Pi.single_apply, (finSplit n).injective.eq_iff]

@[simp]
theorem basisSpinor_succ_false {n : ℕ} (a : Fin (n + 1) → Bool) (ha : a (Fin.last n) = false) :
    basisSpinor (n + 1) a = stackVec 0 (basisSpinor n (fun k ↦ a k.castSucc)) := by
  ext i; obtain ⟨x, rfl⟩ := (finSplit n).surjective i
  cases x <;> simp [basisSpinor_def, ha, Pi.single_apply, (finSplit n).injective.eq_iff]

@[simp]
theorem basisSpinor_apply (n : ℕ) (a : Fin n → Bool) (i : Fin (2 ^ n)) :
    basisSpinor n a i = if i = bitcodeEquiv n a then 1 else 0 := by
  simp [basisSpinor_def, Pi.single_apply]

@[simp]
theorem basisSpinor_dotProduct (n : ℕ) (a b : Fin n → Bool) :
    basisSpinor n a ⬝ᵥ basisSpinor n b = if a = b then 1 else 0 := by
  simp only [basisSpinor_def, dotProduct_single, mul_one, Pi.single_apply]
  simp [eq_comm]

@[simp]
theorem basisSpinor_map_conj (n : ℕ) (a : Fin n → Bool) :
    star (basisSpinor n a) = basisSpinor n a := by
  ext i; by_cases h : i = bitcodeEquiv n a <;> simp [h]

end Papers.arxiv_2212_11998
