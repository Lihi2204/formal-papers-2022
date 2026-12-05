module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Singal, Che Chiang, Eugene Hsu,
   Eunsang Kim, Hsi-Sheng Goan, Min-Hsiu Hsieh, "Counting stabiliser codes for arbitrary
   dimension", arXiv:2209.01449 (v1), https://arxiv.org/abs/2209.01449, DOI:
   https://doi.org/10.22331/q-2023-07-06-1048. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.SymplecticGroup

import PaperLib.LinearAlgebra.GeneralLinearGroup.ZModCard
import PaperLib.LinearAlgebra.SymplecticGroup.PrimePowerCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Subgroup Structure of $\mathrm{T}(2n, k, \mathbb{Z}_d)$

This module formalizes Section 3 and Appendix C (symplectic block conditions) of "Counting
stabiliser codes for arbitrary dimension" (`arXiv:2209.01449v1`), proving all results under
standard Lean axioms:

- **4×4 block partition and `tnkSubgroup`** (`sec:groupstructure`, `tnk`, `appendix:M_sycondition`):
  For `k ≤ n`, `sympBlockEquiv hk` partitions `Fin n ⊕ Fin n` into block sizes
  `(n - k, k, n - k, k)`, matching `[E | L_X | H | L_Z]`. `tnkSubgroup d n k hk` is the
  subgroup of `Matrix.symplecticGroup (Fin n) (ZMod d)` whose third column block (`H`) vanishes
  outside the `(3,3)` block `A`, proved equivalent to the full Appendix C symplectic equations,
  explicit inverse formula, $k = 0$ specialization, and check-matrix right-coset invariance.
-/

public section

namespace Papers.arxiv_2209_01449

open Matrix

/-! ### Part 1: Symplectic Form and 4×4 Block Partition -/

section BlockPartition

/-- Standard alternating matrix $\Lambda = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$
on `Fin n ⊕ Fin n`. -/
def tnkLambda (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Unapplied definitional equation for `tnkLambda`. -/
theorem tnkLambda_def (n : ℕ) (R : Type*) [CommRing R] :
    tnkLambda n R = Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) 1 (-1) 0 := by
  rfl

/-- `tnkLambda n R` is the negation of Mathlib's canonical symplectic form `Matrix.J (Fin n) R`. -/
theorem tnkLambda_eq_neg_J (n : ℕ) (R : Type*) [CommRing R] :
    tnkLambda n R = -Matrix.J (Fin n) R := by
  rw [tnkLambda_def, Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg]

/-- Entrywise evaluation of `tnkLambda`. -/
@[simp]
theorem tnkLambda_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n ⊕ Fin n) :
    tnkLambda n R i j = (-Matrix.J (Fin n) R) i j := by
  rw [tnkLambda_eq_neg_J]

/-- A matrix preserves `tnkLambda n R` if and only if it belongs to
`Matrix.symplecticGroup (Fin n) R`. -/
@[simp]
theorem mem_symplecticGroup_iff_tnkLambda {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Mᵀ * tnkLambda n R * M = tnkLambda n R ↔ M ∈ Matrix.symplecticGroup (Fin n) R := by
  rw [tnkLambda_eq_neg_J, Matrix.mul_neg, Matrix.neg_mul, neg_inj, SymplecticGroup.mem_iff']

/-- Equivalence splitting `Fin n` into `Fin (n - k) ⊕ Fin k` for `k ≤ n`. -/
def splitIndexEquiv {n k : ℕ} (hk : k ≤ n) : Fin (n - k) ⊕ Fin k ≃ Fin n :=
  finSumFinEquiv.trans (Fin.castOrderIso (Nat.sub_add_cancel hk)).toEquiv

/-- Unapplied definitional equation for `splitIndexEquiv`. -/
theorem splitIndexEquiv_def {n k : ℕ} (hk : k ≤ n) :
    splitIndexEquiv hk =
      finSumFinEquiv.trans (Fin.castOrderIso (Nat.sub_add_cancel hk)).toEquiv := by
  rfl

/-- Evaluation of `splitIndexEquiv` on the left summand. -/
@[simp]
theorem splitIndexEquiv_inl {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) :
    splitIndexEquiv hk (Sum.inl i) =
      Fin.cast (Nat.sub_add_cancel hk) (Fin.castAdd k i) := by
  rfl

/-- Evaluation of `splitIndexEquiv` on the right summand. -/
@[simp]
theorem splitIndexEquiv_inr {n k : ℕ} (hk : k ≤ n) (j : Fin k) :
    splitIndexEquiv hk (Sum.inr j) =
      Fin.cast (Nat.sub_add_cancel hk) (Fin.natAdd (n - k) j) := by
  rfl

/-- Natural-number value of `splitIndexEquiv` on the left summand. -/
theorem val_splitIndexEquiv_inl {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) :
    (splitIndexEquiv hk (Sum.inl i)).val = i.val := by
  simp

/-- Natural-number value of `splitIndexEquiv` on the right summand. -/
theorem val_splitIndexEquiv_inr {n k : ℕ} (hk : k ≤ n) (j : Fin k) :
    (splitIndexEquiv hk (Sum.inr j)).val = (n - k) + j.val := by
  simp

/-- Equivalence partitioning `Fin n ⊕ Fin n` into four blocks of sizes `(n - k, k, n - k, k)`. -/
def sympBlockEquiv {n k : ℕ} (hk : k ≤ n) :
    (Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k) ≃ Fin n ⊕ Fin n :=
  (splitIndexEquiv hk).sumCongr (splitIndexEquiv hk)

/-- Unapplied definitional equation for `sympBlockEquiv`. -/
theorem sympBlockEquiv_def {n k : ℕ} (hk : k ≤ n) :
    sympBlockEquiv hk = (splitIndexEquiv hk).sumCongr (splitIndexEquiv hk) := by
  rfl

/-- Evaluation of `sympBlockEquiv` on `Sum.inl`. -/
@[simp]
theorem sympBlockEquiv_inl {n k : ℕ} (hk : k ≤ n) (x : Fin (n - k) ⊕ Fin k) :
    sympBlockEquiv hk (Sum.inl x) = Sum.inl (splitIndexEquiv hk x) := by
  rfl

/-- Evaluation of `sympBlockEquiv` on `Sum.inr`. -/
@[simp]
theorem sympBlockEquiv_inr {n k : ℕ} (hk : k ≤ n) (x : Fin (n - k) ⊕ Fin k) :
    sympBlockEquiv hk (Sum.inr x) = Sum.inr (splitIndexEquiv hk x) := by
  rfl

/-- Reindexing a `2n × 2n` matrix into 4×4 block coordinates of sizes `(n - k, k, n - k, k)`. -/
def reindex4x4 {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k))
      ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k)) R :=
  M.submatrix (sympBlockEquiv hk) (sympBlockEquiv hk)

/-- Inverse of `reindex4x4`: assembling a `2n × 2n` matrix from 4×4 block coordinates. -/
def unindex4x4 {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (B : Matrix ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k))
      ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k)) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  B.submatrix (sympBlockEquiv hk).symm (sympBlockEquiv hk).symm

/-- Unapplied definitional equation for `reindex4x4`. -/
theorem reindex4x4_def {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    reindex4x4 hk M = M.submatrix (sympBlockEquiv hk) (sympBlockEquiv hk) := by
  rfl

/-- Unapplied definitional equation for `unindex4x4`. -/
theorem unindex4x4_def {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (B : Matrix ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k))
      ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k)) R) :
    unindex4x4 hk B = B.submatrix (sympBlockEquiv hk).symm (sympBlockEquiv hk).symm := by
  rfl

/-- Entrywise evaluation of `reindex4x4`. -/
@[simp]
theorem reindex4x4_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (i j : (Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k)) :
    reindex4x4 hk M i j = M (sympBlockEquiv hk i) (sympBlockEquiv hk j) := by
  rfl

/-- Entrywise evaluation of `unindex4x4`. -/
@[simp]
theorem unindex4x4_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (B : Matrix ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k))
      ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k)) R)
    (i j : Fin n ⊕ Fin n) :
    unindex4x4 hk B i j = B ((sympBlockEquiv hk).symm i) ((sympBlockEquiv hk).symm j) := by
  rfl

/-- `reindex4x4` cancels `unindex4x4`. -/
@[simp]
theorem reindex4x4_unindex4x4 {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (B : Matrix ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k))
      ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k)) R) :
    reindex4x4 hk (unindex4x4 hk B) = B := by
  ext i j
  simp

/-- `unindex4x4` cancels `reindex4x4`. -/
@[simp]
theorem unindex4x4_reindex4x4 {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    unindex4x4 hk (reindex4x4 hk M) = M := by
  ext i j
  simp

/-- `reindex4x4` is injective. -/
theorem reindex4x4_injective {n k : ℕ} {R : Type*} (hk : k ≤ n) :
    Function.Injective (reindex4x4 (R := R) hk) := by
  intro M N h
  simpa using congrArg (unindex4x4 hk) h

/-- `reindex4x4` preserves the identity matrix. -/
@[simp]
theorem reindex4x4_one {n k : ℕ} {R : Type*} [Zero R] [One R] (hk : k ≤ n) :
    reindex4x4 hk (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- `reindex4x4` preserves matrix multiplication. -/
@[simp]
theorem reindex4x4_mul {n k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] (hk : k ≤ n)
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    reindex4x4 hk (M * N) = reindex4x4 hk M * reindex4x4 hk N :=
  (Matrix.submatrix_mul_equiv M N (sympBlockEquiv hk) (sympBlockEquiv hk)
    (sympBlockEquiv hk)).symm

/-- `unindex4x4` preserves matrix multiplication. -/
@[simp]
theorem unindex4x4_mul {n k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R] (hk : k ≤ n)
    (B C : Matrix ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k))
      ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k)) R) :
    unindex4x4 hk (B * C) = unindex4x4 hk B * unindex4x4 hk C := by
  apply reindex4x4_injective hk
  simp

/-- `reindex4x4` commutes with matrix transpose. -/
@[simp]
theorem reindex4x4_transpose {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    reindex4x4 hk Mᵀ = (reindex4x4 hk M)ᵀ := by
  rfl

/-- `reindex4x4` maps `Matrix.J (Fin n) R` to `Matrix.J (Fin (n - k) ⊕ Fin k) R`. -/
@[simp]
theorem reindex4x4_J {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n) :
    reindex4x4 hk (Matrix.J (Fin n) R) = Matrix.J (Fin (n - k) ⊕ Fin k) R := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]

/-- Symplectic membership is invariant under `reindex4x4`. -/
@[simp]
theorem reindex4x4_mem_symplecticGroup_iff {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    reindex4x4 hk M ∈ Matrix.symplecticGroup (Fin (n - k) ⊕ Fin k) R ↔
      M ∈ Matrix.symplecticGroup (Fin n) R := by
  rw [SymplecticGroup.mem_iff', SymplecticGroup.mem_iff']
  constructor
  · intro h
    apply reindex4x4_injective hk
    simpa [reindex4x4_mul, reindex4x4_transpose, reindex4x4_J] using h
  · intro h
    have h' := congrArg (reindex4x4 hk) h
    simpa [reindex4x4_mul, reindex4x4_transpose, reindex4x4_J] using h'

/-- Symplectic membership of `unindex4x4 hk B`. -/
@[simp]
theorem unindex4x4_mem_symplecticGroup_iff {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (B : Matrix ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k))
      ((Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k)) R) :
    unindex4x4 hk B ∈ Matrix.symplecticGroup (Fin n) R ↔
      B ∈ Matrix.symplecticGroup (Fin (n - k) ⊕ Fin k) R := by
  rw [← reindex4x4_mem_symplecticGroup_iff hk, reindex4x4_unindex4x4]

/-- The `(1,1)` block of size `(n - k) × (n - k)` of a `2n × 2n` matrix. -/
def block₁₁ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin (n - k)) (Fin (n - k)) R :=
  (reindex4x4 hk M).toBlocks₁₁.toBlocks₁₁

/-- The `(1,2)` block of size `(n - k) × k` of a `2n × 2n` matrix. -/
def block₁₂ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin (n - k)) (Fin k) R :=
  (reindex4x4 hk M).toBlocks₁₁.toBlocks₁₂

/-- The `(1,3)` block of size `(n - k) × (n - k)` of a `2n × 2n` matrix. -/
def block₁₃ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin (n - k)) (Fin (n - k)) R :=
  (reindex4x4 hk M).toBlocks₁₂.toBlocks₁₁

/-- The `(1,4)` block of size `(n - k) × k` of a `2n × 2n` matrix. -/
def block₁₄ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin (n - k)) (Fin k) R :=
  (reindex4x4 hk M).toBlocks₁₂.toBlocks₁₂

/-- The `(2,1)` block of size `k × (n - k)` of a `2n × 2n` matrix. -/
def block₂₁ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin k) (Fin (n - k)) R :=
  (reindex4x4 hk M).toBlocks₁₁.toBlocks₂₁

/-- The `(2,2)` block of size `k × k` of a `2n × 2n` matrix. -/
def block₂₂ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin k) (Fin k) R :=
  (reindex4x4 hk M).toBlocks₁₁.toBlocks₂₂

/-- The `(2,3)` block of size `k × (n - k)` of a `2n × 2n` matrix. -/
def block₂₃ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin k) (Fin (n - k)) R :=
  (reindex4x4 hk M).toBlocks₁₂.toBlocks₂₁

/-- The `(2,4)` block of size `k × k` of a `2n × 2n` matrix. -/
def block₂₄ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin k) (Fin k) R :=
  (reindex4x4 hk M).toBlocks₁₂.toBlocks₂₂

/-- The `(3,1)` block of size `(n - k) × (n - k)` of a `2n × 2n` matrix. -/
def block₃₁ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin (n - k)) (Fin (n - k)) R :=
  (reindex4x4 hk M).toBlocks₂₁.toBlocks₁₁

/-- The `(3,2)` block of size `(n - k) × k` of a `2n × 2n` matrix. -/
def block₃₂ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin (n - k)) (Fin k) R :=
  (reindex4x4 hk M).toBlocks₂₁.toBlocks₁₂

/-- The `(3,3)` block of size `(n - k) × (n - k)` of a `2n × 2n` matrix. -/
def block₃₃ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin (n - k)) (Fin (n - k)) R :=
  (reindex4x4 hk M).toBlocks₂₂.toBlocks₁₁

/-- The `(3,4)` block of size `(n - k) × k` of a `2n × 2n` matrix. -/
def block₃₄ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin (n - k)) (Fin k) R :=
  (reindex4x4 hk M).toBlocks₂₂.toBlocks₁₂

/-- The `(4,1)` block of size `k × (n - k)` of a `2n × 2n` matrix. -/
def block₄₁ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin k) (Fin (n - k)) R :=
  (reindex4x4 hk M).toBlocks₂₁.toBlocks₂₁

/-- The `(4,2)` block of size `k × k` of a `2n × 2n` matrix. -/
def block₄₂ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin k) (Fin k) R :=
  (reindex4x4 hk M).toBlocks₂₁.toBlocks₂₂

/-- The `(4,3)` block of size `k × (n - k)` of a `2n × 2n` matrix. -/
def block₄₃ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin k) (Fin (n - k)) R :=
  (reindex4x4 hk M).toBlocks₂₂.toBlocks₂₁

/-- The `(4,4)` block of size `k × k` of a `2n × 2n` matrix. -/
def block₄₄ {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin k) (Fin k) R :=
  (reindex4x4 hk M).toBlocks₂₂.toBlocks₂₂

/-- Entrywise evaluation of `block₁₁`. -/
@[simp] theorem block₁₁_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i j : Fin (n - k)) :
    block₁₁ hk M i j = reindex4x4 hk M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) := by rfl

/-- Entrywise evaluation of `block₁₂`. -/
@[simp] theorem block₁₂_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin (n - k)) (j : Fin k) :
    block₁₂ hk M i j = reindex4x4 hk M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) := by rfl

/-- Entrywise evaluation of `block₁₃`. -/
@[simp] theorem block₁₃_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i j : Fin (n - k)) :
    block₁₃ hk M i j = reindex4x4 hk M (Sum.inl (Sum.inl i)) (Sum.inr (Sum.inl j)) := by rfl

/-- Entrywise evaluation of `block₁₄`. -/
@[simp] theorem block₁₄_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin (n - k)) (j : Fin k) :
    block₁₄ hk M i j = reindex4x4 hk M (Sum.inl (Sum.inl i)) (Sum.inr (Sum.inr j)) := by rfl

/-- Entrywise evaluation of `block₂₁`. -/
@[simp] theorem block₂₁_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin k) (j : Fin (n - k)) :
    block₂₁ hk M i j = reindex4x4 hk M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) := by rfl

/-- Entrywise evaluation of `block₂₂`. -/
@[simp] theorem block₂₂_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i j : Fin k) :
    block₂₂ hk M i j = reindex4x4 hk M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) := by rfl

/-- Entrywise evaluation of `block₂₃`. -/
@[simp] theorem block₂₃_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin k) (j : Fin (n - k)) :
    block₂₃ hk M i j = reindex4x4 hk M (Sum.inl (Sum.inr i)) (Sum.inr (Sum.inl j)) := by rfl

/-- Entrywise evaluation of `block₂₄`. -/
@[simp] theorem block₂₄_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i j : Fin k) :
    block₂₄ hk M i j = reindex4x4 hk M (Sum.inl (Sum.inr i)) (Sum.inr (Sum.inr j)) := by rfl

/-- Entrywise evaluation of `block₃₁`. -/
@[simp] theorem block₃₁_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i j : Fin (n - k)) :
    block₃₁ hk M i j = reindex4x4 hk M (Sum.inr (Sum.inl i)) (Sum.inl (Sum.inl j)) := by rfl

/-- Entrywise evaluation of `block₃₂`. -/
@[simp] theorem block₃₂_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin (n - k)) (j : Fin k) :
    block₃₂ hk M i j = reindex4x4 hk M (Sum.inr (Sum.inl i)) (Sum.inl (Sum.inr j)) := by rfl

/-- Entrywise evaluation of `block₃₃`. -/
@[simp] theorem block₃₃_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i j : Fin (n - k)) :
    block₃₃ hk M i j = reindex4x4 hk M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) := by rfl

/-- Entrywise evaluation of `block₃₄`. -/
@[simp] theorem block₃₄_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin (n - k)) (j : Fin k) :
    block₃₄ hk M i j = reindex4x4 hk M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) := by rfl

/-- Entrywise evaluation of `block₄₁`. -/
@[simp] theorem block₄₁_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin k) (j : Fin (n - k)) :
    block₄₁ hk M i j = reindex4x4 hk M (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inl j)) := by rfl

/-- Entrywise evaluation of `block₄₂`. -/
@[simp] theorem block₄₂_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i j : Fin k) :
    block₄₂ hk M i j = reindex4x4 hk M (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inr j)) := by rfl

/-- Entrywise evaluation of `block₄₃`. -/
@[simp] theorem block₄₃_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin k) (j : Fin (n - k)) :
    block₄₃ hk M i j = reindex4x4 hk M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) := by rfl

/-- Entrywise evaluation of `block₄₄`. -/
@[simp] theorem block₄₄_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i j : Fin k) :
    block₄₄ hk M i j = reindex4x4 hk M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) := by rfl

/-- Reconstructing `reindex4x4 hk M` from its 16 subblocks via nested `Matrix.fromBlocks`. -/
theorem reindex4x4_eq_fromBlocks {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    reindex4x4 hk M =
      Matrix.fromBlocks
        (Matrix.fromBlocks (block₁₁ hk M) (block₁₂ hk M) (block₂₁ hk M) (block₂₂ hk M))
        (Matrix.fromBlocks (block₁₃ hk M) (block₁₄ hk M) (block₂₃ hk M) (block₂₄ hk M))
        (Matrix.fromBlocks (block₃₁ hk M) (block₃₂ hk M) (block₄₁ hk M) (block₄₂ hk M))
        (Matrix.fromBlocks (block₃₃ hk M) (block₃₄ hk M) (block₄₃ hk M) (block₄₄ hk M)) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> rfl

/-- The `2k × 2k` logical submatrix formed by blocks `(2,2)`, `(2,4)`, `(4,2)`, `(4,4)`. -/
def logicalSubmatrix {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R :=
  Matrix.fromBlocks (block₂₂ hk M) (block₂₄ hk M) (block₄₂ hk M) (block₄₄ hk M)

/-- Unapplied definitional equation for `logicalSubmatrix`. -/
theorem logicalSubmatrix_def {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    logicalSubmatrix hk M =
      Matrix.fromBlocks (block₂₂ hk M) (block₂₄ hk M) (block₄₂ hk M) (block₄₄ hk M) := by
  rfl

/-- Entrywise evaluation of `logicalSubmatrix`. -/
@[simp]
theorem logicalSubmatrix_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i j : Fin k ⊕ Fin k) :
    logicalSubmatrix hk M i j =
      Matrix.fromBlocks (block₂₂ hk M) (block₂₄ hk M) (block₄₂ hk M) (block₄₄ hk M) i j := by
  rfl

/-- The first column block `E` of size `2n × (n - k)` of a `2n × 2n` matrix. -/
def errorColsBlock {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin (n - k)) R :=
  fun i j ↦ M i (sympBlockEquiv hk (Sum.inl (Sum.inl j)))

/-- The second column block `L_X` of size `2n × k` of a `2n × 2n` matrix. -/
def logicalXColsBlock {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin k) R :=
  fun i j ↦ M i (sympBlockEquiv hk (Sum.inl (Sum.inr j)))

/-- The third column block `H` (the stabilizer check matrix) of size `2n × (n - k)`. -/
def checkColsBlock {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin (n - k)) R :=
  fun i j ↦ M i (sympBlockEquiv hk (Sum.inr (Sum.inl j)))

/-- The fourth column block `L_Z` of size `2n × k` of a `2n × 2n` matrix. -/
def logicalZColsBlock {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin k) R :=
  fun i j ↦ M i (sympBlockEquiv hk (Sum.inr (Sum.inr j)))

/-- Entrywise evaluation of `errorColsBlock`. -/
@[simp] theorem errorColsBlock_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin n ⊕ Fin n) (j : Fin (n - k)) :
    errorColsBlock hk M i j = M i (sympBlockEquiv hk (Sum.inl (Sum.inl j))) := by rfl

/-- Entrywise evaluation of `logicalXColsBlock`. -/
@[simp] theorem logicalXColsBlock_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin n ⊕ Fin n) (j : Fin k) :
    logicalXColsBlock hk M i j = M i (sympBlockEquiv hk (Sum.inl (Sum.inr j))) := by rfl

/-- Entrywise evaluation of `checkColsBlock`. -/
@[simp] theorem checkColsBlock_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin n ⊕ Fin n) (j : Fin (n - k)) :
    checkColsBlock hk M i j = M i (sympBlockEquiv hk (Sum.inr (Sum.inl j))) := by rfl

/-- Entrywise evaluation of `logicalZColsBlock`. -/
@[simp] theorem logicalZColsBlock_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin n ⊕ Fin n) (j : Fin k) :
    logicalZColsBlock hk M i j = M i (sympBlockEquiv hk (Sum.inr (Sum.inr j))) := by rfl

private theorem mul_col_split {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (i : Fin n ⊕ Fin n)
    (c : (Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k)) :
    (M * N) i (sympBlockEquiv hk c) =
      (∑ x, errorColsBlock hk M i x * reindex4x4 hk N (Sum.inl (Sum.inl x)) c) +
      (∑ x, logicalXColsBlock hk M i x * reindex4x4 hk N (Sum.inl (Sum.inr x)) c) +
      (∑ x, checkColsBlock hk M i x * reindex4x4 hk N (Sum.inr (Sum.inl x)) c) +
      (∑ x, logicalZColsBlock hk M i x * reindex4x4 hk N (Sum.inr (Sum.inr x)) c) := by
  rw [Matrix.mul_apply, Fintype.sum_equiv (sympBlockEquiv hk).symm _ (fun x ↦
    M i (sympBlockEquiv hk x) * reindex4x4 hk N x c) (fun x ↦ by simp)]
  simp only [Fintype.sum_sum_type, add_assoc]
  rfl

/-- Right multiplication formula for the first column block `E`. -/
theorem errorColsBlock_mul {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    errorColsBlock hk (M * N) =
      errorColsBlock hk M * block₁₁ hk N + logicalXColsBlock hk M * block₂₁ hk N +
        checkColsBlock hk M * block₃₁ hk N + logicalZColsBlock hk M * block₄₁ hk N := by
  ext i j
  rw [errorColsBlock_apply, mul_col_split]
  simp [Matrix.mul_apply, block₁₁_apply, block₂₁_apply, block₃₁_apply, block₄₁_apply]

/-- Right multiplication formula for the second column block `L_X`. -/
theorem logicalXColsBlock_mul {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    logicalXColsBlock hk (M * N) =
      errorColsBlock hk M * block₁₂ hk N + logicalXColsBlock hk M * block₂₂ hk N +
        checkColsBlock hk M * block₃₂ hk N + logicalZColsBlock hk M * block₄₂ hk N := by
  ext i j
  rw [logicalXColsBlock_apply, mul_col_split]
  simp [Matrix.mul_apply, block₁₂_apply, block₂₂_apply, block₃₂_apply, block₄₂_apply]

/-- Right multiplication formula for the third column block `H`. -/
theorem checkColsBlock_mul {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    checkColsBlock hk (M * N) =
      errorColsBlock hk M * block₁₃ hk N + logicalXColsBlock hk M * block₂₃ hk N +
        checkColsBlock hk M * block₃₃ hk N + logicalZColsBlock hk M * block₄₃ hk N := by
  ext i j
  rw [checkColsBlock_apply, mul_col_split]
  simp [Matrix.mul_apply, block₁₃_apply, block₂₃_apply, block₃₃_apply, block₄₃_apply]

/-- Right multiplication formula for the fourth column block `L_Z`. -/
theorem logicalZColsBlock_mul {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    logicalZColsBlock hk (M * N) =
      errorColsBlock hk M * block₁₄ hk N + logicalXColsBlock hk M * block₂₄ hk N +
        checkColsBlock hk M * block₃₄ hk N + logicalZColsBlock hk M * block₄₄ hk N := by
  ext i j
  rw [logicalZColsBlock_apply, mul_col_split]
  simp [Matrix.mul_apply, block₁₄_apply, block₂₄_apply, block₃₄_apply, block₄₄_apply]

/-- Left multiplication of `checkColsBlock` commutes with matrix multiplication on the left. -/
theorem mul_checkColsBlock {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    M * checkColsBlock hk N = checkColsBlock hk (M * N) := by
  ext i j
  simp [Matrix.mul_apply]

end BlockPartition

/-! ### Part 2: `tnkSubgroup`, Appendix C Equations, Inverse, and Cosets -/

section TnkSubgroup

/-- Defining third-column-block sparsity condition for stabilizer-preserving symplectic
matrices: `M₁₃ = 0`, `M₂₃ = 0`, and `M₄₃ = 0`. -/
def IsTnkMatrix {n k : ℕ} {R : Type*} [Zero R] (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) : Prop :=
  block₁₃ hk M = 0 ∧ block₂₃ hk M = 0 ∧ block₄₃ hk M = 0

/-- Unapplied definitional equation for `IsTnkMatrix`. -/
theorem isTnkMatrix_def {n k : ℕ} {R : Type*} [Zero R] (hk : k ≤ n) :
    IsTnkMatrix (R := R) hk =
      fun M ↦ block₁₃ hk M = 0 ∧ block₂₃ hk M = 0 ∧ block₄₃ hk M = 0 := by
  rfl

/-- Characterization of `IsTnkMatrix`. -/
@[simp]
theorem isTnkMatrix_iff {n k : ℕ} {R : Type*} [Zero R] (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    IsTnkMatrix hk M ↔ block₁₃ hk M = 0 ∧ block₂₃ hk M = 0 ∧ block₄₃ hk M = 0 := by
  rfl

private theorem fromBlocks_sub_fromBlocks {l m p q : Type*} {R : Type*} [Sub R]
    (A₁ A₂ : Matrix l p R) (B₁ B₂ : Matrix l q R)
    (C₁ C₂ : Matrix m p R) (D₁ D₂ : Matrix m q R) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> rfl

private theorem isTnkMatrix_one {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n) :
    IsTnkMatrix hk (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  · rw [block₁₃_apply, reindex4x4_one]; simp
  · rw [block₂₃_apply, reindex4x4_one]; simp
  · rw [block₄₃_apply, reindex4x4_one]; simp

private theorem reindex4x4_mul_inr_inl {n k : ℕ} {R : Type*} [CommRing R] {hk : k ≤ n}
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (hN : IsTnkMatrix hk N)
    (r : (Fin (n - k) ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin k)) (j : Fin (n - k)) :
    reindex4x4 hk (M * N) r (Sum.inr (Sum.inl j)) =
      ∑ x, reindex4x4 hk M r (Sum.inr (Sum.inl x)) * block₃₃ hk N x j := by
  rw [reindex4x4_mul, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have h1 : ∀ x, reindex4x4 hk N (Sum.inl (Sum.inl x)) (Sum.inr (Sum.inl j)) = 0 := fun x ↦ by
    rw [← block₁₃_apply, hN.1]; rfl
  have h2 : ∀ x, reindex4x4 hk N (Sum.inl (Sum.inr x)) (Sum.inr (Sum.inl j)) = 0 := fun x ↦ by
    rw [← block₂₃_apply, hN.2.1]; rfl
  have h4 : ∀ x, reindex4x4 hk N (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inl j)) = 0 := fun x ↦ by
    rw [← block₄₃_apply, hN.2.2]; rfl
  simp only [h1, h2, h4, mul_zero, Finset.sum_const_zero, add_zero, zero_add, block₃₃_apply]

private theorem isTnkMatrix_mul {n k : ℕ} {R : Type*} [CommRing R] {hk : k ≤ n}
    {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hM : IsTnkMatrix hk M) (hN : IsTnkMatrix hk N) : IsTnkMatrix hk (M * N) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  · rw [block₁₃_apply, reindex4x4_mul_inr_inl M N hN]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [← block₁₃_apply, hM.1]; simp
  · rw [block₂₃_apply, reindex4x4_mul_inr_inl M N hN]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [← block₂₃_apply, hM.2.1]; simp
  · rw [block₄₃_apply, reindex4x4_mul_inr_inl M N hN]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [← block₄₃_apply, hM.2.2]; simp

/-- For matrices satisfying `IsTnkMatrix`, the `(3,3)` block is multiplicative. -/
theorem block₃₃_mul_of_isTnk {n k : ℕ} {R : Type*} [CommRing R] {hk : k ≤ n}
    {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (_hM : IsTnkMatrix hk M) (hN : IsTnkMatrix hk N) :
    block₃₃ hk (M * N) = block₃₃ hk M * block₃₃ hk N := by
  ext i j
  rw [block₃₃_apply, reindex4x4_mul_inr_inl M N hN, Matrix.mul_apply]
  simp [block₃₃_apply]

/-- Forward characterization of symplectic matrices satisfying `IsTnkMatrix`: they satisfy all
block equations characterizing the stabilizer-preserving symplectic group. -/
theorem blockConditions_of_symplectic_of_isTnk {n k : ℕ} {R : Type*} [CommRing R] {hk : k ≤ n}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hSp : M ∈ Matrix.symplecticGroup (Fin n) R) (hT : IsTnkMatrix hk M) :
    block₁₁ hk M * (block₃₃ hk M)ᵀ = 1 ∧
      block₁₂ hk M = 0 ∧
      block₁₄ hk M = 0 ∧
      logicalSubmatrix hk M ∈ Matrix.symplecticGroup (Fin k) R ∧
      block₃₁ hk M * (block₃₃ hk M)ᵀ - block₃₃ hk M * (block₃₁ hk M)ᵀ =
        block₃₃ hk M *
          ((block₄₁ hk M)ᵀ * block₂₁ hk M - (block₂₁ hk M)ᵀ * block₄₁ hk M) *
          (block₃₃ hk M)ᵀ ∧
      block₃₂ hk M =
        block₃₃ hk M * ((block₄₁ hk M)ᵀ * block₂₂ hk M - (block₂₁ hk M)ᵀ * block₄₂ hk M) ∧
      block₃₄ hk M =
        block₃₃ hk M * ((block₄₁ hk M)ᵀ * block₂₄ hk M - (block₂₁ hk M)ᵀ * block₄₄ hk M) := by
  set M₁₁ := block₁₁ hk M; set M₁₂ := block₁₂ hk M; set M₁₄ := block₁₄ hk M
  set M₂₁ := block₂₁ hk M; set M₂₂ := block₂₂ hk M; set M₂₄ := block₂₄ hk M
  set M₃₁ := block₃₁ hk M; set M₃₂ := block₃₂ hk M; set A := block₃₃ hk M; set M₃₄ := block₃₄ hk M
  set M₄₁ := block₄₁ hk M; set M₄₂ := block₄₂ hk M; set M₄₄ := block₄₄ hk M
  have hRe : reindex4x4 hk M ∈ Matrix.symplecticGroup (Fin (n - k) ⊕ Fin k) R :=
    (reindex4x4_mem_symplecticGroup_iff hk M).mpr hSp
  have hBlocks :
      reindex4x4 hk M =
        Matrix.fromBlocks
          (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂)
          (Matrix.fromBlocks 0 M₁₄ 0 M₂₄)
          (Matrix.fromBlocks M₃₁ M₃₂ M₄₁ M₄₂)
          (Matrix.fromBlocks A M₃₄ 0 M₄₄) := by
    rw [reindex4x4_eq_fromBlocks hk M, hT.1, hT.2.1, hT.2.2]
  rw [hBlocks, SymplecticGroup.fromBlocks_mem_iff] at hRe
  rcases hRe with ⟨hAC, hBD, hAD⟩
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, add_zero,
    Matrix.fromBlocks_inj] at hAC hBD
  rcases hAC with ⟨hAC11, hAC12, _, hAC22⟩
  rcases hBD with ⟨_, _, hBD21, hBD22⟩
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero,
    fromBlocks_sub_fromBlocks, sub_zero, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hAD
  rcases hAD with ⟨h11T_A, hAD12_raw, h12T_A, h22_44⟩
  have hA_M11T : A * M₁₁ᵀ = 1 := mul_eq_one_comm.mp h11T_A
  have hM11_AT : M₁₁ * Aᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hA_M11T
  have h12 : M₁₂ = 0 := by
    have h12T : M₁₂ᵀ = 0 := by
      calc M₁₂ᵀ = (M₁₂ᵀ * A) * M₁₁ᵀ := by rw [Matrix.mul_assoc, hA_M11T, Matrix.mul_one]
        _ = 0 := by rw [h12T_A, Matrix.zero_mul]
    simpa using congrArg Matrix.transpose h12T
  have h14 : M₁₄ = 0 := by
    have h14T : M₁₄ᵀ = 0 := by
      calc M₁₄ᵀ = (M₁₄ᵀ * A) * M₁₁ᵀ := by rw [Matrix.mul_assoc, hA_M11T, Matrix.mul_one]
        _ = 0 := by rw [hBD21, Matrix.zero_mul]
    simpa using congrArg Matrix.transpose h14T
  have hAD12 : M₁₁ᵀ * M₃₄ + M₂₁ᵀ * M₄₄ - M₄₁ᵀ * M₂₄ = 0 := by
    simpa [h14] using hAD12_raw
  have h32 : M₃₂ = A * (M₄₁ᵀ * M₂₂ - M₂₁ᵀ * M₄₂) := by
    have hmul := congrArg (A * ·) hAC12
    rw [h12, Matrix.mul_zero, zero_add, Matrix.mul_add, ← Matrix.mul_assoc, hA_M11T,
      Matrix.one_mul] at hmul
    rw [Matrix.mul_sub]
    exact eq_sub_of_add_eq hmul
  have h34 : M₃₄ = A * (M₄₁ᵀ * M₂₄ - M₂₁ᵀ * M₄₄) := by
    have hmul := congrArg (A * ·) hAD12
    rw [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc,
      hA_M11T, Matrix.one_mul] at hmul
    rw [Matrix.mul_sub]
    calc M₃₄ = (M₃₄ + A * (M₂₁ᵀ * M₄₄) - A * (M₄₁ᵀ * M₂₄)) +
            (A * (M₄₁ᵀ * M₂₄) - A * (M₂₁ᵀ * M₄₄)) := by abel
      _ = A * (M₄₁ᵀ * M₂₄) - A * (M₂₁ᵀ * M₄₄) := by rw [hmul, zero_add]
  have h31 : M₃₁ * Aᵀ - A * M₃₁ᵀ = A * (M₄₁ᵀ * M₂₁ - M₂₁ᵀ * M₄₁) * Aᵀ := by
    have hmul := congrArg (fun X ↦ A * X * Aᵀ) hAC11
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at hmul
    have hL : A * (M₁₁ᵀ * (M₃₁ * Aᵀ)) = M₃₁ * Aᵀ := by
      rw [← Matrix.mul_assoc, hA_M11T, Matrix.one_mul]
    have hR : A * (M₃₁ᵀ * (M₁₁ * Aᵀ)) = A * M₃₁ᵀ := by
      rw [hM11_AT, Matrix.mul_one]
    rw [hL, hR] at hmul
    rw [Matrix.mul_sub, Matrix.sub_mul]
    calc M₃₁ * Aᵀ - A * M₃₁ᵀ
        = (M₃₁ * Aᵀ + A * (M₂₁ᵀ * (M₄₁ * Aᵀ))) -
            (A * M₃₁ᵀ + A * (M₂₁ᵀ * (M₄₁ * Aᵀ))) := by abel
      _ = (A * M₃₁ᵀ + A * (M₄₁ᵀ * (M₂₁ * Aᵀ))) -
            (A * M₃₁ᵀ + A * (M₂₁ᵀ * (M₄₁ * Aᵀ))) := by rw [hmul]
      _ = A * (M₄₁ᵀ * (M₂₁ * Aᵀ)) - A * (M₂₁ᵀ * (M₄₁ * Aᵀ)) := by abel
      _ = A * (M₄₁ᵀ * M₂₁) * Aᵀ - A * (M₂₁ᵀ * M₄₁) * Aᵀ := by
            simp only [← Matrix.mul_assoc]
  have hSpL : logicalSubmatrix hk M ∈ Matrix.symplecticGroup (Fin k) R := by
    rw [logicalSubmatrix_def, SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · simpa [h12] using hAC22
    · simpa [h14] using hBD22
    · simpa [h12, h14] using h22_44
  exact ⟨hM11_AT, h12, h14, hSpL, h31, h32, h34⟩

/-- Converse characterization of symplectic matrices satisfying `IsTnkMatrix`: any matrix
satisfying `IsTnkMatrix` and all block conditions is symplectic. -/
theorem symplectic_of_isTnk_of_blockConditions {n k : ℕ} {R : Type*} [CommRing R] {hk : k ≤ n}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} (hT : IsTnkMatrix hk M)
    (h11 : block₁₁ hk M * (block₃₃ hk M)ᵀ = 1)
    (h12 : block₁₂ hk M = 0) (h14 : block₁₄ hk M = 0)
    (hSpL : logicalSubmatrix hk M ∈ Matrix.symplecticGroup (Fin k) R)
    (h31 : block₃₁ hk M * (block₃₃ hk M)ᵀ - block₃₃ hk M * (block₃₁ hk M)ᵀ =
      block₃₃ hk M *
        ((block₄₁ hk M)ᵀ * block₂₁ hk M - (block₂₁ hk M)ᵀ * block₄₁ hk M) *
        (block₃₃ hk M)ᵀ)
    (h32 : block₃₂ hk M =
      block₃₃ hk M * ((block₄₁ hk M)ᵀ * block₂₂ hk M - (block₂₁ hk M)ᵀ * block₄₂ hk M))
    (h34 : block₃₄ hk M =
      block₃₃ hk M * ((block₄₁ hk M)ᵀ * block₂₄ hk M - (block₂₁ hk M)ᵀ * block₄₄ hk M)) :
    M ∈ Matrix.symplecticGroup (Fin n) R := by
  set M₁₁ := block₁₁ hk M; set M₂₁ := block₂₁ hk M; set M₂₂ := block₂₂ hk M
  set M₂₄ := block₂₄ hk M; set M₃₁ := block₃₁ hk M; set M₃₂ := block₃₂ hk M
  set A := block₃₃ hk M; set M₃₄ := block₃₄ hk M; set M₄₁ := block₄₁ hk M
  set M₄₂ := block₄₂ hk M; set M₄₄ := block₄₄ hk M
  have hAT_M11 : Aᵀ * M₁₁ = 1 := mul_eq_one_comm.mp h11
  have hM11T_A : M₁₁ᵀ * A = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAT_M11
  rw [logicalSubmatrix_def, SymplecticGroup.fromBlocks_mem_iff] at hSpL
  have hBlocks :
      reindex4x4 hk M =
        Matrix.fromBlocks
          (Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂)
          (Matrix.fromBlocks 0 0 0 M₂₄)
          (Matrix.fromBlocks M₃₁ M₃₂ M₄₁ M₄₂)
          (Matrix.fromBlocks A M₃₄ 0 M₄₄) := by
    rw [reindex4x4_eq_fromBlocks hk M, hT.1, hT.2.1, hT.2.2, h12, h14]
  rw [← reindex4x4_mem_symplecticGroup_iff hk M, hBlocks, SymplecticGroup.fromBlocks_mem_iff]
  have hAC12 : M₁₁ᵀ * M₃₂ + M₂₁ᵀ * M₄₂ = M₄₁ᵀ * M₂₂ := by
    have hmul := congrArg (M₁₁ᵀ * ·) h32
    rw [← Matrix.mul_assoc, hM11T_A, Matrix.one_mul] at hmul
    rw [hmul]
    abel
  have hAC11 : M₁₁ᵀ * M₃₁ + M₂₁ᵀ * M₄₁ = M₃₁ᵀ * M₁₁ + M₄₁ᵀ * M₂₁ := by
    have hmul := congrArg (fun X ↦ M₁₁ᵀ * X * M₁₁) h31
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] at hmul
    have hL1 : M₁₁ᵀ * (M₃₁ * (Aᵀ * M₁₁)) = M₁₁ᵀ * M₃₁ := by rw [hAT_M11, Matrix.mul_one]
    have hL2 : M₁₁ᵀ * (A * (M₃₁ᵀ * M₁₁)) = M₃₁ᵀ * M₁₁ := by
      rw [← Matrix.mul_assoc M₁₁ᵀ A, hM11T_A, Matrix.one_mul]
    have hR1 : M₁₁ᵀ * (A * (M₄₁ᵀ * (M₂₁ * (Aᵀ * M₁₁)))) = M₄₁ᵀ * M₂₁ := by
      rw [hAT_M11, Matrix.mul_one, ← Matrix.mul_assoc M₁₁ᵀ A, hM11T_A, Matrix.one_mul]
    have hR2 : M₁₁ᵀ * (A * (M₂₁ᵀ * (M₄₁ * (Aᵀ * M₁₁)))) = M₂₁ᵀ * M₄₁ := by
      rw [hAT_M11, Matrix.mul_one, ← Matrix.mul_assoc M₁₁ᵀ A, hM11T_A, Matrix.one_mul]
    rw [hL1, hL2, hR1, hR2] at hmul
    calc M₁₁ᵀ * M₃₁ + M₂₁ᵀ * M₄₁
        = (M₁₁ᵀ * M₃₁ - M₃₁ᵀ * M₁₁) + M₃₁ᵀ * M₁₁ + M₂₁ᵀ * M₄₁ := by abel
      _ = (M₄₁ᵀ * M₂₁ - M₂₁ᵀ * M₄₁) + M₃₁ᵀ * M₁₁ + M₂₁ᵀ * M₄₁ := by rw [hmul]
      _ = M₃₁ᵀ * M₁₁ + M₄₁ᵀ * M₂₁ := by abel
  have hAD12 : M₁₁ᵀ * M₃₄ + M₂₁ᵀ * M₄₄ - M₄₁ᵀ * M₂₄ = 0 := by
    have hmul := congrArg (M₁₁ᵀ * ·) h34
    rw [← Matrix.mul_assoc, hM11T_A, Matrix.one_mul] at hmul
    rw [hmul]
    abel
  have hAC21 : M₃₂ᵀ * M₁₁ + M₄₂ᵀ * M₂₁ = M₂₂ᵀ * M₄₁ := by
    have ht := congrArg Matrix.transpose hAC12
    simpa [Matrix.transpose_add, Matrix.transpose_mul] using ht
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, zero_add,
      Matrix.fromBlocks_inj]
    exact ⟨hAC11, hAC12, hAC21.symm, hSpL.1⟩
  · simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, zero_add,
      Matrix.fromBlocks_inj]
    exact ⟨trivial, trivial, trivial, hSpL.2.1⟩
  · simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, add_zero, zero_add,
      fromBlocks_sub_fromBlocks, sub_zero, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    exact ⟨hM11T_A, hAD12, trivial, hSpL.2.2⟩

/-- Explicit block formula for the inverse of a symplectic matrix satisfying `IsTnkMatrix`. -/
theorem reindex4x4_inv_of_isTnk {n k : ℕ} {R : Type*} [CommRing R] {hk : k ≤ n}
    {M : Matrix.symplecticGroup (Fin n) R} (hT : IsTnkMatrix hk M.1) :
    reindex4x4 hk (M⁻¹ : Matrix.symplecticGroup (Fin n) R).1 =
      Matrix.fromBlocks
        (Matrix.fromBlocks (block₃₃ hk M.1)ᵀ 0 (block₃₄ hk M.1)ᵀ (block₄₄ hk M.1)ᵀ)
        (Matrix.fromBlocks 0 0 0 (-(block₂₄ hk M.1)ᵀ))
        (Matrix.fromBlocks (-(block₃₁ hk M.1)ᵀ) (-(block₄₁ hk M.1)ᵀ)
          (-(block₃₂ hk M.1)ᵀ) (-(block₄₂ hk M.1)ᵀ))
        (Matrix.fromBlocks (block₁₁ hk M.1)ᵀ (block₂₁ hk M.1)ᵀ 0 (block₂₂ hk M.1)ᵀ) := by
  have hcond := blockConditions_of_symplectic_of_isTnk M.2 hT
  have hinv : (M⁻¹ : Matrix.symplecticGroup (Fin n) R).1 =
      (-Matrix.J (Fin n) R) * M.1ᵀ * Matrix.J (Fin n) R := SymplecticGroup.coe_inv M
  rw [hinv, reindex4x4_mul, reindex4x4_mul]
  have hnegJ : reindex4x4 hk (-Matrix.J (Fin n) R) =
      Matrix.fromBlocks (0 : Matrix (Fin (n - k) ⊕ Fin k) (Fin (n - k) ⊕ Fin k) R) 1 (-1) 0 := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  have hMt :
      (reindex4x4 hk M.1)ᵀ =
        Matrix.fromBlocks
          (Matrix.fromBlocks (block₁₁ hk M.1)ᵀ (block₂₁ hk M.1)ᵀ 0 (block₂₂ hk M.1)ᵀ)
          (Matrix.fromBlocks (block₃₁ hk M.1)ᵀ (block₄₁ hk M.1)ᵀ
            (block₃₂ hk M.1)ᵀ (block₄₂ hk M.1)ᵀ)
          (Matrix.fromBlocks 0 0 0 (block₂₄ hk M.1)ᵀ)
          (Matrix.fromBlocks (block₃₃ hk M.1)ᵀ 0 (block₃₄ hk M.1)ᵀ (block₄₄ hk M.1)ᵀ) := by
    rw [reindex4x4_eq_fromBlocks hk M.1, hT.1, hT.2.1, hT.2.2, hcond.2.1, hcond.2.2.1]
    simp [Matrix.fromBlocks_transpose]
  rw [hnegJ, reindex4x4_transpose, hMt, reindex4x4_J, Matrix.J, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_neg, zero_add, add_zero, Matrix.fromBlocks_neg, neg_neg, neg_zero]

private theorem isTnkMatrix_inv {n k : ℕ} {R : Type*} [CommRing R] {hk : k ≤ n}
    {M : Matrix.symplecticGroup (Fin n) R} (hT : IsTnkMatrix hk M.1) :
    IsTnkMatrix hk (M⁻¹ : Matrix.symplecticGroup (Fin n) R).1 := by
  have h := reindex4x4_inv_of_isTnk hT
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  · exact congrFun (congrFun h (Sum.inl (Sum.inl i))) (Sum.inr (Sum.inl j))
  · exact congrFun (congrFun h (Sum.inl (Sum.inr i))) (Sum.inr (Sum.inl j))
  · exact congrFun (congrFun h (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inl j))

/-- The subgroup $\mathrm{T}(2n, k, \mathbb{Z}_d) \le \mathrm{Sp}(2n, \mathbb{Z}_d)$ of
symplectic matrices preserving the trivial check-matrix column span. -/
def tnkSubgroup (d n k : ℕ) (hk : k ≤ n) :
    Subgroup (Matrix.symplecticGroup (Fin n) (ZMod d)) where
  carrier := { M | IsTnkMatrix hk M.1 }
  one_mem' := isTnkMatrix_one hk
  mul_mem' hM hN := isTnkMatrix_mul hM hN
  inv_mem' hM := isTnkMatrix_inv hM

/-- Unapplied definitional equation for `tnkSubgroup`. -/
theorem tnkSubgroup_def (d n k : ℕ) (hk : k ≤ n) :
    (tnkSubgroup d n k hk : Set (Matrix.symplecticGroup (Fin n) (ZMod d))) =
      { M | IsTnkMatrix hk M.1 } := by
  rfl

/-- Membership characterization for `tnkSubgroup`. -/
@[simp]
theorem mem_tnkSubgroup_iff {d n k : ℕ} {hk : k ≤ n}
    (M : Matrix.symplecticGroup (Fin n) (ZMod d)) :
    M ∈ tnkSubgroup d n k hk ↔ IsTnkMatrix hk M.1 := by
  rfl

/-- Full Appendix C equivalence: a `2n × 2n` matrix belongs to `tnkSubgroup` if and only if
it satisfies the col-3 sparsity equations together with all six block conditions. -/
theorem mem_tnkSubgroup_iff_blockConditions {d n k : ℕ} {hk : k ≤ n}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) :
    (∃ hSp : M ∈ Matrix.symplecticGroup (Fin n) (ZMod d),
        (⟨M, hSp⟩ : Matrix.symplecticGroup (Fin n) (ZMod d)) ∈ tnkSubgroup d n k hk) ↔
      IsTnkMatrix hk M ∧
        block₁₁ hk M * (block₃₃ hk M)ᵀ = 1 ∧
        block₁₂ hk M = 0 ∧
        block₁₄ hk M = 0 ∧
        logicalSubmatrix hk M ∈ Matrix.symplecticGroup (Fin k) (ZMod d) ∧
        block₃₁ hk M * (block₃₃ hk M)ᵀ - block₃₃ hk M * (block₃₁ hk M)ᵀ =
          block₃₃ hk M *
            ((block₄₁ hk M)ᵀ * block₂₁ hk M - (block₂₁ hk M)ᵀ * block₄₁ hk M) *
            (block₃₃ hk M)ᵀ ∧
        block₃₂ hk M =
          block₃₃ hk M * ((block₄₁ hk M)ᵀ * block₂₂ hk M - (block₂₁ hk M)ᵀ * block₄₂ hk M) ∧
        block₃₄ hk M =
          block₃₃ hk M * ((block₄₁ hk M)ᵀ * block₂₄ hk M - (block₂₁ hk M)ᵀ * block₄₄ hk M) := by
  constructor
  · rintro ⟨hSp, hT⟩
    exact ⟨hT, blockConditions_of_symplectic_of_isTnk hSp hT⟩
  · rintro ⟨hT, h11, h12, h14, hSpL, h31, h32, h34⟩
    exact ⟨symplectic_of_isTnk_of_blockConditions hT h11 h12 h14 hSpL h31 h32 h34, hT⟩

/-- $k = 0$ specialization: `M ∈ tnkSubgroup d n 0 _` if and only if `M` is lower block
triangular with invertible diagonal blocks `(Aᵀ)⁻¹`, `A` and symmetric `M₃₁ * Aᵀ`. -/
theorem mem_tnkSubgroup_zero_iff {d n : ℕ} (hk : 0 ≤ n)
    (M : Matrix.symplecticGroup (Fin n) (ZMod d)) :
    M ∈ tnkSubgroup d n 0 hk ↔
      M.1.toBlocks₁₂ = 0 ∧
        M.1.toBlocks₁₁ * M.1.toBlocks₂₂ᵀ = 1 ∧
        (M.1.toBlocks₂₁ * M.1.toBlocks₂₂ᵀ).IsSymm := by
  let e : Fin (n - 0) ≃ Fin n := finCongr (Nat.sub_zero n)
  have heq : ∀ i : Fin (n - 0), splitIndexEquiv hk (Sum.inl i) = e i := by
    intro i
    rw [splitIndexEquiv_inl]
    rfl
  have h11 : block₁₁ hk M.1 = M.1.toBlocks₁₁.submatrix e e := by
    ext i j
    simp only [block₁₁_apply, reindex4x4_apply, sympBlockEquiv_inl, heq, Matrix.submatrix_apply,
      Matrix.toBlocks₁₁]
    rfl
  have h13 : block₁₃ hk M.1 = M.1.toBlocks₁₂.submatrix e e := by
    ext i j
    simp only [block₁₃_apply, reindex4x4_apply, sympBlockEquiv_inl, sympBlockEquiv_inr, heq,
      Matrix.submatrix_apply, Matrix.toBlocks₁₂]
    rfl
  have h31 : block₃₁ hk M.1 = M.1.toBlocks₂₁.submatrix e e := by
    ext i j
    simp only [block₃₁_apply, reindex4x4_apply, sympBlockEquiv_inr, sympBlockEquiv_inl, heq,
      Matrix.submatrix_apply, Matrix.toBlocks₂₁]
    rfl
  have h33 : block₃₃ hk M.1 = M.1.toBlocks₂₂.submatrix e e := by
    ext i j
    simp only [block₃₃_apply, reindex4x4_apply, sympBlockEquiv_inr, heq, Matrix.submatrix_apply,
      Matrix.toBlocks₂₂]
    rfl
  have he_symm_mul : ∀ A B : Matrix (Fin n) (Fin n) (ZMod d),
      ((A.submatrix e e) * (B.submatrix e e)).submatrix e.symm e.symm = A * B := by
    intro A B
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix]
    simp
  have hsub12 : M.1.toBlocks₁₂ = 0 ↔ block₁₃ hk M.1 = 0 := by
    rw [h13]
    constructor
    · intro h; simp [h]
    · intro h
      ext i j
      have := congrFun (congrFun h (e.symm i)) (e.symm j)
      simpa using this
  constructor
  · intro hM
    have hcond := blockConditions_of_symplectic_of_isTnk M.2 hM
    refine ⟨hsub12.mpr hM.1, ?_, ?_⟩
    · have h1 := hcond.1
      rw [h11, h33, Matrix.transpose_submatrix] at h1
      have h1' := congrArg (fun X ↦ X.submatrix e.symm e.symm) h1
      rw [he_symm_mul] at h1'
      simpa using h1'
    · have h5 := hcond.2.2.2.2.1
      have h0_21 : block₂₁ hk M.1 = 0 := by ext i; exact Fin.elim0 i
      have h0_41 : block₄₁ hk M.1 = 0 := by ext i; exact Fin.elim0 i
      rw [h0_21, h0_41] at h5
      simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_self, Matrix.mul_zero,
        sub_eq_zero] at h5
      simp_rw [h31, h33, Matrix.transpose_submatrix] at h5
      have ht := congrArg (fun X ↦ X.submatrix e.symm e.symm) h5
      rw [he_symm_mul, he_symm_mul] at ht
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
      exact ht.symm
  · rintro ⟨h12, _, _⟩
    refine ⟨hsub12.mp h12, ?_, ?_⟩ <;> ext i <;> exact Fin.elim0 i

/-- Right-multiplying a matrix by an element of `tnkSubgroup` transforms its check block `H`
by right-multiplication with the invertible `(3,3)` block `A`. -/
theorem checkColsBlock_mul_of_isTnk {n k : ℕ} {R : Type*} [CommRing R] {hk : k ≤ n}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    {N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} (hN : IsTnkMatrix hk N) :
    checkColsBlock hk (M * N) = checkColsBlock hk M * block₃₃ hk N := by
  rw [checkColsBlock_mul, hN.1, hN.2.1, hN.2.2]
  simp

/-- Two symplectic matrices `M₁, M₂` differ by right-multiplication in `tnkSubgroup` if and
only if their check-matrix column blocks differ by right-multiplication by a `GL (Fin (n - k))`
matrix (equivalently, by any square matrix). -/
theorem mul_inv_mem_tnkSubgroup_iff_checkColsBlock {d n k : ℕ} {hk : k ≤ n}
    (M₁ M₂ : Matrix.symplecticGroup (Fin n) (ZMod d)) :
    M₁⁻¹ * M₂ ∈ tnkSubgroup d n k hk ↔
      ∃ A : GL (Fin (n - k)) (ZMod d),
        checkColsBlock hk M₂.1 = checkColsBlock hk M₁.1 * A.1 := by
  constructor
  · intro h
    have hcond := blockConditions_of_symplectic_of_isTnk (M₁⁻¹ * M₂).2 h
    have hA_right : block₃₃ hk (M₁⁻¹ * M₂).1 * (block₁₁ hk (M₁⁻¹ * M₂).1)ᵀ = 1 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hcond.1
    have hA_left : (block₁₁ hk (M₁⁻¹ * M₂).1)ᵀ * block₃₃ hk (M₁⁻¹ * M₂).1 = 1 :=
      mul_eq_one_comm.mp hA_right
    let A : GL (Fin (n - k)) (ZMod d) :=
      ⟨block₃₃ hk (M₁⁻¹ * M₂).1, (block₁₁ hk (M₁⁻¹ * M₂).1)ᵀ, hA_right, hA_left⟩
    refine ⟨A, ?_⟩
    have hm : M₂.1 = M₁.1 * (M₁⁻¹ * M₂).1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel_left]
    rw [hm, checkColsBlock_mul_of_isTnk M₁.1 h]
  · rintro ⟨A, hA⟩
    have hM12 : (M₁⁻¹ * M₂).1 = (M₁⁻¹ : Matrix.symplecticGroup (Fin n) (ZMod d)).1 * M₂.1 := rfl
    have hinv_mul : (M₁⁻¹ : Matrix.symplecticGroup (Fin n) (ZMod d)).1 * M₁.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel M₁)
    have hchk : checkColsBlock hk (M₁⁻¹ * M₂).1 =
        checkColsBlock hk (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) * A.1 := by
      rw [hM12, ← mul_checkColsBlock, hA, ← Matrix.mul_assoc, mul_checkColsBlock, hinv_mul]
    have hval : ∀ c (j : Fin (n - k)),
        reindex4x4 hk (M₁⁻¹ * M₂).1 c (Sum.inr (Sum.inl j)) =
          (checkColsBlock hk (1 : Matrix _ _ (ZMod d)) * A.1) (sympBlockEquiv hk c) j := by
      intro c j
      have hc := congrFun (congrFun hchk (sympBlockEquiv hk c)) j
      simpa [reindex4x4_apply, checkColsBlock_apply] using hc
    refine ⟨?_, ?_, ?_⟩ <;> ext i j
    · rw [block₁₃_apply, hval]
      simp [Matrix.mul_apply]
    · rw [block₂₃_apply, hval]
      simp [Matrix.mul_apply]
    · rw [block₄₃_apply, hval]
      simp only [Matrix.mul_apply, checkColsBlock_apply, sympBlockEquiv_inr, splitIndexEquiv_inr,
        splitIndexEquiv_inl, Matrix.one_apply, Sum.inr.injEq, Fin.cast_inj]
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hne : Fin.natAdd (n - k) i ≠ Fin.castAdd k x := fun h ↦ by
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp [hne]

end TnkSubgroup

end Papers.arxiv_2209_01449
