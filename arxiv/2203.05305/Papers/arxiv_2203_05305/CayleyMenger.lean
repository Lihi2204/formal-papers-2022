module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, "How to decide whether
   two convex octahedra are affinely equivalent using their natural developments only",
   arXiv:2203.05305, https://arxiv.org/abs/2203.05305. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cayley--Menger Determinants, Gram Reduction, and Euclidean Simplex Volume

This module formalizes the Cayley--Menger determinant, its reduction to Gram determinants, and
the Euclidean simplex volume identity (Eq. (1)) from Section 2 (`alex_hs80.tex:97-128`) of Victor
Alexandrov's paper *How to decide whether two convex octahedra are affinely equivalent using their
natural developments only* (`arXiv:2203.05305v1`).

## Main declarations

* `cayleyMengerMatrix`, `cayleyMengerDet`, `gramMatrix`: the `(k + 2) × (k + 2)` Cayley--Menger
  matrix, its determinant, and the `k × k` Gram matrix of displacement vectors from vertex `0`.
* `borderedMatrix`, `reducedMatrix`, `borderedMatrix_det_eq_reducedMatrix_det`: reduction of a
  bordered squared-distance matrix to its `k × k` Schur complement.
* `cayleyMengerDet_reindex`, `cayleyMengerDet_eq_gramDet`, `transpose_mul_invOf_gram_mul`:
  permutation invariance, exact proportionality between the Cayley--Menger determinant and the
  Gram determinant, and Gram-projection identity in any real inner product space.
* `cayleyMengerDet_simplex_eq`, `simplex_volume_sq_eq_cayleyMengerDet`,
  `eq1_printed_counterexample`: bridge to `Affine.Simplex.cayleyMengerDet`, the repaired Euclidean
  simplex volume identity (with `(n!)^2` in the denominator), and a counterexample for every
  `n ≥ 2` to the printed formula in Eq. (1) with `n!`.

## Source correspondence

* `alex_hs80.tex:101-115`: `cayleyMengerMatrix`, `cayleyMengerDet`, `cayleyMengerDet_eq_gramDet`.
* `alex_hs80.tex:122-127`: `simplex_volume_sq_eq_cayleyMengerDet` (repaired) and
  `eq1_printed_counterexample`.

## Formalization Notes

* Eq. (1) (`alex_hs80.tex:122-127`) states `[vol(x_0, ..., x_n)]^2 = (-1)^(n+1) / (2^n n!) cm(...)`
  with `n!` instead of `(n!)^2`. `eq1_printed_counterexample` refutes the printed formula for
  every `n ≥ 2` on the standard orthogonal simplex, and `simplex_volume_sq_eq_cayleyMengerDet`
  proves the corrected formula with `2^n (n!)^2`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2203_05305

/-! ### Cayley--Menger matrix and determinant -/

/-- The `(k + 2) × (k + 2)` Cayley--Menger matrix of `k + 1` points `x : Fin (k + 1) → M`
with respect to `ρ : M → M → ℝ`, bordered at index `0`. -/
def cayleyMengerMatrix {M : Type*} {k : ℕ} (ρ : M → M → ℝ) (x : Fin (k + 1) → M) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
      (fun i' ↦ Fin.cases 1 (fun j' ↦ (ρ (x i') (x j')) ^ 2) j) i

/-- Equational unfolding of `cayleyMengerMatrix`. -/
theorem cayleyMengerMatrix_def {M : Type*} {k : ℕ} (ρ : M → M → ℝ) (x : Fin (k + 1) → M) :
    cayleyMengerMatrix ρ x =
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
          (fun i' ↦ Fin.cases 1 (fun j' ↦ (ρ (x i') (x j')) ^ 2) j) i := by rfl

@[simp]
theorem cayleyMengerMatrix_zero_zero {M : Type*} {k : ℕ} (ρ : M → M → ℝ)
    (x : Fin (k + 1) → M) :
    cayleyMengerMatrix ρ x 0 0 = 0 := by rfl

@[simp]
theorem cayleyMengerMatrix_zero_succ {M : Type*} {k : ℕ} (ρ : M → M → ℝ)
    (x : Fin (k + 1) → M) (j : Fin (k + 1)) :
    cayleyMengerMatrix ρ x 0 j.succ = 1 := by rfl

@[simp]
theorem cayleyMengerMatrix_succ_zero {M : Type*} {k : ℕ} (ρ : M → M → ℝ)
    (x : Fin (k + 1) → M) (i : Fin (k + 1)) :
    cayleyMengerMatrix ρ x i.succ 0 = 1 := by rfl

@[simp]
theorem cayleyMengerMatrix_succ_succ {M : Type*} {k : ℕ} (ρ : M → M → ℝ)
    (x : Fin (k + 1) → M) (i j : Fin (k + 1)) :
    cayleyMengerMatrix ρ x i.succ j.succ = (ρ (x i) (x j)) ^ 2 := by rfl

/-- The Cayley--Menger determinant of `k + 1` points `x : Fin (k + 1) → M`
with respect to `ρ : M → M → ℝ`. -/
def cayleyMengerDet {M : Type*} {k : ℕ} (ρ : M → M → ℝ) (x : Fin (k + 1) → M) : ℝ :=
  (cayleyMengerMatrix ρ x).det

/-- Equational unfolding of `cayleyMengerDet`. -/
theorem cayleyMengerDet_def {M : Type*} {k : ℕ} (ρ : M → M → ℝ) (x : Fin (k + 1) → M) :
    cayleyMengerDet ρ x = (cayleyMengerMatrix ρ x).det := by rfl

/-- The `k × k` Gram matrix of the displacement vectors `x i.succ - x 0` (`i : Fin k`). -/
def gramMatrix {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (x : Fin (k + 1) → E) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.gram ℝ (fun i : Fin k ↦ x i.succ - x 0)

/-- Equational unfolding of `gramMatrix`. -/
theorem gramMatrix_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (x : Fin (k + 1) → E) :
    gramMatrix x = Matrix.gram ℝ (fun i : Fin k ↦ x i.succ - x 0) := by rfl

@[simp]
theorem gramMatrix_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (x : Fin (k + 1) → E) (i j : Fin k) :
    gramMatrix x i j = ⟪x i.succ - x 0, x j.succ - x 0⟫ := by rfl

/-- Reindexing the tuple `x` by a permutation preserves `cayleyMengerDet`. -/
theorem cayleyMengerDet_reindex {M : Type*} {k : ℕ} (ρ : M → M → ℝ)
    (x : Fin (k + 1) → M) (e : Fin (k + 1) ≃ Fin (k + 1)) :
    cayleyMengerDet ρ (x ∘ e) = cayleyMengerDet ρ x := by
  let e' : Fin (k + 2) ≃ Fin (k + 2) :=
    ⟨Fin.cons 0 (fun i ↦ (e i).succ), Fin.cons 0 (fun i ↦ (e.symm i).succ),
      fun i ↦ Fin.cases rfl (fun i' ↦ by simp) i,
      fun i ↦ Fin.cases rfl (fun i' ↦ by simp) i⟩
  have hmat : cayleyMengerMatrix ρ (x ∘ e) = (cayleyMengerMatrix ρ x).submatrix e' e' := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [cayleyMengerMatrix_def, e']
  simp only [cayleyMengerDet_def, hmat, Matrix.det_submatrix_equiv_self]

/-- Distance-preserving maps preserve `cayleyMengerDet`. -/
theorem cayleyMengerDet_comp_of_isometry {M E : Type*} [Dist E] {ρ : M → M → ℝ} {f : M → E}
    (hf : ∀ x y : M, dist (f x) (f y) = ρ x y) {k : ℕ} (x : Fin (k + 1) → M) :
    cayleyMengerDet ρ x = cayleyMengerDet dist (f ∘ x) := by
  simp only [cayleyMengerDet_def]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simp [hf]

/-! ### Bordered matrix reduction and Gram determinant identity -/

/-- Bordering of a `(k + 1) × (k + 1)` squared-distance matrix `D` by row/column `0`. -/
def borderedMatrix {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
      (fun i' ↦ Fin.cases 1 (fun j' ↦ D i' j') j) i

/-- Equational unfolding of `borderedMatrix`. -/
theorem borderedMatrix_def {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    borderedMatrix D =
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
          (fun i' ↦ Fin.cases 1 (fun j' ↦ D i' j') j) i := by rfl

@[simp]
theorem borderedMatrix_zero_zero {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    borderedMatrix D 0 0 = 0 := by rfl

@[simp]
theorem borderedMatrix_zero_succ {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (j : Fin (k + 1)) :
    borderedMatrix D 0 j.succ = 1 := by rfl

@[simp]
theorem borderedMatrix_succ_zero {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (i : Fin (k + 1)) :
    borderedMatrix D i.succ 0 = 1 := by rfl

@[simp]
theorem borderedMatrix_succ_succ {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (i j : Fin (k + 1)) :
    borderedMatrix D i.succ j.succ = D i j := by rfl

/-- `cayleyMengerMatrix ρ x` equals `borderedMatrix` of the squared-distance matrix. -/
theorem cayleyMengerMatrix_eq_borderedMatrix {M : Type*} {k : ℕ} (ρ : M → M → ℝ)
    (x : Fin (k + 1) → M) :
    cayleyMengerMatrix ρ x = borderedMatrix (Matrix.of fun i j ↦ (ρ (x i) (x j)) ^ 2) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp

/-- The `k × k` reduced Gram-type matrix `(D_{i+1,0} + D_{0,j+1} - D_{i+1,j+1}) / 2`. -/
noncomputable def reducedMatrix {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (D i.succ 0 + D 0 j.succ - D i.succ j.succ) / 2

/-- Equational unfolding of `reducedMatrix`. -/
theorem reducedMatrix_def {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    reducedMatrix D =
      Matrix.of fun i j ↦ (D i.succ 0 + D 0 j.succ - D i.succ j.succ) / 2 := by rfl

@[simp]
theorem reducedMatrix_apply {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (i j : Fin k) :
    reducedMatrix D i j = (D i.succ 0 + D 0 j.succ - D i.succ j.succ) / 2 := by rfl

private noncomputable def rowElimMatrix (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) - (if 2 ≤ i.val ∧ j.val = 1 then 1 else 0)

private lemma rowElimMatrix_det (k : ℕ) : (rowElimMatrix k).det = 1 := by
  have htri : (rowElimMatrix k).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
    have hnot : ¬(2 ≤ i.val ∧ j.val = 1) := by omega
    simp [rowElimMatrix, hne, hnot]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  have hnot : ¬(2 ≤ i.val ∧ i.val = 1) := by omega
  simp [rowElimMatrix, hnot]

private lemma mulVec_rowElim_eq {k : ℕ} (v : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    (rowElimMatrix k).mulVec v i =
      v i - if 2 ≤ i.val then v ⟨1, by omega⟩ else 0 := by
  have h1 : (∑ x : Fin (k + 2), (if i = x then (1 : ℝ) else 0) * v x) = v i := by simp
  by_cases hi : 2 ≤ i.val
  · have h2 : (∑ x : Fin (k + 2),
        (if 2 ≤ i.val ∧ x.val = 1 then (1 : ℝ) else 0) * v x) = v ⟨1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · simp [hi]
      · intro b _ hb
        have hne : b.val ≠ 1 := fun h ↦ hb (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.mulVec, dotProduct, rowElimMatrix, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, h1, h2]
    simp only [hi, ↓reduceIte]
  · simp [Matrix.mulVec, dotProduct, rowElimMatrix, hi]

private lemma rowElim_mul_transpose_apply {k : ℕ}
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (a b : Fin (k + 2)) :
    (rowElimMatrix k * A * (rowElimMatrix k)ᵀ) a b =
      (rowElimMatrix k).mulVec
        (fun r ↦ (rowElimMatrix k).mulVec (fun s ↦ A s r) a) b := by
  have h1 : ∀ r, (rowElimMatrix k * A) a r = (rowElimMatrix k).mulVec (fun s ↦ A s r) a := by
    intro r
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, h1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private noncomputable def swap2x2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma swap2x2_mul_self : swap2x2 * swap2x2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap2x2, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable instance instInvertibleSwap2x2 : Invertible swap2x2 where
  invOf := swap2x2
  invOf_mul_self := swap2x2_mul_self
  mul_invOf_self := swap2x2_mul_self

private lemma swap2x2_det : swap2x2.det = -1 := by
  rw [Matrix.det_fin_two]
  norm_num [swap2x2]

private def splitTwoEquiv (k : ℕ) : Fin 2 ⊕ Fin k ≃ Fin (k + 2) where
  toFun := Sum.elim (fun a ↦ Fin.cases 0 (fun _ ↦ (0 : Fin (k + 1)).succ) a)
    (fun i ↦ i.succ.succ)
  invFun := Fin.cases (Sum.inl 0) (Fin.cases (Sum.inl 1) (fun i ↦ Sum.inr i))
  left_inv x := by
    rcases x with a | i
    · fin_cases a <;> rfl
    · rfl
  right_inv i := by
    refine Fin.cases rfl (fun i' ↦ ?_) i
    refine Fin.cases rfl (fun i'' ↦ ?_) i'
    rfl

private lemma borderedMatrix_zero_one {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    borderedMatrix D 0 1 = 1 := by
  rw [← Fin.succ_zero_eq_one]
  exact borderedMatrix_zero_succ D 0

private lemma borderedMatrix_one_zero {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    borderedMatrix D 1 0 = 1 := by
  rw [← Fin.succ_zero_eq_one]
  exact borderedMatrix_succ_zero D 0

private lemma borderedMatrix_one_one {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    borderedMatrix D 1 1 = D 0 0 := by
  rw [← Fin.succ_zero_eq_one]
  exact borderedMatrix_succ_succ D 0 0

private lemma borderedMatrix_one_succ_succ {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (j : Fin k) :
    borderedMatrix D 1 j.succ.succ = D 0 j.succ := by
  rw [← Fin.succ_zero_eq_one]
  exact borderedMatrix_succ_succ D 0 j.succ

private lemma borderedMatrix_succ_succ_one {k : ℕ} (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (i : Fin k) :
    borderedMatrix D i.succ.succ 1 = D i.succ 0 := by
  rw [← Fin.succ_zero_eq_one]
  exact borderedMatrix_succ_succ D i.succ 0

/-- Determinant identity relating `borderedMatrix D` and `reducedMatrix D` when `D 0 0 = 0`. -/
theorem borderedMatrix_det_eq_reducedMatrix_det {k : ℕ}
    (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hD0 : D 0 0 = 0) :
    (borderedMatrix D).det = (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ k * (reducedMatrix D).det := by
  let B := rowElimMatrix k * borderedMatrix D * (rowElimMatrix k)ᵀ
  have hdetB : B.det = (borderedMatrix D).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, rowElimMatrix_det, one_mul, mul_one]
  let e := splitTwoEquiv k
  let Q : Matrix (Fin 2) (Fin k) ℝ :=
    Matrix.of fun a j ↦ Fin.cases 0 (fun _ ↦ D 0 j.succ - D 0 0) a
  let R : Matrix (Fin k) (Fin 2) ℝ :=
    Matrix.of fun i b ↦ Fin.cases 0 (fun _ ↦ D i.succ 0 - D 0 0) b
  let S : Matrix (Fin k) (Fin k) ℝ := (-2 : ℝ) • reducedMatrix D
  have h1eq : (⟨1, by omega⟩ : Fin (k + 2)) = 1 := Fin.ext (by simp)
  have hsub : B.submatrix e e = Matrix.fromBlocks swap2x2 Q R S := by
    ext (a | i) (b | j)
    · fin_cases a <;> fin_cases b
      · change (rowElimMatrix k * borderedMatrix D * (rowElimMatrix k)ᵀ) 0 0 = swap2x2 0 0
        rw [rowElim_mul_transpose_apply]; simp [mulVec_rowElim_eq, swap2x2]
      · change (rowElimMatrix k * borderedMatrix D * (rowElimMatrix k)ᵀ)
            0 (0 : Fin (k + 1)).succ = swap2x2 0 1
        rw [rowElim_mul_transpose_apply]; simp [mulVec_rowElim_eq, swap2x2, borderedMatrix_zero_one]
      · change (rowElimMatrix k * borderedMatrix D * (rowElimMatrix k)ᵀ)
            (0 : Fin (k + 1)).succ 0 = swap2x2 1 0
        rw [rowElim_mul_transpose_apply]; simp [mulVec_rowElim_eq, swap2x2, borderedMatrix_one_zero]
      · change (rowElimMatrix k * borderedMatrix D * (rowElimMatrix k)ᵀ)
            (0 : Fin (k + 1)).succ (0 : Fin (k + 1)).succ = swap2x2 1 1
        rw [rowElim_mul_transpose_apply]
        simp [mulVec_rowElim_eq, swap2x2, borderedMatrix_one_one, hD0]
    · fin_cases a
      · change (rowElimMatrix k * borderedMatrix D * (rowElimMatrix k)ᵀ) 0 j.succ.succ = Q 0 j
        rw [rowElim_mul_transpose_apply]
        simp [mulVec_rowElim_eq, h1eq, borderedMatrix_zero_one, Q]
      · change (rowElimMatrix k * borderedMatrix D * (rowElimMatrix k)ᵀ)
            (0 : Fin (k + 1)).succ j.succ.succ = Q 1 j
        rw [rowElim_mul_transpose_apply]
        simp [mulVec_rowElim_eq, h1eq, borderedMatrix_one_one, borderedMatrix_one_succ_succ, Q]
        rfl
    · fin_cases b
      · change (rowElimMatrix k * borderedMatrix D * (rowElimMatrix k)ᵀ) i.succ.succ 0 = R i 0
        rw [rowElim_mul_transpose_apply]
        simp [mulVec_rowElim_eq, h1eq, borderedMatrix_one_zero, R]
      · change (rowElimMatrix k * borderedMatrix D * (rowElimMatrix k)ᵀ)
            i.succ.succ (0 : Fin (k + 1)).succ = R i 1
        rw [rowElim_mul_transpose_apply]
        simp [mulVec_rowElim_eq, h1eq, borderedMatrix_one_one, borderedMatrix_succ_succ_one, R]
        rfl
    · change (rowElimMatrix k * borderedMatrix D * (rowElimMatrix k)ᵀ)
          i.succ.succ j.succ.succ = S i j
      rw [rowElim_mul_transpose_apply]
      simp only [mulVec_rowElim_eq, Fin.val_succ, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
        h1eq, borderedMatrix_succ_succ, borderedMatrix_one_one, borderedMatrix_one_succ_succ,
        borderedMatrix_succ_succ_one, hD0, S, Matrix.smul_apply, reducedMatrix_apply, smul_eq_mul]
      linarith
  have hRPQ : R * ⅟swap2x2 * Q = 0 := by
    change R * swap2x2 * Q = 0
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, swap2x2, Q, R]
  rw [← hdetB, ← Matrix.det_submatrix_equiv_self e B, hsub, Matrix.det_fromBlocks₁₁, hRPQ,
    sub_zero, swap2x2_det, Matrix.det_smul, Fintype.card_fin]
  have hpow : (-2 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  rw [hpow, pow_succ']
  ring

/-- In any real inner product space, the Cayley--Menger determinant of `x : Fin (k + 1) → E`
equals `(-1)^(k + 1) * 2^k` times the determinant of the `k × k` Gram matrix of the vectors
`x i.succ - x 0`. -/
theorem cayleyMengerDet_eq_gramDet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (x : Fin (k + 1) → E) :
    cayleyMengerDet dist x = (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ k * (gramMatrix x).det := by
  let D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j ↦ (dist (x i) (x j)) ^ 2
  have hcm : cayleyMengerDet dist x = (borderedMatrix D).det := by
    rw [cayleyMengerDet_def, cayleyMengerMatrix_eq_borderedMatrix]
  have hred : reducedMatrix D = gramMatrix x := by
    ext i j
    simp only [reducedMatrix_apply, gramMatrix_apply, Matrix.of_apply, D, dist_eq_norm]
    set u := x i.succ - x 0
    set v := x j.succ - x 0
    have h0j : x 0 - x j.succ = -v := by simp [v]
    have hij : x i.succ - x j.succ = u - v := by simp [u, v]
    rw [h0j, hij, norm_neg, norm_sub_sq_real u v]
    ring
  rw [hcm, borderedMatrix_det_eq_reducedMatrix_det D (by simp [D]), hred]

/-- Gram-matrix projection identity: if every vector `y j` lies in `Submodule.span ℝ (Set.range p)`,
then the inner-product matrix `B_{i,j} = ⟪p i, y j⟫` satisfies `Bᵀ * (Matrix.gram ℝ p)⁻¹ * B =
Matrix.gram ℝ y`. -/
theorem transpose_mul_invOf_gram_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m r : ℕ} (p : Fin m → E) [Invertible (Matrix.gram ℝ p)]
    (y : Fin r → E) (hy : ∀ j : Fin r, y j ∈ Submodule.span ℝ (Set.range p)) :
    let B : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ ⟪p i, y j⟫
    Bᵀ * ⅟(Matrix.gram ℝ p) * B = Matrix.gram ℝ y := by
  intro B
  let G := Matrix.gram ℝ p
  have hc : ∀ j : Fin r, ∃ c : Fin m → ℝ, ∑ i : Fin m, c i • p i = y j := fun j ↦
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hy j)
  choose c hcy using hc
  have hBcol : ∀ j : Fin r, (fun k : Fin m ↦ B k j) = G.mulVec (c j) := by
    intro j
    ext k
    simp only [B, G, Matrix.of_apply, ← hcy j, inner_sum, inner_smul_right, Matrix.mulVec,
      dotProduct, Matrix.gram_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hinvB : ∀ k : Fin m, ∀ j : Fin r, (⅟(Matrix.gram ℝ p) * B) k j = c j k := by
    intro k j
    have hmul : ((⅟G).mulVec (fun r' ↦ B r' j)) k = (⅟(Matrix.gram ℝ p) * B) k j := rfl
    rw [← hmul, hBcol j, Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
  ext j₁ j₂
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.gram_apply]
  simp_rw [hinvB]
  calc
    ∑ k : Fin m, B k j₁ * c j₂ k
      = ∑ k : Fin m, c j₂ k * ⟪p k, y j₁⟫ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [B, mul_comm]
    _ = ⟪∑ k : Fin m, c j₂ k • p k, y j₁⟫ := by
        simp [sum_inner, inner_smul_left]
    _ = ⟪y j₂, y j₁⟫ := by rw [hcy j₂]
    _ = ⟪y j₁, y j₂⟫ := real_inner_comm _ _

/-! ### Simplex volume identity and single-factorial counterexample -/

/-- The `cayleyMengerDet` of a simplex `s` (bordered at index `0`) coincides with
`Affine.Simplex.cayleyMengerDet s` (bordered at `Fin.last (n + 1)`). -/
theorem cayleyMengerDet_simplex_eq {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {n : ℕ} (s : Affine.Simplex ℝ P n) :
    cayleyMengerDet dist s.points = s.cayleyMengerDet := by
  let e : Fin (n + 2) ≃ Fin (n + 2) :=
    { toFun := Fin.cases (Fin.last (n + 1)) Fin.castSucc
      invFun := Fin.lastCases 0 Fin.succ
      left_inv := fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
      right_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i }
  have hmat : cayleyMengerMatrix dist s.points = s.cayleyMengerMatrix.submatrix e e := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [e]
  rw [cayleyMengerDet_def, hmat, Matrix.det_submatrix_equiv_self,
    Affine.Simplex.cayleyMengerDet_def]

/-- The squared `n`-dimensional volume of a Euclidean `n`-simplex equals
`(-1)^(n + 1) / (2^n * (n!)^2)` times the Cayley--Menger determinant of its vertices. -/
theorem simplex_volume_sq_eq_cayleyMengerDet {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {n : ℕ}
    (s : Affine.Simplex ℝ P n) :
    (s.volume) ^ 2 =
      (-1 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ 2)) *
        cayleyMengerDet dist s.points := by
  rw [cayleyMengerDet_simplex_eq, Affine.Simplex.cayleyMengerDet_eq_volume_sq]
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    (s.volume) ^ 2
      = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) * (s.volume) ^ 2 := by rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ 2)) *
          ((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * ((Nat.factorial n : ℝ) * s.volume) ^ 2) := by
        field_simp [h2, hfac]

/-- For every `n ≥ 2`, the standard orthogonal `n`-simplex in `ℝⁿ` refutes the single-factorial
denominator `2^n * n!` (as opposed to `2^n * (n!)^2`) in the Cayley--Menger simplex volume
expression. -/
theorem eq1_printed_counterexample {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      (s.volume) ^ 2 ≠
        (-1 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) *
          cayleyMengerDet dist s.points := by
  let pts : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.cons 0 (fun i : Fin n ↦ EuclideanSpace.single i 1)
  have hli : LinearIndependent ℝ (fun i : Fin n ↦ pts i.succ -ᵥ pts 0) := by
    have hortho : Orthonormal ℝ (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
      rw [orthonormal_iff_ite]
      intro i j
      simp [EuclideanSpace.inner_single_right, eq_comm]
    convert hortho.linearIndependent with i
    simp [pts]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0]
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun i ↦ i.1.pred i.2
        left_inv := fun i ↦ Fin.pred_succ i
        right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
    rw [← linearIndependent_equiv e]
    exact hli
  refine ⟨⟨pts, hind⟩, ?_⟩
  rw [simplex_volume_sq_eq_cayleyMengerDet, cayleyMengerDet_eq_gramDet]
  have hgram : gramMatrix pts = 1 := by
    ext i j
    simp only [gramMatrix_apply, pts, Fin.cons_succ, Fin.cons_zero, sub_zero,
      EuclideanSpace.inner_single_right, PiLp.single_apply, Matrix.one_apply]
    split_ifs with hij <;> simp_all [eq_comm]
  rw [hgram, Matrix.det_one, mul_one]
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfac_ge : 2 ≤ Nat.factorial n := by
    calc 2 = Nat.factorial 2 := rfl
    _ ≤ Nat.factorial n := Nat.factorial_le hn
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne_one : (Nat.factorial n : ℝ) ≠ 1 := by
    have : (2 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast hfac_ge
    linarith
  intro heq
  have h1 : (-1 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ 2)) *
      ((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n) = 1 / ((Nat.factorial n : ℝ) ^ 2) := by
    calc
      (-1 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ 2)) *
          ((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n)
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) * (2 : ℝ) ^ n /
            ((2 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ 2)) := by ring
      _ = 1 / ((Nat.factorial n : ℝ) ^ 2) := by
          rw [hsign, one_mul]
          field_simp [h2, hfac_ne]
  have h2_eq : (-1 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) *
      ((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n) = 1 / (Nat.factorial n : ℝ) := by
    calc
      (-1 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) *
          ((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n)
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) * (2 : ℝ) ^ n /
            ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by ring
      _ = 1 / (Nat.factorial n : ℝ) := by
          rw [hsign, one_mul]
          field_simp [h2, hfac_ne]
  rw [h1, h2_eq] at heq
  field_simp [hfac_ne] at heq
  exact hfac_ne_one heq.symm

end Papers.arxiv_2203_05305
