/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "The
   g-Drazin invertibility in a Banach algebra", arXiv:2203.07568,
   https://arxiv.org/abs/2203.07568. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.BlockDecomposition

/-!
# $2 \times 2$ Block Matrix Helpers over a Banach Algebra

Algebraic and spectral helpers for $2 \times 2$ matrices `Matrix (Fin 2) (Fin 2) A` over a
complete normed unital ring `A`, used throughout the formalization of Huanyin Chen and Marjan
Sheibani, *"The g-Drazin invertibility in a Banach algebra"* (`arXiv:2203.07568`).

## Main declarations

* `Papers.arxiv_2203_07568.mat2`: entrywise constructor for $2 \times 2$ matrices over `A`.
* `Papers.arxiv_2203_07568.antiTriangularMatrix`: the $2 \times 2$ anti-triangular matrix
  $\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$.
* `Papers.arxiv_2203_07568.isGDrazinInvertible_topLeft`: top-left corner embedding preserves
  g-Drazin invertibility.
* `Papers.arxiv_2203_07568.isGDrazinInvertible_upperTriangular_of_bottomRight_qnil` and
  `isGDrazinInvertible_lowerTriangular_of_bottomRight_qnil`: triangular $2 \times 2$ matrices with
  g-Drazin invertible top-left entry and quasinilpotent bottom-right entry are g-Drazin invertible.
-/

@[expose] public section

namespace Papers.arxiv_2203_07568

open Filter Topology

section Matrix2

variable {A : Type*}

/-- Helper constructor for $2 \times 2$ matrices over `A`. -/
def mat2 (a b c d : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

@[simp] theorem mat2_zero_zero (a b c d : A) : mat2 a b c d 0 0 = a := rfl
@[simp] theorem mat2_zero_one (a b c d : A) : mat2 a b c d 0 1 = b := rfl
@[simp] theorem mat2_one_zero (a b c d : A) : mat2 a b c d 1 0 = c := rfl
@[simp] theorem mat2_one_one (a b c d : A) : mat2 a b c d 1 1 = d := rfl

/-- Extensionality for $2 \times 2$ matrices constructed via `mat2`. -/
theorem mat2_ext {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A}
    (h00 : a₁ = a₂) (h01 : b₁ = b₂) (h10 : c₁ = c₂) (h11 : d₁ = d₂) :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- Multiplication formula for $2 \times 2$ matrices constructed via `mat2`. -/
theorem mat2_mul [NonUnitalNonAssocSemiring A] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
           (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Addition formula for $2 \times 2$ matrices constructed via `mat2`. -/
theorem mat2_add [Add A] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Subtraction formula for $2 \times 2$ matrices constructed via `mat2`. -/
theorem mat2_sub [Sub A] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Representation of the zero $2 \times 2$ matrix via `mat2`. -/
theorem mat2_zero [Zero A] : (0 : Matrix (Fin 2) (Fin 2) A) = mat2 0 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Representation of the identity $2 \times 2$ matrix via `mat2`. -/
theorem mat2_one [Zero A] [One A] : (1 : Matrix (Fin 2) (Fin 2) A) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The $2 \times 2$ anti-triangular matrix $\begin{pmatrix} a & 1 \\ b & 0 \end{pmatrix}$ over
a unital ring $\mathcal{A}$. -/
def antiTriangularMatrix [Zero A] [One A] (a b : A) : Matrix (Fin 2) (Fin 2) A :=
  mat2 a 1 b 0

/-- Definitional characterization of `antiTriangularMatrix`. -/
theorem antiTriangularMatrix_def [Zero A] [One A] (a b : A) :
    antiTriangularMatrix a b = mat2 a 1 b 0 := rfl

@[simp] theorem antiTriangularMatrix_zero_zero [Zero A] [One A] (a b : A) :
    antiTriangularMatrix a b 0 0 = a := rfl
@[simp] theorem antiTriangularMatrix_zero_one [Zero A] [One A] (a b : A) :
    antiTriangularMatrix a b 0 1 = 1 := rfl
@[simp] theorem antiTriangularMatrix_one_zero [Zero A] [One A] (a b : A) :
    antiTriangularMatrix a b 1 0 = b := rfl
@[simp] theorem antiTriangularMatrix_one_one [Zero A] [One A] (a b : A) :
    antiTriangularMatrix a b 1 1 = 0 := rfl

variable [NormedRing A] [CompleteSpace A]

omit [CompleteSpace A] in
private lemma norm_mat2_topLeft_le (z : A) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    ‖mat2 z 0 0 0‖ ≤ ‖z‖ := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  change @Norm.norm _ Matrix.linftyOpNormedRing.toNorm (mat2 z 0 0 0) ≤ ‖z‖
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖mat2 z 0 0 0 i j‖₊) ≤ ‖z‖₊ := by
    refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i <;> simp [Fin.sum_univ_two]
  exact_mod_cast hsup

omit [CompleteSpace A] in
private lemma norm_mat2_diag_le (z : A) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    ‖mat2 z 0 0 z‖ ≤ ‖z‖ := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  change @Norm.norm _ Matrix.linftyOpNormedRing.toNorm (mat2 z 0 0 z) ≤ ‖z‖
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖mat2 z 0 0 z i j‖₊) ≤ ‖z‖₊ := by
    refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i <;> simp [Fin.sum_univ_two]
  exact_mod_cast hsup

omit [CompleteSpace A] in
/-- Diagonal embedding of a quasinilpotent element into a $2 \times 2$ matrix is quasinilpotent. -/
theorem isQuasinilpotent_mat2_diag {z : A} (hz : IsQuasinilpotent z) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsQuasinilpotent (mat2 z 0 0 z) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have hpow : ∀ n : ℕ, 1 ≤ n → (mat2 z 0 0 z) ^ n = mat2 (z ^ n) 0 0 (z ^ n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [pow_succ, ih, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [← pow_succ]
  refine hz.of_eventually_norm_pow_le (C := 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hpow n hn, one_mul]
  exact norm_mat2_diag_le _

omit [CompleteSpace A] in
/-- Bottom-right embedding of a quasinilpotent element into a $2 \times 2$ matrix is
quasinilpotent. -/
theorem isQuasinilpotent_mat2_bottomRight {z : A} (hz : IsQuasinilpotent z) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsQuasinilpotent (mat2 0 0 0 z) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have hpow : ∀ n : ℕ, 1 ≤ n → (mat2 (0 : A) 0 0 z) ^ n = mat2 0 0 0 (z ^ n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [pow_succ, ih, mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [← pow_succ]
  refine hz.of_eventually_norm_pow_le (C := 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hpow n hn, one_mul]
  change @Norm.norm _ Matrix.linftyOpNormedRing.toNorm (mat2 0 0 0 (z ^ n)) ≤ ‖z ^ n‖
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖mat2 (0 : A) 0 0 (z ^ n) i j‖₊) ≤
      ‖z ^ n‖₊ := Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [Fin.sum_univ_two]
  exact_mod_cast hsup

/-- Embedding of a g-Drazin invertible element into the top-left corner of a $2 \times 2$
matrix preserves g-Drazin invertibility. -/
theorem isGDrazinInvertible_topLeft {z : A} (hz : IsGDrazinInvertible z) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (mat2 z 0 0 0) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  rcases hz with ⟨w, hcomm, hwzw, hqn⟩
  refine ⟨mat2 w 0 0 0, ?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, mat2_mul, mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [hcomm.eq]
  · rw [mat2_mul, mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [hwzw]
  · have hsq : ∀ M : Matrix (Fin 2) (Fin 2) A, M ^ 2 = M * M := sq
    have hbase : mat2 z 0 0 0 - mat2 z 0 0 0 ^ 2 * mat2 w 0 0 0 =
        mat2 (z - z ^ 2 * w) 0 0 0 := by
      rw [hsq, mat2_mul, mat2_mul, mat2_sub]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [sq]
    have hpow : ∀ n : ℕ, 1 ≤ n →
        (mat2 z 0 0 0 - mat2 z 0 0 0 ^ 2 * mat2 w 0 0 0) ^ n =
          mat2 ((z - z ^ 2 * w) ^ n) 0 0 0 := by
      intro n hn
      rw [hbase]
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
        rw [pow_succ, ih, mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [← pow_succ]
    refine hqn.of_eventually_norm_pow_le (C := 1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hpow n hn, one_mul]
    exact norm_mat2_topLeft_le _

/-- An upper-triangular $2 \times 2$ matrix with g-Drazin invertible top-left entry and
quasinilpotent bottom-right entry is g-Drazin invertible. -/
theorem isGDrazinInvertible_upperTriangular_of_bottomRight_qnil {x y z : A}
    (hx : IsGDrazinInvertible x) (hz : IsQuasinilpotent z) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (mat2 x y 0 z) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  let p0 := mat2 (1 : A) 0 0 0
  have hp0 : IsIdempotentElem p0 := by
    rw [IsIdempotentElem]; dsimp [p0]; rw [mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have h1mp0 : (1 : Matrix (Fin 2) (Fin 2) A) - p0 = mat2 0 0 0 1 := by
    dsimp [p0]; rw [mat2_one, mat2_sub]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have h1mp0Mp0 : (1 - p0) * mat2 x y 0 z * p0 = 0 := by
    rw [h1mp0]; dsimp [p0]; rw [mat2_mul, mat2_mul, mat2_zero]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have h11 : IsGDrazinInvertible (p0 * mat2 x y 0 z * p0) := by
    have heq : p0 * mat2 x y 0 z * p0 = mat2 x 0 0 0 := by
      dsimp [p0]; rw [mat2_mul, mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
    rw [heq]; exact isGDrazinInvertible_topLeft hx
  have h22 : IsGDrazinInvertible ((1 - p0) * mat2 x y 0 z * (1 - p0)) := by
    have heq : (1 - p0) * mat2 x y 0 z * (1 - p0) = mat2 0 0 0 z := by
      rw [h1mp0, mat2_mul, mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
    rw [heq]; exact ⟨0, (isQuasinilpotent_mat2_bottomRight hz).isGDrazinInverseOf_zero⟩
  exact isGDrazinInvertible_of_idempotent_one_sub_mul_eq_zero hp0 h1mp0Mp0 h11 h22

/-- A lower-triangular $2 \times 2$ matrix with g-Drazin invertible top-left entry and
quasinilpotent bottom-right entry is g-Drazin invertible. -/
theorem isGDrazinInvertible_lowerTriangular_of_bottomRight_qnil {x y z : A}
    (hx : IsGDrazinInvertible x) (hz : IsQuasinilpotent z) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    IsGDrazinInvertible (mat2 x 0 y z) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  let p0 := mat2 (1 : A) 0 0 0
  have hp0 : IsIdempotentElem p0 := by
    rw [IsIdempotentElem]; dsimp [p0]; rw [mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have h1mp0 : (1 : Matrix (Fin 2) (Fin 2) A) - p0 = mat2 0 0 0 1 := by
    dsimp [p0]; rw [mat2_one, mat2_sub]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have hp0M1mp0 : p0 * mat2 x 0 y z * (1 - p0) = 0 := by
    rw [h1mp0]; dsimp [p0]; rw [mat2_mul, mat2_mul, mat2_zero]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  have h11 : IsGDrazinInvertible (p0 * mat2 x 0 y z * p0) := by
    have heq : p0 * mat2 x 0 y z * p0 = mat2 x 0 0 0 := by
      dsimp [p0]; rw [mat2_mul, mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
    rw [heq]; exact isGDrazinInvertible_topLeft hx
  have h22 : IsGDrazinInvertible ((1 - p0) * mat2 x 0 y z * (1 - p0)) := by
    have heq : (1 - p0) * mat2 x 0 y z * (1 - p0) = mat2 0 0 0 z := by
      rw [h1mp0, mat2_mul, mat2_mul]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
    rw [heq]; exact ⟨0, (isQuasinilpotent_mat2_bottomRight hz).isGDrazinInverseOf_zero⟩
  exact isGDrazinInvertible_of_idempotent_mul_one_sub_eq_zero hp0 hp0M1mp0 h11 h22

end Matrix2

end Papers.arxiv_2203_07568
