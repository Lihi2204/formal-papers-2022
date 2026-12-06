module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v1), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12274.Geometry
public import Papers.arxiv_2211_12274.DomainWallModel
public import Papers.arxiv_2211_12274.TwistGrapheneWitness
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple Shear Moiré Geometry, Moore–Penrose Pseudoinverse, and 1D Stripes (`arXiv:2211.12274v1`)

Formalization of Section 4.4 ("Simple Shear", `Revision.tex:726--750`) of Cazeaux, Clark,
Engelke, Kim, and Luskin, "Relaxation and domain wall structure of bilayer moiré systems"
(`arXiv:2211.12274v1`), under standard Lean axioms.

## Main declarations

* `simpleShearMatrix`, `simpleShearLayer1`, `simpleShearLayer2`,
  `simpleShearLayer1_inv_sub_simpleShearLayer2_inv`,
  `det_simpleShearLayer1_inv_sub_simpleShearLayer2_inv`,
  `not_isUnit_simpleShearLayer1_inv_sub_simpleShearLayer2_inv`,
  `rank_simpleShearLayer1_inv_sub_simpleShearLayer2_inv`: uniaxial horizontal simple-shear
  deformation matrices, inverse-difference factorization $A_1^{-1} - A_2^{-1} =
  A^{-1} \begin{pmatrix} 0 & \varepsilon \\ 0 & 0 \end{pmatrix}$, vanishing determinant,
  non-invertibility, and rank-1 deficiency for $\det A \neq 0$, $\varepsilon \neq 0$.
* `pinv_simpleShearLayer1_inv_sub_simpleShearLayer2_inv`,
  `pinv_simpleShear_eq_mul_iff_row_orthog`, `pinv_simpleShear_grapheneNumericalBasis`,
  `pinv_simpleShear_grapheneLatticeMatrix_eq`, `pinv_simpleShear_grapheneLatticeMatrix_ne`,
  `pinv_simpleShear_grapheneLatticeMatrix_counterexample`: exact general Moore–Penrose
  pseudoinverse formula on canonical `Matrix.pinv`, exact row-orthogonality characterization for
  the simplified formula $\begin{pmatrix} 0 & 0 \\ 1/\varepsilon & 0 \end{pmatrix} A$, verbatim
  validity on Section 5.1's `grapheneNumericalBasis`, and exact evaluation plus counterexample on
  Section 2.1's `grapheneLatticeMatrix`.
* `simpleShearLayer2_mul_inv_simpleShearLayer1`, `simpleShearLayer1_mul_inv_simpleShearLayer2`,
  `disregistryLin12_simpleShear`, `disregistryLin21_simpleShear`,
  `disregistry12_simpleShear_add_horiz`, `disregistry21_simpleShear_add_horiz`,
  `disregistry12_simpleShear_add_vert`, `disregistry21_simpleShear_add_vert`,
  `disregistry12_simpleShear_grapheneLattice_vert_period`,
  `disregistry12_simpleShear_grapheneNumerical_vert_period`,
  `bernalBurgersHalf_zero_dot_ey`, `intralayerDensity_horizontal_bernalWall`,
  `horizontal_bernalWall_width_eq_shearWidth`: vertical-only linear disregistries
  $(\mp\varepsilon y, 0)$, horizontal translation invariance, vertical 1D moiré periodicity, and
  pure shear-type horizontal AB/BA domain walls ($l_\phi = l_\perp$).

## Source correspondence

* `Revision.tex`, Section 4.4 (`Revision.tex:726--750`):
  `simpleShearMatrix`, `simpleShearLayer1`, `simpleShearLayer2`,
  `det_simpleShearLayer1_inv_sub_simpleShearLayer2_inv`,
  `rank_simpleShearLayer1_inv_sub_simpleShearLayer2_inv`,
  `pinv_simpleShearLayer1_inv_sub_simpleShearLayer2_inv`,
  `pinv_simpleShear_eq_mul_iff_row_orthog`, `pinv_simpleShear_grapheneNumericalBasis`,
  `pinv_simpleShear_grapheneLatticeMatrix_eq`, `pinv_simpleShear_grapheneLatticeMatrix_ne`,
  `disregistryLin12_simpleShear`, `disregistryLin21_simpleShear`,
  `disregistry12_simpleShear_add_horiz`, `disregistry12_simpleShear_add_vert`,
  `bernalBurgersHalf_zero_dot_ey`, `horizontal_bernalWall_width_eq_shearWidth`.

## Formalization Notes

* In `Revision.tex` Section 4.4 (`Revision.tex:743`), the generalized moiré matrix via the
  Moore–Penrose pseudoinverse is written $(A_1^{-1} - A_2^{-1})^\dagger =
  \begin{pmatrix} 0 & 0 \\ 1/\varepsilon & 0 \end{pmatrix} A$. Because the Moore–Penrose
  pseudoinverse does not satisfy $(XY)^\dagger = Y^\dagger X^\dagger$ in general (`(A⁻¹ E)† ≠
  E† A`), this identity holds for nonsingular $A$ and $\varepsilon \neq 0$ if and only if the two
  rows of $A$ are orthogonal (`pinv_simpleShear_eq_mul_iff_row_orthog`). It holds verbatim for
  Section 5.1's basis `grapheneNumericalBasis a₀` (`pinv_simpleShear_grapheneNumericalBasis`,
  used to generate Figure 14), whereas for Section 2.1 Eq. (1)'s `grapheneLatticeMatrix a₀` the
  rows have inner product $-\frac{\sqrt{3}}{4} a_0^2 \neq 0$, yielding the exact pseudoinverse
  $(a_0 / \varepsilon) \begin{pmatrix} 0 & 0 \\ 2\sqrt{3}/5 & \sqrt{3}/5 \end{pmatrix}$ rather
  than $(a_0 / \varepsilon) \begin{pmatrix} 0 & 0 \\ \sqrt{3}/2 & 0 \end{pmatrix}$
  (`pinv_simpleShear_grapheneLatticeMatrix_eq`,
  `pinv_simpleShear_grapheneLatticeMatrix_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

/-! ### 1. Simple-Shear Matrices and Rank-1 Moiré Singularity -/

/-- Uniaxial horizontal simple-shear matrix
$S(\varepsilon) = \begin{pmatrix} 1 & -\varepsilon / 2 \\ 0 & 1 \end{pmatrix}$. -/
def simpleShearMatrix (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -ε / 2; 0, 1]

/-- Definitional unfolding of `simpleShearMatrix`. -/
theorem simpleShearMatrix_def (ε : ℝ) : simpleShearMatrix ε = !![1, -ε / 2; 0, 1] := by rfl

/-- Top-left entry of `simpleShearMatrix ε`. -/
@[simp] theorem simpleShearMatrix_apply_zero_zero (ε : ℝ) : simpleShearMatrix ε 0 0 = 1 := by rfl

/-- Top-right entry of `simpleShearMatrix ε`. -/
@[simp] theorem simpleShearMatrix_apply_zero_one (ε : ℝ) :
    simpleShearMatrix ε 0 1 = -ε / 2 := by rfl

/-- Bottom-left entry of `simpleShearMatrix ε`. -/
@[simp] theorem simpleShearMatrix_apply_one_zero (ε : ℝ) : simpleShearMatrix ε 1 0 = 0 := by rfl

/-- Bottom-right entry of `simpleShearMatrix ε`. -/
@[simp] theorem simpleShearMatrix_apply_one_one (ε : ℝ) : simpleShearMatrix ε 1 1 = 1 := by rfl

/-- Simple shear with parameter $0$ is the identity matrix. -/
@[simp] theorem simpleShearMatrix_zero : simpleShearMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- One-parameter additive group law $S(\varepsilon_1 + \varepsilon_2) =
S(\varepsilon_1) S(\varepsilon_2)$. -/
theorem simpleShearMatrix_add (ε₁ ε₂ : ℝ) :
    simpleShearMatrix (ε₁ + ε₂) = simpleShearMatrix ε₁ * simpleShearMatrix ε₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Determinant of `simpleShearMatrix ε` equals $1$. -/
@[simp] theorem det_simpleShearMatrix (ε : ℝ) : (simpleShearMatrix ε).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Determinant of `simpleShearMatrix ε` is nonzero. -/
theorem det_simpleShearMatrix_ne_zero (ε : ℝ) : (simpleShearMatrix ε).det ≠ 0 := by
  rw [det_simpleShearMatrix]; exact one_ne_zero

/-- Inverse of `simpleShearMatrix ε` is `simpleShearMatrix (-ε)`. -/
@[simp] theorem inv_simpleShearMatrix (ε : ℝ) :
    (simpleShearMatrix ε)⁻¹ = simpleShearMatrix (-ε) := by
  refine Matrix.inv_eq_right_inv (A := simpleShearMatrix ε) ?_
  rw [← simpleShearMatrix_add, add_neg_cancel, simpleShearMatrix_zero]

/-- Simply sheared layer-1 fundamental matrix
$A_1 = \begin{pmatrix} 1 & -\varepsilon / 2 \\ 0 & 1 \end{pmatrix} A$. -/
def simpleShearLayer1 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  simpleShearMatrix ε * A

/-- Definitional unfolding of `simpleShearLayer1`. -/
theorem simpleShearLayer1_def (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    simpleShearLayer1 A ε = simpleShearMatrix ε * A := by rfl

/-- Simply sheared layer-2 fundamental matrix
$A_2 = \begin{pmatrix} 1 & \varepsilon / 2 \\ 0 & 1 \end{pmatrix} A$. -/
def simpleShearLayer2 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  simpleShearMatrix (-ε) * A

/-- Definitional unfolding of `simpleShearLayer2`. -/
theorem simpleShearLayer2_def (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    simpleShearLayer2 A ε = simpleShearMatrix (-ε) * A := by rfl

/-- Explicit $2 \times 2$ shear-factor representation of `simpleShearLayer2`. -/
theorem simpleShearLayer2_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    simpleShearLayer2 A ε = !![1, ε / 2; 0, 1] * A := by
  rw [simpleShearLayer2_def]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Determinant of `simpleShearLayer1 A ε` equals $\det A$. -/
@[simp] theorem det_simpleShearLayer1 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    (simpleShearLayer1 A ε).det = A.det := by
  rw [simpleShearLayer1_def, Matrix.det_mul, det_simpleShearMatrix, one_mul]

/-- Determinant of `simpleShearLayer2 A ε` equals $\det A$. -/
@[simp] theorem det_simpleShearLayer2 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    (simpleShearLayer2 A ε).det = A.det := by
  rw [simpleShearLayer2_def, Matrix.det_mul, det_simpleShearMatrix, one_mul]

private lemma inv_simpleShearLayer1 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (ε : ℝ) :
    (simpleShearLayer1 A ε)⁻¹ = A⁻¹ * simpleShearMatrix (-ε) := by
  refine Matrix.inv_eq_right_inv (A := simpleShearLayer1 A ε) ?_
  rw [simpleShearLayer1_def, mul_assoc, ← mul_assoc A A⁻¹,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), one_mul,
    ← simpleShearMatrix_add, add_neg_cancel, simpleShearMatrix_zero]

private lemma inv_simpleShearLayer2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (ε : ℝ) :
    (simpleShearLayer2 A ε)⁻¹ = A⁻¹ * simpleShearMatrix ε := by
  rw [simpleShearLayer2_def, ← simpleShearLayer1_def, inv_simpleShearLayer1 hA (-ε), neg_neg]

/-- Inverse-difference factorization for uniaxial simple shear:
$A_1^{-1} - A_2^{-1} = A^{-1} \begin{pmatrix} 0 & \varepsilon \\ 0 & 0 \end{pmatrix}$. -/
theorem simpleShearLayer1_inv_sub_simpleShearLayer2_inv {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (ε : ℝ) :
    (simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹ = A⁻¹ * !![0, ε; 0, 0] := by
  rw [inv_simpleShearLayer1 hA ε, inv_simpleShearLayer2 hA ε, ← mul_sub]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Entrywise form of $A_1^{-1} - A_2^{-1}$ in terms of the first column of $A^{-1}$. -/
theorem simpleShear_inv_sub_eq_matrix {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (ε : ℝ) :
    (simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹ =
      !![0, ε * A⁻¹ 0 0; 0, ε * A⁻¹ 1 0] := by
  rw [simpleShearLayer1_inv_sub_simpleShearLayer2_inv hA ε]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Under uniaxial simple shear, $A_1^{-1} - A_2^{-1}$ always has zero determinant. -/
@[simp] theorem det_simpleShearLayer1_inv_sub_simpleShearLayer2_inv
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    ((simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹).det = 0 := by
  rcases eq_or_ne A.det 0 with h0 | hA
  · have h1 : ¬ IsUnit (simpleShearLayer1 A ε).det := by
      rw [det_simpleShearLayer1, isUnit_iff_ne_zero]; exact not_not.mpr h0
    have h2 : ¬ IsUnit (simpleShearLayer2 A ε).det := by
      rw [det_simpleShearLayer2, isUnit_iff_ne_zero]; exact not_not.mpr h0
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h1, Matrix.nonsing_inv_apply_not_isUnit _ h2,
      sub_self, Matrix.det_zero]
  · rw [simpleShearLayer1_inv_sub_simpleShearLayer2_inv hA ε, Matrix.det_mul,
      Matrix.det_fin_two_of]; ring

/-- The inverse difference $A_1^{-1} - A_2^{-1}$ is never invertible in $M_2(\mathbb{R})$. -/
theorem not_isUnit_simpleShearLayer1_inv_sub_simpleShearLayer2_inv
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    ¬ IsUnit ((simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_simpleShearLayer1_inv_sub_simpleShearLayer2_inv]
  exact not_isUnit_zero

private lemma inv_first_col_sq_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    0 < A⁻¹ 0 0 ^ 2 + A⁻¹ 1 0 ^ 2 := by
  by_contra hle
  have hle' : A⁻¹ 0 0 ^ 2 + A⁻¹ 1 0 ^ 2 ≤ 0 := not_lt.mp hle
  have hu0 : A⁻¹ 0 0 = 0 := by nlinarith [sq_nonneg (A⁻¹ 0 0), sq_nonneg (A⁻¹ 1 0)]
  have hv0 : A⁻¹ 1 0 = 0 := by nlinarith [sq_nonneg (A⁻¹ 0 0), sq_nonneg (A⁻¹ 1 0)]
  have hdet_inv : A⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hA
  apply hdet_inv; rw [Matrix.det_fin_two, hu0, hv0]; ring

/-! ### 2. Exact Moore–Penrose Pseudoinverse and Row-Orthogonality Criterion -/

private lemma simpleShear_cand_mul_eq {u v ε : ℝ} (hε : ε ≠ 0) (hsq : u ^ 2 + v ^ 2 ≠ 0) :
    ((ε * (u ^ 2 + v ^ 2))⁻¹ • !![0, 0; u, v]) * !![0, ε * u; 0, ε * v] = !![0, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hε, hsq]

/-- Exact Penrose `{1,2,3,4}`-inverse certificate for $A_1^{-1} - A_2^{-1}$ under simple shear. -/
theorem isMoorePenroseInverse_simpleShear {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) {ε : ℝ} (hε : ε ≠ 0) :
    Matrix.IsMoorePenroseInverse
      ((simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹)
      ((ε * (A⁻¹ 0 0 ^ 2 + A⁻¹ 1 0 ^ 2))⁻¹ • !![0, 0; A⁻¹ 0 0, A⁻¹ 1 0]) := by
  rw [simpleShear_inv_sub_eq_matrix hA ε, Matrix.isMoorePenroseInverse_iff]
  let u := A⁻¹ 0 0; let v := A⁻¹ 1 0
  have hGM := simpleShear_cand_mul_eq hε (inv_first_col_sq_pos hA).ne'
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, ε * u; 0, ε * v]
  let G : Matrix (Fin 2) (Fin 2) ℝ := (ε * (u ^ 2 + v ^ 2))⁻¹ • !![0, 0; u, v]
  change G * M = !![0, 0; 0, 1] at hGM
  change M * G * M = M ∧ G * M * G = G ∧ (M * G).IsHermitian ∧ (G * M).IsHermitian
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hGM]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hGM]; ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, M, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [hGM, Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply]

/-- Exact Moore–Penrose pseudoinverse of $A_1^{-1} - A_2^{-1}$ for any nonsingular $2 \times 2$
lattice matrix $A$ and nonzero shear strain $\varepsilon \neq 0$. -/
theorem pinv_simpleShearLayer1_inv_sub_simpleShearLayer2_inv {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) {ε : ℝ} (hε : ε ≠ 0) :
    ((simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹).pinv =
      (ε * (A⁻¹ 0 0 ^ 2 + A⁻¹ 1 0 ^ 2))⁻¹ • !![0, 0; A⁻¹ 0 0, A⁻¹ 1 0] := by
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_simpleShear hA hε)

/-- When $\det A \neq 0$ and $\varepsilon \neq 0$, the singular difference $A_1^{-1} - A_2^{-1}$
has rank $1$ (strictly less than the ambient rank $2$). -/
theorem rank_simpleShearLayer1_inv_sub_simpleShearLayer2_inv {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) {ε : ℝ} (hε : ε ≠ 0) :
    ((simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹).rank = 1 := by
  let M := (simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹
  let G := (ε * (A⁻¹ 0 0 ^ 2 + A⁻¹ 1 0 ^ 2))⁻¹ • !![0, 0; A⁻¹ 0 0, A⁻¹ 1 0]
  have hrank_eq : M.rank = (G * M).rank :=
    (isMoorePenroseInverse_simpleShear hA hε).isInnerInverse.rank_mul_right.symm
  have hGM : G * M = !![0, 0; 0, 1] := by
    dsimp only [M, G]; rw [simpleShear_inv_sub_eq_matrix hA ε]
    exact simpleShear_cand_mul_eq hε (inv_first_col_sq_pos hA).ne'
  let L₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let R₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  have hLR : L₀ * R₀ = G * M := by
    rw [hGM]; ext i j; fin_cases i <;> fin_cases j <;> simp [L₀, R₀, Matrix.mul_apply]
  have hRL : R₀ * (G * M) * L₀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hGM]; ext i j; fin_cases i; fin_cases j
    simp [L₀, R₀, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hrank_eq]; apply le_antisymm
  · rw [← hLR]; exact (Matrix.rank_mul_le_left L₀ R₀).trans
      ((Matrix.rank_le_card_width L₀).trans_eq (Fintype.card_fin 1))
  · rw [← show (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 by simp, ← hRL]
    exact (Matrix.rank_mul_le_left (R₀ * (G * M)) L₀).trans (Matrix.rank_mul_le_right R₀ (G * M))

private lemma inv_fin_two_explicit {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    A⁻¹ = A.det⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  refine Matrix.inv_eq_right_inv (A := A) ?_
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = A.det := (Matrix.det_fin_two A).symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero]
  · rw [show A 0 0 * (A.det⁻¹ * A 1 1) + A 0 1 * (A.det⁻¹ * -A 1 0) =
      A.det⁻¹ * (A 0 0 * A 1 1 - A 0 1 * A 1 0) by ring, hdet, inv_mul_cancel₀ hA]
  · ring
  · ring
  · rw [show A 1 0 * (A.det⁻¹ * -A 0 1) + A 1 1 * (A.det⁻¹ * A 0 0) =
      A.det⁻¹ * (A 0 0 * A 1 1 - A 0 1 * A 1 0) by ring, hdet, inv_mul_cancel₀ hA]

/-- Exact characterization of when the simple-shear Moore–Penrose pseudoinverse equals
$\begin{pmatrix} 0 & 0 \\ 1/\varepsilon & 0 \end{pmatrix} A$: for $\det A \neq 0$ and
$\varepsilon \neq 0$, equality holds if and only if the two rows of $A$ are orthogonal. -/
theorem pinv_simpleShear_eq_mul_iff_row_orthog {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) {ε : ℝ} (hε : ε ≠ 0) :
    ((simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹).pinv =
        !![0, 0; 1 / ε, 0] * A ↔
      A 0 0 * A 1 0 + A 0 1 * A 1 1 = 0 := by
  rw [pinv_simpleShearLayer1_inv_sub_simpleShearLayer2_inv hA hε]
  have hinv := inv_fin_two_explicit hA
  have hu : A⁻¹ 0 0 = A.det⁻¹ * A 1 1 := by rw [hinv]; simp
  have hv : A⁻¹ 1 0 = A.det⁻¹ * (-A 1 0) := by rw [hinv]; simp
  have hdet_def : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hdc_ne : A 1 1 ^ 2 + A 1 0 ^ 2 ≠ 0 := by
    intro h0
    have hc0 : A 1 0 = 0 := by nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
    have hd0 : A 1 1 = 0 := by nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
    exact hA (by rw [hdet_def, hc0, hd0]; ring)
  constructor
  · intro heq
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) heq
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) heq
    simp only [hu, hv, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero] at h10 h11
    field_simp [hA, hε, hdc_ne] at h10 h11
    have hprod : (A 1 1 ^ 2 + A 1 0 ^ 2) * (A 0 0 * A 1 0 + A 0 1 * A 1 1) = 0 := by
      rw [hdet_def] at h10 h11
      linear_combination -A 1 0 * h10 - A 1 1 * h11
    exact (mul_eq_zero.mp hprod).resolve_left hdc_ne
  · intro horth
    ext i j; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, hu, hv, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
      field_simp [hA, hε, hdc_ne]; rw [hdet_def]; linear_combination -A 1 0 * horth
    · simp only [Fin.mk_one, Fin.isValue, hu, hv, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
      field_simp [hA, hε, hdc_ne]; rw [hdet_def]; linear_combination -A 1 1 * horth

/-- For the symmetric graphene basis `grapheneNumericalBasis a₀` with $a_0 \neq 0$ and
$\varepsilon \neq 0$, the rows are orthogonal and $(A_1^{-1} - A_2^{-1})^\dagger =
\begin{pmatrix} 0 & 0 \\ 1/\varepsilon & 0 \end{pmatrix} A$ holds verbatim. -/
theorem pinv_simpleShear_grapheneNumericalBasis {a₀ : ℝ} (ha : a₀ ≠ 0) {ε : ℝ} (hε : ε ≠ 0) :
    ((simpleShearLayer1 (grapheneNumericalBasis a₀) ε)⁻¹ -
        (simpleShearLayer2 (grapheneNumericalBasis a₀) ε)⁻¹).pinv =
      !![0, 0; 1 / ε, 0] * grapheneNumericalBasis a₀ := by
  rw [pinv_simpleShear_eq_mul_iff_row_orthog (det_grapheneNumericalBasis_ne_zero ha) hε]
  simp only [grapheneNumericalBasis_def, Matrix.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; ring

/-- Exact evaluation of $(A_1^{-1} - A_2^{-1})^\dagger$ on `grapheneLatticeMatrix a₀`:
for $a_0 \neq 0$ and $\varepsilon \neq 0$, the Moore–Penrose pseudoinverse equals
$(a_0 / \varepsilon) \begin{pmatrix} 0 & 0 \\ 2\sqrt{3}/5 & \sqrt{3}/5 \end{pmatrix}$. -/
theorem pinv_simpleShear_grapheneLatticeMatrix_eq {a₀ : ℝ} (ha : a₀ ≠ 0) {ε : ℝ} (hε : ε ≠ 0) :
    ((simpleShearLayer1 (grapheneLatticeMatrix a₀) ε)⁻¹ -
        (simpleShearLayer2 (grapheneLatticeMatrix a₀) ε)⁻¹).pinv =
      (a₀ / ε) • !![0, 0; 2 * Real.sqrt 3 / 5, Real.sqrt 3 / 5] := by
  rw [pinv_simpleShearLayer1_inv_sub_simpleShearLayer2_inv
    (det_grapheneLatticeMatrix_ne_zero ha) hε, inv_grapheneLatticeMatrix ha]
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; field_simp [ha, hε, h3]; norm_num
  · simp only [Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [ha, hε, h3]; norm_num

/-- On `grapheneLatticeMatrix a₀` ($a_0 \neq 0$, $\varepsilon \neq 0$), the rows are not
orthogonal, so $(A_1^{-1} - A_2^{-1})^\dagger \neq
\begin{pmatrix} 0 & 0 \\ 1/\varepsilon & 0 \end{pmatrix} A$. -/
theorem pinv_simpleShear_grapheneLatticeMatrix_ne {a₀ : ℝ} (ha : a₀ ≠ 0) {ε : ℝ} (hε : ε ≠ 0) :
    ((simpleShearLayer1 (grapheneLatticeMatrix a₀) ε)⁻¹ -
        (simpleShearLayer2 (grapheneLatticeMatrix a₀) ε)⁻¹).pinv ≠
      !![0, 0; 1 / ε, 0] * grapheneLatticeMatrix a₀ := by
  rw [Ne, pinv_simpleShear_eq_mul_iff_row_orthog (det_grapheneLatticeMatrix_ne_zero ha) hε]
  simp only [grapheneLatticeMatrix_apply_zero_zero, grapheneLatticeMatrix_apply_one_zero,
    grapheneLatticeMatrix_apply_zero_one, grapheneLatticeMatrix_apply_one_one, zero_mul, add_zero]
  intro h0; have hpos : 0 < Real.sqrt 3 / 4 * a₀ ^ 2 := by positivity
  linarith

/-- Concrete non-orthogonality counterexample on `grapheneLatticeMatrix 1` at $\varepsilon = 1/10$
($10\%$ simple shear). -/
theorem pinv_simpleShear_grapheneLatticeMatrix_counterexample :
    let A := grapheneLatticeMatrix 1; let ε : ℝ := 1 / 10
    A.det ≠ 0 ∧ ε ≠ 0 ∧
      ((simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹).pinv =
        (10 : ℝ) • !![0, 0; 2 * Real.sqrt 3 / 5, Real.sqrt 3 / 5] ∧
      ((simpleShearLayer1 A ε)⁻¹ - (simpleShearLayer2 A ε)⁻¹).pinv ≠
        !![0, 0; 1 / ε, 0] * A := by
  let A := grapheneLatticeMatrix 1; let ε : ℝ := 1 / 10
  have hA : A.det ≠ 0 := det_grapheneLatticeMatrix_ne_zero one_ne_zero
  have hε : ε ≠ 0 := by norm_num [ε]
  refine ⟨hA, hε, ?_, pinv_simpleShear_grapheneLatticeMatrix_ne one_ne_zero hε⟩
  simpa [A, ε] using pinv_simpleShear_grapheneLatticeMatrix_eq one_ne_zero hε

/-! ### 3. One-Dimensional Vertical Moiré Disregistries and Horizontal Shear Domain Walls -/

/-- Relative deformation matrix
$A_2 A_1^{-1} = \begin{pmatrix} 1 & \varepsilon \\ 0 & 1 \end{pmatrix}$ under uniaxial simple shear
for $\det A \neq 0$. -/
theorem simpleShearLayer2_mul_inv_simpleShearLayer1 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (ε : ℝ) :
    simpleShearLayer2 A ε * (simpleShearLayer1 A ε)⁻¹ = !![1, ε; 0, 1] := by
  rw [simpleShearLayer2_def, inv_simpleShearLayer1 hA ε, mul_assoc, ← mul_assoc A A⁻¹,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), one_mul, ← simpleShearMatrix_add]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Relative deformation matrix $A_1 A_2^{-1} =
\begin{pmatrix} 1 & -\varepsilon \\ 0 & 1 \end{pmatrix}$ under uniaxial simple shear for
$\det A \neq 0$. -/
theorem simpleShearLayer1_mul_inv_simpleShearLayer2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (ε : ℝ) :
    simpleShearLayer1 A ε * (simpleShearLayer2 A ε)⁻¹ = !![1, -ε; 0, 1] := by
  have h := simpleShearLayer2_mul_inv_simpleShearLayer1 hA (-ε)
  rw [simpleShearLayer2_def, simpleShearLayer1_def, neg_neg,
    ← simpleShearLayer1_def, ← simpleShearLayer2_def] at h
  exact h

/-- Under uniaxial simple shear, the linear disregistry of layer 1 relative to layer 2 depends
solely on the vertical coordinate $x_1$:
$\mathbf{b}_{1 \to 2}^{\mathrm{lin}}(x_0, x_1) = (-\varepsilon x_1, 0)$. -/
theorem disregistryLin12_simpleShear {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (ε : ℝ) (x : Fin 2 → ℝ) :
    disregistryLin12 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) x = ![-ε * x 1, 0] := by
  rw [disregistryLin12_apply, simpleShearLayer2_mul_inv_simpleShearLayer1 hA ε]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Under uniaxial simple shear, the linear disregistry of layer 2 relative to layer 1 depends
solely on the vertical coordinate $x_1$:
$\mathbf{b}_{2 \to 1}^{\mathrm{lin}}(x_0, x_1) = (\varepsilon x_1, 0)$. -/
theorem disregistryLin21_simpleShear {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (ε : ℝ) (x : Fin 2 → ℝ) :
    disregistryLin21 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) x = ![ε * x 1, 0] := by
  rw [disregistryLin21_apply, simpleShearLayer1_mul_inv_simpleShearLayer2 hA ε]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Horizontal translation invariance of `disregistry12` under uniaxial simple shear:
shifting $x$ horizontally by $(\delta, 0)$ leaves $\mathbf{b}_{1 \to 2}$ unchanged. -/
theorem disregistry12_simpleShear_add_horiz {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (ε : ℝ) (x : Fin 2 → ℝ) (δ : ℝ) :
    disregistry12 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) (x + ![δ, 0]) =
      disregistry12 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) x := by
  rw [disregistry12_apply, disregistry12_apply, disregistryLin12_simpleShear hA ε,
    disregistryLin12_simpleShear hA ε]; simp

/-- Horizontal translation invariance of `disregistry21` under uniaxial simple shear:
shifting $x$ horizontally by $(\delta, 0)$ leaves $\mathbf{b}_{2 \to 1}$ unchanged. -/
theorem disregistry21_simpleShear_add_horiz {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (ε : ℝ) (x : Fin 2 → ℝ) (δ : ℝ) :
    disregistry21 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) (x + ![δ, 0]) =
      disregistry21 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) x := by
  rw [disregistry21_apply, disregistry21_apply, disregistryLin21_simpleShear hA ε,
    disregistryLin21_simpleShear hA ε]; simp

private lemma horiz_vec_mem_simpleShearLattice {A : Matrix (Fin 2) (Fin 2) ℝ} (s L_x : ℝ)
    (hL : ![L_x, 0] ∈ latticeSubgroup A) :
    ![L_x, 0] ∈ latticeSubgroup (simpleShearMatrix s * A) := by
  obtain ⟨n, hn⟩ := (mem_latticeSubgroup A _).mp hL
  refine (mem_latticeSubgroup _ _).mpr ⟨n, ?_⟩
  rw [← Matrix.mulVec_mulVec, hn]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Vertical 1D moiré periodicity of `disregistry12`: whenever $(L_x, 0) \in A\mathbb{Z}^2$ and
$\varepsilon \neq 0$, shifting $x$ vertically by $(0, L_x / \varepsilon)$ leaves
$\mathbf{b}_{1 \to 2}$ invariant. -/
theorem disregistry12_simpleShear_add_vert {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    {ε L_x : ℝ} (hε : ε ≠ 0) (hL : ![L_x, 0] ∈ latticeSubgroup A) (x : Fin 2 → ℝ) :
    disregistry12 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) (x + ![0, L_x / ε]) =
      disregistry12 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) x := by
  rw [disregistry12_apply, disregistry12_apply, map_add,
    disregistryLin12_simpleShear hA ε ![0, L_x / ε], QuotientAddGroup.eq]
  have hvec : -(disregistryLin12 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) x +
      ![-ε * (![0, L_x / ε] 1), 0]) +
      disregistryLin12 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) x = ![L_x, 0] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; field_simp [hε]; ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.neg_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
  rw [hvec, simpleShearLayer2_def]
  exact horiz_vec_mem_simpleShearLattice (-ε) L_x hL

/-- Vertical 1D moiré periodicity of `disregistry21`: whenever $(L_x, 0) \in A\mathbb{Z}^2$ and
$\varepsilon \neq 0$, shifting $x$ vertically by $(0, L_x / \varepsilon)$ leaves
$\mathbf{b}_{2 \to 1}$ invariant. -/
theorem disregistry21_simpleShear_add_vert {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    {ε L_x : ℝ} (hε : ε ≠ 0) (hL : ![L_x, 0] ∈ latticeSubgroup A) (x : Fin 2 → ℝ) :
    disregistry21 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) (x + ![0, L_x / ε]) =
      disregistry21 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) x := by
  rw [disregistry21_apply, disregistry21_apply, map_add,
    disregistryLin21_simpleShear hA ε ![0, L_x / ε], QuotientAddGroup.eq]
  have hvec : -(disregistryLin21 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) x +
      ![ε * (![0, L_x / ε] 1), 0]) +
      disregistryLin21 (simpleShearLayer1 A ε) (simpleShearLayer2 A ε) x = -![L_x, 0] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; field_simp [hε]; ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.neg_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
  rw [hvec, simpleShearLayer1_def]
  exact (latticeSubgroup _).neg_mem (horiz_vec_mem_simpleShearLattice ε L_x hL)

/-- The horizontal Bravais translation $(\sqrt{3}\, a_0, 0) = 2\mathbf{a}_1 + \mathbf{a}_2$ lies
in `latticeSubgroup (grapheneLatticeMatrix a₀)`. -/
theorem sqrt3_horiz_mem_grapheneLatticeSubgroup (a₀ : ℝ) :
    ![Real.sqrt 3 * a₀, 0] ∈ latticeSubgroup (grapheneLatticeMatrix a₀) := by
  refine (mem_latticeSubgroup _ _).mpr ⟨![2, 1], ?_⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Vertical moiré period $\sqrt{3}\, a_0 / \varepsilon$ of `disregistry12` for simply sheared
graphene (`grapheneLatticeMatrix a₀`). -/
theorem disregistry12_simpleShear_grapheneLattice_vert_period {a₀ ε : ℝ}
    (ha : a₀ ≠ 0) (hε : ε ≠ 0) (x : Fin 2 → ℝ) :
    disregistry12 (simpleShearLayer1 (grapheneLatticeMatrix a₀) ε)
        (simpleShearLayer2 (grapheneLatticeMatrix a₀) ε) (x + ![0, Real.sqrt 3 * a₀ / ε]) =
      disregistry12 (simpleShearLayer1 (grapheneLatticeMatrix a₀) ε)
        (simpleShearLayer2 (grapheneLatticeMatrix a₀) ε) x := by
  exact disregistry12_simpleShear_add_vert (det_grapheneLatticeMatrix_ne_zero ha) hε
    (sqrt3_horiz_mem_grapheneLatticeSubgroup a₀) x

/-- The horizontal Bravais translation $(3 a_0, 0) = \mathbf{a}_1 + \mathbf{a}_2$ lies in
`latticeSubgroup (grapheneNumericalBasis a₀)`. -/
theorem three_horiz_mem_grapheneNumericalSubgroup (a₀ : ℝ) :
    ![3 * a₀, 0] ∈ latticeSubgroup (grapheneNumericalBasis a₀) := by
  refine (mem_latticeSubgroup _ _).mpr ⟨![1, 1], ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, grapheneNumericalBasis_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, mul_one]
    calc Real.sqrt 3 * a₀ * (Real.sqrt 3 / 2) + Real.sqrt 3 * a₀ * (Real.sqrt 3 / 2)
        = Real.sqrt 3 ^ 2 * a₀ := by ring
      _ = 3 * a₀ := by rw [Real.sq_sqrt (by norm_num)]
  · simp [grapheneNumericalBasis_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Vertical moiré period $3 a_0 / \varepsilon$ of `disregistry12` for simply sheared graphene in
the numerical basis `grapheneNumericalBasis a₀`, matching the sum $(0, 3 a_0 / \varepsilon)$ of
the two columns of $(A_1^{-1} - A_2^{-1})^\dagger =
\begin{pmatrix} 0 & 0 \\ 1/\varepsilon & 0 \end{pmatrix} A$. -/
theorem disregistry12_simpleShear_grapheneNumerical_vert_period {a₀ ε : ℝ}
    (ha : a₀ ≠ 0) (hε : ε ≠ 0) (x : Fin 2 → ℝ) :
    (!![0, 0; 1 / ε, 0] * grapheneNumericalBasis a₀).mulVec ![1, 1] = ![0, 3 * a₀ / ε] ∧
      disregistry12 (simpleShearLayer1 (grapheneNumericalBasis a₀) ε)
          (simpleShearLayer2 (grapheneNumericalBasis a₀) ε) (x + ![0, 3 * a₀ / ε]) =
        disregistry12 (simpleShearLayer1 (grapheneNumericalBasis a₀) ε)
          (simpleShearLayer2 (grapheneNumericalBasis a₀) ε) x := by
  refine ⟨?_, disregistry12_simpleShear_add_vert (det_grapheneNumericalBasis_ne_zero ha) hε
    (three_horiz_mem_grapheneNumericalSubgroup a₀) x⟩
  ext i; fin_cases i
  · simp [grapheneNumericalBasis_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two]
  · simp only [Fin.mk_one, Fin.isValue, grapheneNumericalBasis_def, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, add_zero, mul_one]
    calc 1 / ε * (Real.sqrt 3 * a₀ * (Real.sqrt 3 / 2)) +
          1 / ε * (Real.sqrt 3 * a₀ * (Real.sqrt 3 / 2))
        = (Real.sqrt 3 ^ 2 * a₀) / ε := by ring
      _ = 3 * a₀ / ε := by rw [Real.sq_sqrt (by norm_num)]

/-- Across a horizontal domain wall ($y = \mathrm{const}$, unit normal $\mathbf{e}_y = (0, 1)$),
the horizontal Bernal half-Burgers vector $\Delta\mathbf{b}_0 = (\frac{\sqrt{3}}{6} a_0, 0)$ is
strictly parallel to the wall ($\Delta\mathbf{b}_0 \cdot \mathbf{e}_y = 0$). -/
theorem bernalBurgersHalf_zero_dot_ey (a₀ : ℝ) :
    dotProduct (bernalBurgersHalf a₀ 0) ![0, 1] = 0 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- For a horizontal domain wall ($\phi = 0$) carrying the horizontal Bernal half-Burgers vector
$\Delta\mathbf{b}_0$, the 2D intralayer elastic density depends solely on the shear modulus $\mu$
(independent of the Lamé bulk parameter $\lambda$). -/
theorem intralayerDensity_horizontal_bernalWall (lam mu a₀ : ℝ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (x : Fin 2 → ℝ) :
    2 * intralayerDensity lam mu (domainWallAnsatz1 0 (bernalBurgersHalf a₀ 0) u) x =
      (1 / 2) * ((mu / 2) * (a₀ ^ 2 / 12)) * (deriv u (x 1)) ^ 2 := by
  rw [two_mul_intralayerDensity_domainWallAnsatz lam mu 0 (bernalBurgersHalf a₀ 0) hu x,
    bernalBurgersHalf_norm_sq a₀ 0, rot2D_zero, Matrix.one_mulVec]
  simp only [bernalBurgersHalf_zero, Pi.smul_apply, Fin.isValue, Matrix.cons_val_one,
    Matrix.cons_val_zero, smul_eq_mul, mul_zero]; ring

/-- Characteristic width of a horizontal shear-type AB/BA domain wall ($\alpha = \pi / 2$) equals
the pure shear domain wall width $l_\perp = \sqrt{\mu / (2 k_{\min})}\,\|\Delta\mathbf{b}\|$. -/
theorem horizontal_bernalWall_width_eq_shearWidth (lam mu k_min a₀ : ℝ) :
    domainWallWidth lam mu k_min (Real.pi / 2)
        (Real.sqrt (∑ k : Fin 2, (bernalBurgersHalf a₀ 0 k) ^ 2)) =
      domainWallShearWidth mu k_min
        (Real.sqrt (∑ k : Fin 2, (bernalBurgersHalf a₀ 0 k) ^ 2)) := by
  exact domainWallWidth_pi_div_two lam mu k_min _

end Papers.arxiv_2211_12274
