module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Gutin, "A visualisation for conveying the dynamics of iterative eigenvalue algorithms over
PSD matrices", arXiv:2204.00383 (2022-03-31), https://arxiv.org/abs/2204.00383. Original paper
copyright (c) 2022 Ran Gutin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2204_00383.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Cholesky / LR Iteration over Positive Semidefinite Matrices

Formalization of the Cholesky / LR algorithm and its properties over PSD matrices from
`paper2.tex` (Section 1, lines 69–79; Section 2 Observations 4, 8, 9,
lines 168–190):

- Existence of lower-triangular Cholesky factorizations `M = L * Lᵀ` with nonnegative diagonal on
  every real PSD matrix, canonical factor `lrCholeskyFactor M` extending `TauCeti.cholesky` to
  singular PSD matrices via `SemidefLDLT`, and uniqueness on positive-definite matrices.
- One step `lrCholeskyStep M = Lᵀ * L`, preservation of PSD and PD, similarity relation
  `lrCholeskyStep M = L⁻¹ * M * L` on positive-definite matrices, and orthogonal similarity
  `OrthogonallySimilar M (lrCholeskyStep M)` across all PSD matrices (including singular ones).
- Exact fixed-point characterization over PSD matrices: `lrCholeskyStep M = M ↔ M.IsDiag`,
  positive scalar homogeneity `lrCholeskyStep (c • M) = c • lrCholeskyStep M` on PD matrices, and
  one-step diagonal alignment on rank-one ("pancaked") PSD matrices `vecMulVec x x` (`x 0 ≠ 0`).

## Main declarations

- **Cholesky decomposition & LR iteration**:
  `exists_lowerTriangular_mul_transpose_eq_of_posSemidef`,
  `lrCholeskyFactor`, `lrCholeskyFactor_def`, `lrCholeskyFactor_of_posDef`,
  `lrCholeskyFactor_isLowerTriangular`, `lrCholeskyFactor_diag_nonneg`,
  `lrCholeskyFactor_diag_pos_of_posDef`, `lrCholeskyFactor_mul_transpose`,
  `lrCholeskyFactor_apply_eq_zero_of_diag_eq_zero`, `lrCholeskyFactor_eq_of_posDef`,
  `lrCholeskyFactor_smul_of_pos`, `lrCholeskyStep`, `lrCholeskyStep_def`,
  `lrCholeskyStep_posSemidef`, `lrCholeskyStep_posDef`,
  `lrCholeskyStep_eq_inv_mul_mul_of_posDef`, `lrCholeskyStep_orthogonallySimilar`,
  `lrCholeskyStep_iterate_orthogonallySimilar`, `lrCholeskyStep_iterate_posSemidef`,
  `lrCholeskyStep_iterate_posDef`.
- **Fixed points, homogeneity & pancaked alignment**: `lrCholeskyStep_of_isDiag`,
  `lrCholeskyStep_eq_self_iff_isDiag`, `lrCholeskyStep_smul_of_pos`,
  `lrCholeskyStep_vecMulVec_eq_diagonal`.

## Source correspondence

- `paper2.tex`, Section 1 (lines 69–79):
  `exists_lowerTriangular_mul_transpose_eq_of_posSemidef`, `lrCholeskyFactor`,
  `lrCholeskyStep`, `lrCholeskyStep_posSemidef`, `lrCholeskyStep_eq_inv_mul_mul_of_posDef`,
  `lrCholeskyStep_orthogonallySimilar`, `lrCholeskyStep_eq_self_iff_isDiag`.
- `paper2.tex`, Section 2 Observations 8–9 (lines 184–190):
  `lrCholeskyStep_smul_of_pos`, `lrCholeskyStep_vecMulVec_eq_diagonal`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_00383

section LRAlgorithm

private lemma isDiag_of_isUpperTriangular_of_transpose_mul_self_lr {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangular) (hnorm : Rᵀ * R = R * Rᵀ) :
    R.IsDiag := by
  have hrow : ∀ k : ℕ, ∀ hk : k < n, ∀ j : Fin n, j ≠ ⟨k, hk⟩ → R ⟨k, hk⟩ j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin n := ⟨k, hk⟩
      have hcol : ∀ a : Fin n, a ≠ i → R a i = 0 := by
        intro a hai
        rcases lt_or_gt_of_ne hai with hai_lt | hia_lt
        · exact ih a.1 hai_lt a.isLt i (Fin.ne_of_lt hai_lt).symm
        · exact hR hia_lt
      have hRtR : (Rᵀ * R) i i = R i i * R i i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [Matrix.transpose_apply]
        · intro a _ hai
          rw [Matrix.transpose_apply, hcol a hai, mul_zero]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      have hRRt : (R * Rᵀ) i i = ∑ j : Fin n, R i j * R i j := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply]
      have hsum : R i i * R i i + ∑ j ∈ Finset.univ.erase i, R i j * R i j = R i i * R i i := by
        rw [Finset.add_sum_erase Finset.univ (fun j ↦ R i j * R i j) (Finset.mem_univ i),
          ← hRRt, ← hnorm, hRtR]
      have hzero : ∑ j ∈ Finset.univ.erase i, R i j * R i j = 0 := by linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (R i j)).mp hzero
      intro j hj
      exact mul_self_eq_zero.mp (hterm j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  intro i j hij
  exact hrow i.1 i.isLt j hij.symm

private lemma exists_canonical_cholesky_of_posSemidef_aux {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    let h := (Matrix.posSemidef_iff_exists_isSemidefLDLT M).mp hM
    let L := h.choose * Matrix.diagonal fun i ↦ Real.sqrt (h.choose_spec.choose i)
    L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ (∀ i j, L j j = 0 → L i j = 0) ∧ L * Lᵀ = M := by
  intro h L
  have hLDLT := h.choose_spec.choose_spec
  have hL_tri : L.IsLowerTriangular :=
    hLDLT.isUnitLowerTriangular.isLowerTriangular.mul (Matrix.blockTriangular_diagonal _)
  have hL_diag : ∀ i, L i i = Real.sqrt (h.choose_spec.choose i) := fun i ↦ by
    dsimp only [L]
    rw [Matrix.mul_apply_diag_of_isLowerTriangular hLDLT.isUnitLowerTriangular.isLowerTriangular
      (Matrix.blockTriangular_diagonal _), hLDLT.isUnitLowerTriangular.apply_diag i, one_mul,
      Matrix.diagonal_apply_eq]
  refine ⟨hL_tri, fun i ↦ ?_, fun i j hj ↦ ?_, ?_⟩
  · rw [hL_diag]
    exact Real.sqrt_nonneg _
  · rw [hL_diag] at hj
    simp only [L, Matrix.mul_diagonal, hj, mul_zero]
  · calc
      L * Lᵀ = h.choose * (Matrix.diagonal (fun i ↦ Real.sqrt (h.choose_spec.choose i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (h.choose_spec.choose i))) * h.chooseᵀ := by
        simp only [L, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = h.choose * Matrix.diagonal h.choose_spec.choose * h.chooseᵀ := by
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Real.mul_self_sqrt (hLDLT.diag_nonneg i)]
        · simp [hij]
      _ = M := hLDLT.eq_mul_diagonal_mul_transpose.symm

/-- Every real positive-semidefinite matrix `M` admits a lower-triangular Cholesky factorization
`M = L * Lᵀ` with nonnegative diagonal entries on `L`. -/
theorem exists_lowerTriangular_mul_transpose_eq_of_posSemidef {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ L * Lᵀ = M :=
  let h := exists_canonical_cholesky_of_posSemidef_aux hM
  ⟨_, h.1, h.2.1, h.2.2.2⟩

/-- Canonical lower-triangular Cholesky factor of `M : Matrix (Fin n) (Fin n) ℝ`, using
`TauCeti.cholesky` when `M.PosDef`, the canonical semidefinite `LDLT`-induced factor when
`M.PosSemidef` (singular), and `0` outside the PSD cone. -/
@[expose] noncomputable def lrCholeskyFactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  @dite _ M.PosDef (Classical.propDecidable _)
    (fun hPD ↦ (TauCeti.cholesky ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp hPD.isHermitian⟩,
      hPD⟩).1)
    (fun _ ↦ @dite _ M.PosSemidef (Classical.propDecidable _)
      (fun hPSD ↦
        let h := (Matrix.posSemidef_iff_exists_isSemidefLDLT M).mp hPSD
        h.choose * Matrix.diagonal fun i ↦ Real.sqrt (h.choose_spec.choose i))
      (fun _ ↦ 0))

/-- Definitional unfolding of `lrCholeskyFactor`. -/
theorem lrCholeskyFactor_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    lrCholeskyFactor M =
      @dite _ M.PosDef (Classical.propDecidable _)
        (fun hPD ↦
          (TauCeti.cholesky ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp hPD.isHermitian⟩,
            hPD⟩).1)
        (fun _ ↦ @dite _ M.PosSemidef (Classical.propDecidable _)
          (fun hPSD ↦
            let h := (Matrix.posSemidef_iff_exists_isSemidefLDLT M).mp hPSD
            h.choose * Matrix.diagonal fun i ↦ Real.sqrt (h.choose_spec.choose i))
          (fun _ ↦ 0)) :=
  rfl

/-- On a positive-definite matrix, `lrCholeskyFactor M` coincides with `TauCeti.cholesky`. -/
theorem lrCholeskyFactor_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    lrCholeskyFactor M =
      (TauCeti.cholesky ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp hM.isHermitian⟩, hM⟩).1 := by
  rw [lrCholeskyFactor_def, dite_eq_left_of_eq_true (eq_true hM)]

private lemma lrCholeskyFactor_of_not_posDef_of_posSemidef {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hPD : ¬ M.PosDef) (hPSD : M.PosSemidef) :
    let h := (Matrix.posSemidef_iff_exists_isSemidefLDLT M).mp hPSD
    lrCholeskyFactor M = h.choose * Matrix.diagonal fun i ↦ Real.sqrt (h.choose_spec.choose i) := by
  rw [lrCholeskyFactor_def, dite_eq_right_of_eq_false (eq_false hPD),
    dite_eq_left_of_eq_true (eq_true hPSD)]

private lemma lrCholeskyFactor_of_not_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : ¬ M.PosSemidef) : lrCholeskyFactor M = 0 := by
  have hPD : ¬ M.PosDef := fun h ↦ hPSD h.posSemidef
  rw [lrCholeskyFactor_def, dite_eq_right_of_eq_false (eq_false hPD),
    dite_eq_right_of_eq_false (eq_false hPSD)]

/-- `lrCholeskyFactor M` is always lower triangular. -/
theorem lrCholeskyFactor_isLowerTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (lrCholeskyFactor M).IsLowerTriangular := by
  by_cases hPD : M.PosDef
  · rw [lrCholeskyFactor_of_posDef hPD]
    exact (TauCeti.cholesky _).2.1
  · by_cases hPSD : M.PosSemidef
    · rw [lrCholeskyFactor_of_not_posDef_of_posSemidef hPD hPSD]
      exact (exists_canonical_cholesky_of_posSemidef_aux hPSD).1
    · rw [lrCholeskyFactor_of_not_posSemidef hPSD]
      exact Matrix.blockTriangular_zero

/-- Every diagonal entry of `lrCholeskyFactor M` is nonnegative. -/
theorem lrCholeskyFactor_diag_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ lrCholeskyFactor M i i := by
  by_cases hPD : M.PosDef
  · rw [lrCholeskyFactor_of_posDef hPD]
    exact ((TauCeti.cholesky _).2.2 i).le
  · by_cases hPSD : M.PosSemidef
    · rw [lrCholeskyFactor_of_not_posDef_of_posSemidef hPD hPSD]
      exact (exists_canonical_cholesky_of_posSemidef_aux hPSD).2.1 i
    · rw [lrCholeskyFactor_of_not_posSemidef hPSD]
      exact le_rfl

/-- Every diagonal entry of `lrCholeskyFactor M` is strictly positive when `M.PosDef`. -/
theorem lrCholeskyFactor_diag_pos_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (i : Fin n) : 0 < lrCholeskyFactor M i i := by
  rw [lrCholeskyFactor_of_posDef hM]
  exact (TauCeti.cholesky _).2.2 i

/-- The Cholesky factor `L = lrCholeskyFactor M` satisfies `L * Lᵀ = M` for every
positive-semidefinite matrix `M`. -/
theorem lrCholeskyFactor_mul_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : lrCholeskyFactor M * (lrCholeskyFactor M)ᵀ = M := by
  by_cases hPD : M.PosDef
  · rw [lrCholeskyFactor_of_posDef hPD]
    exact TauCeti.cholesky_mul_transpose _
  · rw [lrCholeskyFactor_of_not_posDef_of_posSemidef hPD hM]
    exact (exists_canonical_cholesky_of_posSemidef_aux hM).2.2.2

/-- If a diagonal entry of `lrCholeskyFactor M` vanishes (for `M.PosSemidef`), then its entire
column vanishes. -/
theorem lrCholeskyFactor_apply_eq_zero_of_diag_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {i j : Fin n} (hj : lrCholeskyFactor M j j = 0) :
    lrCholeskyFactor M i j = 0 := by
  by_cases hPD : M.PosDef
  · rw [lrCholeskyFactor_of_posDef hPD] at hj
    exact absurd hj ((TauCeti.cholesky _).2.2 j).ne'
  · rw [lrCholeskyFactor_of_not_posDef_of_posSemidef hPD hM] at hj ⊢
    exact (exists_canonical_cholesky_of_posSemidef_aux hM).2.2.1 i j hj

/-- Uniqueness of `lrCholeskyFactor` on positive-definite matrices: any lower-triangular matrix
`L` with positive diagonal satisfying `L * Lᵀ = M` equals `lrCholeskyFactor M`. -/
theorem lrCholeskyFactor_eq_of_posDef {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hL_tri : L.IsLowerTriangular) (hL_pos : ∀ i, 0 < L i i)
    (hL_mul : L * Lᵀ = M) : lrCholeskyFactor M = L :=
  (lrCholeskyFactor_isLowerTriangular M).eq_of_mul_transpose_self_eq hL_tri
    (lrCholeskyFactor_diag_pos_of_posDef hM) hL_pos
    ((lrCholeskyFactor_mul_transpose hM.posSemidef).trans hL_mul.symm)

/-- Positive scalar homogeneity of `lrCholeskyFactor` on positive-definite matrices: for `0 < c`,
`lrCholeskyFactor (c • M) = Real.sqrt c • lrCholeskyFactor M`. -/
theorem lrCholeskyFactor_smul_of_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) :
    lrCholeskyFactor (c • M) = Real.sqrt c • lrCholeskyFactor M := by
  refine lrCholeskyFactor_eq_of_posDef (hM.smul hc)
    (fun i j hij ↦ by simp [lrCholeskyFactor_isLowerTriangular M hij])
    (fun i ↦ mul_pos (Real.sqrt_pos.mpr hc) (lrCholeskyFactor_diag_pos_of_posDef hM i)) ?_
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hc.le, lrCholeskyFactor_mul_transpose hM.posSemidef]

/-- One step of the Cholesky / LR algorithm: for `M = L * Lᵀ` with `L = lrCholeskyFactor M`,
`lrCholeskyStep M = Lᵀ * L`. -/
@[expose] noncomputable def lrCholeskyStep {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (lrCholeskyFactor M)ᵀ * lrCholeskyFactor M

/-- Definitional unfolding of `lrCholeskyStep`. -/
theorem lrCholeskyStep_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    lrCholeskyStep M = (lrCholeskyFactor M)ᵀ * lrCholeskyFactor M :=
  rfl

/-- One step of the Cholesky / LR algorithm always produces a positive-semidefinite matrix (and
in particular preserves positive semidefiniteness). -/
theorem lrCholeskyStep_posSemidef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (lrCholeskyStep M).PosSemidef := by
  rw [lrCholeskyStep_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (lrCholeskyFactor M)

/-- One step of the Cholesky / LR algorithm preserves positive definiteness. -/
theorem lrCholeskyStep_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) : (lrCholeskyStep M).PosDef := by
  have hdet : (lrCholeskyFactor M).det ≠ 0 :=
    (lrCholeskyFactor_isLowerTriangular M).det_ne_zero_iff.mpr fun i ↦
      (lrCholeskyFactor_diag_pos_of_posDef hM i).ne'
  have hinj : Function.Injective (lrCholeskyFactor M).mulVec :=
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  rw [lrCholeskyStep_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.conjTranspose_mul_self (lrCholeskyFactor M) hinj

/-- On a positive-definite matrix `M`, the LR iterate satisfies `M_{n+1} = L_n⁻¹ * M_n * L_n`. -/
theorem lrCholeskyStep_eq_inv_mul_mul_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    lrCholeskyStep M = (lrCholeskyFactor M)⁻¹ * M * lrCholeskyFactor M := by
  have hdet : IsUnit (lrCholeskyFactor M).det :=
    isUnit_iff_ne_zero.mpr ((lrCholeskyFactor_isLowerTriangular M).det_ne_zero_iff.mpr fun i ↦
      (lrCholeskyFactor_diag_pos_of_posDef hM i).ne')
  have hinvL : (lrCholeskyFactor M)⁻¹ * lrCholeskyFactor M = 1 := Matrix.nonsing_inv_mul _ hdet
  calc
    lrCholeskyStep M = ((lrCholeskyFactor M)⁻¹ * lrCholeskyFactor M) *
        (lrCholeskyFactor M)ᵀ * lrCholeskyFactor M := by
      rw [lrCholeskyStep_def, hinvL, Matrix.one_mul]
    _ = (lrCholeskyFactor M)⁻¹ * (lrCholeskyFactor M * (lrCholeskyFactor M)ᵀ) *
        lrCholeskyFactor M := by
      simp only [Matrix.mul_assoc]
    _ = (lrCholeskyFactor M)⁻¹ * M * lrCholeskyFactor M := by
      rw [lrCholeskyFactor_mul_transpose hM.posSemidef]

/-- One step of the Cholesky / LR algorithm produces an orthogonally similar matrix for every
positive-semidefinite matrix `M` (including singular PSD matrices). -/
theorem lrCholeskyStep_orthogonallySimilar {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : OrthogonallySimilar M (lrCholeskyStep M) := by
  have hchar : M.charpoly = (lrCholeskyStep M).charpoly := by
    rw [lrCholeskyStep_def]
    conv_lhs => rw [← lrCholeskyFactor_mul_transpose hM]
    exact Matrix.charpoly_mul_comm (lrCholeskyFactor M) (lrCholeskyFactor M)ᵀ
  exact (orthogonallySimilar_iff_charpoly_eq hM.isHermitian
    (lrCholeskyStep_posSemidef M).isHermitian).mpr hchar

/-- Every LR iterate `lrCholeskyStep^[k] M` of a positive-semidefinite matrix is positive
semidefinite. -/
theorem lrCholeskyStep_iterate_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (k : ℕ) : (lrCholeskyStep^[k] M).PosSemidef := by
  cases k with
  | zero => exact hM
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact lrCholeskyStep_posSemidef _

/-- Every LR iterate `lrCholeskyStep^[k] M` of a positive-semidefinite matrix is orthogonally
similar to `M`. -/
theorem lrCholeskyStep_iterate_orthogonallySimilar {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (k : ℕ) : OrthogonallySimilar M (lrCholeskyStep^[k] M) := by
  induction k with
  | zero => exact OrthogonallySimilar.refl M
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lrCholeskyStep_orthogonallySimilar (lrCholeskyStep_iterate_posSemidef hM k))

/-- Every LR iterate `lrCholeskyStep^[k] M` of a positive-definite matrix is positive definite. -/
theorem lrCholeskyStep_iterate_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (k : ℕ) : (lrCholeskyStep^[k] M).PosDef := by
  induction k generalizing M with
  | zero => exact hM
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (lrCholeskyStep_posDef hM)

/-- Positive scalar homogeneity of `lrCholeskyStep` on positive-definite matrices. -/
theorem lrCholeskyStep_smul_of_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : lrCholeskyStep (c • M) = c • lrCholeskyStep M := by
  rw [lrCholeskyStep_def, lrCholeskyFactor_smul_of_pos hM hc, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc.le, lrCholeskyStep_def]

private lemma isDiag_of_isLowerTriangular_mul_transpose_isDiag {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL_tri : L.IsLowerTriangular)
    (hL_zero : ∀ i j, L j j = 0 → L i j = 0) (hD : (L * Lᵀ).IsDiag) : L.IsDiag := by
  have hcol : ∀ k : ℕ, ∀ hk : k < n, ∀ i : Fin n, i ≠ ⟨k, hk⟩ → L i ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let j : Fin n := ⟨k, hk⟩
      intro i hij
      rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
      · exact hL_tri hij_lt
      · have hzero : (L * Lᵀ) j i = 0 := hD hji_lt.ne
        have hrow : ∀ a : Fin n, a ≠ j → L j a = 0 := by
          intro a haj
          rcases lt_or_gt_of_ne haj with haj_lt | hja_lt
          · exact ih a.1 haj_lt a.isLt j (Fin.ne_of_lt haj_lt).symm
          · exact hL_tri hja_lt
        rw [Matrix.mul_apply, Finset.sum_eq_single j] at hzero
        · rw [Matrix.transpose_apply] at hzero
          rcases mul_eq_zero.mp hzero with hjj | hij0
          · exact hL_zero i j hjj
          · exact hij0
        · intro a _ haj
          rw [hrow a haj, zero_mul]
        · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  intro i j hij
  exact hcol j.1 j.isLt i hij

/-- Every positive-semidefinite diagonal matrix is a fixed point of `lrCholeskyStep`. -/
theorem lrCholeskyStep_of_isDiag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hD : M.IsDiag) : lrCholeskyStep M = M := by
  have hL_diag : (lrCholeskyFactor M).IsDiag :=
    isDiag_of_isLowerTriangular_mul_transpose_isDiag (lrCholeskyFactor_isLowerTriangular M)
      (fun _ _ ↦ lrCholeskyFactor_apply_eq_zero_of_diag_eq_zero hM)
      (by rwa [lrCholeskyFactor_mul_transpose hM])
  rw [lrCholeskyStep_def]
  nth_rw 1 [hL_diag.isSymm.eq]
  nth_rw 2 [← hL_diag.isSymm.eq]
  exact lrCholeskyFactor_mul_transpose hM

/-- **Fixed-point characterization of the Cholesky / LR algorithm**: for any
positive-semidefinite matrix `M` (including singular PSD matrices), `lrCholeskyStep M = M` if and
only if `M` is diagonal. -/
theorem lrCholeskyStep_eq_self_iff_isDiag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : lrCholeskyStep M = M ↔ M.IsDiag := by
  refine ⟨fun h ↦ ?_, lrCholeskyStep_of_isDiag hM⟩
  have hLt_tri : (lrCholeskyFactor M)ᵀ.IsUpperTriangular :=
    (lrCholeskyFactor_isLowerTriangular M).transpose
  have hnorm : ((lrCholeskyFactor M)ᵀ)ᵀ * (lrCholeskyFactor M)ᵀ =
      (lrCholeskyFactor M)ᵀ * ((lrCholeskyFactor M)ᵀ)ᵀ := by
    rw [Matrix.transpose_transpose, lrCholeskyFactor_mul_transpose hM, ← lrCholeskyStep_def, h]
  have hLt_diag : (lrCholeskyFactor M)ᵀ.IsDiag :=
    isDiag_of_isUpperTriangular_of_transpose_mul_self_lr hLt_tri hnorm
  have hL_diag : (lrCholeskyFactor M).IsDiag := Matrix.isDiag_transpose_iff.mp hLt_diag
  rw [← lrCholeskyFactor_mul_transpose hM]
  intro i j hij
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.transpose_apply, hL_diag hij.symm, mul_zero]
  · intro k _ hki
    rw [hL_diag hki.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- **One-step alignment of rank-one ("pancaked") PSD matrices under LR**: for any vector
`x : Fin n → ℝ` with `x 0 ≠ 0`, a single LR step on `Matrix.vecMulVec x x` aligns its principal
axis with the first coordinate axis, producing
`Matrix.diagonal (fun i ↦ if i = 0 then ∑ j, x j ^ 2 else 0)`. -/
theorem lrCholeskyStep_vecMulVec_eq_diagonal {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx0 : x 0 ≠ 0) :
    lrCholeskyStep (Matrix.vecMulVec x x) =
      Matrix.diagonal (fun i ↦ if i = 0 then ∑ j, x j ^ 2 else 0) := by
  have hM : (Matrix.vecMulVec x x).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star x
  let L := lrCholeskyFactor (Matrix.vecMulVec x x)
  have hL_tri : L.IsLowerTriangular := lrCholeskyFactor_isLowerTriangular _
  have hLLt : L * Lᵀ = Matrix.vecMulVec x x := lrCholeskyFactor_mul_transpose hM
  have h00 : L 0 0 ^ 2 = x 0 ^ 2 := by
    have h := congrFun (congrFun hLLt 0) 0
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin n)] at h
    · simpa [Matrix.vecMulVec_apply, sq] using h
    · intro k _ hk0
      have hlt : (0 : Fin n) < k := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
      have h0k : L 0 k = 0 := hL_tri hlt
      simp [Matrix.transpose_apply, h0k]
    · intro h0
      exact absurd (Finset.mem_univ (0 : Fin n)) h0
  have hL00_ne : L 0 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at h00
    exact hx0 (sq_eq_zero_iff.mp h00.symm)
  have hcol0 : ∀ i : Fin n, L i 0 = (x 0 / L 0 0) * x i := by
    intro i
    have h := congrFun (congrFun hLLt i) 0
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin n)] at h
    · simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply] at h
      calc
        L i 0 = (L i 0 * L 0 0) / L 0 0 := (mul_div_cancel_right₀ _ hL00_ne).symm
        _ = (x i * x 0) / L 0 0 := by rw [h]
        _ = (x 0 / L 0 0) * x i := by ring
    · intro k _ hk0
      have hlt : (0 : Fin n) < k := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
      have h0k : L 0 k = 0 := hL_tri hlt
      simp [Matrix.transpose_apply, h0k]
    · intro h0
      exact absurd (Finset.mem_univ (0 : Fin n)) h0
  have hother : ∀ i j : Fin n, j ≠ 0 → L i j = 0 := by
    intro i j hj0
    have hdiag := congrFun (congrFun hLLt i) i
    rw [Matrix.mul_apply,
      ← Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ L i k * Lᵀ k i)
        (Finset.mem_univ (0 : Fin n))] at hdiag
    simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply, hcol0 i] at hdiag
    have hfirst : (x 0 / L 0 0 * x i) * (x 0 / L 0 0 * x i) = x i * x i := by
      calc
        (x 0 / L 0 0 * x i) * (x 0 / L 0 0 * x i)
            = (x 0 ^ 2 / L 0 0 ^ 2) * (x i * x i) := by ring
        _ = 1 * (x i * x i) := by rw [h00, div_self (pow_ne_zero 2 hx0)]
        _ = x i * x i := one_mul _
    rw [hfirst] at hdiag
    have hsum0 : ∑ k ∈ Finset.univ.erase (0 : Fin n), L i k * L i k = 0 := by linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (L i k)).mp hsum0
    exact mul_self_eq_zero.mp (hterm j (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩))
  ext i j
  rw [lrCholeskyStep_def]
  change (Lᵀ * L) i j = _
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcol0 k]
      calc
        (x 0 / L 0 0 * x k) * (x 0 / L 0 0 * x k)
            = (x 0 ^ 2 / L 0 0 ^ 2) * x k ^ 2 := by ring
        _ = 1 * x k ^ 2 := by rw [h00, div_self (pow_ne_zero 2 hx0)]
        _ = x k ^ 2 := one_mul _
    · simp only [Matrix.diagonal_apply_eq, hi0, ↓reduceIte, Matrix.transpose_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hother k i hi0, zero_mul]
  · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0
      rw [hother k j (Ne.symm hij), mul_zero]
    · rw [hother k i hi0, zero_mul]

end LRAlgorithm

end Papers.arxiv_2204_00383
