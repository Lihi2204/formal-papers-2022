module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Gutin, "A visualisation for conveying the dynamics of iterative eigenvalue algorithms over
PSD matrices", arXiv:2204.00383 (2022-03-31), https://arxiv.org/abs/2204.00383. Original paper
copyright (c) 2022 Ran Gutin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2204_00383.Basic

import Mathlib.Analysis.Matrix.Order

/-!
# Naive QR Iteration over Positive Semidefinite Matrices

Formalization of the naive QR algorithm and its properties over PSD matrices from
`paper2.tex` (Section 1, lines 54–68; Section 2 Observations 4, 8, 9,
lines 168–190; Section 3, lines 305–315):

- Canonical QR factorization `(Q, R)` of real square matrices, uniqueness on positive-definite
  matrices, and positive scalar homogeneity `qrFactorPair (c • M) = (Q, c • R)`.
- One step `qrIterStep M = R * Q = Qᵀ * M * Q`, preservation of orthogonal similarity, PSD, and PD
  across arbitrary iterates `qrIterStep^[k] M`.
- Exact fixed-point characterization over PSD matrices: `qrIterStep M = M ↔ M.IsDiag` (covering
  both positive-definite and singular PSD matrices).
- Positive scalar homogeneity `qrIterStep (c • M) = c • qrIterStep M` on PD matrices and one-step
  diagonal alignment on rank-one ("pancaked") PSD matrices `vecMulVec x x` (`x 0 ≠ 0`).

## Main declarations

- **QR decomposition & iteration**: `qrFactorPair`, `qrFactorPair_def`,
  `qrFactorPair_fst_mem_orthogonalGroup`, `qrFactorPair_snd_isUpperTriangular`,
  `qrFactorPair_snd_diag_nonneg`, `qrFactorPair_mul`, `qrFactorPair_of_isUpperTriangular`,
  `qrFactorPair_eq_of_posDef`, `qrFactorPair_smul_of_pos`, `qrIterStep`, `qrIterStep_def`,
  `qrIterStep_eq_conj`, `qrIterStep_orthogonallySimilar`, `qrIterStep_posSemidef`,
  `qrIterStep_posDef`, `qrIterStep_iterate_orthogonallySimilar`, `qrIterStep_iterate_posSemidef`,
  `qrIterStep_iterate_posDef`.
- **Fixed points, homogeneity & pancaked alignment**: `qrIterStep_of_isDiag`,
  `isDiag_of_qr_comm`, `qrIterStep_eq_self_iff_isDiag`, `qrIterStep_smul_of_pos`,
  `qrIterStep_vecMulVec_eq_diagonal`.

## Source correspondence

- `paper2.tex`, Section 1 (lines 54–68): `qrFactorPair`,
  `qrIterStep`, `qrIterStep_eq_conj`, `qrIterStep_orthogonallySimilar`,
  `qrIterStep_eq_self_iff_isDiag`.
- `paper2.tex`, Section 2 Observations 8–9 (lines 184–190) and
  Table 2 (lines 256–269): `qrIterStep_smul_of_pos`, `qrIterStep_vecMulVec_eq_diagonal`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_00383

section QRAlgorithm

private lemma orthogonalGroup_mul_transpose_qr {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ

private lemma orthogonalGroup_transpose_mul_qr {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ

private lemma mem_orthogonalGroup_iff_mem_unitaryGroup_qr {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Q ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  refine ⟨fun h ↦ Matrix.mem_unitaryGroup_iff.mpr ?_,
    fun h ↦ (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp h
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp h

private lemma isDiag_of_isUpperTriangular_of_transpose_mul_self {n : ℕ}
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

/-- Canonical QR factor pair `(Q, R)` of `M : Matrix (Fin n) (Fin n) ℝ`, returning `(1, M)`
when `M` is already upper triangular with nonnegative diagonal, and otherwise choosing a
factorization from `Matrix.exists_qr_factorization`. -/
@[expose] noncomputable def qrFactorPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  if M.IsUpperTriangular ∧ ∀ i, 0 ≤ M i i then (1, M)
  else
    let h := Matrix.exists_qr_factorization M
    (h.choose, h.choose_spec.2.choose)

/-- Definitional unfolding of `qrFactorPair`. -/
theorem qrFactorPair_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    qrFactorPair M =
      if M.IsUpperTriangular ∧ ∀ i, 0 ≤ M i i then (1, M)
      else
        let h := Matrix.exists_qr_factorization M
        (h.choose, h.choose_spec.2.choose) :=
  rfl

/-- The orthogonal factor `(qrFactorPair M).1` belongs to `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem qrFactorPair_fst_mem_orthogonalGroup {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (qrFactorPair M).1 ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [qrFactorPair_def]
  split_ifs
  · exact Submonoid.one_mem _
  · exact mem_orthogonalGroup_iff_mem_unitaryGroup_qr.mpr
      (Matrix.exists_qr_factorization M).choose_spec.1

/-- The triangular factor `(qrFactorPair M).2` is upper triangular. -/
theorem qrFactorPair_snd_isUpperTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (qrFactorPair M).2.IsUpperTriangular := by
  rw [qrFactorPair_def]
  split_ifs with hM
  · exact hM.1
  · exact Matrix.isUpperTrapezoidal_iff_isUpperTriangular.mp
      (Matrix.exists_qr_factorization M).choose_spec.2.choose_spec.1

/-- Every diagonal entry of `(qrFactorPair M).2` is nonnegative. -/
theorem qrFactorPair_snd_diag_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ (qrFactorPair M).2 i i := by
  rw [qrFactorPair_def]
  split_ifs with hM
  · exact hM.2 i
  · exact (Matrix.exists_qr_factorization M).choose_spec.2.choose_spec.2.1 i i rfl

/-- The QR factors reconstruct `M`: `(qrFactorPair M).1 * (qrFactorPair M).2 = M`. -/
@[simp]
theorem qrFactorPair_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (qrFactorPair M).1 * (qrFactorPair M).2 = M := by
  rw [qrFactorPair_def]
  split_ifs
  · exact Matrix.one_mul M
  · exact (Matrix.exists_qr_factorization M).choose_spec.2.choose_spec.2.2.symm

/-- When `M` is already upper triangular with nonnegative diagonal entries, `qrFactorPair M`
returns `(1, M)`. -/
theorem qrFactorPair_of_isUpperTriangular {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hU : M.IsUpperTriangular) (hd : ∀ i, 0 ≤ M i i) : qrFactorPair M = (1, M) := by
  rw [qrFactorPair_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hU, hd⟩ h

/-- Uniqueness of `qrFactorPair` on positive-definite matrices: any orthogonal-upper-triangular
factorization `M = Q * R` with nonnegative diagonal coincides with `qrFactorPair M`. -/
theorem qrFactorPair_eq_of_posDef {n : ℕ} {M Q R : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hR : R.IsUpperTriangular)
    (hR_nonneg : ∀ i, 0 ≤ R i i) (hQR : M = Q * R) : qrFactorPair M = (Q, R) := by
  have hdet_pos : 0 < M.det := hM.det_pos
  have hQ₁_cols : (qrFactorPair M).1.IsUnitaryCols :=
    Matrix.IsUnitaryCols.of_mem_unitaryGroup
      (mem_orthogonalGroup_iff_mem_unitaryGroup_qr.mp (qrFactorPair_fst_mem_orthogonalGroup M))
  have hQ_cols : Q.IsUnitaryCols :=
    Matrix.IsUnitaryCols.of_mem_unitaryGroup (mem_orthogonalGroup_iff_mem_unitaryGroup_qr.mp hQ)
  have hR₁_tri : (qrFactorPair M).2.IsUpperTriangular := qrFactorPair_snd_isUpperTriangular M
  have hR₁_pos : ∀ i, 0 < (qrFactorPair M).2 i i := by
    have hdet_ne : (qrFactorPair M).2.det ≠ 0 := by
      intro h0
      have hmul := congrArg Matrix.det (qrFactorPair_mul M)
      rw [Matrix.det_mul, h0, mul_zero] at hmul
      exact hdet_pos.ne' hmul.symm
    have hdiag_ne := hR₁_tri.det_ne_zero_iff.mp hdet_ne
    intro i
    exact lt_of_le_of_ne (qrFactorPair_snd_diag_nonneg M i) (Ne.symm (hdiag_ne i))
  have hR_pos : ∀ i, 0 < R i i := by
    have hdet_ne : R.det ≠ 0 := by
      intro h0
      have hmul := congrArg Matrix.det hQR
      rw [Matrix.det_mul, h0, mul_zero] at hmul
      exact hdet_pos.ne' hmul
    have hdiag_ne := hR.det_ne_zero_iff.mp hdet_ne
    intro i
    exact lt_of_le_of_ne (hR_nonneg i) (Ne.symm (hdiag_ne i))
  obtain ⟨hQ_eq, hR_eq⟩ := Matrix.thin_qr_unique hQ₁_cols hR₁_tri hR₁_pos (qrFactorPair_mul M).symm
    hQ_cols hR hR_pos hQR
  exact Prod.ext hQ_eq hR_eq

/-- Positive scalar homogeneity of `qrFactorPair` on positive-definite matrices: for `0 < c`,
scaling `M` by `c` leaves the orthogonal factor `Q` unchanged and scales `R` by `c`. -/
theorem qrFactorPair_smul_of_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) :
    qrFactorPair (c • M) = ((qrFactorPair M).1, c • (qrFactorPair M).2) := by
  refine qrFactorPair_eq_of_posDef (hM.smul hc) (qrFactorPair_fst_mem_orthogonalGroup M)
    (fun i j hij ↦ by simp [qrFactorPair_snd_isUpperTriangular M hij])
    (fun i ↦ mul_nonneg hc.le (qrFactorPair_snd_diag_nonneg M i)) ?_
  rw [Matrix.mul_smul, qrFactorPair_mul]

/-- One step of the naive QR algorithm: for `M = Q * R` given by `qrFactorPair M`,
`qrIterStep M = R * Q`. -/
@[expose] noncomputable def qrIterStep {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (qrFactorPair M).2 * (qrFactorPair M).1

/-- Definitional unfolding of `qrIterStep`. -/
theorem qrIterStep_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    qrIterStep M = (qrFactorPair M).2 * (qrFactorPair M).1 :=
  rfl

/-- Conjugation formula for one naive QR step: `qrIterStep M = Qᵀ * M * Q` where
`Q = (qrFactorPair M).1`. -/
theorem qrIterStep_eq_conj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    qrIterStep M = (qrFactorPair M).1ᵀ * M * (qrFactorPair M).1 := by
  have hQtQ : (qrFactorPair M).1ᵀ * (qrFactorPair M).1 = 1 :=
    orthogonalGroup_transpose_mul_qr (qrFactorPair_fst_mem_orthogonalGroup M)
  calc
    qrIterStep M = ((qrFactorPair M).1ᵀ * (qrFactorPair M).1) *
        (qrFactorPair M).2 * (qrFactorPair M).1 := by
      rw [qrIterStep_def, hQtQ, Matrix.one_mul]
    _ = (qrFactorPair M).1ᵀ * ((qrFactorPair M).1 * (qrFactorPair M).2) *
        (qrFactorPair M).1 := by
      simp only [Matrix.mul_assoc]
    _ = (qrFactorPair M).1ᵀ * M * (qrFactorPair M).1 := by
      rw [qrFactorPair_mul M]

/-- One step of the naive QR algorithm produces an orthogonally similar matrix. -/
theorem qrIterStep_orthogonallySimilar {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    OrthogonallySimilar M (qrIterStep M) :=
  orthogonallySimilar_iff.mpr
    ⟨(qrFactorPair M).1, qrFactorPair_fst_mem_orthogonalGroup M, qrIterStep_eq_conj M⟩

/-- The naive QR iteration preserves positive semidefiniteness. -/
theorem qrIterStep_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    (qrIterStep M).PosSemidef :=
  (qrIterStep_orthogonallySimilar M).posSemidef hM

/-- The naive QR iteration preserves positive definiteness. -/
theorem qrIterStep_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (qrIterStep M).PosDef :=
  (qrIterStep_orthogonallySimilar M).posDef hM

/-- Every iterate `qrIterStep^[k] M` is orthogonally similar to `M`. -/
theorem qrIterStep_iterate_orthogonallySimilar {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    OrthogonallySimilar M (qrIterStep^[k] M) := by
  induction k with
  | zero => exact OrthogonallySimilar.refl M
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (qrIterStep_orthogonallySimilar _)

/-- Every QR iterate of a positive-semidefinite matrix is positive semidefinite. -/
theorem qrIterStep_iterate_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (k : ℕ) : (qrIterStep^[k] M).PosSemidef :=
  (qrIterStep_iterate_orthogonallySimilar M k).posSemidef hM

/-- Every QR iterate of a positive-definite matrix is positive definite. -/
theorem qrIterStep_iterate_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (k : ℕ) : (qrIterStep^[k] M).PosDef :=
  (qrIterStep_iterate_orthogonallySimilar M k).posDef hM

/-- Positive scalar homogeneity of `qrIterStep` on positive-definite matrices. -/
theorem qrIterStep_smul_of_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : qrIterStep (c • M) = c • qrIterStep M := by
  rw [qrIterStep_def, qrFactorPair_smul_of_pos hM hc, Matrix.smul_mul, qrIterStep_def]

/-- Every positive-semidefinite diagonal matrix is a fixed point of `qrIterStep`. -/
theorem qrIterStep_of_isDiag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hD : M.IsDiag) : qrIterStep M = M := by
  have hU : M.IsUpperTriangular := fun _ _ hij ↦ hD hij.ne'
  rw [qrIterStep_def, qrFactorPair_of_isUpperTriangular hU fun _ ↦ hM.diag_nonneg, Matrix.mul_one]

/-- Factor-level fixed-point theorem: if a positive-semidefinite matrix `M` admits a QR
factorization `M = Q * R` (with `Q ∈ O(n)`, `R` upper triangular with nonnegative diagonal)
such that `R * Q = M`, then `M` is diagonal. -/
theorem isDiag_of_qr_comm {n : ℕ} {M Q R : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hR : R.IsUpperTriangular) (hR_nonneg : ∀ i, 0 ≤ R i i)
    (hQR : M = Q * R) (hRQ : R * Q = M) : M.IsDiag := by
  open scoped MatrixOrder in
  have hMsymm : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM.isHermitian.eq
  have hRtR : Rᵀ * R = M * M := by
    calc
      Rᵀ * R = Rᵀ * (Qᵀ * Q) * R := by
        rw [orthogonalGroup_transpose_mul_qr hQ, Matrix.mul_one]
      _ = (Q * R)ᵀ * (Q * R) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = M * M := by rw [← hQR, hMsymm]
  have hRRt : R * Rᵀ = M * M := by
    calc
      R * Rᵀ = R * (Q * Qᵀ) * Rᵀ := by
        rw [orthogonalGroup_mul_transpose_qr hQ, Matrix.mul_one]
      _ = (R * Q) * (R * Q)ᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = M * M := by rw [hRQ, hMsymm]
  have hR_diag : R.IsDiag :=
    isDiag_of_isUpperTriangular_of_transpose_mul_self hR (hRtR.trans hRRt.symm)
  have hR_psd : R.PosSemidef := by
    rw [← hR_diag.diagonal_diag]
    exact Matrix.posSemidef_diagonal_iff.mpr hR_nonneg
  have hsq : M ^ 2 = R ^ 2 := by
    rw [sq, sq, ← hRtR, hR_diag.isSymm.eq]
  have hMR : M = R := (CFC.sq_eq_sq_iff M R hM.nonneg hR_psd.nonneg).mp hsq
  rwa [hMR]

/-- **Fixed-point characterization of the naive QR algorithm**: for any positive-semidefinite
matrix `M` (including singular PSD matrices), `qrIterStep M = M` if and only if `M` is
diagonal (and hence diagonal with nonnegative diagonal entries). -/
theorem qrIterStep_eq_self_iff_isDiag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : qrIterStep M = M ↔ M.IsDiag :=
  ⟨fun h ↦ isDiag_of_qr_comm hM (qrFactorPair_fst_mem_orthogonalGroup M)
    (qrFactorPair_snd_isUpperTriangular M) (qrFactorPair_snd_diag_nonneg M)
    (qrFactorPair_mul M).symm h, qrIterStep_of_isDiag hM⟩

/-- **One-step alignment of rank-one ("pancaked") PSD matrices under QR**: for any vector
`x : Fin n → ℝ` with `x 0 ≠ 0`, a single QR step on `Matrix.vecMulVec x x` aligns its principal
axis with the first coordinate axis, producing
`Matrix.diagonal (fun i ↦ if i = 0 then ∑ j, x j ^ 2 else 0)`. -/
theorem qrIterStep_vecMulVec_eq_diagonal {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx0 : x 0 ≠ 0) :
    qrIterStep (Matrix.vecMulVec x x) =
      Matrix.diagonal (fun i ↦ if i = 0 then ∑ j, x j ^ 2 else 0) := by
  let Q := (qrFactorPair (Matrix.vecMulVec x x)).1
  let R := (qrFactorPair (Matrix.vecMulVec x x)).2
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    qrFactorPair_fst_mem_orthogonalGroup (Matrix.vecMulVec x x)
  have hR_tri : R.IsUpperTriangular :=
    qrFactorPair_snd_isUpperTriangular (Matrix.vecMulVec x x)
  have hQR : Q * R = Matrix.vecMulVec x x :=
    qrFactorPair_mul (Matrix.vecMulVec x x)
  have hcol0 : R 0 0 • (Q *ᵥ Pi.single 0 1) = x 0 • x := by
    have hmul : (Q * R) *ᵥ Pi.single 0 1 = (Matrix.vecMulVec x x) *ᵥ Pi.single 0 1 := by
      rw [hQR]
    rw [← Matrix.mulVec_mulVec] at hmul
    have hR0 : R *ᵥ Pi.single 0 (1 : ℝ) = R 0 0 • Pi.single 0 1 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi; simp
      · have hgt : (0 : Fin n) < i := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
        simp [hi, hR_tri hgt]
    rw [hR0, Matrix.mulVec_smul] at hmul
    have hvec0 : (Matrix.vecMulVec x x) *ᵥ Pi.single 0 (1 : ℝ) = x 0 • x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, mul_comm]
    rwa [hvec0] at hmul
  have hx_eq : x = (R 0 0 / x 0) • (Q *ᵥ Pi.single 0 1) := by
    calc
      x = (x 0)⁻¹ • (x 0 • x) := by rw [inv_smul_smul₀ hx0]
      _ = (x 0)⁻¹ • (R 0 0 • (Q *ᵥ Pi.single 0 1)) := by rw [hcol0]
      _ = (R 0 0 / x 0) • (Q *ᵥ Pi.single 0 1) := by rw [smul_smul, div_eq_inv_mul]
  let c : ℝ := R 0 0 / x 0
  have hQtx : Qᵀ *ᵥ x = c • Pi.single 0 1 := by
    rw [hx_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, orthogonalGroup_transpose_mul_qr hQ,
      Matrix.one_mulVec]
  have hconj : qrIterStep (Matrix.vecMulVec x x) =
      Matrix.diagonal (fun i ↦ if i = 0 then c ^ 2 else 0) := by
    rw [qrIterStep_eq_conj]
    change Qᵀ * Matrix.vecMulVec x x * Q = _
    ext i j
    have hentry : (Qᵀ * Matrix.vecMulVec x x * Q) i j = (Qᵀ *ᵥ x) i * (Qᵀ *ᵥ x) j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
        dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hentry, hQtx]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = 0
      · subst hi0; simp [sq]
      · simp [hi0]
    · by_cases hi0 : i = 0
      · subst hi0
        simp [hij, Ne.symm hij]
      · simp [hij, hi0]
  have htrace : (qrIterStep (Matrix.vecMulVec x x)).trace = ∑ j, x j ^ 2 := by
    rw [← (qrIterStep_orthogonallySimilar (Matrix.vecMulVec x x)).trace_eq]
    simp [Matrix.trace, Matrix.vecMulVec_apply, sq]
  rw [hconj] at htrace ⊢
  have hc2 : c ^ 2 = ∑ j, x j ^ 2 := by
    simpa [Matrix.trace] using htrace
  rw [hc2]

end QRAlgorithm

end Papers.arxiv_2204_00383
