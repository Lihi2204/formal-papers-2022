module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Octavian Puiu, "Brand New
   K-FACs: Speeding up K-FAC with Online Decomposition Updates", arXiv:2210.08494 (v1),
   https://arxiv.org/abs/2210.08494. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MirskyOptimality
public import Papers.arxiv_2210_08494.Preliminaries
public import Mathlib.Analysis.Matrix.Spectrum
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.NumericalAnalysis.LinearAlgebra.IncrementalSVD

/-!
# Light Correction (B-KFAC-C) and Linear-Time Factored Inverse Application

Formalizes Sections 3.4 and 5 of Constantin Octavian Puiu's *Brand New K-FACs: Speeding up K-FAC
with Online Decomposition Updates* (`arXiv:2210.08494v1`):

1. **Column-selection partial inverse (`colIdxInv`)**: partial inverse of an injective index
   selection `colIdx : Fin n_crc ↪ Fin r` without replacement.
2. **Repaired Algorithm 6 (Light Correction) & Footnote 8**: projects `M_k` onto the selected
   `n_crc`-dimensional subspace `Q := U_tilde.submatrix id colIdx`, computes the symmetric EVD
   `U_c * diagonal d_c * U_cᵀ = Qᵀ * M_k * Q`, and updates the selected columns of `U_tilde` to
   `Q * U_c` and eigenvalues to `d_c`. Proves column orthonormality, subspace-addition formula,
   projection matching `Qᵀ * (M_k - M_corr) * Q = 0` (line 482), Footnote 8 Frobenius-error
   Pythagorean decrease, and PSD preservation.
3. **Literal Algorithm 6 line 474 (`literalAlg6U`, `literalAlg6Mat`)**: literal square formula
   `U_new := U_c` omitting left-multiplication by `Q` (refuted in `Errata.lean`).
4. **Algorithm 7 (`bkfaccStep`, `bkfaccMat`)**: conditional light correction step applied when
   `k % T_corct = 0`.
5. **Section 5 & Algorithm 8 (`factoredGrad`, `linearPrecondATranspose`, `linearPrecondG`,
   `linearPrecondStep`)**: linear-time application of damped low-rank K-factor inverses directly
   to factored gradients `G * Aᵀ` (eq. 692, 698) and equivalence with Kronecker preconditioning.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2210_08494

open Matrix
open scoped Kronecker

/-! ### 1. Column Selection Index Map -/

section ColIdxInv

/-- Partial inverse of an injective column selection `colIdx : Fin n_crc ↪ Fin r`, returning
`some t` when `colIdx t = j` and `none` when `j ∉ Set.range colIdx`. -/
def colIdxInv {n_crc r : ℕ} (colIdx : Fin n_crc ↪ Fin r) (j : Fin r) : Option (Fin n_crc) :=
  (List.finRange n_crc).find? (fun t ↦ decide (colIdx t = j))

/-- Definitional expansion of `colIdxInv`. -/
theorem colIdxInv_def {n_crc r : ℕ} (colIdx : Fin n_crc ↪ Fin r) (j : Fin r) :
    colIdxInv colIdx j = (List.finRange n_crc).find? (fun t ↦ decide (colIdx t = j)) := by
  rfl

/-- Characterization of `colIdxInv colIdx j = some t` by `colIdx t = j`. -/
@[simp, grind =]
theorem colIdxInv_eq_some_iff {n_crc r : ℕ} (colIdx : Fin n_crc ↪ Fin r) (j : Fin r)
    (t : Fin n_crc) : colIdxInv colIdx j = some t ↔ colIdx t = j := by
  rw [colIdxInv_def]
  constructor
  · intro h
    have hp := List.find?_some (p := fun s ↦ decide (colIdx s = j)) h
    exact decide_eq_true_eq.mp hp
  · intro h
    cases hfind : (List.finRange n_crc).find? (fun s ↦ decide (colIdx s = j)) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind t (List.mem_finRange t)
      exact absurd (decide_eq_true_eq.mpr h) hnone
    | some t' =>
      have hp := List.find?_some (p := fun s ↦ decide (colIdx s = j)) hfind
      have ht' : colIdx t' = j := decide_eq_true_eq.mp hp
      rw [colIdx.injective (ht'.trans h.symm)]

/-- Applying `colIdxInv colIdx` to `colIdx t` recovers `some t`. -/
@[simp, grind =]
theorem colIdxInv_apply_eq {n_crc r : ℕ} (colIdx : Fin n_crc ↪ Fin r) (t : Fin n_crc) :
    colIdxInv colIdx (colIdx t) = some t :=
  (colIdxInv_eq_some_iff colIdx (colIdx t) t).mpr rfl

/-- `colIdxInv colIdx j = none` if and only if `j` is outside the range of `colIdx`. -/
theorem colIdxInv_eq_none {n_crc r : ℕ} (colIdx : Fin n_crc ↪ Fin r) (j : Fin r) :
    colIdxInv colIdx j = none ↔ ∀ t : Fin n_crc, colIdx t ≠ j := by
  rw [colIdxInv_def, List.find?_eq_none]
  simp only [List.mem_finRange, decide_eq_true_eq, true_implies]

end ColIdxInv

/-! ### 2. Repaired Algorithm 6 (Light Correction) and Algorithm 7 (B-KFAC-C) -/

section LightCorrection

/-- Projected `n_crc × n_crc` submatrix `Qᵀ * M_k * Q` in Algorithm 6 (line 469). -/
def lightCorrectSub {d n_crc : ℕ} (Q : Matrix (Fin d) (Fin n_crc) ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin n_crc) (Fin n_crc) ℝ :=
  Qᵀ * M_k * Q

/-- Definitional expansion of `lightCorrectSub`. -/
theorem lightCorrectSub_def {d n_crc : ℕ} (Q : Matrix (Fin d) (Fin n_crc) ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) :
    lightCorrectSub Q M_k = Qᵀ * M_k * Q := by
  rfl

/-- `lightCorrectSub Q M_k` is symmetric whenever `M_k` is symmetric. -/
theorem lightCorrectSub_isSymm {d n_crc : ℕ} (Q : Matrix (Fin d) (Fin n_crc) ℝ)
    {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.IsSymm) :
    (lightCorrectSub Q M_k).IsSymm := by
  rw [lightCorrectSub_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hMk.eq, Matrix.mul_assoc]

/-- `lightCorrectSub Q M_k` is Hermitian whenever `M_k` is symmetric. -/
theorem lightCorrectSub_isHermitian {d n_crc : ℕ} (Q : Matrix (Fin d) (Fin n_crc) ℝ)
    {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.IsSymm) :
    (lightCorrectSub Q M_k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (lightCorrectSub_isSymm Q hMk)

/-- Repaired Algorithm 6 orthogonal basis factor `lightCorrectU`: replaces columns `colIdx t` by
`(Q * U_c) · t` where `Q := U_tilde.submatrix id colIdx` and `U_c` is the eigenvector matrix of
`Qᵀ * M_k * Q`, keeping columns outside `range colIdx` unchanged. Outside the Hermitian locus it
defaults to `U_tilde`. -/
noncomputable def lightCorrectU {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) (M_k : Matrix (Fin d) (Fin d) ℝ)
    (colIdx : Fin n_crc ↪ Fin r) : Matrix (Fin d) (Fin r) ℝ :=
  let Q := U_tilde.submatrix id colIdx
  if hMS : (lightCorrectSub Q M_k).IsHermitian then
    let U_c : Matrix (Fin n_crc) (Fin n_crc) ℝ :=
      (hMS.eigenvectorUnitary : Matrix (Fin n_crc) (Fin n_crc) ℝ)
    Matrix.of fun i j ↦
      match colIdxInv colIdx j with
      | some t => (Q * U_c) i t
      | none => U_tilde i j
  else
    U_tilde

/-- Definitional expansion of `lightCorrectU`. -/
theorem lightCorrectU_def {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) (M_k : Matrix (Fin d) (Fin d) ℝ)
    (colIdx : Fin n_crc ↪ Fin r) :
    lightCorrectU U_tilde M_k colIdx =
      let Q := U_tilde.submatrix id colIdx
      if hMS : (lightCorrectSub Q M_k).IsHermitian then
        let U_c : Matrix (Fin n_crc) (Fin n_crc) ℝ :=
          (hMS.eigenvectorUnitary : Matrix (Fin n_crc) (Fin n_crc) ℝ)
        Matrix.of fun i j ↦
          match colIdxInv colIdx j with
          | some t => (Q * U_c) i t
          | none => U_tilde i j
      else
        U_tilde := by
  rfl

/-- Evaluation of `lightCorrectU` on a selected column `colIdx t` when `M_k` is symmetric. -/
@[simp, grind =]
theorem lightCorrectU_apply_colIdx {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.IsSymm)
    (colIdx : Fin n_crc ↪ Fin r) (i : Fin d) (t : Fin n_crc) :
    lightCorrectU U_tilde M_k colIdx i (colIdx t) =
      ((U_tilde.submatrix id colIdx) *
        ((lightCorrectSub_isHermitian (U_tilde.submatrix id colIdx) hMk).eigenvectorUnitary :
          Matrix (Fin n_crc) (Fin n_crc) ℝ)) i t := by
  rw [lightCorrectU_def]
  dsimp only
  split_ifs with hMS
  · simp
  · exact False.elim (hMS (lightCorrectSub_isHermitian (U_tilde.submatrix id colIdx) hMk))

/-- Evaluation of `lightCorrectU` on an unselected column `j ∉ Set.range colIdx`. -/
theorem lightCorrectU_apply_of_not_mem {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) (M_k : Matrix (Fin d) (Fin d) ℝ)
    (colIdx : Fin n_crc ↪ Fin r) (i : Fin d) {j : Fin r}
    (hj : ∀ t : Fin n_crc, colIdx t ≠ j) :
    lightCorrectU U_tilde M_k colIdx i j = U_tilde i j := by
  rw [lightCorrectU_def]
  dsimp only
  split_ifs with hMS
  · simp [(colIdxInv_eq_none colIdx j).mpr hj]
  · rfl

/-- Repaired Algorithm 6 eigenvalue vector `lightCorrectDiag`: replaces entries `colIdx t` by the
eigenvalues of `Qᵀ * M_k * Q`, keeping entries outside `range colIdx` equal to `d_tilde`. -/
noncomputable def lightCorrectDiag {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) (d_tilde : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) : Fin r → ℝ :=
  let Q := U_tilde.submatrix id colIdx
  if hMS : (lightCorrectSub Q M_k).IsHermitian then
    fun j ↦
      match colIdxInv colIdx j with
      | some t => hMS.eigenvalues t
      | none => d_tilde j
  else
    d_tilde

/-- Definitional expansion of `lightCorrectDiag`. -/
theorem lightCorrectDiag_def {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) (d_tilde : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    lightCorrectDiag U_tilde d_tilde M_k colIdx =
      let Q := U_tilde.submatrix id colIdx
      if hMS : (lightCorrectSub Q M_k).IsHermitian then
        fun j ↦
          match colIdxInv colIdx j with
          | some t => hMS.eigenvalues t
          | none => d_tilde j
      else
        d_tilde := by
  rfl

/-- Evaluation of `lightCorrectDiag` at a selected index `colIdx t` when `M_k` is symmetric. -/
@[simp, grind =]
theorem lightCorrectDiag_apply_colIdx {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) (d_tilde : Fin r → ℝ)
    {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.IsSymm)
    (colIdx : Fin n_crc ↪ Fin r) (t : Fin n_crc) :
    lightCorrectDiag U_tilde d_tilde M_k colIdx (colIdx t) =
      (lightCorrectSub_isHermitian (U_tilde.submatrix id colIdx) hMk).eigenvalues t := by
  rw [lightCorrectDiag_def]
  dsimp only
  split_ifs with hMS
  · simp
  · exact False.elim (hMS (lightCorrectSub_isHermitian (U_tilde.submatrix id colIdx) hMk))

/-- Evaluation of `lightCorrectDiag` at an unselected index `j ∉ Set.range colIdx`. -/
theorem lightCorrectDiag_apply_of_not_mem {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) (d_tilde : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) {j : Fin r}
    (hj : ∀ t : Fin n_crc, colIdx t ≠ j) :
    lightCorrectDiag U_tilde d_tilde M_k colIdx j = d_tilde j := by
  rw [lightCorrectDiag_def]
  dsimp only
  split_ifs with hMS
  · simp [(colIdxInv_eq_none colIdx j).mpr hj]
  · rfl

/-- Repaired Algorithm 6 reconstructed rank-`r` matrix `U_corr * diagonal d_corr * U_corrᵀ`. -/
noncomputable def lightCorrectMat {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) (d_tilde : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) : Matrix (Fin d) (Fin d) ℝ :=
  lightCorrectU U_tilde M_k colIdx *
    Matrix.diagonal (lightCorrectDiag U_tilde d_tilde M_k colIdx) *
    (lightCorrectU U_tilde M_k colIdx)ᵀ

/-- Definitional expansion of `lightCorrectMat`. -/
theorem lightCorrectMat_def {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) (d_tilde : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    lightCorrectMat U_tilde d_tilde M_k colIdx =
      lightCorrectU U_tilde M_k colIdx *
        Matrix.diagonal (lightCorrectDiag U_tilde d_tilde M_k colIdx) *
        (lightCorrectU U_tilde M_k colIdx)ᵀ := by
  rfl

private lemma unitary_transpose_mul_self {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have hstar : (star (U : Matrix (Fin n) (Fin n) ℝ)) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  simpa only [Unitary.coe_star, hstar] using Unitary.coe_star_mul_self U

private lemma spectral_theorem_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = A := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
  have hdiag : RCLike.ofReal ∘ hA.eigenvalues = hA.eigenvalues := rfl
  rw [hdiag] at hspec
  exact hspec.symm

/-- Repaired Algorithm 6 preserves orthonormal columns whenever `U_tilde.IsOrthonormalCols`. -/
theorem lightCorrectU_isOrthonormalCols {d r n_crc : ℕ}
    {U_tilde : Matrix (Fin d) (Fin r) ℝ} (hU : U_tilde.IsOrthonormalCols)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    (lightCorrectU U_tilde M_k colIdx).IsOrthonormalCols := by
  rw [lightCorrectU_def]
  dsimp only
  split_ifs with hMS
  · set Q : Matrix (Fin d) (Fin n_crc) ℝ := U_tilde.submatrix id colIdx
    set U_c : Matrix (Fin n_crc) (Fin n_crc) ℝ :=
      (hMS.eigenvectorUnitary : Matrix (Fin n_crc) (Fin n_crc) ℝ)
    have hQ : Q.IsOrthonormalCols := hU.submatrix_cols colIdx.injective
    have hQUc : (Q * U_c).IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Qᵀ, Matrix.isOrthonormalCols_iff.mp hQ, Matrix.one_mul,
        unitary_transpose_mul_self hMS.eigenvectorUnitary]
    have hU' : U_tildeᵀ * U_tilde = 1 := Matrix.isOrthonormalCols_iff.mp hU
    rw [Matrix.isOrthonormalCols_iff]
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    cases h1 : colIdxInv colIdx j₁ with
    | some t₁ =>
      have hj₁ : colIdx t₁ = j₁ := (colIdxInv_eq_some_iff colIdx j₁ t₁).mp h1
      cases h2 : colIdxInv colIdx j₂ with
      | some t₂ =>
        have hj₂ : colIdx t₂ = j₂ := (colIdxInv_eq_some_iff colIdx j₂ t₂).mp h2
        have hsum : ∑ i : Fin d, (Q * U_c) i t₁ * (Q * U_c) i t₂ =
            ((Q * U_c)ᵀ * (Q * U_c)) t₁ t₂ := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]
        simp only [Matrix.transpose_apply, Matrix.of_apply, h1, h2]
        rw [hsum, Matrix.isOrthonormalCols_iff.mp hQUc, Matrix.one_apply]
        by_cases ht : t₁ = t₂
        · subst ht; simp [← hj₁, ← hj₂]
        · have hne : j₁ ≠ j₂ := fun h ↦ ht (colIdx.injective (hj₁.trans (h.trans hj₂.symm)))
          simp [ht, hne]
      | none =>
        have hnot₂ : ∀ t : Fin n_crc, colIdx t ≠ j₂ := (colIdxInv_eq_none colIdx j₂).mp h2
        have hne : j₁ ≠ j₂ := fun h ↦ hnot₂ t₁ (hj₁.trans h)
        simp only [Matrix.transpose_apply, Matrix.of_apply, h1, h2,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
        have hcol : ∀ i : Fin d, (Q * U_c) i t₁ * U_tilde i j₂ =
            ∑ s : Fin n_crc, U_c s t₁ * (U_tilde i (colIdx s) * U_tilde i j₂) := fun i ↦ by
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [Q]
          rw [Matrix.submatrix_apply, id_eq]
          ring
        rw [Finset.sum_congr rfl fun i _ ↦ hcol i, Finset.sum_comm]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [← Finset.mul_sum]
        have hent : ∑ i : Fin d, U_tilde i (colIdx s) * U_tilde i j₂ =
            (U_tildeᵀ * U_tilde) (colIdx s) j₂ := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]
        rw [hent, hU', Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot₂ s h)),
          mul_zero]
    | none =>
      have hnot₁ : ∀ t : Fin n_crc, colIdx t ≠ j₁ := (colIdxInv_eq_none colIdx j₁).mp h1
      cases h2 : colIdxInv colIdx j₂ with
      | some t₂ =>
        have hj₂ : colIdx t₂ = j₂ := (colIdxInv_eq_some_iff colIdx j₂ t₂).mp h2
        have hne : j₁ ≠ j₂ := fun h ↦ hnot₁ t₂ (hj₂.trans h.symm)
        simp only [Matrix.transpose_apply, Matrix.of_apply, h1, h2,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
        have hcol : ∀ i : Fin d, U_tilde i j₁ * (Q * U_c) i t₂ =
            ∑ s : Fin n_crc, U_c s t₂ * (U_tilde i j₁ * U_tilde i (colIdx s)) := fun i ↦ by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [Q]
          rw [Matrix.submatrix_apply, id_eq]
          ring
        rw [Finset.sum_congr rfl fun i _ ↦ hcol i, Finset.sum_comm]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [← Finset.mul_sum]
        have hent : ∑ i : Fin d, U_tilde i j₁ * U_tilde i (colIdx s) =
            (U_tildeᵀ * U_tilde) j₁ (colIdx s) := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]
        rw [hent, hU', Matrix.one_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim ((hnot₁ s).symm h)), mul_zero]
      | none =>
        simp only [Matrix.transpose_apply, Matrix.of_apply, h1, h2]
        have hent : ∑ i : Fin d, U_tilde i j₁ * U_tilde i j₂ =
            (U_tildeᵀ * U_tilde) j₁ j₂ := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]
        rw [hent, hU', Matrix.one_apply]
  · exact hU

private lemma mul_diagonal_mul_transpose_apply {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (s : Fin r → ℝ) (i j : Fin d) :
    (U * Matrix.diagonal s * Uᵀ) i j = ∑ k : Fin r, U i k * s k * U j k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

private lemma submatrix_transpose_mul_diagonal_mul_transpose_submatrix {d r n_crc : ℕ}
    {U_tilde : Matrix (Fin d) (Fin r) ℝ} (hU : U_tilde.IsOrthonormalCols)
    (d_tilde : Fin r → ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    let Q := U_tilde.submatrix id colIdx
    Qᵀ * (U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ) * Q =
      Matrix.diagonal (d_tilde ∘ colIdx) := by
  intro Q
  have hU' : U_tildeᵀ * U_tilde = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hQU : ∀ (t : Fin n_crc) (k : Fin r), (Qᵀ * U_tilde) t k =
      if colIdx t = k then 1 else 0 := fun t k ↦ by
    have hent := congrFun (congrFun hU' (colIdx t)) k
    simpa only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] using hent
  have hUQ : ∀ (k : Fin r) (t : Fin n_crc), (U_tildeᵀ * Q) k t =
      if k = colIdx t then 1 else 0 := fun k t ↦ by
    have hent := congrFun (congrFun hU' k) (colIdx t)
    simpa only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] using hent
  have hassoc : Qᵀ * (U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ) * Q =
      (Qᵀ * U_tilde) * Matrix.diagonal d_tilde * (U_tildeᵀ * Q) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  ext t₁ t₂
  rw [Matrix.mul_apply]
  have hleft : ∀ k : Fin r, ((Qᵀ * U_tilde) * Matrix.diagonal d_tilde) t₁ k =
      (if colIdx t₁ = k then 1 else 0) * d_tilde k := fun k ↦ by
    rw [Matrix.mul_diagonal, hQU]
  simp_rw [hleft, hUQ]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.diagonal_apply, Function.comp_apply]
  by_cases ht : t₁ = t₂
  · subst ht; simp
  · have hne : colIdx t₁ ≠ colIdx t₂ := fun h ↦ ht (colIdx.injective h)
    simp [ht, hne]

/-- Exact subspace-update decomposition of `lightCorrectMat`: correcting columns `colIdx` adds
the orthogonal projection `Q * (Qᵀ * (M_k - M_tilde) * Q) * Qᵀ` onto `Q := U_tilde.submatrix id
colIdx`. -/
theorem lightCorrectMat_eq_add_subspace {d r n_crc : ℕ}
    {U_tilde : Matrix (Fin d) (Fin r) ℝ} (hU : U_tilde.IsOrthonormalCols)
    (d_tilde : Fin r → ℝ) {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.IsSymm)
    (colIdx : Fin n_crc ↪ Fin r) :
    let Q := U_tilde.submatrix id colIdx
    let M_tilde := U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ
    lightCorrectMat U_tilde d_tilde M_k colIdx =
      M_tilde + Q * (Qᵀ * (M_k - M_tilde) * Q) * Qᵀ := by
  intro Q M_tilde
  set hMS : (lightCorrectSub Q M_k).IsHermitian := lightCorrectSub_isHermitian Q hMk
  set U_c : Matrix (Fin n_crc) (Fin n_crc) ℝ :=
    (hMS.eigenvectorUnitary : Matrix (Fin n_crc) (Fin n_crc) ℝ)
  set S : Finset (Fin r) := Finset.univ.image colIdx
  have hS_iff : ∀ k : Fin r, k ∈ S ↔ ∃ t : Fin n_crc, colIdx t = k := fun k ↦ by
    simp [S]
  have hS_compl : ∀ k ∈ Sᶜ, ∀ t : Fin n_crc, colIdx t ≠ k := fun k hk t ht ↦ by
    dsimp only [S] at hk
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
    exact hk t ht
  have hcorr_part :
      lightCorrectMat U_tilde d_tilde M_k colIdx =
        Q * (Qᵀ * M_k * Q) * Qᵀ +
          ∑ k ∈ Sᶜ, (Matrix.of fun i j ↦ U_tilde i k * d_tilde k * U_tilde j k) := by
    ext i j
    rw [Matrix.add_apply, Matrix.sum_apply, lightCorrectMat_def,
      mul_diagonal_mul_transpose_apply, ← Finset.sum_compl_add_sum S]
    have hSsum :
        (∑ k ∈ S, lightCorrectU U_tilde M_k colIdx i k *
          lightCorrectDiag U_tilde d_tilde M_k colIdx k *
          lightCorrectU U_tilde M_k colIdx j k) = (Q * (Qᵀ * M_k * Q) * Qᵀ) i j := by
      rw [Finset.sum_image (fun a _ b _ h ↦ colIdx.injective h)]
      have hterm : ∀ t : Fin n_crc,
          lightCorrectU U_tilde M_k colIdx i (colIdx t) *
            lightCorrectDiag U_tilde d_tilde M_k colIdx (colIdx t) *
            lightCorrectU U_tilde M_k colIdx j (colIdx t) =
            (Q * U_c) i t * hMS.eigenvalues t * (Q * U_c) j t := fun t ↦ by
        rw [lightCorrectU_apply_colIdx U_tilde hMk colIdx i t,
          lightCorrectU_apply_colIdx U_tilde hMk colIdx j t,
          lightCorrectDiag_apply_colIdx U_tilde d_tilde hMk colIdx t]
      simp_rw [hterm, ← mul_diagonal_mul_transpose_apply (Q * U_c) hMS.eigenvalues i j]
      have hspec := spectral_theorem_real hMS
      have hmat : (Q * U_c) * Matrix.diagonal hMS.eigenvalues * (Q * U_c)ᵀ =
          Q * (Qᵀ * M_k * Q) * Qᵀ := by
        calc
          (Q * U_c) * Matrix.diagonal hMS.eigenvalues * (Q * U_c)ᵀ
              = Q * (U_c * Matrix.diagonal hMS.eigenvalues * U_cᵀ) * Qᵀ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = Q * (Qᵀ * M_k * Q) * Qᵀ := by rw [hspec, lightCorrectSub_def]
      rw [hmat]
    have hScsum :
        (∑ k ∈ Sᶜ, lightCorrectU U_tilde M_k colIdx i k *
          lightCorrectDiag U_tilde d_tilde M_k colIdx k *
          lightCorrectU U_tilde M_k colIdx j k) =
          ∑ k ∈ Sᶜ, U_tilde i k * d_tilde k * U_tilde j k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnot := hS_compl k hk
      rw [lightCorrectU_apply_of_not_mem U_tilde M_k colIdx i hnot,
        lightCorrectU_apply_of_not_mem U_tilde M_k colIdx j hnot,
        lightCorrectDiag_apply_of_not_mem U_tilde d_tilde M_k colIdx hnot]
    rw [hSsum, hScsum]
    simp only [Matrix.of_apply]
    ring
  have htilde_part :
      M_tilde =
        Q * (Qᵀ * M_tilde * Q) * Qᵀ +
          ∑ k ∈ Sᶜ, (Matrix.of fun i j ↦ U_tilde i k * d_tilde k * U_tilde j k) := by
    ext i j
    rw [Matrix.add_apply, Matrix.sum_apply, show M_tilde = U_tilde * Matrix.diagonal d_tilde *
      U_tildeᵀ from rfl, mul_diagonal_mul_transpose_apply, ← Finset.sum_compl_add_sum S,
      submatrix_transpose_mul_diagonal_mul_transpose_submatrix hU d_tilde colIdx]
    have hSsum :
        (∑ k ∈ S, U_tilde i k * d_tilde k * U_tilde j k) =
          (Q * Matrix.diagonal (d_tilde ∘ colIdx) * Qᵀ) i j := by
      rw [Finset.sum_image (fun a _ b _ h ↦ colIdx.injective h),
        mul_diagonal_mul_transpose_apply]
      rfl
    rw [hSsum]
    simp only [Matrix.of_apply]
    ring
  have hQdiff : Q * (Qᵀ * M_k * Q) * Qᵀ =
      Q * (Qᵀ * M_tilde * Q) * Qᵀ + Q * (Qᵀ * (M_k - M_tilde) * Q) * Qᵀ := by
    have hs : M_k = M_tilde + (M_k - M_tilde) := (add_sub_cancel M_tilde M_k).symm
    conv_lhs => rw [hs]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  rw [hcorr_part, hQdiff]
  conv_rhs => arg 1; rw [htilde_part]
  abel

/-- Projection-matching identity (`line 482`): the corrected residual vanishes on the `Q`
subspace, `Qᵀ * (M_k - lightCorrectMat U_tilde d_tilde M_k colIdx) * Q = 0`. -/
theorem lightCorrectMat_proj_eq {d r n_crc : ℕ}
    {U_tilde : Matrix (Fin d) (Fin r) ℝ} (hU : U_tilde.IsOrthonormalCols)
    (d_tilde : Fin r → ℝ) {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.IsSymm)
    (colIdx : Fin n_crc ↪ Fin r) :
    let Q := U_tilde.submatrix id colIdx
    Qᵀ * (M_k - lightCorrectMat U_tilde d_tilde M_k colIdx) * Q = 0 := by
  intro Q
  have hQ : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp (hU.submatrix_cols colIdx.injective)
  rw [lightCorrectMat_eq_add_subspace hU d_tilde hMk colIdx]
  set E := M_k - U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ
  have hsub : M_k - (U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ + Q * (Qᵀ * E * Q) * Qᵀ) =
      E - Q * (Qᵀ * E * Q) * Qᵀ := by
    simp only [E]; abel
  rw [hsub, Matrix.mul_sub, Matrix.sub_mul]
  have hterm : Qᵀ * (Q * (Qᵀ * E * Q) * Qᵀ) * Q = Qᵀ * E * Q := by
    calc
      Qᵀ * (Q * (Qᵀ * E * Q) * Qᵀ) * Q
          = (Qᵀ * Q) * (Qᵀ * E * Q) * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * E * Q := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
  rw [hterm, sub_self]

open scoped Matrix.Norms.Frobenius in
/-- Footnote 8 Frobenius Pythagorean identity: light correction strictly decreases the squared
Frobenius error by `‖Qᵀ * (M_k - M_tilde) * Q‖ ^ 2`. -/
theorem lightCorrectMat_frobenius_sq_eq {d r n_crc : ℕ}
    {U_tilde : Matrix (Fin d) (Fin r) ℝ} (hU : U_tilde.IsOrthonormalCols)
    (d_tilde : Fin r → ℝ) {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.IsSymm)
    (colIdx : Fin n_crc ↪ Fin r) :
    let Q := U_tilde.submatrix id colIdx
    ‖M_k - U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ‖ ^ 2 =
      ‖M_k - lightCorrectMat U_tilde d_tilde M_k colIdx‖ ^ 2 +
        ‖Qᵀ * (M_k - U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ) * Q‖ ^ 2 := by
  intro Q
  have hQ : Q.IsOrthonormalCols := hU.submatrix_cols colIdx.injective
  obtain ⟨Q_perp, _, hQQp, hpart⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hQ
  have hQpQ : Q_perpᵀ * Q = 0 := by
    calc
      Q_perpᵀ * Q = Q_perpᵀ * Qᵀᵀ := by rw [Matrix.transpose_transpose]
      _ = (Qᵀ * Q_perp)ᵀ := by rw [← Matrix.transpose_mul]
      _ = 0 := by rw [hQQp, Matrix.transpose_zero]
  set E_pre := M_k - U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ
  set E_post := M_k - lightCorrectMat U_tilde d_tilde M_k colIdx
  have hE_diff : E_post = E_pre - Q * (Qᵀ * E_pre * Q) * Qᵀ := by
    simp only [E_post, E_pre, lightCorrectMat_eq_add_subspace hU d_tilde hMk colIdx]
    abel
  have hblk_pre := Matrix.frobenius_norm_sq_orth_block Q Q_perp hpart E_pre
  have hblk_post := Matrix.frobenius_norm_sq_orth_block Q Q_perp hpart E_post
  have h1 : Qᵀ * E_post * Q = 0 := lightCorrectMat_proj_eq hU d_tilde hMk colIdx
  have h2 : Q_perpᵀ * E_post * Q = Q_perpᵀ * E_pre * Q := by
    rw [hE_diff, Matrix.mul_sub, Matrix.sub_mul,
      show Q_perpᵀ * (Q * (Qᵀ * E_pre * Q) * Qᵀ) * Q =
        (Q_perpᵀ * Q) * ((Qᵀ * E_pre * Q) * (Qᵀ * Q)) from by simp only [Matrix.mul_assoc],
      hQpQ, Matrix.zero_mul, sub_zero]
  have h3 : Qᵀ * E_post * Q_perp = Qᵀ * E_pre * Q_perp := by
    rw [hE_diff, Matrix.mul_sub, Matrix.sub_mul,
      show Qᵀ * (Q * (Qᵀ * E_pre * Q) * Qᵀ) * Q_perp =
        (Qᵀ * Q * (Qᵀ * E_pre * Q)) * (Qᵀ * Q_perp) from by simp only [Matrix.mul_assoc],
      hQQp, Matrix.mul_zero, sub_zero]
  have h4 : Q_perpᵀ * E_post * Q_perp = Q_perpᵀ * E_pre * Q_perp := by
    rw [hE_diff, Matrix.mul_sub, Matrix.sub_mul,
      show Q_perpᵀ * (Q * (Qᵀ * E_pre * Q) * Qᵀ) * Q_perp =
        (Q_perpᵀ * Q) * ((Qᵀ * E_pre * Q) * Qᵀ * Q_perp) from by simp only [Matrix.mul_assoc],
      hQpQ, Matrix.zero_mul, sub_zero]
  rw [h1, h2, h3, h4, norm_zero, zero_pow two_ne_zero, zero_add] at hblk_post
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Footnote 8 Frobenius-error non-increase: light correction cannot increase the Frobenius
approximation error `‖M_k - M_tilde‖`. -/
theorem lightCorrectMat_frobenius_norm_le {d r n_crc : ℕ}
    {U_tilde : Matrix (Fin d) (Fin r) ℝ} (hU : U_tilde.IsOrthonormalCols)
    (d_tilde : Fin r → ℝ) {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.IsSymm)
    (colIdx : Fin n_crc ↪ Fin r) :
    ‖M_k - lightCorrectMat U_tilde d_tilde M_k colIdx‖ ≤
      ‖M_k - U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ‖ := by
  have hsq := lightCorrectMat_frobenius_sq_eq hU d_tilde hMk colIdx
  have hle : ‖M_k - lightCorrectMat U_tilde d_tilde M_k colIdx‖ ^ 2 ≤
      ‖M_k - U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ‖ ^ 2 := by
    rw [hsq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hle

private lemma posSemidef_mul_diagonal_mul_transpose_of_nonneg {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) {w : Fin r → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (U * Matrix.diagonal w * Uᵀ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · have hquad : star x ⬝ᵥ ((U * Matrix.diagonal w * Uᵀ) *ᵥ x) =
        ∑ k : Fin r, w k * ((Uᵀ *ᵥ x) k) ^ 2 := by
      rw [star_trivial, dotProduct]
      simp only [Matrix.mulVec, dotProduct, mul_diagonal_mul_transpose_apply,
        Matrix.transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hi : ∀ i : Fin d, (∑ j : Fin d, x i * (U i k * w k * U j k * x j)) =
          (U i k * x i) * (w k * ∑ j : Fin d, U j k * x j) := fun i ↦ by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hi, ← Finset.sum_mul]
      ring
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)

/-- Light correction preserves positive semidefiniteness whenever `M_k.PosSemidef` and
`∀ j, 0 ≤ d_tilde j`. -/
theorem lightCorrectMat_posSemidef {d r n_crc : ℕ}
    (U_tilde : Matrix (Fin d) (Fin r) ℝ) {d_tilde : Fin r → ℝ} (hd : ∀ j, 0 ≤ d_tilde j)
    {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.PosSemidef)
    (colIdx : Fin n_crc ↪ Fin r) :
    (lightCorrectMat U_tilde d_tilde M_k colIdx).PosSemidef := by
  set Q := U_tilde.submatrix id colIdx
  have hMk_symm : M_k.IsSymm := hMk.isHermitian
  have hMS_psd : (lightCorrectSub Q M_k).PosSemidef := by
    rw [lightCorrectSub_def]
    have hQT : Qᵀ = Qᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial Q).symm
    rw [hQT]
    exact hMk.conjTranspose_mul_mul_same Q
  have hd_corr : ∀ j : Fin r, 0 ≤ lightCorrectDiag U_tilde d_tilde M_k colIdx j := by
    intro j
    cases hj : colIdxInv colIdx j with
    | some t =>
      have hjt : colIdx t = j := (colIdxInv_eq_some_iff colIdx j t).mp hj
      rw [← hjt, lightCorrectDiag_apply_colIdx U_tilde d_tilde hMk_symm colIdx t]
      set hMS := lightCorrectSub_isHermitian Q hMk_symm
      rw [hMS.eigenvalues_eq t, RCLike.re_to_real]
      exact hMS_psd.dotProduct_mulVec_nonneg (hMS.eigenvectorBasis t)
    | none =>
      have hnot : ∀ t : Fin n_crc, colIdx t ≠ j := (colIdxInv_eq_none colIdx j).mp hj
      rw [lightCorrectDiag_apply_of_not_mem U_tilde d_tilde M_k colIdx hnot]
      exact hd j
  rw [lightCorrectMat_def]
  exact posSemidef_mul_diagonal_mul_transpose_of_nonneg (lightCorrectU U_tilde M_k colIdx) hd_corr

/-- Literal square boundary case (`d = r = n_crc`, `colIdx = id`) of Algorithm 6 line 474: sets
`U_new := U_c` instead of `Q * U_c`, omitting left-multiplication by `Q = U_tilde`. Refuted in
`Papers.arxiv-2210.08494.Errata`. -/
noncomputable def literalAlg6U {d : ℕ} (U_tilde : Matrix (Fin d) (Fin d) ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  if hMS : (lightCorrectSub U_tilde M_k).IsHermitian then
    (hMS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  else
    U_tilde

/-- Definitional expansion of `literalAlg6U`. -/
theorem literalAlg6U_def {d : ℕ} (U_tilde : Matrix (Fin d) (Fin d) ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) :
    literalAlg6U U_tilde M_k =
      if hMS : (lightCorrectSub U_tilde M_k).IsHermitian then
        (hMS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
      else
        U_tilde := by
  rfl

/-- Eigenvalue diagonal vector of the literal square Algorithm 6 line 474 formula. -/
noncomputable def literalAlg6Diag {d : ℕ} (U_tilde : Matrix (Fin d) (Fin d) ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  if hMS : (lightCorrectSub U_tilde M_k).IsHermitian then
    hMS.eigenvalues
  else
    fun _ ↦ 0

/-- Definitional expansion of `literalAlg6Diag`. -/
theorem literalAlg6Diag_def {d : ℕ} (U_tilde : Matrix (Fin d) (Fin d) ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) :
    literalAlg6Diag U_tilde M_k =
      if hMS : (lightCorrectSub U_tilde M_k).IsHermitian then
        hMS.eigenvalues
      else
        fun _ ↦ 0 := by
  rfl

/-- Reconstructed matrix `U_c * diagonal d_c * U_cᵀ` of literal Algorithm 6 line 474 in the
square boundary case `d = r = n_crc` (`colIdx = id`). Omitting left-multiplication by `Q` causes
`literalAlg6Mat` to reconstruct `U_tildeᵀ * M_k * U_tilde` instead of `Q * (Qᵀ * M_k * Q) * Qᵀ`
(see `Errata.lean` for an explicit `Fin 2` counterexample). -/
noncomputable def literalAlg6Mat {d : ℕ} (U_tilde : Matrix (Fin d) (Fin d) ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  literalAlg6U U_tilde M_k * Matrix.diagonal (literalAlg6Diag U_tilde M_k) *
    (literalAlg6U U_tilde M_k)ᵀ

/-- Definitional expansion of `literalAlg6Mat`. -/
theorem literalAlg6Mat_def {d : ℕ} (U_tilde : Matrix (Fin d) (Fin d) ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) :
    literalAlg6Mat U_tilde M_k =
      literalAlg6U U_tilde M_k * Matrix.diagonal (literalAlg6Diag U_tilde M_k) *
        (literalAlg6U U_tilde M_k)ᵀ := by
  rfl

/-- When `M_k` is symmetric, literal Algorithm 6 line 474 reconstructs `U_tildeᵀ * M_k * U_tilde`.
-/
theorem literalAlg6Mat_eq_sub {d : ℕ} (U_tilde : Matrix (Fin d) (Fin d) ℝ)
    {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.IsSymm) :
    literalAlg6Mat U_tilde M_k = U_tildeᵀ * M_k * U_tilde := by
  have hMS := lightCorrectSub_isHermitian U_tilde hMk
  rw [literalAlg6Mat_def, literalAlg6U_def, literalAlg6Diag_def]
  split_ifs
  simpa only [lightCorrectSub_def] using spectral_theorem_real hMS

/-- Algorithm 7 (`B-KFAC-C`) conditional step wrapper: given the post-B-update representation
`(U_b, d_b)` at step `k`, applies repaired Algorithm 6 (`lightCorrectU`, `lightCorrectDiag`) when
`k % T_corct = 0`, and leaves `(U_b, d_b)` unchanged otherwise. -/
noncomputable def bkfaccStep {d r n_crc : ℕ} (k T_corct : ℕ)
    (U_b : Matrix (Fin d) (Fin r) ℝ) (d_b : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    Matrix (Fin d) (Fin r) ℝ × (Fin r → ℝ) :=
  if k % T_corct = 0 then
    (lightCorrectU U_b M_k colIdx, lightCorrectDiag U_b d_b M_k colIdx)
  else
    (U_b, d_b)

/-- Definitional expansion of `bkfaccStep`. -/
theorem bkfaccStep_def {d r n_crc : ℕ} (k T_corct : ℕ)
    (U_b : Matrix (Fin d) (Fin r) ℝ) (d_b : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    bkfaccStep k T_corct U_b d_b M_k colIdx =
      if k % T_corct = 0 then
        (lightCorrectU U_b M_k colIdx, lightCorrectDiag U_b d_b M_k colIdx)
      else
        (U_b, d_b) := by
  rfl

/-- Evaluation of `bkfaccStep` on a correction iteration `k % T_corct = 0`. -/
@[simp, grind =]
theorem bkfaccStep_pos {d r n_crc : ℕ} {k T_corct : ℕ} (hk : k % T_corct = 0)
    (U_b : Matrix (Fin d) (Fin r) ℝ) (d_b : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    bkfaccStep k T_corct U_b d_b M_k colIdx =
      (lightCorrectU U_b M_k colIdx, lightCorrectDiag U_b d_b M_k colIdx) := by
  rw [bkfaccStep_def, ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hk))]

/-- Evaluation of `bkfaccStep` on a non-correction iteration `k % T_corct ≠ 0`. -/
@[simp, grind =]
theorem bkfaccStep_neg {d r n_crc : ℕ} {k T_corct : ℕ} (hk : k % T_corct ≠ 0)
    (U_b : Matrix (Fin d) (Fin r) ℝ) (d_b : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    bkfaccStep k T_corct U_b d_b M_k colIdx = (U_b, d_b) := by
  rw [bkfaccStep_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h))]

/-- Reconstructed matrix `U_out * diagonal d_out * U_outᵀ` produced by `bkfaccStep`. -/
noncomputable def bkfaccMat {d r n_crc : ℕ} (k T_corct : ℕ)
    (U_b : Matrix (Fin d) (Fin r) ℝ) (d_b : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    Matrix (Fin d) (Fin d) ℝ :=
  let res := bkfaccStep k T_corct U_b d_b M_k colIdx
  res.1 * Matrix.diagonal res.2 * res.1ᵀ

/-- Definitional expansion of `bkfaccMat`. -/
theorem bkfaccMat_def {d r n_crc : ℕ} (k T_corct : ℕ)
    (U_b : Matrix (Fin d) (Fin r) ℝ) (d_b : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    bkfaccMat k T_corct U_b d_b M_k colIdx =
      let res := bkfaccStep k T_corct U_b d_b M_k colIdx
      res.1 * Matrix.diagonal res.2 * res.1ᵀ := by
  rfl

/-- `bkfaccStep` preserves orthonormal columns whenever `U_b.IsOrthonormalCols`. -/
theorem bkfaccStep_isOrthonormalCols {d r n_crc : ℕ} (k T_corct : ℕ)
    {U_b : Matrix (Fin d) (Fin r) ℝ} (hU : U_b.IsOrthonormalCols) (d_b : Fin r → ℝ)
    (M_k : Matrix (Fin d) (Fin d) ℝ) (colIdx : Fin n_crc ↪ Fin r) :
    (bkfaccStep k T_corct U_b d_b M_k colIdx).1.IsOrthonormalCols := by
  rw [bkfaccStep_def]
  split_ifs
  · exact lightCorrectU_isOrthonormalCols hU M_k colIdx
  · exact hU

/-- `bkfaccMat` preserves positive semidefiniteness when `M_k.PosSemidef` and `∀ j, 0 ≤ d_b j`.
-/
theorem bkfaccMat_posSemidef {d r n_crc : ℕ} (k T_corct : ℕ)
    (U_b : Matrix (Fin d) (Fin r) ℝ) {d_b : Fin r → ℝ} (hd : ∀ j, 0 ≤ d_b j)
    {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.PosSemidef) (colIdx : Fin n_crc ↪ Fin r) :
    (bkfaccMat k T_corct U_b d_b M_k colIdx).PosSemidef := by
  rw [bkfaccMat_def]
  by_cases hk : k % T_corct = 0
  · rw [bkfaccStep_pos hk]
    exact lightCorrectMat_posSemidef U_b hd hMk colIdx
  · rw [bkfaccStep_neg hk]
    exact posSemidef_mul_diagonal_mul_transpose_of_nonneg U_b hd

open scoped Matrix.Norms.Frobenius in
/-- `bkfaccMat` never increases the Frobenius error relative to `(U_b, d_b)`. -/
theorem bkfaccMat_frobenius_norm_le {d r n_crc : ℕ} (k T_corct : ℕ)
    {U_b : Matrix (Fin d) (Fin r) ℝ} (hU : U_b.IsOrthonormalCols) (d_b : Fin r → ℝ)
    {M_k : Matrix (Fin d) (Fin d) ℝ} (hMk : M_k.IsSymm) (colIdx : Fin n_crc ↪ Fin r) :
    ‖M_k - bkfaccMat k T_corct U_b d_b M_k colIdx‖ ≤
      ‖M_k - U_b * Matrix.diagonal d_b * U_bᵀ‖ := by
  rw [bkfaccMat_def]
  by_cases hk : k % T_corct = 0
  · rw [bkfaccStep_pos hk]
    exact lightCorrectMat_frobenius_norm_le hU d_b hMk colIdx
  · rw [bkfaccStep_neg hk]

end LightCorrection

/-! ### 3. Section 5 and Algorithm 8: Linear-Time Factored Inverse Application -/

section LinearInverseApplication

/-
Quiet source note (Section 5, lines 694, 696, and 727 of `B_KFAC_arxiv_V2.tex`):
line 694 writes `G ∈ ℝ^{d_A × n_M}` for `A ∈ ℝ^{d_A × n_M}`, and lines 696 and 727 write the
B-update applicability condition as `n_M < n_BS + d_M` where Section 2.3/3.1 has `r + n_M < d_M`.
All algebraic identities in eq. (692), eq. (698), and Algorithm 8 hold for arbitrary dimensions
`dA, dG, nM, rA, rG : ℕ`.
-/

/-- Matrix-form factored layer gradient `Mat(g_k) = G * Aᵀ` (Section 5, eq. 692). -/
def factoredGrad {dG dA nM : ℕ} (G : Matrix (Fin dG) (Fin nM) ℝ)
    (A : Matrix (Fin dA) (Fin nM) ℝ) : Matrix (Fin dG) (Fin dA) ℝ :=
  G * Aᵀ

/-- Definitional expansion of `factoredGrad`. -/
theorem factoredGrad_def {dG dA nM : ℕ} (G : Matrix (Fin dG) (Fin nM) ℝ)
    (A : Matrix (Fin dA) (Fin nM) ℝ) :
    factoredGrad G A = G * Aᵀ := by
  rfl

/-- Entrywise evaluation of `factoredGrad`. -/
@[simp, grind =]
theorem factoredGrad_apply {dG dA nM : ℕ} (G : Matrix (Fin dG) (Fin nM) ℝ)
    (A : Matrix (Fin dA) (Fin nM) ℝ) (i : Fin dG) (j : Fin dA) :
    factoredGrad G A i j = ∑ m : Fin nM, G i m * A j m := by
  simp [factoredGrad_def, Matrix.mul_apply]

/-- Algorithm 8 (line 713) right-preconditioned forward factor `[A_bold]ᵀ ≈ Aᵀ * A_hat⁻¹`. -/
noncomputable def linearPrecondATranspose {dA rA nM : ℕ}
    (V_A : Matrix (Fin dA) (Fin rA) ℝ) (s_A : Fin rA → ℝ) (lamA : ℝ)
    (A : Matrix (Fin dA) (Fin nM) ℝ) : Matrix (Fin nM) (Fin dA) ℝ :=
  Aᵀ * V_A * ((Matrix.diagonal s_A + lamA • (1 : Matrix (Fin rA) (Fin rA) ℝ))⁻¹ -
    lamA⁻¹ • 1) * V_Aᵀ + lamA⁻¹ • Aᵀ

/-- Definitional expansion of `linearPrecondATranspose`. -/
theorem linearPrecondATranspose_def {dA rA nM : ℕ}
    (V_A : Matrix (Fin dA) (Fin rA) ℝ) (s_A : Fin rA → ℝ) (lamA : ℝ)
    (A : Matrix (Fin dA) (Fin nM) ℝ) :
    linearPrecondATranspose V_A s_A lamA A =
      Aᵀ * V_A * ((Matrix.diagonal s_A + lamA • (1 : Matrix (Fin rA) (Fin rA) ℝ))⁻¹ -
        lamA⁻¹ • 1) * V_Aᵀ + lamA⁻¹ • Aᵀ := by
  rfl

/-- Algorithm 8 (line 717) left-preconditioned backward factor `G_bold ≈ Γ_hat⁻¹ * G`. -/
noncomputable def linearPrecondG {dG rG nM : ℕ}
    (V_G : Matrix (Fin dG) (Fin rG) ℝ) (s_G : Fin rG → ℝ) (lamG : ℝ)
    (G : Matrix (Fin dG) (Fin nM) ℝ) : Matrix (Fin dG) (Fin nM) ℝ :=
  V_G * ((Matrix.diagonal s_G + lamG • (1 : Matrix (Fin rG) (Fin rG) ℝ))⁻¹ -
    lamG⁻¹ • 1) * V_Gᵀ * G + lamG⁻¹ • G

/-- Definitional expansion of `linearPrecondG`. -/
theorem linearPrecondG_def {dG rG nM : ℕ}
    (V_G : Matrix (Fin dG) (Fin rG) ℝ) (s_G : Fin rG → ℝ) (lamG : ℝ)
    (G : Matrix (Fin dG) (Fin nM) ℝ) :
    linearPrecondG V_G s_G lamG G =
      V_G * ((Matrix.diagonal s_G + lamG • (1 : Matrix (Fin rG) (Fin rG) ℝ))⁻¹ -
        lamG⁻¹ • 1) * V_Gᵀ * G + lamG⁻¹ • G := by
  rfl

/-- Algorithm 8 (line 721) preconditioned step `S_k = G_bold * [A_bold]ᵀ` assembled without
forming `G * Aᵀ` explicitly. -/
noncomputable def linearPrecondStep {dA dG rA rG nM : ℕ}
    (V_A : Matrix (Fin dA) (Fin rA) ℝ) (s_A : Fin rA → ℝ) (lamA : ℝ)
    (V_G : Matrix (Fin dG) (Fin rG) ℝ) (s_G : Fin rG → ℝ) (lamG : ℝ)
    (A : Matrix (Fin dA) (Fin nM) ℝ) (G : Matrix (Fin dG) (Fin nM) ℝ) :
    Matrix (Fin dG) (Fin dA) ℝ :=
  linearPrecondG V_G s_G lamG G * linearPrecondATranspose V_A s_A lamA A

/-- Definitional expansion of `linearPrecondStep`. -/
theorem linearPrecondStep_def {dA dG rA rG nM : ℕ}
    (V_A : Matrix (Fin dA) (Fin rA) ℝ) (s_A : Fin rA → ℝ) (lamA : ℝ)
    (V_G : Matrix (Fin dG) (Fin rG) ℝ) (s_G : Fin rG → ℝ) (lamG : ℝ)
    (A : Matrix (Fin dA) (Fin nM) ℝ) (G : Matrix (Fin dG) (Fin nM) ℝ) :
    linearPrecondStep V_A s_A lamA V_G s_G lamG A G =
      linearPrecondG V_G s_G lamG G * linearPrecondATranspose V_A s_A lamA A := by
  rfl

/-- Algorithm 8 line 713 equals `Aᵀ * (V_A * diagonal s_A * V_Aᵀ + lamA • 1)⁻¹`. -/
theorem linearPrecondATranspose_eq_mul_inv {dA rA nM : ℕ} {V_A : Matrix (Fin dA) (Fin rA) ℝ}
    (hVA : V_Aᵀ * V_A = 1) (s_A : Fin rA → ℝ) {lamA : ℝ} (hlamA : lamA ≠ 0)
    (hsA : ∀ i, s_A i + lamA ≠ 0) (A : Matrix (Fin dA) (Fin nM) ℝ) :
    linearPrecondATranspose V_A s_A lamA A =
      Aᵀ * (V_A * Matrix.diagonal s_A * V_Aᵀ + lamA • 1)⁻¹ :=
  rkfac_right_apply_eq hVA s_A hlamA hsA Aᵀ

/-- Algorithm 8 line 717 equals `(V_G * diagonal s_G * V_Gᵀ + lamG • 1)⁻¹ * G`. -/
theorem linearPrecondG_eq_inv_mul {dG rG nM : ℕ} {V_G : Matrix (Fin dG) (Fin rG) ℝ}
    (hVG : V_Gᵀ * V_G = 1) (s_G : Fin rG → ℝ) {lamG : ℝ} (hlamG : lamG ≠ 0)
    (hsG : ∀ i, s_G i + lamG ≠ 0) (G : Matrix (Fin dG) (Fin nM) ℝ) :
    linearPrecondG V_G s_G lamG G =
      (V_G * Matrix.diagonal s_G * V_Gᵀ + lamG • 1)⁻¹ * G :=
  rkfac_left_apply_eq hVG s_G hlamG hsG G

/-- Section 5 (eq. 698) & Algorithm 8 (line 721): `linearPrecondStep` equals the damped low-rank
Kronecker inverse sandwich `Γ_hat⁻¹ * (G * Aᵀ) * A_hat⁻¹`. -/
theorem linearPrecondStep_eq_sandwich {dA dG rA rG nM : ℕ}
    {V_A : Matrix (Fin dA) (Fin rA) ℝ} (hVA : V_Aᵀ * V_A = 1)
    {V_G : Matrix (Fin dG) (Fin rG) ℝ} (hVG : V_Gᵀ * V_G = 1)
    (s_A : Fin rA → ℝ) (s_G : Fin rG → ℝ) {lamA lamG : ℝ} (hlamA : lamA ≠ 0)
    (hlamG : lamG ≠ 0) (hsA : ∀ i, s_A i + lamA ≠ 0) (hsG : ∀ i, s_G i + lamG ≠ 0)
    (A : Matrix (Fin dA) (Fin nM) ℝ) (G : Matrix (Fin dG) (Fin nM) ℝ) :
    linearPrecondStep V_A s_A lamA V_G s_G lamG A G =
      (V_G * Matrix.diagonal s_G * V_Gᵀ + lamG • 1)⁻¹ * (G * Aᵀ) *
        (V_A * Matrix.diagonal s_A * V_Aᵀ + lamA • 1)⁻¹ := by
  rw [linearPrecondStep_def, linearPrecondG_eq_inv_mul hVG s_G hlamG hsG G,
    linearPrecondATranspose_eq_mul_inv hVA s_A hlamA hsA A]
  simp only [Matrix.mul_assoc]

/-- Vectorizing `linearPrecondStep` equals applying the Kronecker inverse
`((V_A * diagonal s_A * V_Aᵀ + lamA • 1) ⊗ₖ (V_G * diagonal s_G * V_Gᵀ + lamG • 1))⁻¹` to
`(G * Aᵀ).vec`, matching Algorithm 1 (`rkfac_step_vec_eq`) at reduced `O(r (d_A + d_G) n_M)`
cost. -/
theorem linearPrecondStep_vec_eq_kronecker_inv {dA dG rA rG nM : ℕ}
    {V_A : Matrix (Fin dA) (Fin rA) ℝ} (hVA : V_Aᵀ * V_A = 1)
    {V_G : Matrix (Fin dG) (Fin rG) ℝ} (hVG : V_Gᵀ * V_G = 1)
    (s_A : Fin rA → ℝ) (s_G : Fin rG → ℝ) {lamA lamG : ℝ} (hlamA : lamA ≠ 0)
    (hlamG : lamG ≠ 0) (hsA : ∀ i, s_A i + lamA ≠ 0) (hsG : ∀ i, s_G i + lamG ≠ 0)
    (A : Matrix (Fin dA) (Fin nM) ℝ) (G : Matrix (Fin dG) (Fin nM) ℝ) :
    (linearPrecondStep V_A s_A lamA V_G s_G lamG A G).vec =
      ((V_A * Matrix.diagonal s_A * V_Aᵀ + lamA • 1) ⊗ₖ
        (V_G * Matrix.diagonal s_G * V_Gᵀ + lamG • 1))⁻¹ *ᵥ (G * Aᵀ).vec := by
  have hsymm : (V_A * Matrix.diagonal s_A * V_Aᵀ + lamA • 1).IsSymm := by
    simpa only [dampedLowRank_def] using dampedLowRank_isSymm V_A s_A lamA
  rw [linearPrecondStep_eq_sandwich hVA hVG s_A s_G hlamA hlamG hsA hsG A G,
    kfac_block_inv_mulVec_vec hsymm]

/-- Positive-damping specialization of `linearPrecondStep_vec_eq_kronecker_inv` when `0 < lamA`,
`0 < lamG`, and all retained eigenvalues `s_A`, `s_G` are nonnegative. -/
theorem linearPrecondStep_vec_eq_kronecker_inv_of_nonneg {dA dG rA rG nM : ℕ}
    {V_A : Matrix (Fin dA) (Fin rA) ℝ} (hVA : V_Aᵀ * V_A = 1)
    {V_G : Matrix (Fin dG) (Fin rG) ℝ} (hVG : V_Gᵀ * V_G = 1)
    {s_A : Fin rA → ℝ} (hsA : ∀ i, 0 ≤ s_A i) {s_G : Fin rG → ℝ} (hsG : ∀ i, 0 ≤ s_G i)
    {lamA lamG : ℝ} (hlamA : 0 < lamA) (hlamG : 0 < lamG)
    (A : Matrix (Fin dA) (Fin nM) ℝ) (G : Matrix (Fin dG) (Fin nM) ℝ) :
    (linearPrecondStep V_A s_A lamA V_G s_G lamG A G).vec =
      ((V_A * Matrix.diagonal s_A * V_Aᵀ + lamA • 1) ⊗ₖ
        (V_G * Matrix.diagonal s_G * V_Gᵀ + lamG • 1))⁻¹ *ᵥ (factoredGrad G A).vec := by
  rw [factoredGrad_def]
  exact linearPrecondStep_vec_eq_kronecker_inv hVA hVG s_A s_G hlamA.ne' hlamG.ne'
    (fun i ↦ (add_pos_of_nonneg_of_pos (hsA i) hlamA).ne')
    (fun i ↦ (add_pos_of_nonneg_of_pos (hsG i) hlamG).ne') A G

end LinearInverseApplication

end Papers.arxiv_2210_08494

end
