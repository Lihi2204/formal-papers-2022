module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Youssef Diouane, Selime Gürol, Alexandre Scotto Di Perrotolo, Xavier Vasseur,
"A general error analysis for randomized low-rank approximation methods",
arXiv:2206.08793 (2022-06-17 source), https://arxiv.org/abs/2206.08793v2.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_08793.Defs
public import Papers.arxiv_2206_08793.GaussianPreparatory

import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# RSVD Power-Iteration Covariance Structure & Unimodal Index (Section 3 Preparatory)

Formalizes the stochastic and spectral structure of power-iteration sketches `Z = A_q G` from
Section `\label{sec:3}` of Diouane, Gürol, Scotto di Perrotolo, and Vasseur (`arXiv:2206.08793v2`).

## Main declarations

* `Papers.arxiv_2206_08793.powerIterMat`: power-iteration sketch operator `A_q = (A Aᵀ)^q A`.
* `Papers.arxiv_2206_08793.rsvdSketchMeasure`: law of `Z = A_q G` for `G ~ N(0, I_m)`.
* `Papers.arxiv_2206_08793.svRatio`: singular value ratios `γ_{i+1} = σ_{k+1} / σ_{i+1}`.
* `Papers.arxiv_2206_08793.lem_3_rsvd`: projected covariances, conditional Gaussian law, and
  independence (`\label{lem:3:rsvd}` and Remark).
* `Papers.arxiv_2206_08793.rsvdOptIdx` and
  `Papers.arxiv_2206_08793.rsvdSpecObjective_le_rsvdOptIdx`: unimodal optimal index `ℓ`.

## Source correspondence

* `main.tex`, Section `\label{sec:3}`:
  `\label{lem:3:rsvd}`, Remark after `\label{lem:3:rsvd}`,
  and `\label{eq:index:l}`.

## Formalization Notes

* `\label{eq:index:l}` (`main.tex:951`) writes the bracketing interval as `[σ_i, σ_{i+1}]`, whose
  endpoints are reversed under `σ_i ≥ σ_{i+1}`; `rsvdOptIdx` uses the intended order
  `σ_{i+1} ≤ σ_{k+1} √(1 + 1/(2q)) ≤ σ_i` (0-indexed). See `README.md#formalization-notes`
  and `Errata.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_08793

/-- The `i`-th singular value of `A` is strictly positive if and only if `i < A.rank`. -/
theorem singularValue_pos_iff_lt_rank {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : ℕ) :
    0 < A.singularValue i ↔ i < A.rank := by
  by_cases hi : i < min n m
  · obtain ⟨D₀, hD₀⟩ := Matrix.exists_fullSVD A
    rw [Matrix.singularValue_def, ← hD₀.singularValues_eq ⟨i, hi⟩]
    exact hD₀.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨i, hi⟩
  · have hn : A.rank ≤ n := by simpa using A.rank_le_card_height
    have hm : A.rank ≤ m := by simpa using A.rank_le_card_width
    have hge : A.rank ≤ i := by omega
    rw [Matrix.singularValue_eq_zero_of_rank_le hge]
    simp [not_lt.mpr hge]

/-! ### 1. Power-Iteration Sketch Matrix & Singular Value Ratios -/

section PowerIterationDefs

/-- Power-iteration sketch operator `A_q = (A * Aᵀ)^q * A` (`Section 3`). -/
def powerIterMat {n m : ℕ} (q : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  (A * Aᵀ) ^ q * A

theorem powerIterMat_def {n m : ℕ} (q : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) :
    powerIterMat q A = (A * Aᵀ) ^ q * A := rfl

@[simp]
theorem powerIterMat_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    powerIterMat 0 A = A := by
  rw [powerIterMat_def, pow_zero, Matrix.one_mul]

/-- Law of the randomized SVD power-iteration sketch `Z = A_q * G` where `G ~ N(0, I_m)`. -/
noncomputable def rsvdSketchMeasure {n m : ℕ} (q : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (p : ℕ) :
    Measure (Matrix (Fin n) (Fin p) ℝ) :=
  (stdGaussianMatrix m p).map (fun G ↦ powerIterMat q A * G)

theorem rsvdSketchMeasure_def {n m : ℕ} (q : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (p : ℕ) :
    rsvdSketchMeasure q A p = (stdGaussianMatrix m p).map (fun G ↦ powerIterMat q A * G) := rfl

/-- Singular value ratio `γ_{i+1} = σ_{k+1} / σ_{i+1}` (`\label{eq:ratio_singular_values}`,
using 0-indexed `A.singularValue`). -/
noncomputable def svRatio {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k i : ℕ) : ℝ :=
  A.singularValue k / A.singularValue i

theorem svRatio_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k i : ℕ) :
    svRatio A k i = A.singularValue k / A.singularValue i := rfl

end PowerIterationDefs

/-! ### 2. SVD Factorization of `A_q` and Projected Covariance Blocks (Lemma 3-RSVD) -/

section PowerIterationSVD

private lemma mul_transpose_eq_svd {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) :
    A * Aᵀ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ := by
  have hA : A = D.U * D.sigmaMatrix * D.Vᵀ := hD.2.2.2.2
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.2.1
  calc A * Aᵀ
      = (D.U * D.sigmaMatrix * D.Vᵀ) * (D.V * D.sigmaMatrixᵀ * D.Uᵀ) := by
          rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
    _ = D.U * D.sigmaMatrix * (D.Vᵀ * D.V) * D.sigmaMatrixᵀ * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

private lemma mul_transpose_pow_eq_svd {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (q : ℕ) :
    (A * Aᵀ) ^ q = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q * D.Uᵀ := by
  have hU_left : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  have hU_right : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.1
  induction q with
  | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one, hU_right]
  | succ q ih =>
      rw [pow_succ, ih, mul_transpose_eq_svd hD]
      calc (D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q * D.Uᵀ) *
            (D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ)
          = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q * (D.Uᵀ * D.U) *
              (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ := by simp only [Matrix.mul_assoc]
        _ = D.U * ((D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q *
              (D.sigmaMatrix * D.sigmaMatrixᵀ)) * D.Uᵀ := by
              rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) ^ (q + 1) * D.Uᵀ := by
              rw [← pow_succ]

private lemma powerIterMat_eq_svd {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (q : ℕ) :
    powerIterMat q A = D.U * ((D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q * D.sigmaMatrix) * D.Vᵀ := by
  have hU_left : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  rw [powerIterMat_def, mul_transpose_pow_eq_svd hD q]
  conv_lhs => rhs; rw [hD.2.2.2.2]
  calc (D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)
      = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * ((D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q * D.sigmaMatrix) * D.Vᵀ := by
          rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma powerIterMat_mul_transpose_eq_svd {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {D : FullSVD n m} (hD : D.IsFullSVD A) (q : ℕ) :
    powerIterMat q A * (powerIterMat q A)ᵀ =
      D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) ^ (2 * q + 1) * D.Uᵀ := by
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.2.1
  have hS_symm : (D.sigmaMatrix * D.sigmaMatrixᵀ)ᵀ = D.sigmaMatrix * D.sigmaMatrixᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hSpow_symm : ((D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q)ᵀ =
      (D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q := by
    rw [Matrix.transpose_pow, hS_symm]
  rw [powerIterMat_eq_svd hD q]
  calc (D.U * ((D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q * D.sigmaMatrix) * D.Vᵀ) *
        (D.U * ((D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q * D.sigmaMatrix) * D.Vᵀ)ᵀ
      = D.U * ((D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q * D.sigmaMatrix) * (D.Vᵀ * D.V) *
          (D.sigmaMatrixᵀ * ((D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q)ᵀ) * D.Uᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
    _ = D.U * ((D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q *
          (D.sigmaMatrix * D.sigmaMatrixᵀ) * (D.sigmaMatrix * D.sigmaMatrixᵀ) ^ q) * D.Uᵀ := by
          rw [hV, Matrix.mul_one, hSpow_symm]
          simp only [Matrix.mul_assoc]
    _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) ^ (2 * q + 1) * D.Uᵀ := by
          rw [← pow_succ, ← pow_add, show q + 1 + q = 2 * q + 1 by omega]

private lemma sigmaMatrix_mul_transpose_eq_diagonal {n m : ℕ} (D : FullSVD n m) (hnm : m ≤ n) :
    D.sigmaMatrix * D.sigmaMatrixᵀ =
      Matrix.diagonal fun i : Fin n ↦
        if h : i.1 < m then D.s ⟨i.1, by omega⟩ ^ 2 else 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases him : i.1 < m
    · rw [Finset.sum_eq_single ⟨i.1, him⟩]
      · simp [FullSVD.sigmaMatrix_apply, him, sq]
      · intro l _ hl
        have hne : i.1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
        simp [FullSVD.sigmaMatrix_apply, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right (fun h ↦ absurd h him)]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : i.1 ≠ l.1 := fun h ↦ him (h ▸ l.2)
      simp [FullSVD.sigmaMatrix_apply, hne]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hil : i.1 = l.1
    · have hjl : j.1 ≠ l.1 := fun h ↦ hij (Fin.ext (hil.trans h.symm))
      simp [FullSVD.sigmaMatrix_apply, hjl]
    · simp [FullSVD.sigmaMatrix_apply, hil]

private lemma svdLeftTop_transpose_mul_U {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {D : FullSVD n m} (hD : D.IsFullSVD A) (hkn : k ≤ n) :
    (svdLeftTop D k hkn)ᵀ * D.U =
      Matrix.of fun (i : Fin k) (j : Fin n) ↦ if i.1 = j.1 then (1 : ℝ) else 0 := by
  have hU_left : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  ext i j
  have h := congrFun (congrFun hU_left (Fin.castLE hkn i)) j
  simpa [svdLeftTop_def, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h

private lemma svdLeftBot_transpose_mul_U {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {D : FullSVD n m} (hD : D.IsFullSVD A) (hkn : k ≤ n) :
    (svdLeftBot D k hkn)ᵀ * D.U =
      Matrix.of fun (i : Fin (n - k)) (j : Fin n) ↦ if k + i.1 = j.1 then (1 : ℝ) else 0 := by
  have hU_left : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  ext i j
  have h := congrFun (congrFun hU_left ⟨k + i.1, by omega⟩) j
  simpa [svdLeftBot_def, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h

/-- Top-left projected covariance for `Z = A_q * G`:
`Cov_k(Z) = Σ_k^{4q+2}` (`\label{eq:partitioning_covariance_matrix:rsvd}`, eq. 1). -/
theorem projCovTop_rsvd {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (q : ℕ) :
    let hkn := hkm.trans hnm
    let hkmin := le_min hkn hkm
    projCovTop D k hkn (powerIterMat q A * (powerIterMat q A)ᵀ) =
      svdSigmaTop D k hkmin ^ (4 * q + 2) := by
  intro hkn hkmin
  rw [projCovTop_def, powerIterMat_mul_transpose_eq_svd hD q,
    sigmaMatrix_mul_transpose_eq_diagonal D hnm, Matrix.diagonal_pow]
  let M := Matrix.diagonal fun i : Fin n ↦
    (if h : i.1 < m then D.s ⟨i.1, by omega⟩ ^ 2 else 0) ^ (2 * q + 1)
  change (svdLeftTop D k hkn)ᵀ * (D.U * M * D.Uᵀ) * svdLeftTop D k hkn = _
  have hL := svdLeftTop_transpose_mul_U hD hkn
  have hR : D.Uᵀ * svdLeftTop D k hkn =
      (Matrix.of fun (i : Fin k) (j : Fin n) ↦ if i.1 = j.1 then (1 : ℝ) else 0)ᵀ := by
    rw [← hL, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc (svdLeftTop D k hkn)ᵀ * (D.U * M * D.Uᵀ) * svdLeftTop D k hkn
      = ((svdLeftTop D k hkn)ᵀ * D.U) * M * (D.Uᵀ * svdLeftTop D k hkn) := by
          simp only [Matrix.mul_assoc]
    _ = svdSigmaTop D k hkmin ^ (4 * q + 2) := by
          rw [hL, hR, svdSigmaTop_def, Matrix.diagonal_pow]
          ext i j
          simp only [M, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
            Matrix.of_apply, Pi.pow_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hij : i = j
          · subst hij
            have him : i.1 < m := Nat.lt_of_lt_of_le i.2 hkm
            rw [ite_eq_left rfl, Finset.sum_eq_single (Fin.castLE hkn i)]
            · simp only [Fin.val_castLE, ↓reduceIte, him, ↓reduceDIte, one_mul, mul_one,
                ← pow_mul]
              congr 1
              omega
            · intro l _ hl
              have hne : i.1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
              simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [ite_eq_right hij]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            by_cases hil : i.1 = l.1
            · have hjl : j.1 ≠ l.1 := fun h ↦ hij (Fin.ext (hil.trans h.symm))
              simp [hjl]
            · simp [hil]

/-- Off-diagonal projected covariance for `Z = A_q * G`:
`Cov_{⊥,k}(Z) = 0` (`\label{eq:partitioning_covariance_matrix:rsvd}`, eq. 2). -/
theorem projCovCross_rsvd {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (q : ℕ) :
    let hkn := hkm.trans hnm
    projCovCross D k hkn (powerIterMat q A * (powerIterMat q A)ᵀ) = 0 := by
  intro hkn
  rw [projCovCross_def, powerIterMat_mul_transpose_eq_svd hD q,
    sigmaMatrix_mul_transpose_eq_diagonal D hnm, Matrix.diagonal_pow]
  let M := Matrix.diagonal fun i : Fin n ↦
    (if h : i.1 < m then D.s ⟨i.1, by omega⟩ ^ 2 else 0) ^ (2 * q + 1)
  change (svdLeftBot D k hkn)ᵀ * (D.U * M * D.Uᵀ) * svdLeftTop D k hkn = 0
  have hL := svdLeftBot_transpose_mul_U hD hkn
  have hR : D.Uᵀ * svdLeftTop D k hkn =
      (Matrix.of fun (i : Fin k) (j : Fin n) ↦ if i.1 = j.1 then (1 : ℝ) else 0)ᵀ := by
    rw [← svdLeftTop_transpose_mul_U hD hkn, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc (svdLeftBot D k hkn)ᵀ * (D.U * M * D.Uᵀ) * svdLeftTop D k hkn
      = ((svdLeftBot D k hkn)ᵀ * D.U) * M * (D.Uᵀ * svdLeftTop D k hkn) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [hL, hR]
          ext i j
          simp only [M, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
            Matrix.of_apply, Matrix.zero_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hkl : k + i.1 = l.1
          · have hjl : j.1 ≠ l.1 := by omega
            simp [hjl]
          · simp [hkl]

/-- Bottom-right projected covariance for `Z = A_q * G`:
`Cov̄_k(Z) = (Σ_⊥ * Σ_⊥ᵀ)^{2q+1}` (`\label{eq:partitioning_covariance_matrix:rsvd}`, eq. 3). -/
theorem projCovBot_rsvd {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (q : ℕ) :
    let hkn := hkm.trans hnm
    projCovBot D k hkn (powerIterMat q A * (powerIterMat q A)ᵀ) =
      (svdSigmaBot D k hkn hkm * (svdSigmaBot D k hkn hkm)ᵀ) ^ (2 * q + 1) := by
  intro hkn
  have hbot_diag : svdSigmaBot D k hkn hkm * (svdSigmaBot D k hkn hkm)ᵀ =
      Matrix.diagonal fun i : Fin (n - k) ↦
        if h : i.1 < m - k then D.s ⟨k + i.1, by omega⟩ ^ 2 else 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      by_cases him : i.1 < m - k
      · rw [Finset.sum_eq_single ⟨i.1, him⟩]
        · simp [svdSigmaBot_def, FullSVD.sigmaMatrix_apply, him, sq]
        · intro l _ hl
          have hne : i.1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
          simp [svdSigmaBot_def, FullSVD.sigmaMatrix_apply, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_right (fun h ↦ absurd h him)]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hne : i.1 ≠ l.1 := fun h ↦ him (h ▸ l.2)
        simp [svdSigmaBot_def, FullSVD.sigmaMatrix_apply, hne]
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hil : i.1 = l.1
      · have hjl : j.1 ≠ l.1 := fun h ↦ hij (Fin.ext (hil.trans h.symm))
        simp [svdSigmaBot_def, FullSVD.sigmaMatrix_apply, hjl]
      · simp [svdSigmaBot_def, FullSVD.sigmaMatrix_apply, hil]
  rw [projCovBot_def, powerIterMat_mul_transpose_eq_svd hD q,
    sigmaMatrix_mul_transpose_eq_diagonal D hnm, Matrix.diagonal_pow,
    hbot_diag, Matrix.diagonal_pow]
  let M := Matrix.diagonal fun i : Fin n ↦
    (if h : i.1 < m then D.s ⟨i.1, by omega⟩ ^ 2 else 0) ^ (2 * q + 1)
  change (svdLeftBot D k hkn)ᵀ * (D.U * M * D.Uᵀ) * svdLeftBot D k hkn = _
  have hL := svdLeftBot_transpose_mul_U hD hkn
  have hR : D.Uᵀ * svdLeftBot D k hkn =
      (Matrix.of fun (i : Fin (n - k)) (j : Fin n) ↦ if k + i.1 = j.1 then (1 : ℝ) else 0)ᵀ := by
    rw [← hL, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc (svdLeftBot D k hkn)ᵀ * (D.U * M * D.Uᵀ) * svdLeftBot D k hkn
      = ((svdLeftBot D k hkn)ᵀ * D.U) * M * (D.Uᵀ * svdLeftBot D k hkn) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [hL, hR]
          ext i j
          simp only [M, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
            Matrix.of_apply, Pi.pow_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hij : i = j
          · subst hij
            rw [ite_eq_left rfl, Finset.sum_eq_single ⟨k + i.1, by have := i.2; omega⟩]
            · by_cases him : i.1 < m - k
              · have hkm_i : k + i.1 < m := by omega
                simp only [↓reduceIte, him, hkm_i, ↓reduceDIte, one_mul, mul_one]
              · have hkm_i : ¬ k + i.1 < m := by omega
                simp only [↓reduceIte, him, hkm_i, ↓reduceDIte, one_mul, mul_one,
                  zero_pow (Nat.succ_ne_zero _)]
            · intro l _ hl
              have hne : k + i.1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
              simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [ite_eq_right hij]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
            by_cases hkl : k + i.1 = l.1
            · have hjl : k + j.1 ≠ l.1 := by omega
              simp [hjl]
            · simp [hkl]

/-- Conditional covariance for `Z = A_q * G`:
`Cov(Ω_⊥ | Ω_k) = (Σ_⊥ * Σ_⊥ᵀ)^{2q+1}`. -/
theorem condCov_rsvd {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (q : ℕ) :
    let hkn := hkm.trans hnm
    condCov D k hkn (powerIterMat q A * (powerIterMat q A)ᵀ) =
      (svdSigmaBot D k hkn hkm * (svdSigmaBot D k hkn hkm)ᵀ) ^ (2 * q + 1) := by
  intro hkn
  rw [condCov_def, projCovCross_rsvd hD hnm hkm q, Matrix.zero_mul, Matrix.zero_mul, sub_zero,
    projCovBot_rsvd hD hnm hkm q]

/-- The RSVD sketch law `rsvdSketchMeasure q A p` equals `N(0, A_q A_qᵀ)`
(`matrixNormalMeasure 0 (A_q * A_qᵀ) 1`). -/
theorem rsvdSketchMeasure_eq_matrixNormalMeasure {n m p : ℕ} (q : ℕ)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    rsvdSketchMeasure q A p =
      matrixNormalMeasure 0 (powerIterMat q A * (powerIterMat q A)ᵀ) 1 := by
  have hfn : (fun G : Matrix (Fin m) (Fin p) ℝ ↦ powerIterMat q A * G) =
      fun G ↦ powerIterMat q A * G * (1 : Matrix (Fin p) (Fin p) ℝ) + 0 := by
    funext G; simp
  rw [rsvdSketchMeasure_def, stdGaussianMatrix_def, hfn,
    map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one
      (powerIterMat q A) 1 0]
  simp

/-- `rsvdSketchMeasure q A p` is a probability measure. -/
instance instIsProbabilityMeasure_rsvdSketchMeasure {n m p : ℕ} (q : ℕ)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    IsProbabilityMeasure (rsvdSketchMeasure q A p) := by
  rw [rsvdSketchMeasure_eq_matrixNormalMeasure]
  infer_instance

/-- **Lemma 3-RSVD** (`\label{lem:3:rsvd}` and Remark):
for `Z = A_q G` with `G ~ N(0, I_m)` and `1 ≤ k ≤ p ≤ rank(A)`:
1. `Z ~ N(0, A_q A_qᵀ)`,
2. `Cov_k(Z) = Σ_k^{4q+2}`, `Cov_{⊥,k}(Z) = 0`, `Cov̄_k(Z) = (Σ_⊥ Σ_⊥ᵀ)^{2q+1}`,
3. `Cov_k(Z)` is invertible and `Ω_k = U_kᵀ Z` has full row rank `k` almost surely,
4. `condDistrib Ω_⊥ Ω_k μ =ᵐ[μ.map Ω_k] fun _ ↦ N(0, (Σ_⊥ Σ_⊥ᵀ)^{2q+1})`,
5. `Ω_k` and `Ω_⊥` are independent (`IndepFun Ω_k Ω_⊥ μ`). -/
theorem lem_3_rsvd {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkp : k ≤ p) (hpr : p ≤ A.rank) (q : ℕ) :
    let CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
    let hkm : k ≤ m := hkp.trans (hpr.trans (by simpa using A.rank_le_card_width))
    let hkn := hkm.trans hnm
    let hkmin := le_min hkn hkm
    let Ω_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin k) (Fin p) ℝ :=
      fun Z ↦ (svdLeftTop D k hkn)ᵀ * Z
    let Ω_perp : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin p) ℝ :=
      fun Z ↦ (svdLeftBot D k hkn)ᵀ * Z
    rsvdSketchMeasure q A p = matrixNormalMeasure 0 CovZ 1 ∧
      projCovTop D k hkn CovZ = svdSigmaTop D k hkmin ^ (4 * q + 2) ∧
      projCovCross D k hkn CovZ = 0 ∧
      projCovBot D k hkn CovZ =
        (svdSigmaBot D k hkn hkm * (svdSigmaBot D k hkn hkm)ᵀ) ^ (2 * q + 1) ∧
      IsUnit (projCovTop D k hkn CovZ) ∧
      (∀ᵐ Z ∂(rsvdSketchMeasure q A p), (Ω_k Z).rank = k) ∧
      (condDistrib Ω_perp Ω_k (rsvdSketchMeasure q A p) =ᵐ[(rsvdSketchMeasure q A p).map Ω_k]
        fun _ ↦ matrixNormalMeasure 0
          ((svdSigmaBot D k hkn hkm * (svdSigmaBot D k hkn hkm)ᵀ) ^ (2 * q + 1)) 1) ∧
      IndepFun Ω_k Ω_perp (rsvdSketchMeasure q A p) := by
  intro CovZ hkm hkn hkmin Ω_k Ω_perp
  have hμ : rsvdSketchMeasure q A p = matrixNormalMeasure 0 CovZ 1 := by
    have hfn : (fun G : Matrix (Fin m) (Fin p) ℝ ↦ powerIterMat q A * G) =
        fun G ↦ powerIterMat q A * G * (1 : Matrix (Fin p) (Fin p) ℝ) + 0 := by
      funext G; simp
    rw [rsvdSketchMeasure_def, stdGaussianMatrix_def, hfn,
      map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one
        (powerIterMat q A) 1 0]
    simp [CovZ]
  have hCov_psd : CovZ.PosSemidef := by
    simpa only [CovZ, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (powerIterMat q A)
  have hunit_top : IsUnit (projCovTop D k hkn CovZ) := by
    rw [projCovTop_rsvd hD hnm hkm q, svdSigmaTop_def, Matrix.diagonal_pow,
      Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    have hpos : 0 < D.s (Fin.castLE hkmin i) := by
      rw [hD.singularValues_eq, ← Matrix.singularValue_def, singularValue_pos_iff_lt_rank]
      exact (Fin.isLt i).trans_le (hkp.trans hpr)
    exact pow_ne_zero _ hpos.ne'
  have hae_rank : ∀ᵐ Z ∂(rsvdSketchMeasure q A p), (Ω_k Z).rank = k := by
    rw [hμ]
    simpa only [sub_zero] using
      ae_rank_svdLeftTop_mul_sub D hkn (0 : Matrix (Fin n) (Fin p) ℝ) hCov_psd hunit_top hkp
  have hcond := lemma_3 D hkn (0 : Matrix (Fin n) (Fin p) ℝ) hCov_psd hunit_top
  rw [projCovCross_rsvd hD hnm hkm q, condCov_rsvd hD hnm hkm q] at hcond
  simp only [sub_zero, Matrix.zero_mul] at hcond
  have hind := (hasLaw_svdBlocks_sub_matrixNormalMeasure D hkn
    (0 : Matrix (Fin n) (Fin p) ℝ) hCov_psd hunit_top).2.2
  rw [projCovCross_rsvd hD hnm hkm q] at hind
  simp only [sub_zero, Matrix.zero_mul] at hind
  simp only [← hμ] at hcond hind
  exact ⟨hμ, projCovTop_rsvd hD hnm hkm q, projCovCross_rsvd hD hnm hkm q,
    projCovBot_rsvd hD hnm hkm q, hunit_top, hae_rank, hcond, hind⟩

end PowerIterationSVD

/-! ### 3. Unimodal Optimal Index `ℓ` -/

section OptimalIndex

/-- Objective function `g(i) = √(1 - γ_{i+1}²) / σ_{i+1}^{2q}` maximized over `i : Fin k`
in Corollary 5-RSVD (`main.tex:966`). -/
noncomputable def rsvdSpecObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (k q i : ℕ) : ℝ :=
  Real.sqrt (1 - svRatio A k i ^ 2) / A.singularValue i ^ (2 * q)

theorem rsvdSpecObjective_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (k q i : ℕ) :
    rsvdSpecObjective A k q i =
      Real.sqrt (1 - svRatio A k i ^ 2) / A.singularValue i ^ (2 * q) := rfl

private lemma rsvd_unimodal_aux (s x y : ℝ) (hs : 0 ≤ s) (hx : 0 < x) (hxy : x ≤ y) (q : ℕ)
    (hq : 1 ≤ q) :
    (2 * (q : ℝ) * y ≤ (2 * (q : ℝ) + 1) * s →
      (x - s) / x ^ (2 * q + 1) ≤ (y - s) / y ^ (2 * q + 1)) ∧
    ((2 * (q : ℝ) + 1) * s ≤ 2 * (q : ℝ) * x →
      (y - s) / y ^ (2 * q + 1) ≤ (x - s) / x ^ (2 * q + 1)) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h2q : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have h2q1 : (0 : ℝ) < 2 * (q : ℝ) + 1 := by positivity
  let a : ℕ → ℝ := fun j ↦ y ^ j * x ^ (2 * q - j)
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ by dsimp [a]; positivity
  have ha_mono : ∀ i j, i ≤ j → j ≤ 2 * q → a i ≤ a j := by
    intro i j hij hj
    dsimp [a]
    have hsplit : y ^ j * x ^ (2 * q - j) =
        (y ^ i * x ^ (2 * q - j)) * y ^ (j - i) := by
      rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hij]
    have hsplitx : y ^ i * x ^ (2 * q - i) =
        (y ^ i * x ^ (2 * q - j)) * x ^ (j - i) := by
      rw [mul_assoc, ← pow_add, show 2 * q - j + (j - i) = 2 * q - i by omega]
    rw [hsplit, hsplitx]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy _) (by positivity)
  have htele : ∀ r : ℕ,
      (y - x) * ∑ j ∈ Finset.range (r + 1), y ^ j * x ^ (r - j) =
        y ^ (r + 1) - x ^ (r + 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
        rw [Finset.sum_range_succ, mul_add]
        have hpull : ∑ j ∈ Finset.range (r + 1), y ^ j * x ^ (r + 1 - j) =
            x * ∑ j ∈ Finset.range (r + 1), y ^ j * x ^ (r - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show r + 1 - j = (r - j) + 1 by omega, pow_succ']; ring
        rw [hpull, ← mul_assoc, mul_comm (y - x) x, mul_assoc, ihr]
        simp only [Nat.sub_self, pow_zero, mul_one]
        rw [pow_succ', pow_succ']; ring
  have htele_curr : (y - x) * ∑ j ∈ Finset.range (2 * q + 1), a j =
      y ^ (2 * q + 1) - x ^ (2 * q + 1) :=
    htele (2 * q)
  have htele_prev : (y - x) * ∑ j ∈ Finset.range (2 * q), a j =
      x * (y ^ (2 * q) - x ^ (2 * q)) := by
    have h1 := htele (2 * q - 1)
    rw [show 2 * q - 1 + 1 = 2 * q by omega] at h1
    calc (y - x) * ∑ j ∈ Finset.range (2 * q), a j
        = (y - x) * (x * ∑ j ∈ Finset.range (2 * q), y ^ j * x ^ (2 * q - 1 - j)) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjq : j < 2 * q := Finset.mem_range.mp hj
            dsimp [a]
            rw [show 2 * q - j = (2 * q - 1 - j) + 1 by omega, pow_succ']; ring
      _ = x * ((y - x) * ∑ j ∈ Finset.range (2 * q), y ^ j * x ^ (2 * q - 1 - j)) := by ring
      _ = x * (y ^ (2 * q) - x ^ (2 * q)) := by rw [h1]
  have hpoly : (y - s) * x ^ (2 * q + 1) - (x - s) * y ^ (2 * q + 1) =
      (y - x) * (s * ∑ j ∈ Finset.range (2 * q + 1), a j -
        y * ∑ j ∈ Finset.range (2 * q), a j) := by
    calc (y - s) * x ^ (2 * q + 1) - (x - s) * y ^ (2 * q + 1)
        = s * (y ^ (2 * q + 1) - x ^ (2 * q + 1)) -
            y * (x * (y ^ (2 * q) - x ^ (2 * q))) := by ring
      _ = s * ((y - x) * ∑ j ∈ Finset.range (2 * q + 1), a j) -
            y * ((y - x) * ∑ j ∈ Finset.range (2 * q), a j) := by
            rw [htele_curr, htele_prev]
      _ = (y - x) * (s * ∑ j ∈ Finset.range (2 * q + 1), a j -
            y * ∑ j ∈ Finset.range (2 * q), a j) := by ring
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · rw [div_le_div_iff₀ (pow_pos hx _) (pow_pos hy _), ← sub_nonneg, hpoly]
    refine mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr ?_)
    have htop_bound : ∑ j ∈ Finset.range (2 * q), a j ≤ (2 * (q : ℝ)) * a (2 * q) := by
      calc ∑ j ∈ Finset.range (2 * q), a j
          ≤ ∑ _j ∈ Finset.range (2 * q), a (2 * q) :=
              Finset.sum_le_sum fun j hj ↦ ha_mono j (2 * q)
                (by have := Finset.mem_range.mp hj; omega) le_rfl
        _ = (2 * (q : ℝ)) * a (2 * q) := by simp
    have hsum_bound : (2 * (q : ℝ) + 1) * ∑ j ∈ Finset.range (2 * q), a j ≤
        (2 * (q : ℝ)) * ∑ j ∈ Finset.range (2 * q + 1), a j := by
      rw [Finset.sum_range_succ]
      linarith
    have hmul_y : (2 * (q : ℝ) + 1) * (y * ∑ j ∈ Finset.range (2 * q), a j) ≤
        (2 * (q : ℝ) + 1) * (s * ∑ j ∈ Finset.range (2 * q + 1), a j) := by
      calc (2 * (q : ℝ) + 1) * (y * ∑ j ∈ Finset.range (2 * q), a j)
          = y * ((2 * (q : ℝ) + 1) * ∑ j ∈ Finset.range (2 * q), a j) := by ring
        _ ≤ y * ((2 * (q : ℝ)) * ∑ j ∈ Finset.range (2 * q + 1), a j) :=
              mul_le_mul_of_nonneg_left hsum_bound hy.le
        _ = (2 * (q : ℝ) * y) * ∑ j ∈ Finset.range (2 * q + 1), a j := by ring
        _ ≤ ((2 * (q : ℝ) + 1) * s) * ∑ j ∈ Finset.range (2 * q + 1), a j :=
              mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ ↦ ha_nonneg _)
        _ = (2 * (q : ℝ) + 1) * (s * ∑ j ∈ Finset.range (2 * q + 1), a j) := by ring
    exact le_of_mul_le_mul_left hmul_y h2q1
  · rw [div_le_div_iff₀ (pow_pos hy _) (pow_pos hx _), ← sub_nonpos, hpoly]
    refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (sub_nonpos.mpr ?_)
    have hyx_shift : y * ∑ j ∈ Finset.range (2 * q), a j =
        x * ∑ j ∈ Finset.range (2 * q), a (j + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq : j < 2 * q := Finset.mem_range.mp hj
      dsimp [a]
      rw [show 2 * q - j = (2 * q - (j + 1)) + 1 by omega, pow_succ', pow_succ']; ring
    have hbot_bound : (2 * (q : ℝ)) * a 0 ≤ ∑ j ∈ Finset.range (2 * q), a (j + 1) := by
      calc (2 * (q : ℝ)) * a 0
          = ∑ _j ∈ Finset.range (2 * q), a 0 := by simp
        _ ≤ ∑ j ∈ Finset.range (2 * q), a (j + 1) :=
              Finset.sum_le_sum fun j hj ↦ ha_mono 0 (j + 1) (Nat.zero_le _)
                (by have := Finset.mem_range.mp hj; omega)
    have hsum_bound : (2 * (q : ℝ)) * ∑ j ∈ Finset.range (2 * q + 1), a j ≤
        (2 * (q : ℝ) + 1) * ∑ j ∈ Finset.range (2 * q), a (j + 1) := by
      rw [Finset.sum_range_succ']
      linarith
    have hmul_2q : (2 * (q : ℝ)) * (s * ∑ j ∈ Finset.range (2 * q + 1), a j) ≤
        (2 * (q : ℝ)) * (y * ∑ j ∈ Finset.range (2 * q), a j) := by
      calc (2 * (q : ℝ)) * (s * ∑ j ∈ Finset.range (2 * q + 1), a j)
          = s * ((2 * (q : ℝ)) * ∑ j ∈ Finset.range (2 * q + 1), a j) := by ring
        _ ≤ s * ((2 * (q : ℝ) + 1) * ∑ j ∈ Finset.range (2 * q), a (j + 1)) :=
              mul_le_mul_of_nonneg_left hsum_bound hs
        _ = ((2 * (q : ℝ) + 1) * s) * ∑ j ∈ Finset.range (2 * q), a (j + 1) := by ring
        _ ≤ (2 * (q : ℝ) * x) * ∑ j ∈ Finset.range (2 * q), a (j + 1) :=
              mul_le_mul_of_nonneg_right hge (Finset.sum_nonneg fun _ _ ↦ ha_nonneg _)
        _ = (2 * (q : ℝ)) * (x * ∑ j ∈ Finset.range (2 * q), a (j + 1)) := by ring
        _ = (2 * (q : ℝ)) * (y * ∑ j ∈ Finset.range (2 * q), a j) := by rw [hyx_shift]
    exact le_of_mul_le_mul_left hmul_2q h2q

/-- Intermediate-value bracketing for ordered singular values: if `σ_k < thresh < σ_1`
(`¬ σ_1 ≤ thresh` and `¬ thresh ≤ σ_k`), then `σ_{i+2} ≤ thresh ≤ σ_{i+1}` for some `i + 1 < k`. -/
theorem exists_rsvdOptIdx_bracket {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (thresh : ℝ)
    (htop : ¬ A.singularValue 0 ≤ thresh) (hbot : ¬ thresh ≤ A.singularValue (k - 1)) :
    ∃ i, i + 1 < k ∧ A.singularValue (i + 1) ≤ thresh ∧ thresh ≤ A.singularValue i := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ r, r < k → thresh < A.singularValue r := by
    intro r hr
    induction r with
    | zero => exact lt_of_not_ge htop
    | succ r ihr =>
        by_contra hle
        push Not at hle
        exact lt_irrefl _ ((ihr (by omega)).trans (hnone r hr hle))
  exact hbot (hall (k - 1) (Nat.sub_lt hk1 zero_lt_one)).le

/-- Optimal index `ℓ` in `\label{eq:index:l}` (`main.tex:948-955`, 0-indexed in `Fin k`):
- `0` when `q = 0` or `σ_{k+1} √(1 + 1/(2q)) ≥ σ_1`,
- `k - 1` when `q ≥ 1` and `σ_{k+1} √(1 + 1/(2q)) ≤ σ_k`,
- `argmax_{j ∈ {i, i+1}} (√(1 - γ_{j+1}²) / σ_{j+1}^{2q})` for the bracketing index `i` with
  `σ_{i+2} ≤ σ_{k+1} √(1 + 1/(2q)) ≤ σ_{i+1}` otherwise. -/
noncomputable def rsvdOptIdx {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k q : ℕ)
    (hk1 : 1 ≤ k) : Fin k :=
  let thresh := A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ)))
  if _hq : q = 0 then ⟨0, hk1⟩
  else if htop : A.singularValue 0 ≤ thresh then ⟨0, hk1⟩
  else if hbot : thresh ≤ A.singularValue (k - 1) then ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
  else
    let hex : ∃ i, i + 1 < k ∧ A.singularValue (i + 1) ≤ thresh ∧
        thresh ≤ A.singularValue i := exists_rsvdOptIdx_bracket A k hk1 thresh htop hbot
    let i := Nat.find hex
    have hi : i + 1 < k := (Nat.find_spec hex).1
    if rsvdSpecObjective A k q (i + 1) ≤ rsvdSpecObjective A k q i then
      ⟨i, by omega⟩
    else
      ⟨i + 1, hi⟩

/-- First branch of `\label{eq:index:l}` (`q = 0`): `rsvdOptIdx A k 0 hk1 = 0`. -/
@[simp]
theorem rsvdOptIdx_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (hk1 : 1 ≤ k) :
    rsvdOptIdx A k 0 hk1 = ⟨0, hk1⟩ := by
  dsimp only [rsvdOptIdx]
  rw [dite_eq_left rfl]

/-- First branch of `\label{eq:index:l}` (`σ_1 ≤ σ_{k+1} √(1 + 1/(2q))`):
`rsvdOptIdx A k q hk1 = 0`. -/
theorem rsvdOptIdx_of_top_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k q : ℕ) (hk1 : 1 ≤ k)
    (htop : A.singularValue 0 ≤ A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ)))) :
    rsvdOptIdx A k q hk1 = ⟨0, hk1⟩ := by
  dsimp only [rsvdOptIdx]
  by_cases hq : q = 0
  · rw [dite_eq_left hq]
  · rw [dite_eq_right hq, dite_eq_left htop]

/-- Third branch of `\label{eq:index:l}` (`q ≠ 0` and `σ_{k+1} √(1 + 1/(2q)) ≤ σ_k < σ_1` or
`¬ σ_1 ≤ thresh`): `rsvdOptIdx A k q hk1 = k - 1`. -/
theorem rsvdOptIdx_of_le_bot {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k q : ℕ) (hk1 : 1 ≤ k)
    (hq : q ≠ 0)
    (htop : ¬ A.singularValue 0 ≤ A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ))))
    (hbot : A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ))) ≤ A.singularValue (k - 1)) :
    rsvdOptIdx A k q hk1 = ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ := by
  dsimp only [rsvdOptIdx]
  rw [dite_eq_right hq, dite_eq_right htop, dite_eq_left hbot]

/-- Middle bracketing branch of `\label{eq:index:l}` (`q ≠ 0` and
`σ_k < σ_{k+1} √(1 + 1/(2q)) < σ_1`): there exists `i` with `i + 1 < k` and
`σ_{i+2} ≤ σ_{k+1} √(1 + 1/(2q)) ≤ σ_{i+1}` (0-indexed `σ_{i+1} ≤ thresh ≤ σ_i`) such that
`rsvdOptIdx A k q hk1` chooses whichever of `i` and `i + 1` maximizes `rsvdSpecObjective`. -/
theorem exists_rsvdOptIdx_middle_branch {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k q : ℕ)
    (hk1 : 1 ≤ k) (hq : q ≠ 0)
    (htop : ¬ A.singularValue 0 ≤ A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ))))
    (hbot : ¬ A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ))) ≤ A.singularValue (k - 1)) :
    ∃ (i : ℕ) (hi : i + 1 < k),
      A.singularValue (i + 1) ≤ A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ))) ∧
      A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ))) ≤ A.singularValue i ∧
      rsvdOptIdx A k q hk1 =
        if rsvdSpecObjective A k q (i + 1) ≤ rsvdSpecObjective A k q i then
          ⟨i, by omega⟩
        else
          ⟨i + 1, hi⟩ := by
  let thresh := A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ)))
  let hex := exists_rsvdOptIdx_bracket A k hk1 thresh htop hbot
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
    (Nat.find_spec hex).2.2, ?_⟩
  dsimp only [rsvdOptIdx]
  rw [dite_eq_right hq, dite_eq_right htop, dite_eq_right hbot]

/-- **Unimodality maximality** (`main.tex:964-968`): `rsvdOptIdx A k q hk1` maximizes
`√(1 - γ_{j+1}²) / σ_{j+1}^{2q}` over all `j : Fin k`. -/
theorem rsvdSpecObjective_le_rsvdOptIdx {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (k q : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ A.rank) (j : Fin k) :
    rsvdSpecObjective A k q j.1 ≤ rsvdSpecObjective A k q (rsvdOptIdx A k q hk1).1 := by
  have hpos : ∀ r, r < k → 0 < A.singularValue r := fun r hr ↦
    (singularValue_pos_iff_lt_rank A r).mpr (hr.trans_le hkr)
  have hsq_eq : ∀ r, r < k →
      rsvdSpecObjective A k q r ^ 2 =
        (A.singularValue r ^ 2 - A.singularValue k ^ 2) / A.singularValue r ^ (4 * q + 2) := by
    intro r hr
    have hpr := hpos r hr
    have hsub : 0 ≤ 1 - svRatio A k r ^ 2 := by
      rw [svRatio_def, div_pow, sub_nonneg, div_le_one (sq_pos_of_pos hpr)]
      exact pow_le_pow_left₀ (Matrix.singularValue_nonneg A k)
        (Matrix.singularValue_antitone A hr.le) 2
    rw [rsvdSpecObjective, div_pow, Real.sq_sqrt hsub, svRatio_def, div_pow,
      one_sub_div (sq_pos_of_pos hpr).ne', div_div, ← pow_mul, ← pow_add,
      show 2 + 2 * q * 2 = 4 * q + 2 by omega]
  have hsq_le_iff : ∀ r₁ r₂, r₁ < k → r₂ < k →
      (rsvdSpecObjective A k q r₁ ≤ rsvdSpecObjective A k q r₂ ↔
        (A.singularValue r₁ ^ 2 - A.singularValue k ^ 2) / A.singularValue r₁ ^ (4 * q + 2) ≤
          (A.singularValue r₂ ^ 2 - A.singularValue k ^ 2) / A.singularValue r₂ ^ (4 * q + 2)) := by
    intro r₁ r₂ hr₁ hr₂
    have hp₁ := hpos r₁ hr₁
    have hp₂ := hpos r₂ hr₂
    have h1 : rsvdSpecObjective A k q r₁ ≤ rsvdSpecObjective A k q r₂ ↔
        rsvdSpecObjective A k q r₁ ^ 2 ≤ rsvdSpecObjective A k q r₂ ^ 2 :=
      (sq_le_sq₀ (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hp₁.le _))
        (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hp₂.le _))).symm
    rw [h1, hsq_eq r₁ hr₁, hsq_eq r₂ hr₂]
  rw [hsq_le_iff j.1 _ j.2 (rsvdOptIdx A k q hk1).2]
  by_cases hq : q = 0
  · have hidx : rsvdOptIdx A k q hk1 = ⟨0, hk1⟩ := by
      dsimp only [rsvdOptIdx]
      rw [dite_eq_left_of_eq_true (eq_true hq)]
    rw [hidx]
    subst hq
    simp only [mul_zero, zero_add]
    have h0 := hpos 0 hk1
    have hj := hpos j.1 j.2
    have hanti : A.singularValue j.1 ≤ A.singularValue 0 :=
      Matrix.singularValue_antitone A (Nat.zero_le _)
    have hxy : A.singularValue j.1 ^ 2 ≤ A.singularValue 0 ^ 2 :=
      pow_le_pow_left₀ (Matrix.singularValue_nonneg A j.1) hanti 2
    rw [div_le_div_iff₀ (sq_pos_of_pos hj) (sq_pos_of_pos h0)]
    nlinarith [sq_nonneg (A.singularValue k)]
  · by_cases htop : A.singularValue 0 ≤
        A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ)))
    · have hidx : rsvdOptIdx A k q hk1 = ⟨0, hk1⟩ := by
        dsimp only [rsvdOptIdx]
        rw [dite_eq_right_of_eq_false (eq_false hq), dite_eq_left_of_eq_true (eq_true htop)]
      rw [hidx]
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
      have h2q : (0 : ℝ) < 2 * (q : ℝ) := by positivity
      have hrad : 0 ≤ 1 + 1 / (2 * (q : ℝ)) := by positivity
      have hthresh_sq : A.singularValue 0 ^ 2 ≤
          A.singularValue k ^ 2 * (1 + 1 / (2 * (q : ℝ))) := by
        have h := pow_le_pow_left₀ (Matrix.singularValue_nonneg A 0) htop 2
        rw [mul_pow, Real.sq_sqrt hrad] at h
        exact h
      have hcond : 2 * (q : ℝ) * A.singularValue 0 ^ 2 ≤
          (2 * (q : ℝ) + 1) * A.singularValue k ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hthresh_sq h2q.le
        have hsimp : 2 * (q : ℝ) * (A.singularValue k ^ 2 * (1 + 1 / (2 * (q : ℝ)))) =
            (2 * (q : ℝ) + 1) * A.singularValue k ^ 2 := by
          field_simp [h2q.ne']
        linarith
      have hanti : A.singularValue j.1 ≤ A.singularValue 0 :=
        Matrix.singularValue_antitone A (Nat.zero_le _)
      have hxy : A.singularValue j.1 ^ 2 ≤ A.singularValue 0 ^ 2 :=
        pow_le_pow_left₀ (Matrix.singularValue_nonneg A j.1) hanti 2
      have hres := (rsvd_unimodal_aux (A.singularValue k ^ 2)
        (A.singularValue j.1 ^ 2) (A.singularValue 0 ^ 2) (sq_nonneg (A.singularValue k))
        (sq_pos_of_pos (hpos j.1 j.2)) hxy q hq1).1 hcond
      rw [← pow_mul, ← pow_mul, show 2 * (2 * q + 1) = 4 * q + 2 by omega] at hres
      exact hres
    · by_cases hbot : A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ))) ≤
          A.singularValue (k - 1)
      · have hidx : rsvdOptIdx A k q hk1 = ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ := by
          dsimp only [rsvdOptIdx]
          rw [dite_eq_right_of_eq_false (eq_false hq), dite_eq_right_of_eq_false (eq_false htop),
            dite_eq_left_of_eq_true (eq_true hbot)]
        rw [hidx]
        have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
        have h2q : (0 : ℝ) < 2 * (q : ℝ) := by positivity
        have hrad : 0 ≤ 1 + 1 / (2 * (q : ℝ)) := by positivity
        have hthresh_sq : A.singularValue k ^ 2 * (1 + 1 / (2 * (q : ℝ))) ≤
            A.singularValue (k - 1) ^ 2 := by
          have h := pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg A k)
            (Real.sqrt_nonneg _)) hbot 2
          rw [mul_pow, Real.sq_sqrt hrad] at h
          exact h
        have hcond : (2 * (q : ℝ) + 1) * A.singularValue k ^ 2 ≤
            2 * (q : ℝ) * A.singularValue (k - 1) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hthresh_sq h2q.le
          have hsimp : 2 * (q : ℝ) * (A.singularValue k ^ 2 * (1 + 1 / (2 * (q : ℝ)))) =
              (2 * (q : ℝ) + 1) * A.singularValue k ^ 2 := by
            field_simp [h2q.ne']
          linarith
        have hanti : A.singularValue (k - 1) ≤ A.singularValue j.1 :=
          Matrix.singularValue_antitone A (by omega)
        have hxy : A.singularValue (k - 1) ^ 2 ≤ A.singularValue j.1 ^ 2 :=
          pow_le_pow_left₀ (Matrix.singularValue_nonneg A (k - 1)) hanti 2
        have hres := (rsvd_unimodal_aux (A.singularValue k ^ 2)
          (A.singularValue (k - 1) ^ 2) (A.singularValue j.1 ^ 2) (sq_nonneg (A.singularValue k))
          (sq_pos_of_pos (hpos (k - 1) (Nat.sub_lt hk1 zero_lt_one)))
          hxy q hq1).2 hcond
        rw [← pow_mul, ← pow_mul, show 2 * (2 * q + 1) = 4 * q + 2 by omega] at hres
        exact hres
      · set hex := exists_rsvdOptIdx_bracket A k hk1
            (A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ)))) htop hbot
        set i := Nat.find hex
        have hi : i + 1 < k := (Nat.find_spec hex).1
        have hhi : A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ))) ≤
            A.singularValue i := (Nat.find_spec hex).2.2
        have hlo : A.singularValue (i + 1) ≤
            A.singularValue k * Real.sqrt (1 + 1 / (2 * (q : ℝ))) := (Nat.find_spec hex).2.1
        have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
        have h2q : (0 : ℝ) < 2 * (q : ℝ) := by positivity
        have hrad : 0 ≤ 1 + 1 / (2 * (q : ℝ)) := by positivity
        have hsimp : 2 * (q : ℝ) * (A.singularValue k ^ 2 * (1 + 1 / (2 * (q : ℝ)))) =
            (2 * (q : ℝ) + 1) * A.singularValue k ^ 2 := by
          field_simp [h2q.ne']
        by_cases hcmp : rsvdSpecObjective A k q (i + 1) ≤ rsvdSpecObjective A k q i
        · have hidx : rsvdOptIdx A k q hk1 = ⟨i, by omega⟩ := by
            dsimp only [rsvdOptIdx]
            rw [dite_eq_right_of_eq_false (eq_false hq), dite_eq_right_of_eq_false (eq_false htop),
              dite_eq_right_of_eq_false (eq_false hbot)]
            change (if rsvdSpecObjective A k q (i + 1) ≤ rsvdSpecObjective A k q i then
              (⟨i, by omega⟩ : Fin k) else (⟨i + 1, hi⟩ : Fin k)) = _
            simp only [hcmp, ↓reduceIte]
          rw [hidx]
          by_cases hji : j.1 ≤ i
          · have hxy : A.singularValue i ^ 2 ≤ A.singularValue j.1 ^ 2 :=
              pow_le_pow_left₀ (Matrix.singularValue_nonneg A i)
                (Matrix.singularValue_antitone A hji) 2
            have hsq_hi : A.singularValue k ^ 2 * (1 + 1 / (2 * (q : ℝ))) ≤
                A.singularValue i ^ 2 := by
              have h := pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg A k)
                (Real.sqrt_nonneg _)) hhi 2
              rw [mul_pow, Real.sq_sqrt hrad] at h
              exact h
            have hmul := mul_le_mul_of_nonneg_left hsq_hi h2q.le
            have hres := (rsvd_unimodal_aux (A.singularValue k ^ 2)
              (A.singularValue i ^ 2) (A.singularValue j.1 ^ 2) (sq_nonneg (A.singularValue k))
              (sq_pos_of_pos (hpos i (by omega))) hxy q hq1).2 (by linarith)
            rw [← pow_mul, ← pow_mul, show 2 * (2 * q + 1) = 4 * q + 2 by omega] at hres
            exact hres
          · have hj_ge : i + 1 ≤ j.1 := by omega
            have hxy : A.singularValue j.1 ^ 2 ≤ A.singularValue (i + 1) ^ 2 :=
              pow_le_pow_left₀ (Matrix.singularValue_nonneg A j.1)
                (Matrix.singularValue_antitone A hj_ge) 2
            have hsq_lo : A.singularValue (i + 1) ^ 2 ≤
                A.singularValue k ^ 2 * (1 + 1 / (2 * (q : ℝ))) := by
              have h := pow_le_pow_left₀ (Matrix.singularValue_nonneg A (i + 1)) hlo 2
              rw [mul_pow, Real.sq_sqrt hrad] at h
              exact h
            have hmul := mul_le_mul_of_nonneg_left hsq_lo h2q.le
            have hle_i1 := (rsvd_unimodal_aux (A.singularValue k ^ 2)
              (A.singularValue j.1 ^ 2) (A.singularValue (i + 1) ^ 2)
              (sq_nonneg (A.singularValue k)) (sq_pos_of_pos (hpos j.1 j.2))
              hxy q hq1).1 (by linarith)
            rw [← pow_mul, ← pow_mul, show 2 * (2 * q + 1) = 4 * q + 2 by omega] at hle_i1
            have hcmp_sq := (hsq_le_iff (i + 1) i hi (by omega)).mp hcmp
            exact hle_i1.trans hcmp_sq
        · have hidx : rsvdOptIdx A k q hk1 = ⟨i + 1, hi⟩ := by
            dsimp only [rsvdOptIdx]
            rw [dite_eq_right_of_eq_false (eq_false hq), dite_eq_right_of_eq_false (eq_false htop),
              dite_eq_right_of_eq_false (eq_false hbot)]
            change (if rsvdSpecObjective A k q (i + 1) ≤ rsvdSpecObjective A k q i then
              (⟨i, by omega⟩ : Fin k) else (⟨i + 1, hi⟩ : Fin k)) = _
            simp only [hcmp, ↓reduceIte]
          rw [hidx]
          by_cases hji : j.1 ≤ i
          · have hxy : A.singularValue i ^ 2 ≤ A.singularValue j.1 ^ 2 :=
              pow_le_pow_left₀ (Matrix.singularValue_nonneg A i)
                (Matrix.singularValue_antitone A hji) 2
            have hsq_hi : A.singularValue k ^ 2 * (1 + 1 / (2 * (q : ℝ))) ≤
                A.singularValue i ^ 2 := by
              have h := pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg A k)
                (Real.sqrt_nonneg _)) hhi 2
              rw [mul_pow, Real.sq_sqrt hrad] at h
              exact h
            have hmul := mul_le_mul_of_nonneg_left hsq_hi h2q.le
            have hle_i := (rsvd_unimodal_aux (A.singularValue k ^ 2)
              (A.singularValue i ^ 2) (A.singularValue j.1 ^ 2) (sq_nonneg (A.singularValue k))
              (sq_pos_of_pos (hpos i (by omega))) hxy q hq1).2 (by linarith)
            rw [← pow_mul, ← pow_mul, show 2 * (2 * q + 1) = 4 * q + 2 by omega] at hle_i
            have hcmp_sq := (hsq_le_iff i (i + 1) (by omega) hi).mp (le_of_not_ge hcmp)
            exact hle_i.trans hcmp_sq
          · have hj_ge : i + 1 ≤ j.1 := by omega
            have hxy : A.singularValue j.1 ^ 2 ≤ A.singularValue (i + 1) ^ 2 :=
              pow_le_pow_left₀ (Matrix.singularValue_nonneg A j.1)
                (Matrix.singularValue_antitone A hj_ge) 2
            have hsq_lo : A.singularValue (i + 1) ^ 2 ≤
                A.singularValue k ^ 2 * (1 + 1 / (2 * (q : ℝ))) := by
              have h := pow_le_pow_left₀ (Matrix.singularValue_nonneg A (i + 1)) hlo 2
              rw [mul_pow, Real.sq_sqrt hrad] at h
              exact h
            have hmul := mul_le_mul_of_nonneg_left hsq_lo h2q.le
            have hres := (rsvd_unimodal_aux (A.singularValue k ^ 2)
              (A.singularValue j.1 ^ 2) (A.singularValue (i + 1) ^ 2)
              (sq_nonneg (A.singularValue k)) (sq_pos_of_pos (hpos j.1 j.2))
              hxy q hq1).1 (by linarith)
            rw [← pow_mul, ← pow_mul, show 2 * (2 * q + 1) = 4 * q + 2 by omega] at hres
            exact hres

end OptimalIndex

end Papers.arxiv_2206_08793
