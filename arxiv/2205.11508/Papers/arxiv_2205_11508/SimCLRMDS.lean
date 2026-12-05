module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2205_11508.SimCLR

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum

/-!
# SimCLR Step 2: Optimal Representation, Dimensional Collapse, and MDS Equivalence

This module formalizes Step 2 of the contrastive-learning analysis (optimal SimCLR representation,
dimensional collapse, Torgerson double-centering, row-KL / cross-entropy minimization, and
equivalences with ISOMAP, Multi-Dimensional Scaling, and Kernel MDS / Kernel PCA) of Randall
Balestriero and Yann LeCun, *Contrastive and Non-Contrastive Self-Supervised Learning Recover
Global and Local Spectral Embedding Methods* (`arXiv:2205.11508v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».posSemidef_eq_zero_of_diag_zero`,
  `Papers.«arxiv-2205.11508».simclrEuclidLoss_reluGraphEst_zero_counterexample`: collapse of
  zero-diagonal positive semidefinite target matrices to `0` and non-vanishing Euclidean ReLU loss
  on `N = 2`.
* `Papers.«arxiv-2205.11508».simclrOptimalRepr`,
  `Papers.«arxiv-2205.11508».singularValues_eq_eigenvalues₀_of_posSemidef`,
  `Papers.«arxiv-2205.11508».rank_simclrOptimalRepr_mul_transpose`,
  `Papers.«arxiv-2205.11508».rank_simclrOptimalRepr`,
  `Papers.«arxiv-2205.11508».sum_sq_eigenvalues₀_le_mdsLoss`,
  `Papers.«arxiv-2205.11508».mdsLoss_simclrOptimalRepr`: optimal rank-`min K (rank G)` outer-product
  representation and Mirsky–Eckart–Young Frobenius attainment.
* `Papers.«arxiv-2205.11508».reluGraphEst_pairwiseSqDistMatrix_eq_of_le`,
  `Papers.«arxiv-2205.11508».centeringMatrix_mul_pairwiseSqDistMatrix_mul`,
  `Papers.«arxiv-2205.11508».centeringMatrix_simclr_reluGraphEst_isomap`: Torgerson double-centering
  identity linking Euclidean ReLU graph matching to `G + I - (2 / τ) Z Zᵀ`.
* `Papers.«arxiv-2205.11508».simclrCrossEntropyLoss_self_le`,
  `Papers.«arxiv-2205.11508».simclrCrossEntropyLoss_eq_self_iff`,
  `Papers.«arxiv-2205.11508».simclrCrossEntropyLoss_self_le_of_offDiag_pos`: Gibbs' inequality for
  the row-normalized SimCLR cross-entropy objective.
* `Papers.«arxiv-2205.11508».mdsLoss_eq_gram_mds_iff`,
  `Papers.«arxiv-2205.11508».add_one_mulVec_eigenvectorBasis`,
  `Papers.«arxiv-2205.11508».eigenvalues₀_add_one`,
  `Papers.«arxiv-2205.11508».kernelMdsLoss_eq_mdsLoss`,
  `Papers.«arxiv-2205.11508».kernelPcaHead`,
  `Papers.«arxiv-2205.11508».sum_sq_eigenvalues₀_le_kernelMdsLoss`,
  `Papers.«arxiv-2205.11508».kernelMdsLoss_kernelPcaHead`: equivalences with classical MDS, ISOMAP
  identity-shift spectra, and input-space Kernel MDS / Kernel PCA.

## Source correspondence

* `content/simclr.tex`: `\label{sec:simclr_second}`, `\label{eq:simCLR2}`, `\label{thm:simclr}`,
  `\label{sec:simclr_isomap}`, `\label{thm:simclr_mds}`, and the input-space Kernel MDS / Kernel PCA
  proposition.
* `content/proof.tex`: `\label{proof:simclr}`, `\label{proof:simclr_mds}`.

## Formalization notes

See `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for genuine mathematical
discrepancies verified in this module: every positive semidefinite zero-diagonal matrix `G` vanishes
identically, and uncentered `reluGraphEst` Euclidean loss is positive (`2 ≠ 0` on `N = 2`), whereas
double-centering via `centeringMatrix` recovers the exact ISOMAP identity on
`G + I - (2 / τ) Z Zᵀ`.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius

/-! ### Frobenius Norm and Orthogonal Conjugation Helpers -/

private theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

private theorem frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem frobenius_norm_sq_orthogonal_conj {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hUtU : Uᵀ * U = 1) (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖U * M * Uᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul]
  have htr : (U * M * Uᵀ)ᵀ * (U * M * Uᵀ) = U * (Mᵀ * M) * Uᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc U * (Mᵀ * Uᵀ) * (U * M * Uᵀ)
        = U * Mᵀ * (Uᵀ * U) * M * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Mᵀ * M) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]

private theorem frobenius_norm_sq_diagonal {N : ℕ} (d : Fin N → ℝ) :
    ‖Matrix.diagonal d‖ ^ 2 = ∑ i : Fin N, d i ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne d (Ne.symm hji)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem rank_orthogonal_conj {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hUUt : U * Uᵀ = 1) (M : Matrix (Fin N) (Fin N) ℝ) :
    (U * M * Uᵀ).rank = M.rank := by
  have hdet : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hUUt, Matrix.det_one]
  have huU : IsUnit U.det := IsUnit.of_mul_eq_one Uᵀ.det hdet
  have huUt : IsUnit Uᵀ.det := IsUnit.of_mul_eq_one U.det (mul_comm Uᵀ.det U.det ▸ hdet)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Uᵀ (U * M) huUt,
    Matrix.rank_mul_eq_right_of_isUnit_det U M huU]

/-! ### Zero-Diagonal Positive Semidefinite Collapse Counterexample -/

/-- Every positive semidefinite matrix `G` with zero diagonal is identically `0`. -/
theorem posSemidef_eq_zero_of_diag_zero {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hdiag : ∀ i : Fin N, G i i = 0) :
    G = 0 := by
  have htr : G.trace = 0 := by simp [Matrix.trace, hdiag]
  exact hG.trace_eq_zero_iff.mp htr

/-- Counterexample on `N = 2, K = 2, τ = 1` showing that on the unique zero-diagonal positive
semidefinite matrix `G = 0`, the uncentered Euclidean ReLU loss `simclrEuclidLoss` at `Z = 0`
equals `2 ≠ 0`. -/
theorem simclrEuclidLoss_reluGraphEst_zero_counterexample :
    let G : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
    G.PosSemidef ∧ IsSymmetricGraph G ∧ (∀ i j : Fin 2, pairwiseSqDistMatrix Z i j ≤ 1) ∧
      simclrEuclidLoss G (reluGraphEst 1 (pairwiseSqDistMatrix Z)) = 2 ∧
      simclrEuclidLoss G (reluGraphEst 1 (pairwiseSqDistMatrix Z)) ≠ 0 := by
  dsimp only
  refine ⟨Matrix.PosSemidef.zero, ?_, ?_, ?_, ?_⟩
  · rw [isSymmetricGraph_iff, isZeroDiagNonneg_iff]
    exact ⟨Matrix.isSymm_zero, fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩
  · intro i j
    simp [pairwiseSqDistMatrix_apply]
  · rw [simclrEuclidLoss_def, zero_sub, norm_neg, frobenius_norm_sq_eq_sum_sq]
    simp [Fin.sum_univ_two, reluGraphEst_apply, onesMatrix_apply, pairwiseSqDistMatrix_apply]
    norm_num
  · rw [simclrEuclidLoss_def, zero_sub, norm_neg, frobenius_norm_sq_eq_sum_sq]
    simp [Fin.sum_univ_two, reluGraphEst_apply, onesMatrix_apply, pairwiseSqDistMatrix_apply]

/-! ### Optimal SimCLR Outer-Product Representation and Eckart–Young Collapse -/

/-- Singular values of `toEuclideanLin G` coincide with the ordered eigenvalues
`hG.isHermitian.eigenvalues₀` for any positive semidefinite matrix `G`. -/
theorem singularValues_eq_eigenvalues₀_of_posSemidef {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (i : Fin (Fintype.card (Fin N))) :
    (toEuclideanLin G).singularValues i = hG.isHermitian.eigenvalues₀ i := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hb (j : Fin (Fintype.card (Fin N))) :
      (LinearMap.adjoint (toEuclideanLin G) ∘ₗ toEuclideanLin G) (b j) =
        (hG.isHermitian.eigenvalues₀ j ^ 2) • b j := by
    have h1 : toEuclideanLin G (b j) = hG.isHermitian.eigenvalues₀ j • b j :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace j
    rw [LinearMap.comp_apply, h1, map_smul, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hG.isHermitian.eq, h1, smul_smul, sq]
  have hanti : Antitone fun j : Fin (Fintype.card (Fin N)) ↦ hG.isHermitian.eigenvalues₀ j ^ 2 :=
    fun _ _ hjk ↦ pow_le_pow_left₀ (hG.eigenvalues₀_nonneg _)
      (hG.isHermitian.eigenvalues₀_antitone hjk) 2
  have hsq :=
    (toEuclideanLin G).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti hb i
  exact (sq_eq_sq₀ ((toEuclideanLin G).singularValues_nonneg _) (hG.eigenvalues₀_nonneg i)).mp hsq

/-- Optimal `N × K` representation $Z^* = (U_G \Sigma_G^{1/2})_{:, 1:K}$ constructed from the
ordered orthonormal eigenvectors and square-root eigenvalues of a positive semidefinite target
matrix `G`. -/
noncomputable def simclrOptimalRepr {N : ℕ} (K : ℕ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) : Matrix (Fin N) (Fin K) ℝ :=
  Matrix.of fun i k ↦
    if hk : (k : ℕ) < N then
      let r : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩
      let idx : Fin N := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) r
      Real.sqrt (hG.isHermitian.eigenvalues₀ r) * (hG.isHermitian.eigenvectorBasis idx) i
    else 0

theorem simclrOptimalRepr_def {N : ℕ} (K : ℕ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) :
    simclrOptimalRepr K hG = Matrix.of fun (i : Fin N) (k : Fin K) ↦
      if hk : (k : ℕ) < N then
        let r : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩
        let idx : Fin N := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) r
        Real.sqrt (hG.isHermitian.eigenvalues₀ r) * (hG.isHermitian.eigenvectorBasis idx) i
      else 0 := by rfl

@[simp]
theorem simclrOptimalRepr_apply {N : ℕ} (K : ℕ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (i : Fin N) (k : Fin K) :
    simclrOptimalRepr K hG i k =
      if hk : (k : ℕ) < N then
        let r : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩
        let idx : Fin N := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) r
        Real.sqrt (hG.isHermitian.eigenvalues₀ r) * (hG.isHermitian.eigenvectorBasis idx) i
      else 0 := by rfl

private noncomputable def orderedEigenPerm (N : ℕ) : Fin N ≃ Fin N :=
  (finCongr (Fintype.card_fin N).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))

private noncomputable def orderedEigenMatrix {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsHermitian) : Matrix (Fin N) (Fin N) ℝ :=
  (hG.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ).submatrix id (orderedEigenPerm N)

private theorem orderedEigenMatrix_orthogonal {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsHermitian) :
    (orderedEigenMatrix hG)ᵀ * orderedEigenMatrix hG = 1 ∧
      orderedEigenMatrix hG * (orderedEigenMatrix hG)ᵀ = 1 := by
  set U := (hG.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  set π := orderedEigenPerm N
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hG.eigenvectorUnitary
  constructor
  · ext i j
    have h1 : ((orderedEigenMatrix hG)ᵀ * orderedEigenMatrix hG) i j = (Uᵀ * U) (π i) (π j) := by
      simp only [orderedEigenMatrix, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq, U, π]
    rw [h1, hUtU]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (π.injective.ne hij)]
  · ext i j
    have h1 : (orderedEigenMatrix hG * (orderedEigenMatrix hG)ᵀ) i j = (U * Uᵀ) i j := by
      simp only [orderedEigenMatrix, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq]
      exact π.sum_comp fun idx ↦ U i idx * U j idx
    rw [h1, hUUt]

private theorem eq_orderedEigenMatrix_conj {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsHermitian) :
    G = orderedEigenMatrix hG *
        Matrix.diagonal
          (fun r : Fin N ↦ hG.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm r)) *
        (orderedEigenMatrix hG)ᵀ := by
  set U := (hG.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  set π := orderedEigenPerm N
  ext i j
  have hGij : G i j = ∑ idx : Fin N, hG.eigenvalues idx * U i idx * U j idx := by
    simpa [U] using hG.apply_eq_sum_eigenvalues i j
  rw [hGij, Matrix.mul_apply, ← π.sum_comp (fun idx ↦ hG.eigenvalues idx * U i idx * U j idx)]
  simp_rw [Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have heig : hG.eigenvalues (π r) =
      hG.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm r) :=
    hG.eigenvalues_apply_equivOfCardEq (Fin.cast (Fintype.card_fin N).symm r)
  simp only [orderedEigenMatrix, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply, U, π]
  rw [heig]
  ring

private theorem simclrOptimalRepr_mul_transpose_eq {N : ℕ} (K : ℕ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) :
    simclrOptimalRepr K hG * (simclrOptimalRepr K hG)ᵀ =
      orderedEigenMatrix hG.isHermitian *
        Matrix.diagonal (fun r : Fin N ↦
          if (r : ℕ) < K then
            hG.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm r)
          else 0) *
        (orderedEigenMatrix hG.isHermitian)ᵀ := by
  ext i j
  have hLHS : ∑ k : Fin K, simclrOptimalRepr K hG i k * simclrOptimalRepr K hG j k =
      ∑ m : Fin (min K N),
        hG.isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm (Fin.castLE (min_le_right K N) m)) *
          (hG.isHermitian.eigenvectorBasis
            (orderedEigenPerm N (Fin.castLE (min_le_right K N) m))) i *
          (hG.isHermitian.eigenvectorBasis
            (orderedEigenPerm N (Fin.castLE (min_le_right K N) m))) j := by
    symm
    refine Finset.sum_bij_ne_zero
      (fun m _ _ ↦ Fin.castLE (min_le_left K N) m)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective (min_le_left K N) h)
      ?_ ?_
    · intro k _ hne
      have hkN : (k : ℕ) < N := by
        by_contra hge
        simp [simclrOptimalRepr_apply, hge] at hne
      have hkM : (k : ℕ) < min K N := Nat.lt_min.mpr ⟨k.isLt, hkN⟩
      refine ⟨⟨k.1, hkM⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
      intro h0
      apply hne
      simp only [simclrOptimalRepr_apply, hkN, ↓reduceDIte]
      set c := Fin.cast (Fintype.card_fin N).symm ⟨k.1, hkN⟩
      have hsq : Real.sqrt (hG.isHermitian.eigenvalues₀ c) *
          Real.sqrt (hG.isHermitian.eigenvalues₀ c) = hG.isHermitian.eigenvalues₀ c :=
        Real.mul_self_sqrt (hG.eigenvalues₀_nonneg c)
      have heq : (Real.sqrt (hG.isHermitian.eigenvalues₀ c) *
            (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨k.1, hkN⟩)) i) *
          (Real.sqrt (hG.isHermitian.eigenvalues₀ c) *
            (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨k.1, hkN⟩)) j) =
          hG.isHermitian.eigenvalues₀ c *
            (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨k.1, hkN⟩)) i *
            (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨k.1, hkN⟩)) j := by
        calc (Real.sqrt (hG.isHermitian.eigenvalues₀ c) *
                (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨k.1, hkN⟩)) i) *
              (Real.sqrt (hG.isHermitian.eigenvalues₀ c) *
                (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨k.1, hkN⟩)) j)
            = (Real.sqrt (hG.isHermitian.eigenvalues₀ c) *
                Real.sqrt (hG.isHermitian.eigenvalues₀ c)) *
                (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨k.1, hkN⟩)) i *
                (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨k.1, hkN⟩)) j := by ring
          _ = _ := by rw [hsq]
      exact heq.trans h0
    · intro m _ _
      have hmN : (m : ℕ) < N := m.isLt.trans_le (min_le_right K N)
      simp only [simclrOptimalRepr_apply, Fin.val_castLE, hmN, ↓reduceDIte]
      set c := Fin.cast (Fintype.card_fin N).symm ⟨m.1, hmN⟩
      have hsq : Real.sqrt (hG.isHermitian.eigenvalues₀ c) *
          Real.sqrt (hG.isHermitian.eigenvalues₀ c) = hG.isHermitian.eigenvalues₀ c :=
        Real.mul_self_sqrt (hG.eigenvalues₀_nonneg c)
      have hperm : orderedEigenPerm N ⟨m.1, hmN⟩ =
          Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) c := rfl
      rw [← hperm]
      calc hG.isHermitian.eigenvalues₀ c *
              (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨m.1, hmN⟩)) i *
              (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨m.1, hmN⟩)) j
          = (Real.sqrt (hG.isHermitian.eigenvalues₀ c) *
              Real.sqrt (hG.isHermitian.eigenvalues₀ c)) *
              (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨m.1, hmN⟩)) i *
              (hG.isHermitian.eigenvectorBasis (orderedEigenPerm N ⟨m.1, hmN⟩)) j := by rw [hsq]
        _ = _ := by ring
  have hRHS : (∑ r : Fin N,
      orderedEigenMatrix hG.isHermitian i r *
        (if (r : ℕ) < K then
          hG.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm r)
        else 0) *
        orderedEigenMatrix hG.isHermitian j r) =
      ∑ m : Fin (min K N),
        hG.isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm (Fin.castLE (min_le_right K N) m)) *
          (hG.isHermitian.eigenvectorBasis
            (orderedEigenPerm N (Fin.castLE (min_le_right K N) m))) i *
          (hG.isHermitian.eigenvectorBasis
            (orderedEigenPerm N (Fin.castLE (min_le_right K N) m))) j := by
    symm
    refine Finset.sum_bij_ne_zero
      (fun m _ _ ↦ Fin.castLE (min_le_right K N) m)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective (min_le_right K N) h)
      ?_ ?_
    · intro r _ hne
      have hrK : (r : ℕ) < K := by
        by_contra hge
        simp [hge] at hne
      have hrM : (r : ℕ) < min K N := Nat.lt_min.mpr ⟨hrK, r.isLt⟩
      refine ⟨⟨r.1, hrM⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
      intro h0
      apply hne
      simp only [orderedEigenMatrix, Matrix.submatrix_apply, id_eq,
        IsHermitian.eigenvectorUnitary_apply, hrK, ↓reduceIte]
      have hcast : Fin.castLE (min_le_right K N) ⟨r.1, hrM⟩ = r := Fin.ext rfl
      rw [hcast] at h0
      linarith
    · intro m _ _
      have hmK : (m : ℕ) < K := m.isLt.trans_le (min_le_left K N)
      simp only [orderedEigenMatrix, Matrix.submatrix_apply, id_eq,
        IsHermitian.eigenvectorUnitary_apply, Fin.val_castLE, hmK, ↓reduceIte]
      ring
  have h1 : (simclrOptimalRepr K hG * (simclrOptimalRepr K hG)ᵀ) i j =
      ∑ k : Fin K, simclrOptimalRepr K hG i k * simclrOptimalRepr K hG j k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h2 : (orderedEigenMatrix hG.isHermitian *
        Matrix.diagonal (fun r : Fin N ↦
          if (r : ℕ) < K then
            hG.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm r)
          else 0) *
        (orderedEigenMatrix hG.isHermitian)ᵀ) i j =
      ∑ r : Fin N,
        orderedEigenMatrix hG.isHermitian i r *
          (if (r : ℕ) < K then
            hG.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm r)
          else 0) *
          orderedEigenMatrix hG.isHermitian j r := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact h1.trans (hLHS.trans (hRHS.symm.trans h2.symm))

private theorem eigenvalues₀_ne_zero_iff_lt_rank {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (i : Fin (Fintype.card (Fin N))) :
    hG.isHermitian.eigenvalues₀ i ≠ 0 ↔ (i : ℕ) < G.rank := by
  constructor
  · intro hne
    by_contra hge
    exact hne (hG.eigenvalues₀_eq_zero_of_rank_le le_rfl i (not_lt.mp hge))
  · intro hlt hzero
    have hall : ∀ j : Fin (Fintype.card (Fin N)), (i : ℕ) ≤ (j : ℕ) →
        hG.isHermitian.eigenvalues₀ j = 0 := by
      intro j hij
      have hle : hG.isHermitian.eigenvalues₀ j ≤ hG.isHermitian.eigenvalues₀ i :=
        hG.isHermitian.eigenvalues₀_antitone hij
      linarith [hG.eigenvalues₀_nonneg j]
    have hrank_le : G.rank ≤ (i : ℕ) := (hG.rank_le_iff_eigenvalues₀_eq_zero i).mpr hall
    omega

/-- The outer product `simclrOptimalRepr K hG * (simclrOptimalRepr K hG)ᵀ` has rank
`min K G.rank`. -/
theorem rank_simclrOptimalRepr_mul_transpose {N : ℕ} (K : ℕ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) :
    (simclrOptimalRepr K hG * (simclrOptimalRepr K hG)ᵀ).rank = min K G.rank := by
  rw [simclrOptimalRepr_mul_transpose_eq K hG,
    rank_orthogonal_conj (orderedEigenMatrix_orthogonal hG.isHermitian).2, Matrix.rank_diagonal]
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun r : Fin N ↦
      (if (r : ℕ) < K then
        hG.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm r)
      else 0) ≠ 0) =
      Finset.univ.filter (fun r : Fin N ↦ (r : ℕ) < min K G.rank) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Nat.lt_min]
    by_cases hrK : (r : ℕ) < K
    · simp only [hrK, ite_true, true_and]
      have hiff :=
        eigenvalues₀_ne_zero_iff_lt_rank hG (Fin.cast (Fintype.card_fin N).symm r)
      simpa using hiff
    · simp [hrK]
  rw [hfilt, Fin.card_filter_val_lt]
  have hrN : G.rank ≤ N := by simpa [Fintype.card_fin] using G.rank_le_card_width
  exact min_eq_right ((min_le_right K G.rank).trans hrN)

/-- Dimensional collapse of the optimal SimCLR representation: `simclrOptimalRepr K hG` has matrix
rank `min K G.rank`. -/
theorem rank_simclrOptimalRepr {N : ℕ} (K : ℕ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) :
    (simclrOptimalRepr K hG).rank = min K G.rank := by
  rw [← Matrix.rank_self_mul_transpose (simclrOptimalRepr K hG)]
  exact rank_simclrOptimalRepr_mul_transpose K hG

/-- Global Mirsky–Eckart–Young lower bound on `mdsLoss G Z` for every `N × K` representation `Z`. -/
theorem sum_sq_eigenvalues₀_le_mdsLoss {N : ℕ} {K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (Z : Matrix (Fin N) (Fin K) ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin N)) ↦ K ≤ (i : ℕ)),
      (hG.isHermitian.eigenvalues₀ i) ^ 2) ≤ mdsLoss G Z := by
  rw [mdsLoss_def]
  have hrank : (Z * Zᵀ).rank ≤ K := by
    rw [Matrix.rank_self_mul_transpose]
    simpa [Fintype.card_fin] using Z.rank_le_card_width
  have hbound := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le G hrank
  refine le_trans ?_ hbound
  refine le_of_eq (Finset.sum_bij (fun i _ ↦ Fin.cast (min_self _).symm i) ?_ ?_ ?_ ?_)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congr_arg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨Fin.cast (min_self _) j, by simp [hj], Fin.ext rfl⟩
  · intro i _
    have hcast :
        (toEuclideanLin G).singularValues (Fin.cast (min_self _).symm i) =
          (toEuclideanLin G).singularValues i := rfl
    rw [hcast, singularValues_eq_eigenvalues₀_of_posSemidef hG i]

/-- Exact Frobenius attainment of the tail eigenvalue sum by `simclrOptimalRepr K hG`. -/
theorem mdsLoss_simclrOptimalRepr {N : ℕ} (K : ℕ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) :
    mdsLoss G (simclrOptimalRepr K hG) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin N)) ↦ K ≤ (i : ℕ)),
        (hG.isHermitian.eigenvalues₀ i) ^ 2 := by
  rw [mdsLoss_def]
  have hsub : G - simclrOptimalRepr K hG * (simclrOptimalRepr K hG)ᵀ =
      orderedEigenMatrix hG.isHermitian *
        Matrix.diagonal (fun r : Fin N ↦
          if K ≤ (r : ℕ) then
            hG.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm r)
          else 0) *
        (orderedEigenMatrix hG.isHermitian)ᵀ := by
    have h1 := eq_orderedEigenMatrix_conj hG.isHermitian
    have h2 := simclrOptimalRepr_mul_transpose_eq K hG
    refine (congr_arg₂ (· - ·) h1 h2).trans ?_
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
      by_cases ha : (a : ℕ) < K
      · simp [ha, not_le.mpr ha]
      · simp [ha, not_lt.mp ha]
    · simp [Matrix.diagonal_apply_ne _ hab]
  rw [hsub, frobenius_norm_sq_orthogonal_conj (orderedEigenMatrix_orthogonal hG.isHermitian).1,
    frobenius_norm_sq_diagonal]
  rw [Finset.sum_filter]
  refine Finset.sum_bij (fun r _ ↦ Fin.cast (Fintype.card_fin N).symm r) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
  · intro i _; exact ⟨Fin.cast (Fintype.card_fin N) i, Finset.mem_univ _, Fin.ext rfl⟩
  · intro r _
    by_cases hr : K ≤ (r : ℕ) <;> simp [hr]

/-! ### Double-Centered ReLU ISOMAP / Torgerson Identity -/

/-- When all pairwise squared Euclidean distances of `Z` are bounded by `τ > 0`, `reluGraphEst`
drops the `ReLU` clipping and equals $\mathbf{1}\mathbf{1}^T - I - \tau^{-1} D$. -/
theorem reluGraphEst_pairwiseSqDistMatrix_eq_of_le {N K : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {Z : Matrix (Fin N) (Fin K) ℝ}
    (hZ : ∀ i j : Fin N, pairwiseSqDistMatrix Z i j ≤ τ) :
    reluGraphEst τ (pairwiseSqDistMatrix Z) =
      onesMatrix N - 1 - τ⁻¹ • pairwiseSqDistMatrix Z := by
  ext i j
  rw [reluGraphEst_apply]
  by_cases hij : i = j
  · subst hij
    simp [onesMatrix_apply]
  · refine max_eq_right ?_
    simp only [Matrix.sub_apply, onesMatrix_apply, Matrix.one_apply_ne hij, sub_zero,
      Matrix.smul_apply, smul_eq_mul]
    have hmul : τ⁻¹ * pairwiseSqDistMatrix Z i j ≤ 1 := by
      calc τ⁻¹ * pairwiseSqDistMatrix Z i j
          ≤ τ⁻¹ * τ := mul_le_mul_of_nonneg_left (hZ i j) (inv_nonneg.mpr hτ.le)
        _ = 1 := inv_mul_cancel₀ hτ.ne'
    linarith

/-- Classical Torgerson double-centering identity:
$-\frac{1}{2} H D(Z) H = H Z Z^T H$ for $H = I_N - \frac{1}{N}\mathbf{1}\mathbf{1}^T$. -/
theorem centeringMatrix_mul_pairwiseSqDistMatrix_mul {N K : ℕ} (hN : 0 < N)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    -(2 : ℝ)⁻¹ • (centeringMatrix N * pairwiseSqDistMatrix Z * centeringMatrix N) =
      centeringMatrix N * (Z * Zᵀ) * centeringMatrix N := by
  let sqNormVec : Fin N → ℝ := fun i ↦ ∑ k : Fin K, Z i k ^ 2
  have hexp : pairwiseSqDistMatrix Z =
      (rowConstMatrix N sqNormVec)ᵀ + rowConstMatrix N sqNormVec - (2 : ℝ) • (Z * Zᵀ) := by
    ext i j
    simp only [pairwiseSqDistMatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.transpose_apply, rowConstMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, sqNormVec]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hrow0 : centeringMatrix N * rowConstMatrix N sqNormVec = 0 :=
    centeringMatrix_mul_rowConstMatrix hN sqNormVec
  have hcol0 : (rowConstMatrix N sqNormVec)ᵀ * centeringMatrix N = 0 := by
    rw [← centeringMatrix_transpose N, ← Matrix.transpose_mul, hrow0, Matrix.transpose_zero]
  rw [hexp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc (centeringMatrix N) (rowConstMatrix N sqNormVec)ᵀ (centeringMatrix N),
    hcol0, Matrix.mul_zero, hrow0, Matrix.zero_mul, add_zero, zero_sub,
    Matrix.mul_smul, Matrix.smul_mul, smul_neg, neg_smul, neg_neg, smul_smul]
  norm_num

/-- Torgerson double-centering identity for the SimCLR ReLU graph-matching residual: under
$\max_{i,j} D_{i,j} \le \tau$, double-centering reduces the residual to
$H (G + I - \frac{2}{\tau} Z Z^T) H$. -/
theorem centeringMatrix_simclr_reluGraphEst_isomap {N K : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    (G : Matrix (Fin N) (Fin N) ℝ) {Z : Matrix (Fin N) (Fin K) ℝ}
    (hZ : ∀ i j : Fin N, pairwiseSqDistMatrix Z i j ≤ τ) :
    centeringMatrix N * (G - reluGraphEst τ (pairwiseSqDistMatrix Z)) * centeringMatrix N =
        centeringMatrix N * (G + 1 - (2 / τ) • (Z * Zᵀ)) * centeringMatrix N ∧
      -(2 : ℝ)⁻¹ • (centeringMatrix N *
          (reluGraphEst τ (pairwiseSqDistMatrix Z) - G) * centeringMatrix N) =
        (2 : ℝ)⁻¹ • (centeringMatrix N * (G + 1 - (2 / τ) • (Z * Zᵀ)) * centeringMatrix N) := by
  rw [reluGraphEst_pairwiseSqDistMatrix_eq_of_le hτ hZ]
  have hsub : G - (onesMatrix N - 1 - τ⁻¹ • pairwiseSqDistMatrix Z) =
      G + 1 - onesMatrix N + τ⁻¹ • pairwiseSqDistMatrix Z := by abel
  have htorg : centeringMatrix N * pairwiseSqDistMatrix Z * centeringMatrix N =
      (-2 : ℝ) • (centeringMatrix N * (Z * Zᵀ) * centeringMatrix N) := by
    rw [← centeringMatrix_mul_pairwiseSqDistMatrix_mul hN Z]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hmain :
      centeringMatrix N * (G - (onesMatrix N - 1 - τ⁻¹ • pairwiseSqDistMatrix Z)) *
          centeringMatrix N =
        centeringMatrix N * (G + 1 - (2 / τ) • (Z * Zᵀ)) * centeringMatrix N := by
    rw [hsub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      centeringMatrix_mul_onesMatrix hN, Matrix.zero_mul, sub_zero,
      Matrix.mul_smul, Matrix.smul_mul, htorg, smul_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨hmain, ?_⟩
  have hneg : (onesMatrix N - 1 - τ⁻¹ • pairwiseSqDistMatrix Z) - G =
      -(G - (onesMatrix N - 1 - τ⁻¹ • pairwiseSqDistMatrix Z)) := by abel
  rw [hneg, Matrix.mul_neg, Matrix.neg_mul, hmain, smul_neg, neg_smul, neg_neg]

/-! ### Cross-Entropy / Row-KL Gibbs Inequality -/

private theorem row_kl_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hsupp : 0 < p → 0 < q) :
    0 ≤ p * Real.log p - p * Real.log q - p + q := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simpa using hq
  · have hq_pos : 0 < q := hsupp hp_pos
    have hexp : Real.log (q / p) + 1 ≤ q / p := by
      have h := Real.add_one_le_exp (Real.log (q / p))
      rwa [Real.exp_log (div_pos hq_pos hp_pos)] at h
    have hmul : 0 ≤ p * (q / p - (Real.log (q / p) + 1)) :=
      mul_nonneg hp_pos.le (sub_nonneg.mpr hexp)
    have hid : p * (q / p - (Real.log (q / p) + 1)) =
        p * Real.log p - p * Real.log q - p + q := by
      rw [Real.log_div hq_pos.ne' hp_pos.ne']
      field_simp [hp_pos.ne']
      ring
    rwa [← hid]

private theorem row_kl_eq_zero_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hsupp : 0 < p → 0 < q) :
    p * Real.log p - p * Real.log q - p + q = 0 ↔ p = q := by
  constructor
  · intro heq
    rcases hp.eq_or_lt with rfl | hp_pos
    · simp only [zero_mul, sub_zero, zero_add] at heq
      exact heq.symm
    · have hq_pos : 0 < q := hsupp hp_pos
      have hid : p * (q / p - (Real.log (q / p) + 1)) =
          p * Real.log p - p * Real.log q - p + q := by
        rw [Real.log_div hq_pos.ne' hp_pos.ne']
        field_simp [hp_pos.ne']
        ring
      have hsub : q / p - (Real.log (q / p) + 1) = 0 :=
        (mul_eq_zero.mp (hid.trans heq)).resolve_left hp_pos.ne'
      have hlog : Real.log (q / p) = 0 := by
        by_contra hne
        have hlt := Real.add_one_lt_exp hne
        rw [Real.exp_log (div_pos hq_pos hp_pos)] at hlt
        linarith
      have hdiv : q / p = 1 := by
        rw [← Real.exp_log (div_pos hq_pos hp_pos), hlog, Real.exp_zero]
      exact ((div_eq_one_iff_eq hp_pos.ne').mp hdiv).symm
  · rintro rfl
    ring

private theorem simclrCrossEntropyLoss_sub_self_eq_kl {N : ℕ}
    {G Ghat : Matrix (Fin N) (Fin N) ℝ} (hG : IsRightStochasticGraph G)
    (hGhat : IsRightStochasticGraph Ghat) :
    simclrCrossEntropyLoss G Ghat - simclrCrossEntropyLoss G G =
      ∑ i : Fin N, ∑ j : Fin N,
        (G i j * Real.log (G i j) - G i j * Real.log (Ghat i j) - G i j + Ghat i j) := by
  rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff] at hG hGhat
  rw [simclrCrossEntropyLoss_def, simclrCrossEntropyLoss_def, neg_sub_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : ∑ j : Fin N,
      (G i j * Real.log (G i j) - G i j * Real.log (Ghat i j) - G i j + Ghat i j) =
      (∑ j : Fin N, (G i j * Real.log (G i j) - G i j * Real.log (Ghat i j))) -
        (∑ j : Fin N, G i j) + ∑ j : Fin N, Ghat i j := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit, hG.2 i, hGhat.2 i, sub_add_cancel, Finset.sum_sub_distrib]

/-- Gibbs' inequality for the SimCLR cross-entropy loss on right-stochastic graphs whenever
`Ghat` is positive on the support of `G`. -/
theorem simclrCrossEntropyLoss_self_le {N : ℕ} {G Ghat : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsRightStochasticGraph G) (hGhat : IsRightStochasticGraph Ghat)
    (hsupp : ∀ i j : Fin N, 0 < G i j → 0 < Ghat i j) :
    simclrCrossEntropyLoss G G ≤ simclrCrossEntropyLoss G Ghat := by
  have hdiff := simclrCrossEntropyLoss_sub_self_eq_kl hG hGhat
  rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff] at hG hGhat
  have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      (G i j * Real.log (G i j) - G i j * Real.log (Ghat i j) - G i j + Ghat i j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      row_kl_nonneg (hG.1.2 i j) (hGhat.1.2 i j) (hsupp i j)
  linarith

/-- Equality in Gibbs' inequality for `simclrCrossEntropyLoss` holds if and only if `Ghat` agrees
with `G` on all positive entries of `G`, and equivalently `Ghat = G`. -/
theorem simclrCrossEntropyLoss_eq_self_iff {N : ℕ} {G Ghat : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsRightStochasticGraph G) (hGhat : IsRightStochasticGraph Ghat)
    (hsupp : ∀ i j : Fin N, 0 < G i j → 0 < Ghat i j) :
    (simclrCrossEntropyLoss G Ghat = simclrCrossEntropyLoss G G ↔
        ∀ i j : Fin N, 0 < G i j → Ghat i j = G i j) ∧
      (simclrCrossEntropyLoss G Ghat = simclrCrossEntropyLoss G G ↔ Ghat = G) := by
  have hG0 := hG; have hGhat0 := hGhat
  rw [isRightStochasticGraph_iff, isZeroDiagNonneg_iff] at hG0 hGhat0
  have heq_iff_eq : simclrCrossEntropyLoss G Ghat = simclrCrossEntropyLoss G G ↔ Ghat = G := by
    constructor
    · intro heq
      have hdiff := simclrCrossEntropyLoss_sub_self_eq_kl hG hGhat
      rw [heq, sub_self] at hdiff
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦
          row_kl_nonneg (hG0.1.2 i j) (hGhat0.1.2 i j) (hsupp i j)).mp hdiff.symm
      ext i j
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        row_kl_nonneg (hG0.1.2 i k) (hGhat0.1.2 i k) (hsupp i k)).mp
          (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
      exact ((row_kl_eq_zero_iff (hG0.1.2 i j) (hGhat0.1.2 i j) (hsupp i j)).mp hterm).symm
    · rintro rfl; rfl
  have hon_pos_iff : (∀ i j : Fin N, 0 < G i j → Ghat i j = G i j) ↔ Ghat = G := by
    constructor
    · intro hon
      ext i j
      have hle_all : ∀ k ∈ (Finset.univ : Finset (Fin N)), G i k ≤ Ghat i k := by
        intro k _
        rcases (hG0.1.2 i k).eq_or_lt with h0 | hpos
        · rw [← h0]; exact hGhat0.1.2 i k
        · exact (hon i k hpos).symm.le
      have hsum_eq : ∑ k : Fin N, G i k = ∑ k : Fin N, Ghat i k := by
        rw [hG0.2 i, hGhat0.2 i]
      exact ((Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq j (Finset.mem_univ j)).symm
    · rintro rfl _ _ _; rfl
  exact ⟨heq_iff_eq.trans hon_pos_iff.symm, heq_iff_eq⟩

/-- Specialization of Gibbs' inequality for `simclrCrossEntropyLoss` when every off-diagonal entry
of `Ghat` is strictly positive. -/
theorem simclrCrossEntropyLoss_self_le_of_offDiag_pos {N : ℕ}
    {G Ghat : Matrix (Fin N) (Fin N) ℝ} (hG : IsRightStochasticGraph G)
    (hGhat : IsRightStochasticGraph Ghat) (hpos : ∀ i j : Fin N, i ≠ j → 0 < Ghat i j) :
    simclrCrossEntropyLoss G G ≤ simclrCrossEntropyLoss G Ghat ∧
      (simclrCrossEntropyLoss G Ghat = simclrCrossEntropyLoss G G ↔
        ∀ i j : Fin N, 0 < G i j → Ghat i j = G i j) ∧
      (simclrCrossEntropyLoss G Ghat = simclrCrossEntropyLoss G G ↔ Ghat = G) := by
  have hsupp : ∀ i j : Fin N, 0 < G i j → 0 < Ghat i j := by
    intro i j hGij
    have hG0 := (isRightStochasticGraph_iff G |>.mp hG).1
    rw [isZeroDiagNonneg_iff] at hG0
    have hij : i ≠ j := by
      rintro rfl
      linarith [hG0.1 i]
    exact hpos i j hij
  exact ⟨simclrCrossEntropyLoss_self_le hG hGhat hsupp,
    simclrCrossEntropyLoss_eq_self_iff hG hGhat hsupp⟩

/-! ### Equivalence with ISOMAP, MDS, and Input-Space Kernel MDS / Kernel PCA -/

/-- Generalized MDS `mdsLoss G Z` coincides identically across all `N × N` embeddings with
classical input-Gram MDS `mdsLoss (X * Xᵀ) Z` if and only if `G = X * Xᵀ`. -/
theorem mdsLoss_eq_gram_mds_iff {N D : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef)
    (X : Matrix (Fin N) (Fin D) ℝ) :
    (∀ Z : Matrix (Fin N) (Fin N) ℝ, mdsLoss G Z = mdsLoss (X * Xᵀ) Z) ↔ G = X * Xᵀ := by
  constructor
  · intro hall
    let Z0 := simclrOptimalRepr N hG
    have hZ0 : mdsLoss G Z0 = 0 := by
      rw [mdsLoss_simclrOptimalRepr N hG]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiN : (i : ℕ) < N := by have := Fintype.card_fin N; omega
      have hge : N ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
      omega
    have hG_eq : Z0 * Z0ᵀ = G := by
      rw [mdsLoss_def] at hZ0
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hZ0))).symm
    have hX := hall Z0
    rw [hZ0, mdsLoss_def, hG_eq] at hX
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hX.symm))).symm
  · rintro rfl _
    rfl

/-- Shifting a symmetric matrix `G` to `G + 1` preserves every eigenvector of `G` while shifting
its eigenvalue by `+ 1`. -/
theorem add_one_mulVec_eigenvectorBasis {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsHermitian) (j : Fin N) :
    (G + 1) *ᵥ ⇑(hG.eigenvectorBasis j) = (hG.eigenvalues j + 1) • ⇑(hG.eigenvectorBasis j) := by
  rw [Matrix.add_mulVec, hG.mulVec_eigenvectorBasis, Matrix.one_mulVec, add_smul, one_smul]

/-- Shifting a symmetric matrix `G` to `G + 1` shifts every ordered eigenvalue `eigenvalues₀` by
`+ 1`. -/
theorem eigenvalues₀_add_one {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsHermitian)
    (i : Fin (Fintype.card (Fin N))) :
    (hG.add Matrix.isHermitian_one).eigenvalues₀ i = hG.eigenvalues₀ i + 1 := by
  let h1 : (1 : Matrix (Fin N) (Fin N) ℝ).IsHermitian := Matrix.isHermitian_one
  have heig1 : ∀ j : Fin (Fintype.card (Fin N)), h1.eigenvalues₀ j = 1 := by
    intro j
    let idx := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) j
    rw [← h1.eigenvalues_apply_equivOfCardEq j]
    have hv : (1 : ℝ) • h1.eigenvectorBasis idx =
        h1.eigenvalues idx • h1.eigenvectorBasis idx := by
      ext r
      have hm := congr_fun (h1.mulVec_eigenvectorBasis idx) r
      simpa [Matrix.one_mulVec] using hm
    have hne : h1.eigenvectorBasis idx ≠ 0 := by
      rw [← norm_ne_zero_iff, h1.eigenvectorBasis.orthonormal.1 idx]
      exact one_ne_zero
    exact (smul_left_injective ℝ hne hv).symm
  have hM_pos : 0 < Fintype.card (Fin N) := i.pos
  let j0 : Fin (Fintype.card (Fin N)) := ⟨0, hM_pos⟩
  let jmax : Fin (Fintype.card (Fin N)) := ⟨Fintype.card (Fin N) - 1, Nat.sub_lt hM_pos zero_lt_one⟩
  have hle := hG.eigenvalues₀_add_le h1 (i := i) (j := j0) (k := i) (by simp [j0])
  have hge := hG.le_eigenvalues₀_add h1 (i := i) (j := jmax) (k := i) (by simp [jmax]; omega)
  rw [heig1 j0] at hle
  rw [heig1 jmax] at hge
  linarith

/-- Input-space Kernel MDS / Kernel ISOMAP loss `kernelMdsLoss G Φ W` equals feature-space
`mdsLoss G (Φ * W)`. -/
theorem kernelMdsLoss_eq_mdsLoss {N S K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin S) ℝ) (W : Matrix (Fin S) (Fin K) ℝ) :
    kernelMdsLoss G Φ W = mdsLoss G (Φ * W) := by
  rw [kernelMdsLoss_def, mdsLoss_def, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Optimal `S × K` Kernel PCA linear projection head formed by the leading `K` right singular
vectors of the feature map `Φ` when `K ≤ S`. -/
noncomputable def kernelPcaHead {N S K : ℕ} (hKS : K ≤ S) (Φ : Matrix (Fin N) (Fin S) ℝ) :
    Matrix (Fin S) (Fin K) ℝ :=
  (Matrix.canonicalFullSVD Φ).V.submatrix id (Fin.castLE hKS)

theorem kernelPcaHead_def {N S K : ℕ} (hKS : K ≤ S) (Φ : Matrix (Fin N) (Fin S) ℝ) :
    kernelPcaHead hKS Φ = (Matrix.canonicalFullSVD Φ).V.submatrix id (Fin.castLE hKS) := by rfl

@[simp]
theorem kernelPcaHead_apply {N S K : ℕ} (hKS : K ≤ S) (Φ : Matrix (Fin N) (Fin S) ℝ)
    (s : Fin S) (k : Fin K) :
    kernelPcaHead hKS Φ s k = (Matrix.canonicalFullSVD Φ).V s (Fin.castLE hKS k) := by rfl

/-- Positive semidefiniteness of the feature kernel matrix $K_\Phi = \Phi \Phi^T$. -/
theorem posSemidef_mul_transpose_self {N S : ℕ} (Φ : Matrix (Fin N) (Fin S) ℝ) :
    (Φ * Φᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose Φ

/-- Global Kernel PCA / Eckart–Young lower bound on `kernelMdsLoss (Φ * Φᵀ) Φ W` for every linear
head `W`. -/
theorem sum_sq_eigenvalues₀_le_kernelMdsLoss {N S K : ℕ} (Φ : Matrix (Fin N) (Fin S) ℝ)
    (W : Matrix (Fin S) (Fin K) ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin N)) ↦ K ≤ (i : ℕ)),
      ((posSemidef_mul_transpose_self Φ).isHermitian.eigenvalues₀ i) ^ 2) ≤
      kernelMdsLoss (Φ * Φᵀ) Φ W := by
  rw [kernelMdsLoss_eq_mdsLoss]
  exact sum_sq_eigenvalues₀_le_mdsLoss (posSemidef_mul_transpose_self Φ) (Φ * W)

/-- Whenever `K ≤ S`, minimizing `kernelMdsLoss (Φ * Φᵀ) Φ W` at `W = kernelPcaHead hKS Φ` attains
the exact Kernel PCA tail eigenvalue error $\sum_{i \ge K} \lambda_i(\Phi \Phi^T)^2$. -/
theorem kernelMdsLoss_kernelPcaHead {N S K : ℕ} (hKS : K ≤ S) (Φ : Matrix (Fin N) (Fin S) ℝ) :
    kernelMdsLoss (Φ * Φᵀ) Φ (kernelPcaHead hKS Φ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin N)) ↦ K ≤ (i : ℕ)),
        ((posSemidef_mul_transpose_self Φ).isHermitian.eigenvalues₀ i) ^ 2 := by
  set D := Matrix.canonicalFullSVD Φ
  set W := kernelPcaHead hKS Φ
  have hD : D.IsFullSVD Φ := Matrix.isFullSVD_canonicalFullSVD Φ
  have hSVD := (Matrix.FullSVD.isFullSVD_iff D Φ).mp hD
  rcases hSVD with ⟨hU_orth, hV_orth, _, _, hΦ_eq⟩
  rw [Matrix.FullSVD.eval_def] at hΦ_eq
  have hUtU : D.Uᵀ * D.U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU_orth).1
  have hVtV : D.Vᵀ * D.V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hV_orth).1
  have hV_proj : D.Vᵀ * W * Wᵀ * D.V =
      Matrix.diagonal (fun s : Fin S ↦ if (s : ℕ) < K then (1 : ℝ) else 0) := by
    have hVW : D.Vᵀ * W =
        Matrix.of (fun (s : Fin S) (k : Fin K) ↦ if (s : ℕ) = (k : ℕ) then (1 : ℝ) else 0) := by
      ext s k
      have h1 : (D.Vᵀ * W) s k = (D.Vᵀ * D.V) s (Fin.castLE hKS k) := by
        simp [W, kernelPcaHead_def, D, Matrix.mul_apply]
      rw [h1, hVtV]
      by_cases hsk : (s : ℕ) = (k : ℕ)
      · have hfin : s = Fin.castLE hKS k := Fin.ext hsk
        rw [hfin]
        simp
      · have hfin : s ≠ Fin.castLE hKS k := fun h ↦ hsk (congr_arg Fin.val h)
        simp [Matrix.one_apply_ne hfin, hsk]
    have hassoc : D.Vᵀ * W * Wᵀ * D.V = (D.Vᵀ * W) * (D.Vᵀ * W)ᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc, hVW]
    ext s₁ s₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [↓reduceIte]
      by_cases hsK : (s₁ : ℕ) < K
      · rw [Finset.sum_eq_single ⟨s₁.1, hsK⟩]
        · simp [hsK]
        · intro k _ hk
          have hval : (s₁ : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
          simp [hval]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hsK, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hval : (s₁ : ℕ) ≠ (k : ℕ) := by omega
        simp [hval]
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : (s₁ : ℕ) = (k : ℕ)
      · have h2 : (s₂ : ℕ) ≠ (k : ℕ) := fun h ↦ hs (Fin.ext (h1.trans h.symm))
        simp [h1, h2]
      · simp [h1]
  have hsig_full : D.sigmaMatrix * D.sigmaMatrixᵀ =
      Matrix.diagonal (fun i : Fin N ↦
        if hi : (i : ℕ) < S then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 else 0) := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
      Matrix.diagonal_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte]
      by_cases hiS : (i₁ : ℕ) < S
      · rw [Finset.sum_eq_single ⟨i₁.1, hiS⟩]
        · simp [hiS, sq]
        · intro s _ hs
          have hval : (i₁ : ℕ) ≠ (s : ℕ) := fun h ↦ hs (Fin.ext h.symm)
          simp [hval]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hiS, ↓reduceDIte]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hval : (i₁ : ℕ) ≠ (s : ℕ) := by omega
        simp [hval]
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases h1 : (i₁ : ℕ) = (s : ℕ)
      · have h2 : (i₂ : ℕ) ≠ (s : ℕ) := fun h ↦ hi (Fin.ext (h1.trans h.symm))
        simp [h1, h2]
      · simp [h1]
  have hsig_trunc : D.sigmaMatrix *
        Matrix.diagonal (fun s : Fin S ↦ if (s : ℕ) < K then (1 : ℝ) else 0) *
        D.sigmaMatrixᵀ =
      Matrix.diagonal (fun i : Fin N ↦
        if hi : (i : ℕ) < K then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi.trans_le hKS⟩⟩ ^ 2 else 0) := by
    ext i₁ i₂
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte]
      by_cases hiK : (i₁ : ℕ) < K
      · have hiS : (i₁ : ℕ) < S := hiK.trans_le hKS
        rw [Finset.sum_eq_single ⟨i₁.1, hiS⟩]
        · simp [hiK, sq]
        · intro s _ hs
          have hval : (i₁ : ℕ) ≠ (s : ℕ) := fun h ↦ hs (Fin.ext h.symm)
          simp [hval]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hiK, ↓reduceDIte]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hsK : (s : ℕ) < K
        · have hval : (i₁ : ℕ) ≠ (s : ℕ) := by omega
          simp [hsK, hval]
        · simp [hsK]
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hsK : (s : ℕ) < K
      · by_cases h1 : (i₁ : ℕ) = (s : ℕ)
        · have h2 : (i₂ : ℕ) ≠ (s : ℕ) := fun h ↦ hi (Fin.ext (h1.trans h.symm))
          simp [hsK, h1, h2]
        · simp [hsK, h1]
      · simp [hsK]
  have hKΦ_eq : Φ * Φᵀ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ := by
    conv_lhs => rw [hΦ_eq]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc D.U * D.sigmaMatrix * D.Vᵀ * (D.V * (D.sigmaMatrixᵀ * D.Uᵀ))
        = D.U * D.sigmaMatrix * (D.Vᵀ * D.V) * D.sigmaMatrixᵀ * D.Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ := by
            rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hproj_eq : Φ * W * Wᵀ * Φᵀ =
      D.U * (D.sigmaMatrix *
        Matrix.diagonal (fun s : Fin S ↦ if (s : ℕ) < K then (1 : ℝ) else 0) *
        D.sigmaMatrixᵀ) * D.Uᵀ := by
    rw [hΦ_eq]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc D.U * D.sigmaMatrix * D.Vᵀ * W * Wᵀ * (D.V * (D.sigmaMatrixᵀ * D.Uᵀ))
        = D.U * (D.sigmaMatrix * (D.Vᵀ * W * Wᵀ * D.V) * D.sigmaMatrixᵀ) * D.Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix *
            Matrix.diagonal (fun s : Fin S ↦ if (s : ℕ) < K then (1 : ℝ) else 0) *
            D.sigmaMatrixᵀ) * D.Uᵀ := by rw [hV_proj]
  have hdiag_diff :
      Matrix.diagonal (fun i : Fin N ↦
          if hi : (i : ℕ) < S then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 else 0) -
        Matrix.diagonal (fun i : Fin N ↦
          if hi : (i : ℕ) < K then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi.trans_le hKS⟩⟩ ^ 2 else 0) =
      Matrix.diagonal (fun i : Fin N ↦
        (if hi : (i : ℕ) < S then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 else 0) -
          (if hi : (i : ℕ) < K then
            D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi.trans_le hKS⟩⟩ ^ 2 else 0)) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.diagonal_apply_ne _ hab]
  have hLHS : kernelMdsLoss (Φ * Φᵀ) Φ W =
      ∑ i : Fin N,
        ((if hi : (i : ℕ) < S then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 else 0) -
          (if hi : (i : ℕ) < K then
            D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi.trans_le hKS⟩⟩ ^ 2 else 0)) ^ 2 := by
    rw [kernelMdsLoss_def, hKΦ_eq, hproj_eq, hsig_full, hsig_trunc, ← Matrix.sub_mul,
      ← Matrix.mul_sub, hdiag_diff, frobenius_norm_sq_orthogonal_conj hUtU,
      frobenius_norm_sq_diagonal]
  rw [hLHS]
  have heig_eq : ∀ j : Fin (Fintype.card (Fin N)),
      (posSemidef_mul_transpose_self Φ).isHermitian.eigenvalues₀ j =
        if hj : (j : ℕ) < S then
          D.s ⟨j.1, Nat.lt_min.2 ⟨by have := Fintype.card_fin N; omega, hj⟩⟩ ^ 2
        else 0 := by
    intro j
    have hcomp : toEuclideanLin (Φ * Φᵀ) =
        toEuclideanLin Φ ∘ₗ LinearMap.adjoint (toEuclideanLin Φ) := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext x i
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hsq := (toEuclideanLin Φ).sq_singularValues_eq_eigenvalues_self_comp_adjoint
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin N)) j.isLt
    have heig0 : (posSemidef_mul_transpose_self Φ).isHermitian.eigenvalues₀ j =
        (toEuclideanLin Φ).isSymmetric_self_comp_adjoint.eigenvalues
          (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin N)) j := by
      simp only [IsHermitian.eigenvalues₀]
      congr 1
    rw [heig0, ← hsq]
    by_cases hjS : (j : ℕ) < S
    · have hlt : (j : ℕ) < min N S :=
        Nat.lt_min.2 ⟨by have := Fintype.card_fin N; omega, hjS⟩
      have hDs := hD.singularValues_eq ⟨j.1, hlt⟩
      simp only [hjS, ↓reduceDIte, hDs]
    · simp only [hjS, ↓reduceDIte]
      have hge : Module.finrank ℝ (EuclideanSpace ℝ (Fin S)) ≤ (j : ℕ) := by
        rw [finrank_euclideanSpace, Fintype.card_fin]
        omega
      have hz : (toEuclideanLin Φ).singularValues j = 0 := by
        rw [← LinearMap.singularValues_adjoint,
          LinearMap.singularValues_of_finrank_le_right _ hge]
      rw [hz, zero_pow two_ne_zero]
  rw [Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ Fin.cast (Fintype.card_fin N).symm i) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
  · intro j _; exact ⟨Fin.cast (Fintype.card_fin N) j, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    simp only [Fin.val_cast]
    rw [heig_eq (Fin.cast (Fintype.card_fin N).symm i)]
    simp only [Fin.val_cast]
    by_cases hiK : (i : ℕ) < K
    · have hiS : (i : ℕ) < S := hiK.trans_le hKS
      have hnot : ¬ K ≤ (i : ℕ) := not_le.mpr hiK
      simp [hiK, hiS, hnot]
    · have hle : K ≤ (i : ℕ) := not_lt.mp hiK
      by_cases hiS : (i : ℕ) < S <;> simp [hiK, hiS, hle]

end Papers.arxiv_2205_11508
