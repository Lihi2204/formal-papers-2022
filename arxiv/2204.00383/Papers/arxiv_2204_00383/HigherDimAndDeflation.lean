module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Gutin, "A visualisation for conveying the dynamics of iterative eigenvalue algorithms over
PSD matrices", arXiv:2204.00383 (2022-03-31), https://arxiv.org/abs/2204.00383. Original paper
copyright (c) 2022 Ran Gutin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2204_00383.Basic
public import Papers.arxiv_2204_00383.QRAlgorithm
public import Papers.arxiv_2204_00383.LRAlgorithm

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2204_00383.TwoByTwoDynamics

/-!
# Higher-Dimensional Fixed Points, Eigenvector Instability, and Deflation

Formalization of the higher-dimensional algebraic fixed-point structure, dynamical instability of
unsorted diagonal fixed points, eigenvector instability at repeated eigenvalues, and block-diagonal
deflation properties of the QR and Cholesky/LR algorithms over positive semidefinite (PSD) matrices
from `paper2.tex` (Section 2, lines 194–236 and lines 284–287; Section 3, lines 298–330):

- **Block-diagonal deflation (Section 2, lines 284–287; Section 3, lines 326–327)**:
  - `qrFactorPair_fromBlocks_of_posDef` and `qrIterStep_fromBlocks_of_posDef`: on a block-diagonal
    positive-definite matrix `fromBlocks A 0 0 B` (reindexed to `Fin (m + k)`), both the QR
    factorization `(Q, R)` and the naive QR step `R * Q` decouple blockwise.
  - `qrIterStep_fromBlocks_zero_of_posDef`: when a zero block is deflated (`fromBlocks A 0 0 0`
    with `A.PosDef`), one naive QR step reduces the `(m + k) × (m + k)` step to `qrIterStep A`
    padded by `0`.
  - `lrCholeskyFactor_fromBlocks_of_posDef`, `lrCholeskyStep_fromBlocks_of_posDef`, and
    `lrCholeskyStep_fromBlocks_zero_of_posSemidef`: blockwise decoupling of the Cholesky factor
    and LR step on positive-definite block-diagonal matrices, and exact zero-block deflation under
    `lrCholeskyStep` for every positive-semidefinite `A`.
- **Higher-dimensional diagonal fixed points and instability (Section 3, lines 305–310)**:
  - `orthogonallySimilar_diagonal_comp_equiv`: permuting the diagonal entries of a diagonal
    matrix preserves orthogonal similarity.
  - `exists_two_diag_orthogonallySimilar`: algebraic existence of at least two distinct diagonal
    matrices on the orthogonal similarity orbit of any non-scalar real symmetric matrix (which are
    fixed points of QR and LR when `M` is PSD).
  - `exists_sorted_diag_orthogonallySimilar`: algebraic existence of the sorted nonincreasing
    nonnegative diagonal fixed point `Matrix.diagonal hM.isHermitian.eigenvalues₀` on the
    orthogonal similarity orbit of every real PSD matrix `M`.
  - `exists_orbit_tendsto_swapped_diag_of_pos_not_antitone` and
    `exists_pd_tendsto_away_of_nonneg_not_antitone`: dynamical instability in arbitrary dimension
    `n` of every non-antitone diagonal PSD matrix (`¬ Antitone d`), witnessed by arbitrarily close
    positive-definite matrices (lying in `OrthogonalOrbit` when `∀ i, 0 < d i`) whose QR and LR
    iterates converge to a diagonal matrix separated from `Matrix.diagonal d` by `d q - d p > 0`.
- **Eigenvector instability at eigenvalue clashes (Section 2, lines 194–236; Section 3, lines
  317–320)**:
  - `eigenvector_instability_at_scalar_matrix` and `exists_eigenvector_instability_witness`:
    near any repeated-eigenvalue scalar matrix `c • 1` in dimension `n ≥ 2`, arbitrarily small
    rank-one symmetric perturbations `M_u = c • 1 + ε • u uᵀ` and `M_v = c • 1 + ε • v vᵀ`
    (`‖M_u - c • 1‖ ≤ ε`, `‖M_v - c • 1‖ ≤ ε`) along orthogonal unit vectors `u, v` select `u`
    and `v` as principal `(c + ε)`-eigenvectors separated by Euclidean distance `‖u - v‖ = √2`.

## Main declarations

- **Block-diagonal deflation**: `qrFactorPair_fromBlocks_of_posDef`,
  `qrIterStep_fromBlocks_of_posDef`, `qrIterStep_fromBlocks_zero_of_posDef`,
  `lrCholeskyFactor_fromBlocks_of_posDef`, `lrCholeskyStep_fromBlocks_of_posDef`,
  `lrCholeskyStep_fromBlocks_zero_of_posSemidef`.
- **Higher-dimensional fixed-point structure & instability**:
  `orthogonallySimilar_diagonal_comp_equiv`, `exists_two_diag_orthogonallySimilar`,
  `exists_sorted_diag_orthogonallySimilar`,
  `exists_orbit_tendsto_swapped_diag_of_pos_not_antitone`,
  `exists_pd_tendsto_away_of_nonneg_not_antitone`.
- **Eigenvector instability**: `eigenvector_instability_at_scalar_matrix`,
  `two_le_of_orthogonal_unit_vectors`, `exists_eigenvector_instability_witness`.

## Source correspondence

- `paper2.tex`, Section 2 (lines 284–287) and Section 3
  (lines 326–327): `qrFactorPair_fromBlocks_of_posDef`, `qrIterStep_fromBlocks_of_posDef`,
  `qrIterStep_fromBlocks_zero_of_posDef`, `lrCholeskyFactor_fromBlocks_of_posDef`,
  `lrCholeskyStep_fromBlocks_of_posDef`, `lrCholeskyStep_fromBlocks_zero_of_posSemidef`.
- `paper2.tex`, Section 3 (lines 305–310):
  `orthogonallySimilar_diagonal_comp_equiv`, `exists_two_diag_orthogonallySimilar`,
  `exists_sorted_diag_orthogonallySimilar`,
  `exists_orbit_tendsto_swapped_diag_of_pos_not_antitone`,
  `exists_pd_tendsto_away_of_nonneg_not_antitone`.
- `paper2.tex`, Section 2 (lines 194–236) and Section 3
  (lines 317–320): `eigenvector_instability_at_scalar_matrix`,
  `exists_eigenvector_instability_witness`.

## Formalization Notes

- `paper2.tex`, Section 3 (lines 298–330) states six informal `n`-dimensional generalization bullets
  without proofs. Among those bullets, orthogonal similarity / ellipsoid congruence (lines 312–315),
  eigenvector instability at repeated eigenvalues (lines 317–320), shifting (lines 322–324),
  zero-block deflation (lines 326–327), algebraic existence of sorted and permuted diagonal fixed
  points (lines 305–310), and dynamical instability of every non-antitone diagonal PSD matrix
  (lines 305–310) are proved in arbitrary dimension `n`. Global convergence of `qrIterStep` and
  `lrCholeskyStep` for all PSD matrices (line 303), dynamical stability/attraction of sorted
  diagonal fixed points, and slow-escape bounds near unstable diagonal fixed points (lines 305–310)
  are proved in dimension `2 × 2` (`TwoByTwoDynamics.lean`), and are not formalized in general
  dimension `n`.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2204_00383

/-! ### 1. Block-diagonal deflation under QR and Cholesky/LR -/

section BlockDeflation

private lemma orthogonalGroup_mul_transpose_hd {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ

private lemma orthogonalGroup_transpose_mul_hd {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ

private lemma reindex_finSumFinEquiv_mul {m k : ℕ}
    (M₁ M₂ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv M₁ *
        Matrix.reindex finSumFinEquiv finSumFinEquiv M₂ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (M₁ * M₂) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact finSumFinEquiv.symm.sum_comp fun x ↦
    M₁ (finSumFinEquiv.symm i) x * M₂ x (finSumFinEquiv.symm j)

private lemma reindex_finSumFinEquiv_transpose {m k : ℕ}
    (M : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv M)ᵀ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv Mᵀ := by
  ext i j
  rfl

private lemma reindex_finSumFinEquiv_one {m k : ℕ} :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (1 : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) = 1 := by
  ext i j
  simp [Matrix.one_apply]

private lemma reindex_fromBlocks_mem_orthogonalGroup {m k : ℕ}
    {Q₁ : Matrix (Fin m) (Fin m) ℝ} {Q₂ : Matrix (Fin k) (Fin k) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Q₁ 0 0 Q₂) ∈
      Matrix.orthogonalGroup (Fin (m + k)) ℝ := by
  refine (Matrix.mem_orthogonalGroup_iff (Fin (m + k)) ℝ).mpr ?_
  rw [reindex_finSumFinEquiv_transpose, reindex_finSumFinEquiv_mul, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    orthogonalGroup_mul_transpose_hd hQ₁, orthogonalGroup_mul_transpose_hd hQ₂,
    Matrix.fromBlocks_one, reindex_finSumFinEquiv_one]

private lemma finSumFinEquiv_lt_iff {m k : ℕ} (a b : Fin m ⊕ Fin k) :
    finSumFinEquiv a < finSumFinEquiv b ↔
      (∃ i i', a = Sum.inl i ∧ b = Sum.inl i' ∧ i < i') ∨
      (∃ i j, a = Sum.inl i ∧ b = Sum.inr j) ∨
      (∃ j j', a = Sum.inr j ∧ b = Sum.inr j' ∧ j < j') := by
  cases a <;> cases b <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, Sum.inl.injEq,
    Sum.inr.injEq, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  · exact ⟨fun h ↦ ⟨_, _, rfl, rfl, h⟩, fun ⟨_, _, h1, h2, h⟩ ↦ h1 ▸ h2 ▸ h⟩
  · exact iff_of_true (by omega) ⟨_, _, rfl, rfl⟩
  · exact iff_of_false (by omega) id
  · exact ⟨fun h ↦ ⟨_, _, rfl, rfl, Nat.add_lt_add_iff_left.mp h⟩,
      fun ⟨_, _, h1, h2, h⟩ ↦ h1 ▸ h2 ▸ Nat.add_lt_add_iff_left.mpr h⟩

private lemma reindex_fromBlocks_isUpperTriangular {m k : ℕ}
    {R₁ : Matrix (Fin m) (Fin m) ℝ} {R₂ : Matrix (Fin k) (Fin k) ℝ}
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks R₁ 0 0 R₂)).IsUpperTriangular := by
  intro i j hij
  have hlt : finSumFinEquiv (finSumFinEquiv.symm j) < finSumFinEquiv (finSumFinEquiv.symm i) := by
    rw [finSumFinEquiv.apply_symm_apply, finSumFinEquiv.apply_symm_apply]
    exact hij
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (finSumFinEquiv_lt_iff _ _).mp hlt with
    ⟨j', i', hb, ha, hji⟩ | ⟨j', i', hb, ha⟩ | ⟨j', i', hb, ha, hji⟩
  · rw [ha, hb, Matrix.fromBlocks_apply₁₁]
    exact hR₁ hji
  · rw [ha, hb, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · rw [ha, hb, Matrix.fromBlocks_apply₂₂]
    exact hR₂ hji

private lemma reindex_fromBlocks_isLowerTriangular {m k : ℕ}
    {L₁ : Matrix (Fin m) (Fin m) ℝ} {L₂ : Matrix (Fin k) (Fin k) ℝ}
    (hL₁ : L₁.IsLowerTriangular) (hL₂ : L₂.IsLowerTriangular) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks L₁ 0 0 L₂)).IsLowerTriangular := by
  intro i j hij
  have hlt : finSumFinEquiv (finSumFinEquiv.symm i) < finSumFinEquiv (finSumFinEquiv.symm j) := by
    rw [finSumFinEquiv.apply_symm_apply, finSumFinEquiv.apply_symm_apply]
    exact hij
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (finSumFinEquiv_lt_iff _ _).mp hlt with
    ⟨i', j', ha, hb, hij'⟩ | ⟨i', j', ha, hb⟩ | ⟨i', j', ha, hb, hij'⟩
  · rw [ha, hb, Matrix.fromBlocks_apply₁₁]
    exact hL₁ hij'
  · rw [ha, hb, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · rw [ha, hb, Matrix.fromBlocks_apply₂₂]
    exact hL₂ hij'

private lemma reindex_fromBlocks_isHermitian {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, reindex_finSumFinEquiv_transpose,
    Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero]
  congr 1
  have hAt : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.eq
  have hBt : Bᵀ = B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB.eq
  rw [hAt, hBt]

private lemma finsupp_quadForm_eq_dotProduct {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
      star (x : Fin n → ℝ) ⬝ᵥ M.mulVec (x : Fin n → ℝ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)) ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma reindex_fromBlocks_quadForm {m k : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin k) (Fin k) ℝ)
    (x : Fin (m + k) → ℝ) :
    star x ⬝ᵥ (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)).mulVec x =
      (star (fun i ↦ x (finSumFinEquiv (Sum.inl i))) ⬝ᵥ
        A.mulVec (fun i ↦ x (finSumFinEquiv (Sum.inl i)))) +
      (star (fun j ↦ x (finSumFinEquiv (Sum.inr j))) ⬝ᵥ
        B.mulVec (fun j ↦ x (finSumFinEquiv (Sum.inr j)))) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    star_trivial]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [Finset.mul_sum]

private lemma reindex_fromBlocks_posSemidef {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)).PosSemidef := by
  refine ⟨reindex_fromBlocks_isHermitian hA.isHermitian hB.isHermitian, fun x ↦ ?_⟩
  rw [finsupp_quadForm_eq_dotProduct, reindex_fromBlocks_quadForm]
  let x₁ : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i ↦ x (finSumFinEquiv (Sum.inl i))
  let x₂ : Fin k →₀ ℝ := Finsupp.equivFunOnFinite.symm fun j ↦ x (finSumFinEquiv (Sum.inr j))
  have h1 : 0 ≤ star (x₁ : Fin m → ℝ) ⬝ᵥ A.mulVec (x₁ : Fin m → ℝ) := by
    rw [← finsupp_quadForm_eq_dotProduct]
    exact hA.2 x₁
  have h2 : 0 ≤ star (x₂ : Fin k → ℝ) ⬝ᵥ B.mulVec (x₂ : Fin k → ℝ) := by
    rw [← finsupp_quadForm_eq_dotProduct]
    exact hB.2 x₂
  exact add_nonneg h1 h2

private lemma reindex_fromBlocks_posDef {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)).PosDef := by
  refine ⟨reindex_fromBlocks_isHermitian hA.isHermitian hB.isHermitian, fun x hx ↦ ?_⟩
  rw [finsupp_quadForm_eq_dotProduct, reindex_fromBlocks_quadForm]
  let x₁ : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i ↦ x (finSumFinEquiv (Sum.inl i))
  let x₂ : Fin k →₀ ℝ := Finsupp.equivFunOnFinite.symm fun j ↦ x (finSumFinEquiv (Sum.inr j))
  have hx₁_coe : (x₁ : Fin m → ℝ) = fun i ↦ x (finSumFinEquiv (Sum.inl i)) := rfl
  have hx₂_coe : (x₂ : Fin k → ℝ) = fun j ↦ x (finSumFinEquiv (Sum.inr j)) := rfl
  have h1_nn : 0 ≤ star (x₁ : Fin m → ℝ) ⬝ᵥ A.mulVec (x₁ : Fin m → ℝ) := by
    rw [← finsupp_quadForm_eq_dotProduct]; exact hA.posSemidef.2 x₁
  have h2_nn : 0 ≤ star (x₂ : Fin k → ℝ) ⬝ᵥ B.mulVec (x₂ : Fin k → ℝ) := by
    rw [← finsupp_quadForm_eq_dotProduct]; exact hB.posSemidef.2 x₂
  rw [hx₁_coe] at h1_nn; rw [hx₂_coe] at h2_nn
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := fun hx₂0 ↦ hx <| Finsupp.ext fun idx ↦ by
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
      cases s with
      | inl i => exact DFunLike.congr_fun hx₁ i
      | inr j => exact DFunLike.congr_fun hx₂0 j
    have h2 : 0 < star (x₂ : Fin k → ℝ) ⬝ᵥ B.mulVec (x₂ : Fin k → ℝ) := by
      rw [← finsupp_quadForm_eq_dotProduct]; exact hB.2 hx₂
    rw [hx₂_coe] at h2; linarith
  · have h1 : 0 < star (x₁ : Fin m → ℝ) ⬝ᵥ A.mulVec (x₁ : Fin m → ℝ) := by
      rw [← finsupp_quadForm_eq_dotProduct]; exact hA.2 hx₁
    rw [hx₁_coe] at h1; linarith

/-- **Block-diagonal decoupling of `qrFactorPair`**: for positive-definite matrices `A` and `B`,
the canonical QR factorization of `fromBlocks A 0 0 B` (reindexed to `Fin (m + k)`) is the
block-diagonal pair formed from `qrFactorPair A` and `qrFactorPair B`. -/
theorem qrFactorPair_fromBlocks_of_posDef {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    qrFactorPair (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (qrFactorPair A).1 0 0 (qrFactorPair B).1),
       Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (qrFactorPair A).2 0 0 (qrFactorPair B).2)) := by
  refine qrFactorPair_eq_of_posDef (reindex_fromBlocks_posDef hA hB)
    (reindex_fromBlocks_mem_orthogonalGroup (qrFactorPair_fst_mem_orthogonalGroup A)
      (qrFactorPair_fst_mem_orthogonalGroup B))
    (reindex_fromBlocks_isUpperTriangular (qrFactorPair_snd_isUpperTriangular A)
      (qrFactorPair_snd_isUpperTriangular B)) ?_ ?_
  · intro idx
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm idx with
    | inl i =>
      rw [Matrix.fromBlocks_apply₁₁]
      exact qrFactorPair_snd_diag_nonneg A i
    | inr j =>
      rw [Matrix.fromBlocks_apply₂₂]
      exact qrFactorPair_snd_diag_nonneg B j
  · rw [reindex_finSumFinEquiv_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, qrFactorPair_mul]

/-- **Block-diagonal decoupling of `qrIterStep`**: for positive-definite matrices `A` and `B`,
one naive QR step on `fromBlocks A 0 0 B` acts independently on `A` and `B`. -/
theorem qrIterStep_fromBlocks_of_posDef {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    qrIterStep (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (qrIterStep A) 0 0 (qrIterStep B)) := by
  rw [qrIterStep_def, qrFactorPair_fromBlocks_of_posDef hA hB, reindex_finSumFinEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← qrIterStep_def]

private lemma eq_fromBlocks_reindex {m k : ℕ} (M : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) :
    M = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks
        (Matrix.of fun i j ↦ M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)))
        (Matrix.of fun i j ↦ M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)))
        (Matrix.of fun i j ↦ M (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)))
        (Matrix.of fun i j ↦ M (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)))) := by
  ext idx₁ idx₂
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective idx₁
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective idx₂
  cases a <;> cases b <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma reindex_fromBlocks_inj {m k : ℕ}
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℝ} {B₁ B₂ : Matrix (Fin m) (Fin k) ℝ}
    {C₁ C₂ : Matrix (Fin k) (Fin m) ℝ} {D₁ D₂ : Matrix (Fin k) (Fin k) ℝ}
    (h : Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ B₁ C₁ D₁) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₂ B₂ C₂ D₂)) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hij
  · ext i j
    have hij := congrFun (congrFun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inr j))
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hij
  · ext i j
    have hij := congrFun (congrFun h (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inl j))
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hij
  · ext i j
    have hij := congrFun (congrFun h (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hij

/-- **Zero-block deflation under the naive QR algorithm** (Section 2, lines 284–287; Section 3,
lines 326–327): once a zero block `0 : Matrix (Fin k) (Fin k) ℝ` has been pancaked out beside a
positive-definite block `A`, one naive QR step on `fromBlocks A 0 0 0` reduces strictly to
`qrIterStep A` padded by `0`. -/
theorem qrIterStep_fromBlocks_zero_of_posDef {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    qrIterStep (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin k) (Fin k) ℝ))) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (qrIterStep A) 0 0 (0 : Matrix (Fin k) (Fin k) ℝ)) := by
  let M := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin k) (Fin k) ℝ))
  let Q := (qrFactorPair M).1
  let R := (qrFactorPair M).2
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin (m + k)) ℝ := qrFactorPair_fst_mem_orthogonalGroup M
  have hR_tri : R.IsUpperTriangular := qrFactorPair_snd_isUpperTriangular M
  have hR_nonneg : ∀ idx, 0 ≤ R idx idx := qrFactorPair_snd_diag_nonneg M
  have hQR : Q * R = M := qrFactorPair_mul M
  let Q₁₁ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ Q (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
  let Q₁₂ : Matrix (Fin m) (Fin k) ℝ :=
    Matrix.of fun i j ↦ Q (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j))
  let Q₂₁ : Matrix (Fin k) (Fin m) ℝ :=
    Matrix.of fun i j ↦ Q (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j))
  let Q₂₂ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j ↦ Q (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
  let R₁₁ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ R (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
  let R₁₂ : Matrix (Fin m) (Fin k) ℝ :=
    Matrix.of fun i j ↦ R (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j))
  let R₂₂ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j ↦ R (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
  have hR₂₁ : (Matrix.of fun (i : Fin k) (j : Fin m) ↦
      R (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j))) = 0 := by
    ext i j
    have hlt : finSumFinEquiv (Sum.inl j) < finSumFinEquiv (Sum.inr i) :=
      (finSumFinEquiv_lt_iff _ _).mpr (Or.inr (Or.inl ⟨j, i, rfl, rfl⟩))
    exact hR_tri hlt
  have hQ_blk : Q = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂) := eq_fromBlocks_reindex Q
  have hR_blk : R = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂) := by
    rw [eq_fromBlocks_reindex R, hR₂₁]
  have hQR_blk : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 0) := by
    rw [← reindex_finSumFinEquiv_mul, ← hQ_blk, ← hR_blk]
    exact hQR
  rw [Matrix.fromBlocks_multiply] at hQR_blk
  obtain ⟨h11, h12, h21, h22⟩ := reindex_fromBlocks_inj hQR_blk
  simp only [Matrix.mul_zero, add_zero] at h11 h12 h21 h22
  have hR₁₁_unit : IsUnit R₁₁ := by
    have hdetA : A.det ≠ 0 := hA.det_pos.ne'
    have hdetmul : Q₁₁.det * R₁₁.det = A.det := by
      rw [← Matrix.det_mul, h11]
    have hdetR : R₁₁.det ≠ 0 := right_ne_zero_of_mul (hdetmul.symm ▸ hdetA)
    exact (Matrix.isUnit_iff_isUnit_det R₁₁).mpr (isUnit_iff_ne_zero.mpr hdetR)
  have hQ₂₁_zero : Q₂₁ = 0 := by
    calc
      Q₂₁ = Q₂₁ * (R₁₁ * R₁₁⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det R₁₁).mp hR₁₁_unit),
          Matrix.mul_one]
      _ = (Q₂₁ * R₁₁) * R₁₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h21, Matrix.zero_mul]
  have hQtQ_blk : Matrix.reindex finSumFinEquiv finSumFinEquiv
      ((Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 0 1) := by
    rw [← reindex_finSumFinEquiv_mul, ← reindex_finSumFinEquiv_transpose, ← hQ_blk,
      orthogonalGroup_transpose_mul_hd hQ]
    simp only [Matrix.fromBlocks_one, reindex_finSumFinEquiv_one]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at hQtQ_blk
  obtain ⟨hQtQ11, hQtQ12, _, _⟩ := reindex_fromBlocks_inj hQtQ_blk
  rw [hQ₂₁_zero, Matrix.transpose_zero, Matrix.zero_mul, add_zero] at hQtQ11 hQtQ12
  have hQ₁₁_orth : Q₁₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr hQtQ11
  have hQ₁₂_zero : Q₁₂ = 0 := by
    calc
      Q₁₂ = (Q₁₁ * Q₁₁ᵀ) * Q₁₂ := by
        rw [orthogonalGroup_mul_transpose_hd hQ₁₁_orth, Matrix.one_mul]
      _ = Q₁₁ * (Q₁₁ᵀ * Q₁₂) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQtQ12, Matrix.mul_zero]
  have hQQt_blk : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 0 1) := by
    rw [← reindex_finSumFinEquiv_mul, ← reindex_finSumFinEquiv_transpose, ← hQ_blk,
      orthogonalGroup_mul_transpose_hd hQ]
    simp only [Matrix.fromBlocks_one, reindex_finSumFinEquiv_one]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at hQQt_blk
  obtain ⟨_, _, _, hQQt22⟩ := reindex_fromBlocks_inj hQQt_blk
  rw [hQ₂₁_zero, Matrix.transpose_zero, Matrix.zero_mul, zero_add] at hQQt22
  have hQ₂₂_orth : Q₂₂ ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mpr hQQt22
  have hR₁₂_zero : R₁₂ = 0 := by
    rw [hQ₁₂_zero, Matrix.zero_mul, add_zero] at h12
    calc
      R₁₂ = (Q₁₁ᵀ * Q₁₁) * R₁₂ := by
        rw [orthogonalGroup_transpose_mul_hd hQ₁₁_orth, Matrix.one_mul]
      _ = Q₁₁ᵀ * (Q₁₁ * R₁₂) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h12, Matrix.mul_zero]
  have hR₂₂_zero : R₂₂ = 0 := by
    rw [hQ₂₁_zero, Matrix.zero_mul, zero_add] at h22
    calc
      R₂₂ = (Q₂₂ᵀ * Q₂₂) * R₂₂ := by
        rw [orthogonalGroup_transpose_mul_hd hQ₂₂_orth, Matrix.one_mul]
      _ = Q₂₂ᵀ * (Q₂₂ * R₂₂) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h22, Matrix.mul_zero]
  have hR₁₁_tri : R₁₁.IsUpperTriangular := by
    intro i j hij
    have hlt : finSumFinEquiv (Sum.inl j) < finSumFinEquiv (Sum.inl i) :=
      (finSumFinEquiv_lt_iff (Sum.inl j : Fin m ⊕ Fin k) (Sum.inl i : Fin m ⊕ Fin k)).mpr
        (Or.inl ⟨j, i, rfl, rfl, hij⟩)
    exact hR_tri hlt
  have hR₁₁_nonneg : ∀ i, 0 ≤ R₁₁ i i := fun i ↦ hR_nonneg (finSumFinEquiv (Sum.inl i))
  have hpairA : qrFactorPair A = (Q₁₁, R₁₁) :=
    qrFactorPair_eq_of_posDef hA hQ₁₁_orth hR₁₁_tri hR₁₁_nonneg h11.symm
  have hRQ_A : R₁₁ * Q₁₁ = qrIterStep A := by
    rw [qrIterStep_def, hpairA]
  rw [qrIterStep_def]
  change R * Q = _
  rw [hR_blk, hQ_blk, hR₁₂_zero, hR₂₂_zero, hQ₁₂_zero, hQ₂₁_zero, reindex_finSumFinEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hRQ_A]

/-- **Block-diagonal decoupling of `lrCholeskyFactor`**: for positive-definite matrices `A` and
`B`, the canonical Cholesky factor of `fromBlocks A 0 0 B` is the block-diagonal matrix formed
from `lrCholeskyFactor A` and `lrCholeskyFactor B`. -/
theorem lrCholeskyFactor_fromBlocks_of_posDef {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    lrCholeskyFactor (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (lrCholeskyFactor A) 0 0 (lrCholeskyFactor B)) := by
  refine lrCholeskyFactor_eq_of_posDef (reindex_fromBlocks_posDef hA hB)
    (reindex_fromBlocks_isLowerTriangular (lrCholeskyFactor_isLowerTriangular A)
      (lrCholeskyFactor_isLowerTriangular B)) ?_ ?_
  · intro idx
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm idx with
    | inl i =>
      rw [Matrix.fromBlocks_apply₁₁]
      exact lrCholeskyFactor_diag_pos_of_posDef hA i
    | inr j =>
      rw [Matrix.fromBlocks_apply₂₂]
      exact lrCholeskyFactor_diag_pos_of_posDef hB j
  · rw [reindex_finSumFinEquiv_transpose, reindex_finSumFinEquiv_mul, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      lrCholeskyFactor_mul_transpose hA.posSemidef, lrCholeskyFactor_mul_transpose hB.posSemidef]

/-- **Block-diagonal decoupling of `lrCholeskyStep`**: for positive-definite matrices `A` and `B`,
one Cholesky/LR step on `fromBlocks A 0 0 B` acts independently on `A` and `B`. -/
theorem lrCholeskyStep_fromBlocks_of_posDef {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    lrCholeskyStep (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (lrCholeskyStep A) 0 0 (lrCholeskyStep B)) := by
  rw [lrCholeskyStep_def, lrCholeskyFactor_fromBlocks_of_posDef hA hB,
    reindex_finSumFinEquiv_transpose, reindex_finSumFinEquiv_mul, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    ← lrCholeskyStep_def]

private lemma isSemidefLDLT_of_cholesky {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hL_tri : L.IsLowerTriangular) (_hL_nonneg : ∀ i, 0 ≤ L i i)
    (hL_zero : ∀ i j, L j j = 0 → L i j = 0) (hLLt : L * Lᵀ = M) :
    M.IsSemidefLDLT
      (Matrix.of fun i j ↦ if L j j = 0 then (if i = j then 1 else 0) else L i j / L j j)
      (fun i ↦ L i i ^ 2) := by
  let U : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if L j j = 0 then (if i = j then 1 else 0) else L i j / L j j
  let d : Fin n → ℝ := fun i ↦ L i i ^ 2
  refine ⟨⟨?_, ?_⟩, fun i ↦ sq_nonneg (L i i), fun i j hd hji ↦ ?_, ?_⟩
  · intro i j hij
    change i < j at hij
    simp only [Matrix.of_apply]
    split_ifs with h0 heq
    · exact absurd heq hij.ne
    · rfl
    · rw [hL_tri hij, zero_div]
  · intro i
    simp only [Matrix.of_apply]
    split_ifs with h0
    · rfl
    · exact div_self h0
  · have hLjj : L j j = 0 := sq_eq_zero_iff.mp hd
    simp only [Matrix.of_apply]
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hLjj hne),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hji.ne')]
  · have hUL : U * Matrix.diagonal (fun i ↦ L i i) = L := by
      ext i j
      simp only [U, Matrix.mul_diagonal, Matrix.of_apply]
      split_ifs with h0 heq
      · subst heq
        rw [h0, one_mul]
      · rw [h0, zero_mul, hL_zero i j h0]
      · exact div_mul_cancel₀ _ h0
    have hd_eq : Matrix.diagonal d =
        Matrix.diagonal (fun i ↦ L i i) * Matrix.diagonal (fun i ↦ L i i) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [d, sq]
      · simp [hij]
    calc
      M = L * Lᵀ := hLLt.symm
      _ = (U * Matrix.diagonal (fun i ↦ L i i)) * (U * Matrix.diagonal (fun i ↦ L i i))ᵀ := by
        rw [hUL]
      _ = U * (Matrix.diagonal (fun i ↦ L i i) * Matrix.diagonal (fun i ↦ L i i)) * Uᵀ := by
        simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uᵀ := by rw [← hd_eq]

private lemma lrCholeskyFactor_eq_of_posSemidef {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hL_tri : L.IsLowerTriangular) (hL_nonneg : ∀ i, 0 ≤ L i i)
    (hL_zero : ∀ i j, L j j = 0 → L i j = 0) (hLLt : L * Lᵀ = M) :
    lrCholeskyFactor M = L := by
  have h1 : M.IsSemidefLDLT
      (Matrix.of fun i j ↦
        if lrCholeskyFactor M j j = 0 then (if i = j then 1 else 0)
        else lrCholeskyFactor M i j / lrCholeskyFactor M j j)
      (fun i ↦ lrCholeskyFactor M i i ^ 2) :=
    isSemidefLDLT_of_cholesky (lrCholeskyFactor_isLowerTriangular M)
      (lrCholeskyFactor_diag_nonneg M)
      (fun _ _ ↦ lrCholeskyFactor_apply_eq_zero_of_diag_eq_zero hM)
      (lrCholeskyFactor_mul_transpose hM)
  have h2 := isSemidefLDLT_of_cholesky hL_tri hL_nonneg hL_zero hLLt
  obtain ⟨hU_eq, hd_eq⟩ := h1.unique h2
  ext i j
  have hdiag_eq : lrCholeskyFactor M j j = L j j := by
    have hsq := congrFun hd_eq j
    exact (sq_eq_sq₀ (lrCholeskyFactor_diag_nonneg M j) (hL_nonneg j)).mp hsq
  have hU_ij := congrFun (congrFun hU_eq i) j
  simp only [Matrix.of_apply, hdiag_eq] at hU_ij
  by_cases h0 : L j j = 0
  · rw [lrCholeskyFactor_apply_eq_zero_of_diag_eq_zero hM (hdiag_eq.trans h0), hL_zero i j h0]
  · simp only [h0, ↓reduceIte] at hU_ij
    exact (div_left_inj₀ h0).mp hU_ij

/-- **Zero-block deflation under the Cholesky/LR algorithm** (Section 2, lines 284–287; Section 3,
lines 326–327): for every positive-semidefinite matrix `A` (including singular PSD matrices),
one Cholesky/LR step on `fromBlocks A 0 0 0` reduces strictly to `lrCholeskyStep A` padded by
`0`. -/
theorem lrCholeskyStep_fromBlocks_zero_of_posSemidef {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    lrCholeskyStep (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin k) (Fin k) ℝ))) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (lrCholeskyStep A) 0 0 (0 : Matrix (Fin k) (Fin k) ℝ)) := by
  let M := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin k) (Fin k) ℝ))
  have hM : M.PosSemidef := reindex_fromBlocks_posSemidef hA Matrix.PosSemidef.zero
  have hL_eq : lrCholeskyFactor M =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (lrCholeskyFactor A) 0 0 (0 : Matrix (Fin k) (Fin k) ℝ)) := by
    refine lrCholeskyFactor_eq_of_posSemidef hM
      (reindex_fromBlocks_isLowerTriangular (lrCholeskyFactor_isLowerTriangular A)
        Matrix.blockTriangular_zero) ?_ ?_ ?_
    · intro idx
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm idx with
      | inl i =>
        rw [Matrix.fromBlocks_apply₁₁]
        exact lrCholeskyFactor_diag_nonneg A i
      | inr j =>
        simp
    · intro idx₁ idx₂ hj
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hj ⊢
      cases hidx₂ : finSumFinEquiv.symm idx₂ with
      | inl j =>
        rw [hidx₂, Matrix.fromBlocks_apply₁₁] at hj
        cases finSumFinEquiv.symm idx₁ with
        | inl i =>
          rw [Matrix.fromBlocks_apply₁₁]
          exact lrCholeskyFactor_apply_eq_zero_of_diag_eq_zero hA hj
        | inr i =>
          rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr j =>
        cases finSumFinEquiv.symm idx₁ with
        | inl i => rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        | inr i => rw [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · rw [reindex_finSumFinEquiv_transpose, reindex_finSumFinEquiv_mul, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        lrCholeskyFactor_mul_transpose hA]
      rfl
  rw [lrCholeskyStep_def, hL_eq, reindex_finSumFinEquiv_transpose, reindex_finSumFinEquiv_mul,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    ← lrCholeskyStep_def]

end BlockDeflation

/-! ### 2. Higher-dimensional fixed-point structure (Section 3, lines 305–310) -/

section HigherDimFixedPoints

private def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if σ j = i then 1 else 0

private lemma permMat_mem_orthogonalGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMat σ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  refine (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr ?_
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij
      simp
    · have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h).symm
      simp [hij, hne]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ (σ i)) hi

/-- **Permutation similarity of diagonal matrices** (Section 3, lines 305–310): permuting the
diagonal entries of a diagonal matrix by `σ : Equiv.Perm (Fin n)` yields an orthogonally similar
diagonal matrix. -/
theorem orthogonallySimilar_diagonal_comp_equiv {n : ℕ} (d : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    OrthogonallySimilar (Matrix.diagonal d) (Matrix.diagonal (d ∘ σ)) := by
  refine orthogonallySimilar_iff.mpr ⟨permMat σ, permMat_mem_orthogonalGroup σ, ?_⟩
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij
        simp
      · have hne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
        simp [hij, hne]
    · intro b _ hbi
      have h0 : (if σ i = b then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbi
      rw [h0, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ (σ i)) hi
  · intro a _ haj
    have h0 : (if σ j = a then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm haj
    rw [h0, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ (σ j)) hj

/-- **Multiplicity of diagonal fixed points in dimension `n ≥ 2`** (Section 3, lines 305–310):
every real symmetric matrix `M` that is not a scalar multiple of the identity is orthogonally
similar to at least two distinct diagonal matrices `D₁ ≠ D₂` (with nonnegative diagonal entries
whenever `M.PosSemidef`). -/
theorem exists_two_diag_orthogonallySimilar {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hscalar : ∀ c : ℝ, M ≠ c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ D₁ D₂ : Matrix (Fin n) (Fin n) ℝ,
      D₁.IsDiag ∧ D₂.IsDiag ∧ D₁ ≠ D₂ ∧
      OrthogonallySimilar M D₁ ∧ OrthogonallySimilar M D₂ ∧
      (M.PosSemidef → (∀ i, 0 ≤ D₁ i i) ∧ (∀ i, 0 ≤ D₂ i i)) := by
  have hne : Nonempty (Fin n) := by
    by_contra hempty
    have hn0 : n = 0 := by simpa using Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hempty)
    subst hn0
    exact hscalar 0 (Subsingleton.elim _ _)
  obtain ⟨i₀⟩ := hne
  let d : Fin n → ℝ := hM.eigenvalues
  let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    refine (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_
    have hu := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hspec : M = U * Matrix.diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem
  have hD₁_sim : OrthogonallySimilar M (Matrix.diagonal d) := by
    refine orthogonallySimilar_iff.mpr ⟨U, hU, ?_⟩
    calc
      Matrix.diagonal d = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by
        rw [orthogonalGroup_transpose_mul_hd hU, Matrix.one_mul, Matrix.mul_one]
      _ = Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * M * U := by rw [← hspec]
  have hnot_const : ∃ i j : Fin n, d i ≠ d j := by
    by_contra hconst
    push Not at hconst
    have hdiag_eq : Matrix.diagonal d = d i₀ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hconst i i₀]
      · simp [hij]
    have hM_eq : M = d i₀ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      calc
        M = U * Matrix.diagonal d * Uᵀ := hspec
        _ = U * (d i₀ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Uᵀ := by rw [hdiag_eq]
        _ = d i₀ • (U * Uᵀ) := by simp
        _ = d i₀ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [orthogonalGroup_mul_transpose_hd hU]
    exact hscalar (d i₀) hM_eq
  obtain ⟨i, j, hdij⟩ := hnot_const
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  refine ⟨Matrix.diagonal d, Matrix.diagonal (d ∘ σ),
    Matrix.isDiag_diagonal d, Matrix.isDiag_diagonal (d ∘ σ), ?_, hD₁_sim,
    hD₁_sim.trans (orthogonallySimilar_diagonal_comp_equiv d σ), fun hPSD ↦ ?_⟩
  · intro heq
    have hii := congrFun (congrFun heq i) i
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply, σ, Equiv.swap_apply_left] at hii
    exact hdij hii
  · exact ⟨fun k ↦ by simpa using hPSD.eigenvalues_nonneg k,
      fun k ↦ by simpa using hPSD.eigenvalues_nonneg (σ k)⟩

/-- **Canonical sorted diagonal fixed point of a PSD matrix** (Section 3, lines 305–310):
every real positive-semidefinite matrix `M` is orthogonally similar to the diagonal matrix
with sorted nonnegative eigenvalues `λ_0 ≥ λ_1 ≥ … ≥ λ_{n-1}`. -/
theorem exists_sorted_diag_orthogonallySimilar {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    let d₀ : Fin n → ℝ :=
      fun i ↦ hM.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)
    OrthogonallySimilar M (Matrix.diagonal d₀) ∧
      (∀ i, 0 ≤ d₀ i) ∧
      Antitone d₀ := by
  intro d₀
  let cFin : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let eHerm : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let σ : Equiv.Perm (Fin n) := cFin.trans eHerm
  let U : Matrix (Fin n) (Fin n) ℝ := hM.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    refine (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_
    have hu := Matrix.mem_unitaryGroup_iff.mp hM.isHermitian.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hspec : M = U * Matrix.diagonal hM.isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.spectral_theorem
  have hsim_eig : OrthogonallySimilar M (Matrix.diagonal hM.isHermitian.eigenvalues) := by
    refine orthogonallySimilar_iff.mpr ⟨U, hU, ?_⟩
    calc
      Matrix.diagonal hM.isHermitian.eigenvalues
          = (Uᵀ * U) * Matrix.diagonal hM.isHermitian.eigenvalues * (Uᵀ * U) := by
        rw [orthogonalGroup_transpose_mul_hd hU, Matrix.one_mul, Matrix.mul_one]
      _ = Uᵀ * (U * Matrix.diagonal hM.isHermitian.eigenvalues * Uᵀ) * U := by
        simp only [Matrix.mul_assoc]
      _ = Uᵀ * M * U := by rw [← hspec]
  have hcomp : hM.isHermitian.eigenvalues ∘ σ = d₀ := by
    ext i
    have he : eHerm.symm (σ i) = cFin i := eHerm.symm_apply_apply (cFin i)
    dsimp only [Function.comp_apply, Matrix.IsHermitian.eigenvalues, d₀]
    rw [he]
    rfl
  refine ⟨?_, fun i ↦ ?_, fun i j hij ↦ hM.isHermitian.eigenvalues₀_antitone hij⟩
  · have hperm := orthogonallySimilar_diagonal_comp_equiv hM.isHermitian.eigenvalues σ
    rw [hcomp] at hperm
    exact hsim_eig.trans hperm
  · have he : eHerm.symm (σ i) = cFin i := eHerm.symm_apply_apply (cFin i)
    have hnonneg := hM.eigenvalues_nonneg (σ i)
    dsimp only [Matrix.IsHermitian.eigenvalues] at hnonneg
    rw [he] at hnonneg
    exact hnonneg

private def embed2 {n : ℕ} (p q : Fin n) (b : Fin n → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = p then (if j = p then A 0 0 else if j = q then A 0 1 else 0)
    else if i = q then (if j = p then A 1 0 else if j = q then A 1 1 else 0)
    else if i = j then b i else 0

private lemma embed2_transpose {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (b : Fin n → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : (embed2 p q b A)ᵀ = embed2 p q b Aᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, embed2, Matrix.of_apply]
  by_cases hij : i = j
  · subst j; split_ifs <;> rfl
  · by_cases hip : i = p <;> by_cases hiq : i = q <;>
      by_cases hjp : j = p <;> by_cases hjq : j = q <;>
      simp [hip, hiq, hjp, hjq, hij, Ne.symm hij, hpq.symm]

private lemma embed2_sum_pq {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (f : Fin n → ℝ)
    (hf : ∀ k, k ≠ p → k ≠ q → f k = 0) : ∑ k : Fin n, f k = f p + f q := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p),
    ← Finset.add_sum_erase (Finset.univ.erase p) f
      (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩), ← add_assoc]
  rw [Finset.sum_eq_zero fun k hk ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hk; exact hf k hk.2.1 hk.1, add_zero]

private lemma embed2_mul {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (b₁ b₂ : Fin n → ℝ)
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    embed2 p q b₁ A₁ * embed2 p q b₂ A₂ = embed2 p q (fun i ↦ b₁ i * b₂ i) (A₁ * A₂) := by
  ext i j
  simp only [Matrix.mul_apply, embed2, Matrix.of_apply, Fin.sum_univ_two]
  by_cases hip : i = p
  · rw [embed2_sum_pq hpq _ (fun k hkp hkq ↦ by simp [hip, hkp, hkq])]
    by_cases hjp : j = p <;> by_cases hjq : j = q <;> simp [hip, hjp, hjq, hpq.symm]
  · by_cases hiq : i = q
    · rw [embed2_sum_pq hpq _ (fun k hkp hkq ↦ by simp [hiq, hkp, hkq])]
      by_cases hjp : j = p <;> by_cases hjq : j = q <;> simp [hiq, hjp, hjq, hpq.symm]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst j; simp [hip, hiq]
        · simp [hip, hiq, hij]
      · intro k _ hki; simp [hip, hiq, hki.symm]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma embed2_diagonal_eq {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (b a : Fin n → ℝ)
    (hb : ∀ i, i ≠ p → i ≠ q → b i = a i) {a0 a1 : ℝ} (h0 : a0 = a p) (h1 : a1 = a q) :
    embed2 p q b (Matrix.diagonal fun k : Fin 2 ↦ if k = 0 then a0 else a1) =
      Matrix.diagonal a := by
  ext i j
  by_cases hij : i = j
  · subst j; by_cases hip : i = p <;> by_cases hiq : i = q <;>
      simp_all [embed2]
  · by_cases hip : i = p <;> by_cases hiq : i = q <;>
      by_cases hjp : j = p <;> by_cases hjq : j = q <;>
      simp_all [embed2]

private lemma embed2_mem_orthogonalGroup {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    embed2 p q (fun _ ↦ 1) Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  refine (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_
  rw [embed2_transpose p q hpq, embed2_mul p q hpq]
  simp only [mul_one, orthogonalGroup_mul_transpose_hd hQ]
  simpa [Matrix.diagonal_one] using
    embed2_diagonal_eq p q hpq (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ ↦ rfl) rfl rfl

private lemma embed2_isUpperTriangular {n : ℕ} (p q : Fin n) (hpq : p < q) (b : Fin n → ℝ)
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.IsUpperTriangular) :
    (embed2 p q b R).IsUpperTriangular := by
  intro i j hij
  have hlt : j < i := hij
  simp only [embed2, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> try rfl
  · rw [h1, h2] at hlt; exact absurd hlt (lt_irrefl _)
  · rw [h1, h3] at hlt; exact absurd hlt (lt_asymm hpq)
  · exact hR (by decide : (0 : Fin 2) < 1)
  · rw [h4, h6] at hlt; exact absurd hlt (lt_irrefl _)
  · exact absurd h7 hlt.ne'

private lemma embed2_isLowerTriangular {n : ℕ} (p q : Fin n) (hpq : p < q) (b : Fin n → ℝ)
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.IsLowerTriangular) :
    (embed2 p q b L).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := hij
  simp only [embed2, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> try rfl
  · rw [h1, h2] at hlt; exact absurd hlt (lt_irrefl _)
  · exact hL (by decide : (0 : Fin 2) < 1)
  · rw [h4, h5] at hlt; exact absurd hlt (lt_asymm hpq)
  · rw [h4, h6] at hlt; exact absurd hlt (lt_irrefl _)
  · exact absurd h7 hlt.ne

private lemma embed2_isHermitian {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (b : Fin n → ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) :
    (embed2 p q b A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, embed2_transpose p q hpq]
  rw [show Aᵀ = A by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.eq]

private lemma embed2_posDef {n : ℕ} (p q : Fin n) (hpq : p < q) (b : Fin n → ℝ)
    (hb : ∀ i, i ≠ p → i ≠ q → 0 < b i) {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    (embed2 p q b A).PosDef := by
  refine ⟨embed2_isHermitian p q hpq.ne b hA.isHermitian, fun x hx ↦ ?_⟩
  rw [finsupp_quadForm_eq_dotProduct]
  let S := (Finset.univ.erase p).erase q
  have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.ne', Finset.mem_univ q⟩
  have hquad :
      star (x : Fin n → ℝ) ⬝ᵥ (embed2 p q b A).mulVec (x : Fin n → ℝ) =
        (x p * (A 0 0 * x p + A 0 1 * x q) + x q * (A 1 0 * x p + A 1 1 * x q)) +
          ∑ i ∈ S, b i * x i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) _ hq_mem]
    have hp_term :
        x p * (∑ j : Fin n, embed2 p q b A p j * x j) = x p * (A 0 0 * x p + A 0 1 * x q) := by
      congr 1; rw [embed2_sum_pq hpq.ne _ (fun j hjp hjq ↦ by simp [embed2, hjp, hjq])]
      simp [embed2, hpq.ne']
    have hq_term :
        x q * (∑ j : Fin n, embed2 p q b A q j * x j) = x q * (A 1 0 * x p + A 1 1 * x q) := by
      congr 1; rw [embed2_sum_pq hpq.ne _ (fun j hjp hjq ↦ by simp [embed2, hjp, hjq])]
      simp [embed2, hpq.ne']
    have hS_term :
        ∑ i ∈ S, x i * (∑ j : Fin n, embed2 p q b A i j * x j) = ∑ i ∈ S, b i * x i ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [embed2, hi.2.1, hi.1, hji.symm])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp [embed2, hi.2.1, hi.1]; ring
    rw [hp_term, hq_term, hS_term]; ring
  rw [hquad]
  let x₂ : Fin 2 →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i : Fin 2 ↦ if i = 0 then x p else x q
  have hx₂_eq : star (x₂ : Fin 2 → ℝ) ⬝ᵥ A.mulVec (x₂ : Fin 2 → ℝ) =
      x p * (A 0 0 * x p + A 0 1 * x q) + x q * (A 1 0 * x p + A 1 1 * x q) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, x₂]
  have hS_nn : ∀ T ⊆ S, 0 ≤ ∑ i ∈ T, b i * x i ^ 2 := fun T hT ↦ Finset.sum_nonneg fun i hi ↦ by
    have hi' := hT hi; rw [Finset.mem_erase, Finset.mem_erase] at hi'
    exact mul_nonneg (hb i hi'.2.1 hi'.1).le (sq_nonneg _)
  by_cases hx₂ : x₂ = 0
  · have hx₂_nn : 0 ≤ x p * (A 0 0 * x p + A 0 1 * x q) + x q * (A 1 0 * x p + A 1 1 * x q) := by
      rw [← hx₂_eq, ← finsupp_quadForm_eq_dotProduct]; exact hA.posSemidef.2 x₂
    have hxp : x p = 0 := by simpa [x₂] using DFunLike.congr_fun hx₂ 0
    have hxq : x q = 0 := by simpa [x₂] using DFunLike.congr_fun hx₂ 1
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
      by_contra hzero; push Not at hzero; exact hx (Finsupp.ext hzero)
    have hi₀p : i₀ ≠ p := fun h ↦ hi₀ (h ▸ hxp)
    have hi₀q : i₀ ≠ q := fun h ↦ hi₀ (h ▸ hxq)
    have hi₀S : i₀ ∈ S :=
      Finset.mem_erase.mpr ⟨hi₀q, Finset.mem_erase.mpr ⟨hi₀p, Finset.mem_univ _⟩⟩
    have hterm_pos : 0 < b i₀ * x i₀ ^ 2 := mul_pos (hb i₀ hi₀p hi₀q) (sq_pos_of_ne_zero hi₀)
    have hrest_nn := hS_nn (S.erase i₀) (Finset.erase_subset _ _)
    rw [← Finset.add_sum_erase S _ hi₀S]; linarith
  · have hx₂_pos : 0 < x p * (A 0 0 * x p + A 0 1 * x q) + x q * (A 1 0 * x p + A 1 1 * x q) := by
      rw [← hx₂_eq, ← finsupp_quadForm_eq_dotProduct]; exact hA.2 hx₂
    have hS0 := hS_nn S (Finset.Subset.refl S); linarith

private lemma qrIterStep_embed2_of_posDef {n : ℕ} (p q : Fin n) (hpq : p < q) (b : Fin n → ℝ)
    (hb : ∀ i, i ≠ p → i ≠ q → 0 < b i) {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    qrIterStep (embed2 p q b A) = embed2 p q b (qrIterStep A) := by
  have hPD : (embed2 p q b A).PosDef := embed2_posDef p q hpq b hb hA
  have hQ := embed2_mem_orthogonalGroup p q hpq.ne (qrFactorPair_fst_mem_orthogonalGroup A)
  have hR := embed2_isUpperTriangular p q hpq b (qrFactorPair_snd_isUpperTriangular A)
  have hR_nn : ∀ i : Fin n, 0 ≤ embed2 p q b (qrFactorPair A).2 i i := fun i ↦ by
    by_cases hip : i = p <;> by_cases hiq : i = q <;>
      simp only [embed2, Matrix.of_apply, hip, hiq, ↓reduceIte, hpq.ne']
    · exact absurd (hip.symm.trans hiq) hpq.ne
    · exact qrFactorPair_snd_diag_nonneg A 0
    · exact qrFactorPair_snd_diag_nonneg A 1
    · exact (hb i hip hiq).le
  have hQR : embed2 p q b A =
      embed2 p q (fun _ ↦ 1) (qrFactorPair A).1 * embed2 p q b (qrFactorPair A).2 := by
    rw [embed2_mul p q hpq.ne]; simp only [one_mul, qrFactorPair_mul]
  rw [qrIterStep_def, qrFactorPair_eq_of_posDef hPD hQ hR hR_nn hQR, embed2_mul p q hpq.ne]
  simp only [mul_one, ← qrIterStep_def]

private lemma qrIterStep_iterate_embed2_of_posDef {n : ℕ} (p q : Fin n) (hpq : p < q)
    (b : Fin n → ℝ) (hb : ∀ i, i ≠ p → i ≠ q → 0 < b i) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (m : ℕ) :
    qrIterStep^[m] (embed2 p q b A) = embed2 p q b (qrIterStep^[m] A) := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    rw [qrIterStep_embed2_of_posDef p q hpq b hb hA]; exact ih (qrIterStep_posDef hA)

private lemma lrCholeskyStep_embed2_of_posDef {n : ℕ} (p q : Fin n) (hpq : p < q) (b : Fin n → ℝ)
    (hb : ∀ i, i ≠ p → i ≠ q → 0 < b i) {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    lrCholeskyStep (embed2 p q b A) = embed2 p q b (lrCholeskyStep A) := by
  have hPD : (embed2 p q b A).PosDef := embed2_posDef p q hpq b hb hA
  have hL := embed2_isLowerTriangular p q hpq (fun i ↦ Real.sqrt (b i))
    (lrCholeskyFactor_isLowerTriangular A)
  have hL_pos : ∀ i : Fin n, 0 < embed2 p q (fun i ↦ Real.sqrt (b i)) (lrCholeskyFactor A) i i :=
    fun i ↦ by
      by_cases hip : i = p <;> by_cases hiq : i = q <;>
        simp only [embed2, Matrix.of_apply, hip, hiq, ↓reduceIte, hpq.ne']
      · exact absurd (hip.symm.trans hiq) hpq.ne
      · exact lrCholeskyFactor_diag_pos_of_posDef hA 0
      · exact lrCholeskyFactor_diag_pos_of_posDef hA 1
      · exact Real.sqrt_pos.mpr (hb i hip hiq)
  have hsq_emb : ∀ M, embed2 p q (fun i ↦ Real.sqrt (b i) * Real.sqrt (b i)) M = embed2 p q b M :=
    fun M ↦ by
      ext i j; simp only [embed2, Matrix.of_apply]
      split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> try rfl
      exact Real.mul_self_sqrt (hb i h1 h4).le
  have hLLt :
      embed2 p q (fun i ↦ Real.sqrt (b i)) (lrCholeskyFactor A) *
          (embed2 p q (fun i ↦ Real.sqrt (b i)) (lrCholeskyFactor A))ᵀ =
        embed2 p q b A := by
    rw [embed2_transpose p q hpq.ne, embed2_mul p q hpq.ne,
      lrCholeskyFactor_mul_transpose hA.posSemidef, hsq_emb]
  rw [lrCholeskyStep_def, lrCholeskyFactor_eq_of_posDef hPD hL hL_pos hLLt,
    embed2_transpose p q hpq.ne, embed2_mul p q hpq.ne, ← lrCholeskyStep_def, hsq_emb]

private lemma lrCholeskyStep_iterate_embed2_of_posDef {n : ℕ} (p q : Fin n) (hpq : p < q)
    (b : Fin n → ℝ) (hb : ∀ i, i ≠ p → i ≠ q → 0 < b i) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (m : ℕ) :
    lrCholeskyStep^[m] (embed2 p q b A) = embed2 p q b (lrCholeskyStep^[m] A) := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    rw [lrCholeskyStep_embed2_of_posDef p q hpq b hb hA]; exact ih (lrCholeskyStep_posDef hA)

private lemma continuous_embed2_uncurry {n : ℕ} (p q : Fin n) :
    Continuous (fun x : (Fin n → ℝ) × Matrix (Fin 2) (Fin 2) ℝ ↦ embed2 p q x.1 x.2) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [embed2, Matrix.of_apply]; split_ifs <;> fun_prop

private lemma two_by_two_rot_seq {lam1 lam2 : ℕ → ℝ} {l1 l2 : ℝ}
    (hlam1 : ∀ k, 0 < lam1 k) (hlam : ∀ k, lam1 k < lam2 k)
    (hl1 : Filter.Tendsto lam1 Filter.atTop (nhds l1))
    (hl2 : Filter.Tendsto lam2 Filter.atTop (nhds l2)) :
    let D₂ : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then lam1 k else lam2 k
    let D₂_swap : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then lam2 k else lam1 k
    let D_lim : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then l1 else l2
    ∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ k : ℕ, OrthogonallySimilar (D₂ k) (A k)) ∧ (∀ k : ℕ, (A k).PosDef) ∧
      Filter.Tendsto A Filter.atTop (nhds D_lim) ∧
      (∀ k : ℕ, Filter.Tendsto (fun m ↦ qrIterStep^[m] (A k)) Filter.atTop (nhds (D₂_swap k))) ∧
      (∀ k : ℕ, Filter.Tendsto (fun m ↦ lrCholeskyStep^[m] (A k))
        Filter.atTop (nhds (D₂_swap k))) := by
  let D₂ : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then lam1 k else lam2 k
  let D₂_swap : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then lam2 k else lam1 k
  let D_lim : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then l1 else l2
  let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos (θ k) else -Real.sin (θ k))
    else (if j = 0 then Real.sin (θ k) else Real.cos (θ k))
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ (Q k)ᵀ * D₂ k * Q k
  have hQ_orth : ∀ k : ℕ, Q k ∈ Matrix.orthogonalGroup (Fin 2) ℝ := fun k ↦ by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j
    · simpa [Q, Matrix.mul_apply] using (by linear_combination Real.cos_sq_add_sin_sq (θ k) :
        Real.cos (θ k) * Real.cos (θ k) + -Real.sin (θ k) * (-Real.sin (θ k)) = 1)
    · simpa [Q, Matrix.mul_apply] using (by ring :
        Real.cos (θ k) * Real.sin (θ k) + -Real.sin (θ k) * Real.cos (θ k) = 0)
    · simpa [Q, Matrix.mul_apply] using (by ring :
        Real.sin (θ k) * Real.cos (θ k) + Real.cos (θ k) * (-Real.sin (θ k)) = 0)
    · simpa [Q, Matrix.mul_apply] using (by linear_combination Real.sin_sq_add_cos_sq (θ k) :
        Real.sin (θ k) * Real.sin (θ k) + Real.cos (θ k) * Real.cos (θ k) = 1)
  have hD_pd : ∀ k : ℕ, (D₂ k).PosDef := fun k ↦
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> simp [hlam1 k, (hlam1 k).trans (hlam k)]
  have hsim : ∀ k : ℕ, OrthogonallySimilar (D₂ k) (A k) := fun k ↦
    orthogonallySimilar_iff.mpr ⟨Q k, hQ_orth k, rfl⟩
  have hA_pd : ∀ k : ℕ, (A k).PosDef := fun k ↦ (hsim k).posDef (hD_pd k)
  have hθ_tend : Filter.Tendsto θ Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hQ_tend : Filter.Tendsto Q Filter.atTop (nhds 1) := by
    have hcos : Filter.Tendsto (fun k ↦ Real.cos (θ k)) Filter.atTop (nhds 1) := by
      simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hθ_tend
    have hsin : Filter.Tendsto (fun k ↦ Real.sin (θ k)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp hθ_tend
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Q, hcos, hsin]
    simpa using hsin.neg
  have hD_tend : Filter.Tendsto D₂ Filter.atTop (nhds D_lim) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      fin_cases i <;> fin_cases j <;> simp [D₂, D_lim, hl1, hl2]
  have hA_tend : Filter.Tendsto A Filter.atTop (nhds D_lim) := by
    have hcont : Continuous
        (fun x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ x.1ᵀ * x.2 * x.1) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; fun_prop
    simpa [A, Function.comp_def] using (hcont.tendsto (1, D_lim)).comp (hQ_tend.prodMk_nhds hD_tend)
  have h01_ne : ∀ k : ℕ, (A k) 0 1 ≠ 0 := fun k ↦ by
    have hθ_pos : 0 < θ k := div_pos zero_lt_one (by positivity)
    have hθ_lt : θ k < Real.pi / 2 := by
      have h1 : θ k ≤ 1 / 2 := by
        dsimp only [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      linarith [Real.pi_gt_three]
    rw [show (A k) 0 1 = (lam2 k - lam1 k) * Real.cos (θ k) * Real.sin (θ k) by
      simp only [A, Q, D₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, ↓reduceIte, zero_ne_one, one_ne_zero]; ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hlam k).ne')
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩).ne')
      (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)).ne'
  have hdiag_eq : ∀ k : ℕ,
      (Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then ((A k).trace + Real.sqrt ((A k).trace ^ 2 - 4 * (A k).det)) / 2
        else ((A k).trace - Real.sqrt ((A k).trace ^ 2 - 4 * (A k).det)) / 2) =
      D₂_swap k := fun k ↦ by
    have htr : (A k).trace = lam1 k + lam2 k := by rw [← (hsim k).trace_eq]; simp [D₂]
    have hdet : (A k).det = lam1 k * lam2 k := by rw [← (hsim k).det_eq]; simp [D₂]
    have hsqrt : Real.sqrt ((A k).trace ^ 2 - 4 * (A k).det) = lam2 k - lam1 k := by
      rw [htr, hdet,
        show (lam1 k + lam2 k) ^ 2 - 4 * (lam1 k * lam2 k) = (lam2 k - lam1 k) ^ 2 by ring,
        Real.sqrt_sq (sub_nonneg.mpr (hlam k).le)]
    ext i j; fin_cases i <;> fin_cases j
    · suffices ((A k).trace + Real.sqrt ((A k).trace ^ 2 - 4 * (A k).det)) / 2 = lam2 k by
        simpa [D₂_swap]
      rw [hsqrt, htr]; ring
    · simp [D₂_swap]
    · simp [D₂_swap]
    · suffices ((A k).trace - Real.sqrt ((A k).trace ^ 2 - 4 * (A k).det)) / 2 = lam1 k by
        simpa [D₂_swap]
      rw [hsqrt, htr]; ring
  refine ⟨A, hsim, hA_pd, hA_tend, fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa [hdiag_eq k] using tendsto_qrIterStep_fin_two (hA_pd k).posSemidef (fun h ↦ h01_ne k h.1)
  · simpa [hdiag_eq k] using
      tendsto_lrCholeskyStep_fin_two (hA_pd k).posSemidef (fun h ↦ h01_ne k h.1)

private lemma embed2_rot_seq {n : ℕ} {d : Fin n → ℝ} (p q : Fin n) (hpq : p < q)
    {ε : ℕ → ℝ} (hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hd : ∀ k i, 0 < d i + ε k) (hdpq : d p < d q) :
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
    let D_swap : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (d ∘ Equiv.swap p q)
    D_swap ≠ D ∧ ∃ M L : ℕ → Matrix (Fin n) (Fin n) ℝ,
      (∀ k : ℕ, OrthogonallySimilar (Matrix.diagonal fun i ↦ d i + ε k) (M k)) ∧
      (∀ k : ℕ, (M k).PosDef) ∧
      Filter.Tendsto M Filter.atTop (nhds D) ∧
      (∀ k : ℕ, L k = Matrix.diagonal (fun i ↦ d (Equiv.swap p q i) + ε k)) ∧
      Filter.Tendsto L Filter.atTop (nhds D_swap) ∧
      (∀ k : ℕ, Filter.Tendsto (fun m ↦ qrIterStep^[m] (M k)) Filter.atTop (nhds (L k))) ∧
      (∀ k : ℕ, Filter.Tendsto (fun m ↦ lrCholeskyStep^[m] (M k)) Filter.atTop (nhds (L k))) := by
  have hl_p : Filter.Tendsto (fun k ↦ d p + ε k) Filter.atTop (nhds (d p)) := by
    simpa using tendsto_const_nhds.add hε_tend
  have hl_q : Filter.Tendsto (fun k ↦ d q + ε k) Filter.atTop (nhds (d q)) := by
    simpa using tendsto_const_nhds.add hε_tend
  obtain ⟨A, hA_sim, hA_pd, hA_tend, hA_qr, hA_lr⟩ := two_by_two_rot_seq
    (fun k ↦ hd k p) (fun k ↦ by linarith) hl_p hl_q
  let d_sh : ℕ → Fin n → ℝ := fun k i ↦ d i + ε k
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let D_swap : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (d ∘ Equiv.swap p q)
  let M : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ embed2 p q (d_sh k) (A k)
  let L : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦
    Matrix.diagonal (fun i ↦ d (Equiv.swap p q i) + ε k)
  have hD_sh : ∀ k, embed2 p q (d_sh k)
      (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then d_sh k p else d_sh k q) =
      Matrix.diagonal (d_sh k) := fun k ↦
    embed2_diagonal_eq p q hpq.ne (d_sh k) (d_sh k) (fun _ _ _ ↦ rfl) rfl rfl
  have hD_lim : embed2 p q d (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then d p else d q) = D :=
    embed2_diagonal_eq p q hpq.ne d d (fun _ _ _ ↦ rfl) rfl rfl
  have hL_eq : ∀ k, embed2 p q (d_sh k)
      (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then d_sh k q else d_sh k p) = L k := fun k ↦
    embed2_diagonal_eq p q hpq.ne (d_sh k) (fun i ↦ d (Equiv.swap p q i) + ε k)
      (fun i hip hiq ↦ by simp [d_sh, Equiv.swap_apply_of_ne_of_ne hip hiq])
      (by simp [d_sh]) (by simp [d_sh])
  have hne : D_swap ≠ D := fun heq ↦ by
    have hpp := congrFun (congrFun heq p) p
    simp only [D_swap, D, Matrix.diagonal_apply_eq, Function.comp_apply,
      Equiv.swap_apply_left] at hpp; linarith
  have hd_sh_tend : Filter.Tendsto d_sh Filter.atTop (nhds d) :=
    tendsto_pi_nhds.mpr fun i ↦ by simpa [d_sh] using tendsto_const_nhds.add hε_tend
  have hL_tend : Filter.Tendsto L Filter.atTop (nhds D_swap) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      by_cases hij : i = j
      · subst hij; simpa [L, D_swap] using tendsto_const_nhds.add hε_tend
      · simp [L, D_swap, Matrix.diagonal_apply_ne _ hij]
  refine ⟨hne, M, L, fun k ↦ ?_, fun k ↦ ?_, ?_, fun _ ↦ rfl, hL_tend, fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨Q₂, hQ₂, hAeq⟩ := orthogonallySimilar_iff.mp (hA_sim k)
    dsimp only at hAeq
    refine orthogonallySimilar_iff.mpr
      ⟨embed2 p q (fun _ ↦ 1) Q₂, embed2_mem_orthogonalGroup p q hpq.ne hQ₂, ?_⟩
    rw [← hD_sh k, embed2_transpose p q hpq.ne, embed2_mul p q hpq.ne, embed2_mul p q hpq.ne]
    simp only [one_mul, mul_one]; rw [← hAeq]
  · exact embed2_posDef p q hpq (d_sh k) (fun i _ _ ↦ hd k i) (hA_pd k)
  · simpa [M, hD_lim, Function.comp_def] using
      ((continuous_embed2_uncurry p q).tendsto (d, _)).comp (hd_sh_tend.prodMk_nhds hA_tend)
  · have hiter : (fun m ↦ qrIterStep^[m] (M k)) =
        fun m ↦ embed2 p q (d_sh k) (qrIterStep^[m] (A k)) := funext fun m ↦
      qrIterStep_iterate_embed2_of_posDef p q hpq (d_sh k) (fun i _ _ ↦ hd k i) (hA_pd k) m
    have hqr_k : Filter.Tendsto (fun m ↦ qrIterStep^[m] (A k)) Filter.atTop
        (nhds (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then d_sh k q else d_sh k p)) :=
      hA_qr k
    rw [hiter]
    simpa [hL_eq k, Function.comp_def] using
      ((continuous_embed2_uncurry p q).tendsto (d_sh k, _)).comp
        (tendsto_const_nhds.prodMk_nhds hqr_k)
  · have hiter : (fun m ↦ lrCholeskyStep^[m] (M k)) =
        fun m ↦ embed2 p q (d_sh k) (lrCholeskyStep^[m] (A k)) := funext fun m ↦
      lrCholeskyStep_iterate_embed2_of_posDef p q hpq (d_sh k) (fun i _ _ ↦ hd k i) (hA_pd k) m
    have hlr_k : Filter.Tendsto (fun m ↦ lrCholeskyStep^[m] (A k)) Filter.atTop
        (nhds (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then d_sh k q else d_sh k p)) :=
      hA_lr k
    rw [hiter]
    simpa [hL_eq k, Function.comp_def] using
      ((continuous_embed2_uncurry p q).tendsto (d_sh k, _)).comp
        (tendsto_const_nhds.prodMk_nhds hlr_k)

private lemma exists_lt_of_not_antitone {n : ℕ} {d : Fin n → ℝ} (hnot : ¬ Antitone d) :
    ∃ p q : Fin n, p < q ∧ d p < d q := by
  by_contra h; push Not at h
  exact hnot fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun e ↦ e ▸ le_rfl) (h i j)

/-- **Dynamical instability of every non-antitone positive-definite diagonal fixed point**
(Section 3, lines 305–310): in any dimension `n`, if `d : Fin n → ℝ` has strictly positive
entries and is not antitone (`¬ Antitone d`), then there exist indices `p < q` with `d p < d q` and
a sequence `M : ℕ → Matrix (Fin n) (Fin n) ℝ` on `orthogonalOrbit (Matrix.diagonal d)` converging
to `Matrix.diagonal d` such that both `qrIterStep^[m] (M k)` and `lrCholeskyStep^[m] (M k)`
converge as `m → ∞` to the distinct swapped diagonal matrix `Matrix.diagonal (d ∘ Equiv.swap p q)`.
-/
theorem exists_orbit_tendsto_swapped_diag_of_pos_not_antitone {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) (hnot : ¬ Antitone d) :
    ∃ p q : Fin n, p < q ∧ d p < d q ∧
      let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
      let D_swap : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (d ∘ Equiv.swap p q)
      D_swap ≠ D ∧
      ∃ M : ℕ → Matrix (Fin n) (Fin n) ℝ,
        (∀ k : ℕ, OrthogonallySimilar D (M k)) ∧
        (∀ k : ℕ, (M k).PosDef) ∧
        Filter.Tendsto M Filter.atTop (nhds D) ∧
        (∀ k : ℕ, Filter.Tendsto (fun m ↦ qrIterStep^[m] (M k)) Filter.atTop (nhds D_swap)) ∧
        (∀ k : ℕ, Filter.Tendsto (fun m ↦ lrCholeskyStep^[m] (M k))
          Filter.atTop (nhds D_swap)) := by
  obtain ⟨p, q, hpq, hdpq⟩ := exists_lt_of_not_antitone hnot
  obtain ⟨hne, M, L, hsim, hpd, hM, hLeq, _, hqr, hlr⟩ :=
    embed2_rot_seq p q hpq (ε := fun _ ↦ 0) tendsto_const_nhds (fun _ i ↦ by simpa using hd i) hdpq
  have hLD : ∀ k, L k = Matrix.diagonal (d ∘ Equiv.swap p q) := fun k ↦ by
    simp [hLeq k]
  refine ⟨p, q, hpq, hdpq, hne, M, ?_, hpd, hM, ?_, ?_⟩
  · intro k; simpa using hsim k
  · intro k; simpa [hLD k] using hqr k
  · intro k; simpa [hLD k] using hlr k

/-- **Dynamical instability of every non-antitone PSD diagonal fixed point**
(Section 3, lines 305–310): in any dimension `n`, if `d : Fin n → ℝ` is nonnegative (`∀ i, 0 ≤ d i`)
and not antitone (`¬ Antitone d`), then there exist indices `p < q` with `d p < d q`, a sequence of
positive-definite matrices `M k → Matrix.diagonal d`, and diagonal limits
`L k → Matrix.diagonal (d ∘ Equiv.swap p q)` such that every `L k` stays uniformly bounded away from
`Matrix.diagonal d` by `d q - d p ≤ |L k p p - d p|` and both `qrIterStep^[m] (M k)` and
`lrCholeskyStep^[m] (M k)` converge to `L k` as `m → ∞`. -/
theorem exists_pd_tendsto_away_of_nonneg_not_antitone {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hnot : ¬ Antitone d) :
    ∃ p q : Fin n, p < q ∧ d p < d q ∧
      let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
      let D_swap : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (d ∘ Equiv.swap p q)
      D_swap ≠ D ∧
      ∃ M L : ℕ → Matrix (Fin n) (Fin n) ℝ,
        (∀ k : ℕ, (M k).PosDef) ∧
        Filter.Tendsto M Filter.atTop (nhds D) ∧
        Filter.Tendsto L Filter.atTop (nhds D_swap) ∧
        (∀ k : ℕ, d q - d p ≤ |L k p p - D p p|) ∧
        (∀ k : ℕ, Filter.Tendsto (fun m ↦ qrIterStep^[m] (M k)) Filter.atTop (nhds (L k))) ∧
        (∀ k : ℕ, Filter.Tendsto (fun m ↦ lrCholeskyStep^[m] (M k))
          Filter.atTop (nhds (L k))) := by
  obtain ⟨p, q, hpq, hdpq⟩ := exists_lt_of_not_antitone hnot
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ div_pos zero_lt_one (by positivity)
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨hne, M, L, _, hpd, hM, hLeq, hL, hqr, hlr⟩ :=
    embed2_rot_seq p q hpq hε_tend (fun k i ↦ add_pos_of_nonneg_of_pos (hd i) (hε_pos k)) hdpq
  refine ⟨p, q, hpq, hdpq, hne, M, L, hpd, hM, hL, fun k ↦ ?_, hqr, hlr⟩
  have hdiff : L k p p - Matrix.diagonal d p p = (d q - d p) + ε k := by
    rw [hLeq k]; simp [Equiv.swap_apply_left]; ring
  rw [hdiff, abs_of_pos (by linarith [hε_pos k])]; linarith [hε_pos k]

end HigherDimFixedPoints

/-! ### 3. Eigenvector instability at repeated eigenvalues (Section 2 & Section 3) -/

section EigenvectorInstability

private lemma vecMulVec_mulVec_self_of_norm_one {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    (Matrix.vecMulVec u.ofLp u.ofLp) *ᵥ u.ofLp = u.ofLp := by
  have hdot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, sq] using hsq
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  calc
    ∑ j : Fin n, u.ofLp i * u.ofLp j * u.ofLp j
        = u.ofLp i * ∑ j : Fin n, u.ofLp j * u.ofLp j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = u.ofLp i * (u.ofLp ⬝ᵥ u.ofLp) := rfl
    _ = u.ofLp i := by rw [hdot, mul_one]

private lemma perturbed_scalar_posSemidef {n : ℕ} {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n)) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec u.ofLp u.ofLp).PosSemidef := by
  open scoped MatrixOrder in
  have h1 : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hc
  have h2 : (ε • Matrix.vecMulVec u.ofLp u.ofLp).PosSemidef := by
    have hv : (Matrix.vecMulVec u.ofLp u.ofLp).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star u.ofLp
    exact hv.smul hε.le
  exact h1.add h2

private lemma perturbed_scalar_posDef {n : ℕ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n)) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec u.ofLp u.ofLp).PosDef := by
  refine ⟨(perturbed_scalar_posSemidef hc.le hε u).isHermitian, fun x hx ↦ ?_⟩
  have hquad :
      (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * (c • (1 : Matrix (Fin n) (Fin n) ℝ) +
          ε • Matrix.vecMulVec u.ofLp u.ofLp) i j * xj) =
      c * (∑ i : Fin n, x i ^ 2) + ε * (∑ i : Fin n, u.ofLp i * x i) ^ 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)) ?_
    simp only [star_trivial, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    have hrow : ∀ i, (∑ j : Fin n,
        x i * (c * (if i = j then 1 else 0) + ε * (u.ofLp i * u.ofLp j)) * x j) =
        c * x i ^ 2 + ε * (u.ofLp i * x i) * ∑ j : Fin n, u.ofLp j * x j := fun i ↦ by
      rw [show (∑ j : Fin n,
            x i * (c * (if i = j then 1 else 0) + ε * (u.ofLp i * u.ofLp j)) * x j) =
          (∑ j : Fin n, (if i = j then c * (x i * x j) else 0)) +
            ∑ j : Fin n, ε * (u.ofLp i * x i) * (u.ofLp j * x j) from by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring]
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h),
        ← Finset.mul_sum]; ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum Finset.univ (fun i ↦ u.ofLp i * x i) ε, mul_assoc, sq]
  rw [hquad]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hx
  have hsum_pos : 0 < ∑ i : Fin n, x i ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have h1 : 0 < c * ∑ i : Fin n, x i ^ 2 := mul_pos hc hsum_pos
  have h2 : 0 ≤ ε * (∑ i : Fin n, u.ofLp i * x i) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  linarith

/-- **Eigenvector instability at repeated eigenvalues / eigenvalue clashes** (Section 2, lines
194–236; Section 3, lines 317–320): for any scalar matrix `c • 1` (which has a repeated
eigenvalue `c`) and any two orthogonal unit vectors `u, v : EuclideanSpace ℝ (Fin n)`, arbitrarily
small symmetric rank-one perturbations `M_u = c • 1 + ε • u uᵀ` and `M_v = c • 1 + ε • v vᵀ`
(`ε > 0`) lie within `ε` of `c • 1` in both Euclidean operator action and entrywise norm, remain
positive definite when `0 < c` (and PSD when `0 ≤ c`), and select `u` and `v` as
`(c + ε)`-eigenvectors separated by Euclidean distance `‖u - v‖ = √2`. -/
theorem eigenvector_instability_at_scalar_matrix {n : ℕ} (c : ℝ)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    let M_u : Matrix (Fin n) (Fin n) ℝ :=
      c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec u.ofLp u.ofLp
    let M_v : Matrix (Fin n) (Fin n) ℝ :=
      c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec v.ofLp v.ofLp
    M_u.IsHermitian ∧ M_v.IsHermitian ∧
      (0 < c → M_u.PosDef ∧ M_v.PosDef) ∧
      (0 ≤ c → M_u.PosSemidef ∧ M_v.PosSemidef) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (M_u - c • (1 : Matrix (Fin n) (Fin n) ℝ)) x‖ ≤ ε * ‖x‖) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (M_v - c • (1 : Matrix (Fin n) (Fin n) ℝ)) x‖ ≤ ε * ‖x‖) ∧
      (∀ i j, |M_u i j - (c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ ε) ∧
      (∀ i j, |M_v i j - (c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ ε) ∧
      Matrix.toEuclideanLin M_u u = (c + ε) • u ∧
      Matrix.toEuclideanLin M_v v = (c + ε) • v ∧
      ‖u - v‖ = Real.sqrt 2 := by
  intro M_u M_v
  have hherm : ∀ w : EuclideanSpace ℝ (Fin n),
      (c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec w.ofLp w.ofLp).IsHermitian :=
    fun w ↦ by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext i j
      simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        eq_comm, mul_comm]
  have hentry_bound : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
      ∀ i j, |(c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec w.ofLp w.ofLp) i j -
        (c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ ε := fun w hw i j ↦ by
    have hsub : (c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec w.ofLp w.ofLp) i j -
        (c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j = ε * (w.ofLp i * w.ofLp j) := by
      simp [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    have hc : ∀ k, |w.ofLp k| ≤ 1 := fun k ↦
      (Real.norm_eq_abs _).symm ▸ (PiLp.norm_apply_le w k).trans_eq hw
    rw [hsub, abs_mul, abs_mul, abs_of_pos hε]
    have hij : |w.ofLp i| * |w.ofLp j| ≤ 1 := by
      nlinarith [hc i, hc j, abs_nonneg (w.ofLp i), abs_nonneg (w.ofLp j)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hij hε.le
  have hop_bound : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin
          ((c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec w.ofLp w.ofLp) -
            c • (1 : Matrix (Fin n) (Fin n) ℝ)) x‖ ≤ ε * ‖x‖ := fun w hw x ↦ by
    have happly :
        Matrix.toEuclideanLin
          ((c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec w.ofLp w.ofLp) -
            c • (1 : Matrix (Fin n) (Fin n) ℝ)) x = (ε * ⟪w, x⟫_ℝ) • w := by
      ext i
      simp only [add_sub_cancel_left, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply, dotProduct, smul_eq_mul,
        PiLp.smul_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [happly, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε, hw, mul_one]
    have hcs : |⟪w, x⟫_ℝ| ≤ ‖w‖ * ‖x‖ := abs_real_inner_le_norm w x
    rw [hw, one_mul] at hcs; exact mul_le_mul_of_nonneg_left hcs hε.le
  have heig : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
      Matrix.toEuclideanLin
        (c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec w.ofLp w.ofLp) w =
      (c + ε) • w := fun w hw ↦ by
    ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec_self_of_norm_one hw, add_smul]
  have hdist : ‖u - v‖ = Real.sqrt 2 := by
    have hsq : ‖u - v‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [real_inner_comm v u] at huv
      rw [Real.sq_sqrt (by norm_num), ← real_inner_self_eq_norm_sq, inner_sub_left,
        inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm v u, hu, hv, huv]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hsq
  refine ⟨hherm u, hherm v,
    fun hc ↦ ⟨perturbed_scalar_posDef hc hε u, perturbed_scalar_posDef hc hε v⟩,
    fun hc ↦ ⟨perturbed_scalar_posSemidef hc hε u, perturbed_scalar_posSemidef hc hε v⟩,
    hop_bound u hu, hop_bound v hv, hentry_bound u hu, hentry_bound v hv,
    heig u hu, heig v hv, hdist⟩

/-- Orthogonal unit vectors in `EuclideanSpace ℝ (Fin n)` exist only when `2 ≤ n`. -/
theorem two_le_of_orthogonal_unit_vectors {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    2 ≤ n := by
  by_contra hlt
  have hle : n ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  interval_cases n
  · simp [Subsingleton.elim u 0] at hu
  · have hu0 : u.ofLp 0 ^ 2 = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] using hsq
    have hv0 : v.ofLp 0 ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] using hsq
    have huv0 : v.ofLp 0 * u.ofLp 0 = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one] using huv
    rcases mul_eq_zero.mp huv0 with h | h <;> [rw [h] at hv0; rw [h] at hu0] <;> norm_num at *

/-- Concrete intended-domain witness of eigenvector instability at `c • 1` in every dimension
`2 ≤ n`, using the first two standard basis vectors `e₀, e₁ : EuclideanSpace ℝ (Fin n)`. -/
theorem exists_eigenvector_instability_witness {n : ℕ} (hn : 2 ≤ n) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : EuclideanSpace ℝ (Fin n),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      let M_u : Matrix (Fin n) (Fin n) ℝ :=
        c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec u.ofLp u.ofLp
      let M_v : Matrix (Fin n) (Fin n) ℝ :=
        c • (1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.vecMulVec v.ofLp v.ofLp
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (M_u - c • (1 : Matrix (Fin n) (Fin n) ℝ)) x‖ ≤ ε * ‖x‖) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (M_v - c • (1 : Matrix (Fin n) (Fin n) ℝ)) x‖ ≤ ε * ‖x‖) ∧
      Matrix.toEuclideanLin M_u u = (c + ε) • u ∧
      Matrix.toEuclideanLin M_v v = (c + ε) • v ∧
      ‖u - v‖ = Real.sqrt 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₀ 1)
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₁ 1)
  have hu : ‖u‖ = 1 := by have hsq : ‖u‖ ^ 2 = 1 := (by simp [u]); nlinarith [norm_nonneg u]
  have hv : ‖v‖ = 1 := by have hsq : ‖v‖ ^ 2 = 1 := (by simp [v]); nlinarith [norm_nonneg v]
  have huv : ⟪u, v⟫_ℝ = 0 := by
    simp [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply, hi01]
  obtain ⟨_, _, _, _, hb1, hb2, _, _, he1, he2, hd⟩ :=
    eigenvector_instability_at_scalar_matrix c hu hv huv hε
  exact ⟨u, v, hu, hv, huv, hb1, hb2, he1, he2, hd⟩

end EigenvectorInstability

end Papers.arxiv_2204_00383
