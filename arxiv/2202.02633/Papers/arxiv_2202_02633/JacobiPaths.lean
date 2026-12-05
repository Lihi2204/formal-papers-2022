module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v1),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_02633.Defs
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.Combinatorics.SimpleGraph.Spectrum

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Zero-Diagonal Jacobi Matrices and the Hollow Inverse Eigenvalue Problem for Paths

This module formalizes the characterization of hollow symmetric matrices described by path graphs,
eigenvalue simplicity and normalizing numbers for unreduced symmetric tridiagonal matrices, the
repaired Aydin-Guseinov theorem (`[AG15]`) for zero-diagonal Jacobi matrices together with an
explicit `2 × 2` counterexample to the un-repaired statement, and the full solution to the hollow
inverse eigenvalue problem for path graphs.

## Main declarations

- **Path-graph tridiagonal matrices**: `symTridiag_mem_hollowSymmPattern_pathGraph_iff`,
  `eq_symTridiag_of_mem_hollowSymmPattern_pathGraph`,
  `existsUnique_symTridiag_of_mem_hollowSymmPattern_pathGraph`,
  `exists_diagonal_orthogonal_conj_symTridiag_abs`,
  `exists_orthogonal_conj_pos_symTridiag_of_mem_hollowSymmPattern_pathGraph`, and
  `symmSpectrum_neg_eq_of_mem_hollowSymmPattern_pathGraph`.
- **Eigenvalue simplicity**: `eq_zero_of_symTridiag_mulVec_eq_smul_of_zero`,
  `finrank_ker_sub_smul_symTridiag_le_one`, `strictMono_eigenvaluesInc_symTridiag`,
  `nodup_symmSpectrum_symTridiag`, and `nodup_symmSpectrum_of_mem_hollowSymmPattern_pathGraph`.
- **Normalizing numbers**: `jacobiNormalizingNumbers`, `jacobiOrderedNormalizingNumbers`,
  `jacobiOrderedNormalizingNumbers_eq_of_eigenvectors`, and
  `jacobiOrderedNormalizingNumbers_rev_of_zero_diag`.
- **Repaired `[AG15]` theorem and counterexample**: `ag15_paired_iff`, `ag15_theorem`, and
  `ag15_unrepaired_counterexample`.
- **Hollow inverse eigenvalue problem for path graphs**:
  `exists_mem_hollowSymmPattern_pathGraph_iff`, `hollowOrderedMultiplicityLists_pathGraph`,
  `isBipartiteSpectrallyArbitrary_pathGraph`, `nodup_symmSpectrum_of_mem_symmPattern_pathGraph`,
  `maxMultiplicity_pathGraph`, `maxHollowMultiplicity_pathGraph`, and
  `minHollowDistinctEigenvalues_pathGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v1`), Subsection 2.3
(`line 418`, `M(P_n) = MM_0(P_n) = 1`, `q_0(P_n) = n`) and Section 4.1 (`Paths`, lines 624--640):
Theorem `[AG15]` and Corollary `\label{c:path-HIEPG}`.

## Formalization notes

In `main.tex` (lines 630--637), the theorem cited from `[AG15]` omits the hypothesis that the
symmetric tridiagonal matrix has zero diagonal (is hollow). Without zero diagonal,
`symTridiag 2 (fun _ ↦ 1) (fun _ ↦ 1) = !![1, 1; 1, 1]` has positive off-diagonals and
spectrum `{0, 2}`, which is not symmetric about `0` (`ag15_unrepaired_counterexample`).
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Path-Graph Tridiagonal Matrices and Diagonal Sign Conjugation -/

section PathTridiagonal

/-- Entrywise expansion of `(symTridiag n a b) *ᵥ v` as a three-term recurrence expression. -/
theorem symTridiag_mulVec_apply {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) (v : Fin n → ℝ)
    (i : Fin n) :
    (symTridiag n a b *ᵥ v) i =
      (if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ * v ⟨i.1 - 1, by omega⟩ else 0) +
        a i * v i +
        (if h : i.1 + 1 < n then b ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    symTridiag_apply_self]
  have hsplit : ∑ j ∈ Finset.univ.erase i, symTridiag n a b i j * v j =
      (∑ j ∈ Finset.univ.erase i, if j.1 + 1 = i.1 then symTridiag n a b i j * v j else 0) +
        (∑ j ∈ Finset.univ.erase i, if i.1 + 1 = j.1 then symTridiag n a b i j * v j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases h1 : j.1 + 1 = i.1
    · simp [h1, show i.1 + 1 ≠ j.1 by omega]
    · by_cases h2 : i.1 + 1 = j.1
      · simp [h1, h2]
      · simp [h1, h2,
          symTridiag_eq_zero_of_dist_gt_one a b (Finset.mem_erase.mp hj).1.symm h2 h1]
  have hprev :
      (∑ j ∈ Finset.univ.erase i, if j.1 + 1 = i.1 then symTridiag n a b i j * v j else 0) =
        if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ * v ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with hi
    · let q : Fin n := ⟨i.1 - 1, by omega⟩
      have hqi : q ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [q] at this; omega
      rw [Finset.sum_eq_single q]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [q]; omega) h)]
        have hp := symTridiag_pred a b ⟨i.1 - 1, by omega⟩
        rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hp
        rw [hp]
      · intro j _ hjq
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [q]; omega)) hjq
      · intro hnm; exact absurd (Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ q⟩) hnm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hnext :
      (∑ j ∈ Finset.univ.erase i, if i.1 + 1 = j.1 then symTridiag n a b i j * v j else 0) =
        if h : i.1 + 1 < n then b ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ else 0 := by
    split_ifs with hi
    · let q : Fin n := ⟨i.1 + 1, hi⟩
      have hqi : q ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [q] at this; omega
      rw [Finset.sum_eq_single q]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (rfl : i.1 + 1 = q.1) h),
          symTridiag_succ a b ⟨i.1, by omega⟩]
      · intro j _ hjq
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hjq
      · intro hnm; exact absurd (Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ q⟩) hnm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hsplit, hprev, hnext]; ring

/-- A zero-diagonal symmetric tridiagonal matrix `symTridiag n 0 b` belongs to
`hollowSymmPattern (pathGraph n) ℝ` if and only if every off-diagonal entry `b k` is nonzero. -/
theorem symTridiag_mem_hollowSymmPattern_pathGraph_iff {n : ℕ} (b : Fin (n - 1) → ℝ) :
    symTridiag n 0 b ∈ hollowSymmPattern (pathGraph n) ℝ ↔ ∀ k : Fin (n - 1), b k ≠ 0 := by
  rw [mem_hollowSymmPattern_iff, SimpleGraph.mem_symmPattern_iff, isHollow_iff]
  constructor
  · rintro ⟨⟨_, hpat⟩, _⟩ k
    have hne : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨k.1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hadj : (pathGraph n).Adj ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
      rw [pathGraph_adj]; left; rfl
    simpa only [symTridiag_succ] using (hpat _ _ hne).mpr hadj
  · intro hb
    refine ⟨⟨isSymm_symTridiag n 0 b, fun i j hij ↦ ?_⟩, fun i ↦ symTridiag_apply_self 0 b i⟩
    rw [pathGraph_adj]
    by_cases h1 : i.1 + 1 = j.1
    · have hsucc := symTridiag_succ (0 : Fin n → ℝ) b ⟨i.1, by omega⟩
      rw [show (⟨i.1 + 1, by omega⟩ : Fin n) = j from Fin.ext h1] at hsucc
      simp [h1, hsucc, hb ⟨i.1, by omega⟩]
    · by_cases h2 : j.1 + 1 = i.1
      · have hpred := symTridiag_pred (0 : Fin n → ℝ) b ⟨j.1, by omega⟩
        rw [show (⟨j.1 + 1, by omega⟩ : Fin n) = i from Fin.ext h2] at hpred
        simp [h1, h2, hpred, hb ⟨j.1, by omega⟩]
      · simp [h1, h2, symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2]

/-- Every matrix `B ∈ hollowSymmPattern (pathGraph n) ℝ` equals `symTridiag n 0 b` for the
superdiagonal vector `b k = B k (k + 1)`. -/
theorem eq_symTridiag_of_mem_hollowSymmPattern_pathGraph {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ hollowSymmPattern (pathGraph n) ℝ) :
    B = symTridiag n 0 (fun k : Fin (n - 1) ↦ B ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) := by
  rw [mem_hollowSymmPattern_iff, SimpleGraph.mem_symmPattern_iff, isHollow_iff] at hB
  rcases hB with ⟨⟨hsym, hpat⟩, hhol⟩
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [hhol i, symTridiag_apply_self]; rfl
  · by_cases h1 : i.1 + 1 = j.1
    · have hsucc := symTridiag_succ (0 : Fin n → ℝ)
        (fun k : Fin (n - 1) ↦ B ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) ⟨i.1, by omega⟩
      rw [show (⟨i.1 + 1, by omega⟩ : Fin n) = j from Fin.ext h1] at hsucc; rw [hsucc]
    · by_cases h2 : j.1 + 1 = i.1
      · have hpred := symTridiag_pred (0 : Fin n → ℝ)
          (fun k : Fin (n - 1) ↦ B ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) ⟨j.1, by omega⟩
        rw [show (⟨j.1 + 1, by omega⟩ : Fin n) = i from Fin.ext h2] at hpred
        rw [hpred, hsym.apply j i]
      · have hnadj : ¬ (pathGraph n).Adj i j := by rw [pathGraph_adj]; tauto
        rw [not_ne_iff.mp ((hpat i j hij).not.mpr hnadj),
          symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2]

/-- Every matrix in `hollowSymmPattern (pathGraph n) ℝ` has a unique representation as
`symTridiag n 0 b` with everywhere nonzero off-diagonal vector `b`. -/
theorem existsUnique_symTridiag_of_mem_hollowSymmPattern_pathGraph {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ hollowSymmPattern (pathGraph n) ℝ) :
    ∃! b : Fin (n - 1) → ℝ, (∀ k, b k ≠ 0) ∧ B = symTridiag n 0 b := by
  let b₀ : Fin (n - 1) → ℝ := fun k ↦ B ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
  have hB_eq : B = symTridiag n 0 b₀ := eq_symTridiag_of_mem_hollowSymmPattern_pathGraph hB
  refine ⟨b₀, ⟨(symTridiag_mem_hollowSymmPattern_pathGraph_iff b₀).mp (hB_eq ▸ hB), hB_eq⟩, ?_⟩
  rintro b ⟨_, hBb⟩
  ext k
  have h := congrFun (congrFun (hB_eq.symm.trans hBb) ⟨k.1, by omega⟩) ⟨k.1 + 1, by omega⟩
  simpa only [symTridiag_succ] using h.symm

private noncomputable def signChain {n : ℕ} (b : Fin (n - 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if hk : k < n - 1 then (if 0 ≤ b ⟨k, hk⟩ then 1 else -1) * signChain b k else 1

private lemma signChain_eq_one_or_neg_one {n : ℕ} (b : Fin (n - 1) → ℝ) :
    ∀ k : ℕ, signChain b k = 1 ∨ signChain b k = -1
  | 0 => Or.inl rfl
  | k + 1 => by
    dsimp [signChain]
    split_ifs with hk hpos
    · simpa only [one_mul] using signChain_eq_one_or_neg_one b k
    · rcases signChain_eq_one_or_neg_one b k with h | h <;> [right; left] <;> linarith
    · exact Or.inl rfl

private lemma signChain_sq {n : ℕ} (b : Fin (n - 1) → ℝ) (k : ℕ) :
    signChain b k * signChain b k = 1 := by
  rcases signChain_eq_one_or_neg_one b k with h | h <;> simp [h]

private lemma signChain_mul_abs {n : ℕ} (b : Fin (n - 1) → ℝ) (k : Fin (n - 1)) :
    signChain b k.1 * b k * signChain b (k.1 + 1) = |b k| := by
  dsimp [signChain]
  rw [dite_eq_left k.2]
  have hsq := signChain_sq b k.1
  split_ifs with hpos
  · calc signChain b k.1 * b k * (1 * signChain b k.1)
        = (signChain b k.1 * signChain b k.1) * b k := by ring
      _ = |b k| := by rw [hsq, one_mul, abs_of_nonneg hpos]
  · calc signChain b k.1 * b k * (-1 * signChain b k.1)
        = (signChain b k.1 * signChain b k.1) * (-b k) := by ring
      _ = |b k| := by rw [hsq, one_mul, abs_of_neg (lt_of_not_ge hpos)]

/-- Conjugating any symmetric tridiagonal matrix `symTridiag n a b` by a diagonal sign matrix
`D = diagonal s` (`s i ∈ {1, -1}`) makes all off-diagonal entries nonnegative (`|b k|`). -/
theorem exists_diagonal_orthogonal_conj_symTridiag_abs (n : ℕ) (a : Fin n → ℝ)
    (b : Fin (n - 1) → ℝ) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      let D := Matrix.diagonal s
      Dᵀ * D = 1 ∧ Dᵀ * symTridiag n a b * D = symTridiag n a (fun k ↦ |b k|) := by
  let s : Fin n → ℝ := fun i ↦ signChain b i.1
  refine ⟨s, fun i ↦ signChain_eq_one_or_neg_one b i.1, ?_, ?_⟩
  · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; exact signChain_sq b i.1
  · ext i j
    rw [diagonal_transpose, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hs : ∀ i : Fin n, s i * s i = 1 := fun i ↦ signChain_sq b i.1
    rcases eq_or_ne i j with rfl | hij
    · simp only [symTridiag_apply_self]
      calc s i * (a i * s i) = (s i * s i) * a i := by ring
        _ = a i := by rw [hs i, one_mul]
    · by_cases h1 : i.1 + 1 = j.1
      · have hsucc₁ := symTridiag_succ a b ⟨i.1, by omega⟩
        have hsucc₂ := symTridiag_succ a (fun k ↦ |b k|) ⟨i.1, by omega⟩
        rw [show (⟨i.1 + 1, by omega⟩ : Fin n) = j from Fin.ext h1] at hsucc₁ hsucc₂
        rw [hsucc₁, hsucc₂]
        calc s i * (b ⟨i.1, by omega⟩ * s j)
            = signChain b i.1 * b ⟨i.1, by omega⟩ * signChain b (i.1 + 1) := by
              dsimp [s]; rw [← h1]; ring
          _ = |b ⟨i.1, by omega⟩| := signChain_mul_abs b ⟨i.1, by omega⟩
      · by_cases h2 : j.1 + 1 = i.1
        · have hpred₁ := symTridiag_pred a b ⟨j.1, by omega⟩
          have hpred₂ := symTridiag_pred a (fun k ↦ |b k|) ⟨j.1, by omega⟩
          rw [show (⟨j.1 + 1, by omega⟩ : Fin n) = i from Fin.ext h2] at hpred₁ hpred₂
          rw [hpred₁, hpred₂]
          calc s i * (b ⟨j.1, by omega⟩ * s j)
              = signChain b j.1 * b ⟨j.1, by omega⟩ * signChain b (j.1 + 1) := by
                dsimp [s]; rw [← h2]; ring
            _ = |b ⟨j.1, by omega⟩| := signChain_mul_abs b ⟨j.1, by omega⟩
        · rw [symTridiag_eq_zero_of_dist_gt_one a b hij h1 h2,
            symTridiag_eq_zero_of_dist_gt_one a (fun k ↦ |b k|) hij h1 h2]; ring

/-- Every matrix `B ∈ hollowSymmPattern (pathGraph n) ℝ` is orthogonally similar to a hollow
Jacobi matrix `symTridiag n 0 b` with strictly positive off-diagonal entries `0 < b k`. -/
theorem exists_orthogonal_conj_pos_symTridiag_of_mem_hollowSymmPattern_pathGraph {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ hollowSymmPattern (pathGraph n) ℝ) :
    ∃ (D : Matrix (Fin n) (Fin n) ℝ) (b : Fin (n - 1) → ℝ),
      Dᵀ * D = 1 ∧ (∀ k, 0 < b k) ∧ Dᵀ * B * D = symTridiag n 0 b := by
  obtain ⟨b₀, ⟨hb₀_ne, rfl⟩, -⟩ := existsUnique_symTridiag_of_mem_hollowSymmPattern_pathGraph hB
  obtain ⟨s, -, hD_orth, hD_conj⟩ := exists_diagonal_orthogonal_conj_symTridiag_abs n 0 b₀
  exact ⟨Matrix.diagonal s, fun k ↦ |b₀ k|, hD_orth, fun k ↦ abs_pos.mpr (hb₀_ne k), hD_conj⟩

private def altSign (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (-1 : ℝ) ^ i.1

private lemma altSign_transpose (n : ℕ) : (altSign n)ᵀ = altSign n :=
  diagonal_transpose _

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_two, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]

private lemma altSign_mul_self (n : ℕ) : (altSign n)ᵀ * altSign n = 1 := by
  rw [altSign_transpose, altSign, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; exact neg_one_pow_sq i.1

private lemma altSign_mul_self_right (n : ℕ) : altSign n * (altSign n)ᵀ = 1 := by
  rw [altSign_transpose, altSign, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; exact neg_one_pow_sq i.1

private lemma altSign_conj_symTridiag_zero {n : ℕ} (b : Fin (n - 1) → ℝ) :
    (altSign n)ᵀ * symTridiag n 0 b * altSign n = -(symTridiag n 0 b) := by
  ext i j
  rw [altSign_transpose, altSign, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.neg_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp [symTridiag_apply_self]
  · by_cases h1 : i.1 + 1 = j.1
    · have hsucc := symTridiag_succ (0 : Fin n → ℝ) b ⟨i.1, by omega⟩
      rw [show (⟨i.1 + 1, by omega⟩ : Fin n) = j from Fin.ext h1] at hsucc
      rw [hsucc, ← h1, pow_succ]
      calc (-1 : ℝ) ^ i.1 * (b ⟨i.1, by omega⟩ * ((-1 : ℝ) ^ i.1 * -1))
          = -(((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ i.1) * b ⟨i.1, by omega⟩) := by ring
        _ = -b ⟨i.1, by omega⟩ := by rw [neg_one_pow_sq, one_mul]
    · by_cases h2 : j.1 + 1 = i.1
      · have hpred := symTridiag_pred (0 : Fin n → ℝ) b ⟨j.1, by omega⟩
        rw [show (⟨j.1 + 1, by omega⟩ : Fin n) = i from Fin.ext h2] at hpred
        rw [hpred, ← h2, pow_succ]
        calc (-1 : ℝ) ^ j.1 * -1 * (b ⟨j.1, by omega⟩ * (-1 : ℝ) ^ j.1)
            = -(((-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ j.1) * b ⟨j.1, by omega⟩) := by ring
          _ = -b ⟨j.1, by omega⟩ := by rw [neg_one_pow_sq, one_mul]
      · rw [symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2]; ring

/-- The spectrum of any zero-diagonal symmetric tridiagonal matrix is symmetric about `0`. -/
theorem symmSpectrum_symTridiag_zero_neg {n : ℕ} (b : Fin (n - 1) → ℝ) :
    symmSpectrum (symTridiag n 0 b) = (symmSpectrum (symTridiag n 0 b)).map Neg.neg := by
  rw [← symmSpectrum_neg (isSymm_symTridiag n 0 b), ← altSign_conj_symTridiag_zero b]
  exact (symmSpectrum_conj_of_orthogonal (isSymm_symTridiag n 0 b) (altSign_mul_self n)).symm

/-- Every matrix `B ∈ hollowSymmPattern (pathGraph n) ℝ` has origin-symmetric spectrum. -/
theorem symmSpectrum_neg_eq_of_mem_hollowSymmPattern_pathGraph {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ hollowSymmPattern (pathGraph n) ℝ) :
    symmSpectrum B = (symmSpectrum B).map Neg.neg := by
  obtain ⟨b, ⟨_, rfl⟩, -⟩ := existsUnique_symTridiag_of_mem_hollowSymmPattern_pathGraph hB
  exact symmSpectrum_symTridiag_zero_neg b

end PathTridiagonal

/-! ### 2. Eigenvalue Simplicity for Unreduced Symmetric Tridiagonal Matrices -/

section Simplicity

/-- If `symTridiag n a b` has everywhere nonzero off-diagonals `b k ≠ 0`, then any eigenvector `v`
vanishing at coordinate `0` vanishes identically. -/
theorem eq_zero_of_symTridiag_mulVec_eq_smul_of_zero {n : ℕ} {a : Fin n → ℝ}
    {b : Fin (n - 1) → ℝ} (hb : ∀ k : Fin (n - 1), b k ≠ 0) {μ : ℝ} {v : Fin n → ℝ}
    (hv : symTridiag n a b *ᵥ v = μ • v) (hv0 : ∀ hn : 0 < n, v ⟨0, hn⟩ = 0) : v = 0 := by
  have hrec : ∀ k : ℕ, (hk : k < n) → v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases k with _ | m
      · exact hv0 hk
      · have hm : m < n := by omega
        have hrow := congrFun hv ⟨m, hm⟩
        rw [symTridiag_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
        have hvm : v ⟨m, hm⟩ = 0 := ih m (Nat.lt_succ_self m) hm
        have hprev : (if h : 0 < m then
            b ⟨m - 1, by omega⟩ * v ⟨m - 1, by omega⟩ else 0) = 0 := by
          split_ifs with hm0
          · rw [ih (m - 1) (by omega) (by omega), mul_zero]
          · rfl
        rw [hprev, hvm, mul_zero, zero_add, zero_add, mul_zero,
          dite_eq_left (hk : m + 1 < n)] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hb ⟨m, by omega⟩)
  ext i; exact hrec i.1 i.2

/-- Every nonzero eigenvector of an unreduced symmetric tridiagonal matrix has nonzero first
coordinate. -/
theorem apply_zero_ne_zero_of_symTridiag_mulVec_eq_smul {n : ℕ} {a : Fin n → ℝ}
    {b : Fin (n - 1) → ℝ} (hb : ∀ k : Fin (n - 1), b k ≠ 0) {μ : ℝ} {v : Fin n → ℝ}
    (hv : symTridiag n a b *ᵥ v = μ • v) (hv_ne : v ≠ 0) (hn : 0 < n) :
    v ⟨0, hn⟩ ≠ 0 := fun hv0 ↦
  hv_ne (eq_zero_of_symTridiag_mulVec_eq_smul_of_zero hb hv fun _ ↦ hv0)

/-- Every eigenspace of an unreduced symmetric tridiagonal matrix has dimension at most `1`. -/
theorem finrank_ker_sub_smul_symTridiag_le_one {n : ℕ} (a : Fin n → ℝ) {b : Fin (n - 1) → ℝ}
    (hb : ∀ k : Fin (n - 1), b k ≠ 0) (μ : ℝ) :
    Module.finrank ℝ
        (LinearMap.ker (symTridiag n a b - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin) ≤ 1 := by
  by_cases hn : 0 < n
  · let φ : LinearMap.ker
        (symTridiag n a b - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v.1 ⟨0, hn⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; ext1
      have hmul : symTridiag n a b *ᵥ v.1 = μ • v.1 := by
        have hker := LinearMap.mem_ker.mp v.2
        rwa [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          sub_eq_zero] at hker
      exact eq_zero_of_symTridiag_mulVec_eq_smul_of_zero hb hmul fun _ ↦ hv
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)
  · have hn0 : n = 0 := by omega
    subst hn0
    exact (Submodule.finrank_le _).trans (by simp)

/-- Any two eigenvectors of an unreduced symmetric tridiagonal matrix for the same eigenvalue are
scalar multiples of one another. -/
theorem eq_smul_of_symTridiag_mulVec_eq_smul {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    {b : Fin (n - 1) → ℝ} (hb : ∀ k : Fin (n - 1), b k ≠ 0) {μ : ℝ} {u w : Fin n → ℝ}
    (hu : symTridiag n a b *ᵥ u = μ • u) (hw : symTridiag n a b *ᵥ w = μ • w) (hw_ne : w ≠ 0) :
    u = (u ⟨0, hn⟩ / w ⟨0, hn⟩) • w := by
  have hw0 := apply_zero_ne_zero_of_symTridiag_mulVec_eq_smul hb hw hw_ne hn
  set c : ℝ := u ⟨0, hn⟩ / w ⟨0, hn⟩
  have hdiff : symTridiag n a b *ᵥ (u - c • w) = μ • (u - c • w) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hw, smul_comm, smul_sub]
  exact sub_eq_zero.mp (eq_zero_of_symTridiag_mulVec_eq_smul_of_zero hb hdiff fun _ ↦ by
    simp [c, div_mul_cancel₀ _ hw0])

/-- Any two unit eigenvectors of an unreduced symmetric tridiagonal matrix for the same eigenvalue
have equal squared first coordinates. -/
theorem sq_apply_zero_eq_of_symTridiag_mulVec_eq_smul {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    {b : Fin (n - 1) → ℝ} (hb : ∀ k : Fin (n - 1), b k ≠ 0) {μ : ℝ} {u w : Fin n → ℝ}
    (hu : symTridiag n a b *ᵥ u = μ • u) (hw : symTridiag n a b *ᵥ w = μ • w)
    (hu_unit : u ⬝ᵥ u = 1) (hw_unit : w ⬝ᵥ w = 1) :
    (u ⟨0, hn⟩) ^ 2 = (w ⟨0, hn⟩) ^ 2 := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_unit
  have heq := eq_smul_of_symTridiag_mulVec_eq_smul hn hb hu hw hw_ne
  set c : ℝ := u ⟨0, hn⟩ / w ⟨0, hn⟩
  have hc_sq : c ^ 2 = 1 := by
    have hdot := congrArg (fun x : Fin n → ℝ ↦ x ⬝ᵥ x) heq
    rw [hu_unit, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hw_unit, mul_one,
      ← pow_two] at hdot
    exact hdot.symm
  have h0 := congrFun heq ⟨0, hn⟩
  rw [Pi.smul_apply, smul_eq_mul] at h0
  rw [h0, mul_pow, hc_sq, one_mul]

/-- The eigenvalues `(isHermitian_symTridiag n a b).eigenvalues` of an unreduced symmetric
tridiagonal matrix are pairwise distinct. -/
theorem injective_eigenvalues_symTridiag {n : ℕ} (a : Fin n → ℝ) {b : Fin (n - 1) → ℝ}
    (hb : ∀ k : Fin (n - 1), b k ≠ 0) :
    Function.Injective (isHermitian_symTridiag n a b).eigenvalues := by
  intro i j hij
  by_contra hne
  by_cases hn : 0 < n
  · have hJ : (symTridiag n a b).IsHermitian := isHermitian_symTridiag n a b
    have hw_ne : ⇑(hJ.eigenvectorBasis j) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hJ.eigenvectorBasis.orthonormal.ne_zero j)
    have hmul_i : symTridiag n a b *ᵥ ⇑(hJ.eigenvectorBasis i) =
        hJ.eigenvalues i • ⇑(hJ.eigenvectorBasis i) := hJ.mulVec_eigenvectorBasis i
    have hmul_j : symTridiag n a b *ᵥ ⇑(hJ.eigenvectorBasis j) =
        hJ.eigenvalues i • ⇑(hJ.eigenvectorBasis j) := by
      rw [hij]; exact hJ.mulVec_eigenvectorBasis j
    have heq := eq_smul_of_symTridiag_mulVec_eq_smul hn hb hmul_i hmul_j hw_ne
    set c : ℝ := (hJ.eigenvectorBasis i) ⟨0, hn⟩ / (hJ.eigenvectorBasis j) ⟨0, hn⟩
    have hc_ne : c ≠ 0 := div_ne_zero
      (apply_zero_ne_zero_of_symTridiag_mulVec_eq_smul hb hmul_i
        ((WithLp.ofLp_eq_zero 2).ne.2 (hJ.eigenvectorBasis.orthonormal.ne_zero i)) hn)
      (apply_zero_ne_zero_of_symTridiag_mulVec_eq_smul hb hmul_j hw_ne hn)
    have hdot : ⟪hJ.eigenvectorBasis j, hJ.eigenvectorBasis i⟫_ℝ = 0 :=
      hJ.eigenvectorBasis.orthonormal.inner_eq_zero (Ne.symm hne)
    have heq' : hJ.eigenvectorBasis i = c • hJ.eigenvectorBasis j :=
      WithLp.ofLp_injective 2 heq
    rw [heq', inner_smul_right, hJ.eigenvectorBasis.inner_eq_one, mul_one] at hdot
    exact hc_ne hdot
  · have hn0 : n = 0 := by omega
    subst hn0; exact hne (Subsingleton.elim i j)

private lemma eigenvalues_apply_equiv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) i) =
      hA.eigenvalues₀ i := by
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- The ascending eigenvalues `(isHermitian_symTridiag n a b).eigenvaluesInc` of an unreduced
symmetric tridiagonal matrix are strictly increasing. -/
theorem strictMono_eigenvaluesInc_symTridiag {n : ℕ} (a : Fin n → ℝ) {b : Fin (n - 1) → ℝ}
    (hb : ∀ k : Fin (n - 1), b k ≠ 0) :
    StrictMono (isHermitian_symTridiag n a b).eigenvaluesInc := by
  have hJ : (symTridiag n a b).IsHermitian := isHermitian_symTridiag n a b
  refine hJ.eigenvaluesInc_mono.strictMono_of_injective ?_
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  intro i j hij
  have he : hJ.eigenvalues (e i.rev) = hJ.eigenvalues (e j.rev) := by
    rw [eigenvalues_apply_equiv hJ, eigenvalues_apply_equiv hJ]
    exact hij
  exact Fin.rev_injective (e.injective (injective_eigenvalues_symTridiag a hb he))

/-- Every eigenvalue of an unreduced symmetric tridiagonal matrix is simple (`symmSpectrum` is
`Nodup`). -/
theorem nodup_symmSpectrum_symTridiag {n : ℕ} (a : Fin n → ℝ) {b : Fin (n - 1) → ℝ}
    (hb : ∀ k : Fin (n - 1), b k ≠ 0) : (symmSpectrum (symTridiag n a b)).Nodup := by
  rw [symmSpectrum_eq_map_eigenvalues (isSymm_symTridiag n a b)]
  exact Multiset.Nodup.map (injective_eigenvalues_symTridiag a hb) Finset.univ.nodup

/-- Every matrix `B ∈ hollowSymmPattern (pathGraph n) ℝ` has all eigenvalues simple. -/
theorem nodup_symmSpectrum_of_mem_hollowSymmPattern_pathGraph {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ hollowSymmPattern (pathGraph n) ℝ) :
    (symmSpectrum B).Nodup := by
  obtain ⟨b, ⟨hb, rfl⟩, -⟩ := existsUnique_symTridiag_of_mem_hollowSymmPattern_pathGraph hB
  exact nodup_symmSpectrum_symTridiag 0 hb

end Simplicity

/-! ### 3. Normalizing Numbers of Symmetric Tridiagonal Matrices -/

section NormalizingNumbers

private lemma map_cast_eigenvaluesInc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) :
    Finset.univ.val.map (fun i : Fin n ↦ hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) =
      symmSpectrum A := by
  rw [symmSpectrum_eq_map_eigenvaluesInc (isHermitian_iff_isSymm.mp hA)]
  let c := finCongr (Fintype.card_fin n).symm
  have hperm : Finset.univ.val.map c = (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val :=
    congrArg Finset.val (Finset.map_univ_equiv c)
  calc Finset.univ.val.map (fun i : Fin n ↦ hA.eigenvaluesInc (c i))
      = (Finset.univ.val.map c).map hA.eigenvaluesInc := by rw [Multiset.map_map]; rfl
    _ = Finset.univ.val.map hA.eigenvaluesInc := by rw [hperm]

private lemma map_rev_eq_self {n : ℕ} (f : Fin n → ℝ) :
    Finset.univ.val.map (fun i : Fin n ↦ f i.rev) = Finset.univ.val.map f := by
  have hperm : Finset.univ.val.map Fin.revPerm = (Finset.univ : Finset (Fin n)).val :=
    congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
  calc Finset.univ.val.map (fun i : Fin n ↦ f i.rev)
      = (Finset.univ.val.map Fin.revPerm).map f := by rw [Multiset.map_map]; rfl
    _ = Finset.univ.val.map f := by rw [hperm]

/-- The multiset of **normalizing numbers** $\beta_i = u_i(0)^2$ of a symmetric tridiagonal matrix
`symTridiag n a b`, computed from an orthonormal eigenbasis. Returns `0` when `n = 0`. -/
noncomputable def jacobiNormalizingNumbers {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    Multiset ℝ :=
  if hn : 0 < n then
    let hJ := isHermitian_symTridiag n a b
    Finset.univ.val.map fun i : Fin n ↦ ((hJ.eigenvectorBasis i) ⟨0, hn⟩) ^ 2
  else 0

theorem jacobiNormalizingNumbers_def {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    jacobiNormalizingNumbers a b =
      if hn : 0 < n then
        let hJ := isHermitian_symTridiag n a b
        Finset.univ.val.map fun i : Fin n ↦ ((hJ.eigenvectorBasis i) ⟨0, hn⟩) ^ 2
      else 0 := by
  rfl

@[simp]
theorem jacobiNormalizingNumbers_zero (a : Fin 0 → ℝ) (b : Fin 0 → ℝ) :
    jacobiNormalizingNumbers a b = 0 := by
  rw [jacobiNormalizingNumbers_def, dite_eq_right (Nat.not_lt_zero 0)]

theorem jacobiNormalizingNumbers_of_pos {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (b : Fin (n - 1) → ℝ) :
    jacobiNormalizingNumbers a b =
      Finset.univ.val.map
        fun i : Fin n ↦ (((isHermitian_symTridiag n a b).eigenvectorBasis i) ⟨0, hn⟩) ^ 2 := by
  rw [jacobiNormalizingNumbers_def, dite_eq_left hn]

@[simp]
theorem card_jacobiNormalizingNumbers {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    (jacobiNormalizingNumbers a b).card = n := by
  by_cases hn : 0 < n
  · rw [jacobiNormalizingNumbers_of_pos hn, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin]
  · have hn0 : n = 0 := by omega
    subst hn0; simp

/-- The **ordered normalizing numbers** of `symTridiag n a b` (`0 < n`), indexed in ascending
eigenvalue order `eigenvaluesInc`. -/
noncomputable def jacobiOrderedNormalizingNumbers {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (b : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  let hJ := isHermitian_symTridiag n a b
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let j : Fin n := e (Fin.cast (Fintype.card_fin n).symm i).rev
  ((hJ.eigenvectorBasis j) ⟨0, hn⟩) ^ 2

theorem jacobiOrderedNormalizingNumbers_def {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (b : Fin (n - 1) → ℝ) :
    jacobiOrderedNormalizingNumbers hn a b = fun i : Fin n ↦
      let hJ := isHermitian_symTridiag n a b
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      let j : Fin n := e (Fin.cast (Fintype.card_fin n).symm i).rev
      ((hJ.eigenvectorBasis j) ⟨0, hn⟩) ^ 2 := by
  rfl

@[simp]
theorem jacobiOrderedNormalizingNumbers_apply {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (b : Fin (n - 1) → ℝ) (i : Fin n) :
    jacobiOrderedNormalizingNumbers hn a b i =
      (((isHermitian_symTridiag n a b).eigenvectorBasis
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
          (Fin.cast (Fintype.card_fin n).symm i).rev)) ⟨0, hn⟩) ^ 2 := by
  rfl

/-- Mapping the ordered normalizing numbers recovers `jacobiNormalizingNumbers a b`. -/
theorem map_jacobiOrderedNormalizingNumbers {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (b : Fin (n - 1) → ℝ) :
    Finset.univ.val.map (jacobiOrderedNormalizingNumbers hn a b) =
      jacobiNormalizingNumbers a b := by
  rw [jacobiNormalizingNumbers_of_pos hn, jacobiOrderedNormalizingNumbers_def]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let σ : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans (Fin.revPerm.trans e)
  have hperm : Finset.univ.val.map σ = (Finset.univ : Finset (Fin n)).val :=
    congrArg Finset.val (Finset.map_univ_equiv σ)
  calc Finset.univ.val.map (fun i : Fin n ↦
        (((isHermitian_symTridiag n a b).eigenvectorBasis (σ i)) ⟨0, hn⟩) ^ 2)
      = (Finset.univ.val.map σ).map (fun j : Fin n ↦
          (((isHermitian_symTridiag n a b).eigenvectorBasis j) ⟨0, hn⟩) ^ 2) := by
        rw [Multiset.map_map]; rfl
    _ = Finset.univ.val.map (fun j : Fin n ↦
          (((isHermitian_symTridiag n a b).eigenvectorBasis j) ⟨0, hn⟩) ^ 2) := by
        rw [hperm]

/-- For `0 < n`, the normalizing numbers of any symmetric tridiagonal matrix sum to `1`. -/
theorem sum_jacobiNormalizingNumbers {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (b : Fin (n - 1) → ℝ) : (jacobiNormalizingNumbers a b).sum = 1 := by
  rw [jacobiNormalizingNumbers_of_pos hn]
  have hJ : (symTridiag n a b).IsHermitian := isHermitian_symTridiag n a b
  let U : Matrix (Fin n) (Fin n) ℝ := hJ.eigenvectorUnitary.1
  have hUU : U * Uᵀ = 1 := by
    have hmul := Unitary.coe_mul_star_self hJ.eigenvectorUnitary
    rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at
      hmul
  have h00 := congrFun (congrFun hUU ⟨0, hn⟩) ⟨0, hn⟩
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
  calc (Finset.univ.val.map fun i : Fin n ↦ ((hJ.eigenvectorBasis i) ⟨0, hn⟩) ^ 2).sum
      = ∑ i : Fin n, ((hJ.eigenvectorBasis i) ⟨0, hn⟩) ^ 2 := by
        rw [← Finset.sum_eq_multiset_sum]
    _ = ∑ i : Fin n, U ⟨0, hn⟩ i * Uᵀ i ⟨0, hn⟩ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Matrix.transpose_apply]; simp [U, sq]
    _ = 1 := h00

/-- For `0 < n`, the ordered normalizing numbers sum to `1`. -/
theorem sum_jacobiOrderedNormalizingNumbers {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (b : Fin (n - 1) → ℝ) : ∑ i : Fin n, jacobiOrderedNormalizingNumbers hn a b i = 1 := by
  rw [Finset.sum_eq_multiset_sum, map_jacobiOrderedNormalizingNumbers,
    sum_jacobiNormalizingNumbers hn]

/-- Every ordered normalizing number of an unreduced symmetric tridiagonal matrix is strictly
positive. -/
theorem jacobiOrderedNormalizingNumbers_pos_of_ne_zero {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    {b : Fin (n - 1) → ℝ} (hb : ∀ k : Fin (n - 1), b k ≠ 0) (i : Fin n) :
    0 < jacobiOrderedNormalizingNumbers hn a b i := by
  rw [jacobiOrderedNormalizingNumbers_apply]
  have hJ : (symTridiag n a b).IsHermitian := isHermitian_symTridiag n a b
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let j : Fin n := e (Fin.cast (Fintype.card_fin n).symm i).rev
  have h0_ne := apply_zero_ne_zero_of_symTridiag_mulVec_eq_smul hb
    (hJ.mulVec_eigenvectorBasis j)
    ((WithLp.ofLp_eq_zero 2).ne.2 (hJ.eigenvectorBasis.orthonormal.ne_zero j)) hn
  exact sq_pos_of_ne_zero h0_ne

private lemma strictMono_eq_of_map_eq {n : ℕ} {f g : Fin n → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) (hmap : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  have himg : Finset.univ.image f = Finset.univ.image g := by
    ext x; simpa using congrArg (x ∈ ·) hmap
  have hsort : ∀ h : Fin n → ℝ, StrictMono h → (Finset.univ.image h).sort (· ≤ ·) = List.ofFn h :=
    fun h hh ↦ by
      have hnodup : (List.ofFn h).Nodup := List.nodup_ofFn.mpr hh.injective
      have htoFin : (List.ofFn h).toFinset = Finset.univ.image h := by
        ext x; simp [List.mem_toFinset]
      rw [← htoFin, (List.toFinset_sort (· ≤ ·) hnodup).mpr
        (List.pairwise_ofFn.mpr fun _ _ hij ↦ (hh hij).le)]
  exact List.ofFn_injective (by rw [← hsort f hf, ← hsort g hg, himg])

/-- **Basis-independence of eigenvalues and normalizing numbers**: if `symTridiag n a b` has
nonzero off-diagonals and unit eigenvectors `v i` for strictly increasing eigenvalues `lam i`,
then `eigenvaluesInc` equals `lam` and `jacobiOrderedNormalizingNumbers` equals `(v i 0) ^ 2`. -/
theorem jacobiOrderedNormalizingNumbers_eq_of_eigenvectors {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℝ) {b : Fin (n - 1) → ℝ} (hb : ∀ k : Fin (n - 1), b k ≠ 0)
    {lam : Fin n → ℝ} (hlam : StrictMono lam) {v : Fin n → Fin n → ℝ}
    (hv_unit : ∀ i, v i ⬝ᵥ v i = 1) (hv_eig : ∀ i, symTridiag n a b *ᵥ v i = lam i • v i) :
    (∀ i : Fin n,
      (isHermitian_symTridiag n a b).eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) =
        lam i) ∧
      (∀ i : Fin n, jacobiOrderedNormalizingNumbers hn a b i = (v i ⟨0, hn⟩) ^ 2) := by
  have hJ : (symTridiag n a b).IsHermitian := isHermitian_symTridiag n a b
  have hv_ne : ∀ i : Fin n, v i ≠ 0 := fun i h0 ↦ by
    have hu := hv_unit i; rw [h0, dotProduct_zero] at hu; exact zero_ne_one hu
  have hmem : ∀ i : Fin n, lam i ∈ symmSpectrum (symTridiag n a b) := fun i ↦
    (mem_symmSpectrum_iff (isSymm_symTridiag n a b)).mpr ⟨v i, hv_ne i, hv_eig i⟩
  have hsub : Finset.univ.image lam ⊆ (symmSpectrum (symTridiag n a b)).toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (hmem i)
  have hcard : (Finset.univ.image lam).card = (symmSpectrum (symTridiag n a b)).toFinset.card := by
    rw [Finset.card_image_of_injective _ hlam.injective, Finset.card_fin,
      Multiset.toFinset_card_of_nodup (nodup_symmSpectrum_symTridiag a hb),
      card_symmSpectrum (isSymm_symTridiag n a b), Fintype.card_fin]
  have himg_eq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hmap_eq : Finset.univ.val.map (fun i : Fin n ↦
        hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) = Finset.univ.val.map lam := by
    rw [map_cast_eigenvaluesInc _ hJ]
    have hnodup2 : (Finset.univ.val.map lam).Nodup :=
      Multiset.Nodup.map hlam.injective Finset.univ.nodup
    have hto :
        (symmSpectrum (symTridiag n a b)).toFinset = (Finset.univ.val.map lam).toFinset := by
      rw [← himg_eq]; ext x; simp
    calc symmSpectrum (symTridiag n a b)
        = (symmSpectrum (symTridiag n a b)).toFinset.val := by
          rw [Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr (nodup_symmSpectrum_symTridiag a hb)]
      _ = (Finset.univ.val.map lam).toFinset.val := congrArg Finset.val hto
      _ = Finset.univ.val.map lam := by
          rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup2]
  have heig : (fun i : Fin n ↦ hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) = lam :=
    strictMono_eq_of_map_eq
      (fun i j hij ↦ strictMono_eigenvaluesInc_symTridiag a hb hij) hlam hmap_eq
  refine ⟨fun i ↦ congrFun heig i, fun i ↦ ?_⟩
  rw [jacobiOrderedNormalizingNumbers_apply]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let j : Fin n := e (Fin.cast (Fintype.card_fin n).symm i).rev
  have hj_eig : hJ.eigenvalues j = lam i := by
    rw [← congrFun heig i, eigenvalues_apply_equiv hJ]
    simpa only [Fin.rev_rev] using
      (hJ.eigenvaluesInc_rev_eq_eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i).rev).symm
  have hw_dot : ⇑(hJ.eigenvectorBasis j) ⬝ᵥ ⇑(hJ.eigenvectorBasis j) = 1 := by
    have h1 := hJ.eigenvectorBasis.inner_eq_one j
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  exact sq_apply_zero_eq_of_symTridiag_mulVec_eq_smul hn hb
    (hj_eig ▸ hJ.mulVec_eigenvectorBasis j) (hv_eig i) hw_dot (hv_unit i)

/-- For a zero-diagonal unreduced Jacobi matrix, the ascending eigenvalues are symmetric about
`0` (`λ_i = -λ_{n-1-i}`). -/
theorem eigenvaluesInc_rev_eq_neg_of_zero_diag {n : ℕ} {b : Fin (n - 1) → ℝ}
    (hb : ∀ k : Fin (n - 1), b k ≠ 0) (i : Fin n) :
    (isHermitian_symTridiag n 0 b).eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) =
      -((isHermitian_symTridiag n 0 b).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm i.rev)) := by
  have hJ : (symTridiag n 0 b).IsHermitian := isHermitian_symTridiag n 0 b
  let lam : Fin n → ℝ := fun k ↦ hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm k)
  let lam' : Fin n → ℝ := fun k ↦ -lam k.rev
  have hlam : StrictMono lam := fun _ _ h ↦ strictMono_eigenvaluesInc_symTridiag 0 hb h
  have hlam' : StrictMono lam' := fun _ _ h ↦ neg_lt_neg (hlam (Fin.rev_lt_rev.mpr h))
  have hmap : Finset.univ.val.map lam = Finset.univ.val.map lam' := by
    have hspec : Finset.univ.val.map lam = symmSpectrum (symTridiag n 0 b) :=
      map_cast_eigenvaluesInc (symTridiag n 0 b) hJ
    calc Finset.univ.val.map lam = symmSpectrum (symTridiag n 0 b) := hspec
      _ = (Finset.univ.val.map lam).map Neg.neg := by
          rw [hspec]; exact symmSpectrum_symTridiag_zero_neg b
      _ = (Finset.univ.val.map fun k : Fin n ↦ lam k.rev).map Neg.neg := by
          rw [map_rev_eq_self]
      _ = Finset.univ.val.map lam' := by rw [Multiset.map_map]; rfl
  exact congrFun (strictMono_eq_of_map_eq hlam hlam' hmap) i

/-- For a zero-diagonal unreduced Jacobi matrix, the ordered normalizing numbers satisfy
`β_i = β_{n-1-i}`. -/
theorem jacobiOrderedNormalizingNumbers_rev_of_zero_diag {n : ℕ} (hn : 0 < n)
    {b : Fin (n - 1) → ℝ} (hb : ∀ k : Fin (n - 1), b k ≠ 0) (i : Fin n) :
    jacobiOrderedNormalizingNumbers hn 0 b i = jacobiOrderedNormalizingNumbers hn 0 b i.rev := by
  have hJ : (symTridiag n 0 b).IsHermitian := isHermitian_symTridiag n 0 b
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let j : Fin n := e (Fin.cast (Fintype.card_fin n).symm i.rev).rev
  let j' : Fin n := e (Fin.cast (Fintype.card_fin n).symm i).rev
  let u : Fin n → ℝ := ⇑(hJ.eigenvectorBasis j)
  let w : Fin n → ℝ := altSign n *ᵥ ⇑(hJ.eigenvectorBasis j')
  have hu_eig : symTridiag n 0 b *ᵥ u =
      hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i.rev) • u := by
    have h1 := hJ.mulVec_eigenvectorBasis j
    rw [eigenvalues_apply_equiv hJ,
      ← hJ.eigenvaluesInc_rev_eq_eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev).rev,
      Fin.rev_rev] at h1
    exact h1
  have hw_eig : symTridiag n 0 b *ᵥ w =
      hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i.rev) • w := by
    have hS_mul : symTridiag n 0 b * altSign n = -(altSign n * symTridiag n 0 b) := by
      calc symTridiag n 0 b * altSign n
          = (altSign n * (altSign n)ᵀ) * symTridiag n 0 b * altSign n := by
            rw [altSign_mul_self_right n, Matrix.one_mul]
        _ = altSign n * ((altSign n)ᵀ * symTridiag n 0 b * altSign n) := by
            simp only [Matrix.mul_assoc]
        _ = -(altSign n * symTridiag n 0 b) := by
            rw [altSign_conj_symTridiag_zero b, Matrix.mul_neg]
    have hmul_j' : symTridiag n 0 b *ᵥ ⇑(hJ.eigenvectorBasis j') =
        hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) • ⇑(hJ.eigenvectorBasis j') := by
      have h1 := hJ.mulVec_eigenvectorBasis j'
      rw [eigenvalues_apply_equiv hJ,
        ← hJ.eigenvaluesInc_rev_eq_eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i).rev,
        Fin.rev_rev] at h1
      exact h1
    calc symTridiag n 0 b *ᵥ w
        = (symTridiag n 0 b * altSign n) *ᵥ ⇑(hJ.eigenvectorBasis j') := by
          rw [Matrix.mulVec_mulVec]
      _ = -(altSign n *ᵥ (symTridiag n 0 b *ᵥ ⇑(hJ.eigenvectorBasis j'))) := by
          rw [hS_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
      _ = -((hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) • w) := by
          rw [hmul_j', Matrix.mulVec_smul]
      _ = hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i.rev) • w := by
          rw [← neg_smul, eigenvaluesInc_rev_eq_neg_of_zero_diag hb i.rev, Fin.rev_rev]
  have hu_dot : u ⬝ᵥ u = 1 := by
    have h1 := hJ.eigenvectorBasis.inner_eq_one j
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hw_dot : w ⬝ᵥ w = 1 := by
    have h1 := hJ.eigenvectorBasis.inner_eq_one j'
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    calc (altSign n *ᵥ ⇑(hJ.eigenvectorBasis j')) ⬝ᵥ (altSign n *ᵥ ⇑(hJ.eigenvectorBasis j'))
        = ⇑(hJ.eigenvectorBasis j') ⬝ᵥ
            ((altSign n)ᵀ *ᵥ (altSign n *ᵥ ⇑(hJ.eigenvectorBasis j'))) := by
          conv_rhs => rw [dotProduct_mulVec, vecMul_transpose]
      _ = 1 := by rw [Matrix.mulVec_mulVec, altSign_mul_self n, Matrix.one_mulVec, h1]
  have hw0 : w ⟨0, hn⟩ = (hJ.eigenvectorBasis j') ⟨0, hn⟩ := by
    simp [w, altSign, Matrix.mulVec_diagonal]
  rw [jacobiOrderedNormalizingNumbers_apply, jacobiOrderedNormalizingNumbers_apply]
  change (hJ.eigenvectorBasis j' ⟨0, hn⟩) ^ 2 = (u ⟨0, hn⟩) ^ 2
  rw [← hw0]
  exact (sq_apply_zero_eq_of_symTridiag_mulVec_eq_smul hn hb hu_eig hw_eig hu_dot hw_dot).symm

end NormalizingNumbers

/-! ### 4. Krylov + Gram-Schmidt Reconstruction and Repaired `[AG15]` Theorem -/

section AG15

private def diagOp {n : ℕ} (lam : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ lam i * x i
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp [mul_left_comm]

private lemma diagOp_apply {n : ℕ} (lam : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagOp lam x i = lam i * x i := rfl

private lemma inner_diagOp_comm {n : ℕ} (lam : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, diagOp lam y⟫_ℝ = ⟪diagOp lam x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagOp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private def revOp (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ x i.rev
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

private lemma revOp_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    revOp n x i = x i.rev := rfl

private lemma inner_revOp {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪revOp n x, revOp n y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, revOp_apply]
  exact Equiv.sum_comp Fin.revPerm fun i ↦ y i * x i

private lemma revOp_diagOp {n : ℕ} {lam : Fin n → ℝ} (hlam_sym : ∀ i, lam i = -lam i.rev)
    (x : EuclideanSpace ℝ (Fin n)) : revOp n (diagOp lam x) = -(diagOp lam (revOp n x)) := by
  ext i; simp only [revOp_apply, diagOp_apply, PiLp.neg_apply]
  rw [show lam i.rev = -lam i by rw [hlam_sym i, neg_neg]]; ring

private noncomputable def krylovVec {n : ℕ} (lam beta : Fin n → ℝ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ (lam i) ^ k.1 * Real.sqrt (beta i)

private lemma krylovVec_apply {n : ℕ} (lam beta : Fin n → ℝ) (k i : Fin n) :
    krylovVec lam beta k i = (lam i) ^ k.1 * Real.sqrt (beta i) := rfl

private lemma diagOp_krylovVec {n : ℕ} (lam beta : Fin n → ℝ) {k : ℕ} (hk1 : k + 1 < n) :
    diagOp lam (krylovVec lam beta ⟨k, by omega⟩) = krylovVec lam beta ⟨k + 1, hk1⟩ := by
  ext i; simp only [diagOp_apply, krylovVec_apply, pow_succ']; ring

private lemma revOp_krylovVec {n : ℕ} {lam beta : Fin n → ℝ}
    (hlam_sym : ∀ i, lam i = -lam i.rev) (hbeta_sym : ∀ i, beta i = beta i.rev) (k : Fin n) :
    revOp n (krylovVec lam beta k) = (-1 : ℝ) ^ k.1 • krylovVec lam beta k := by
  ext i; simp only [revOp_apply, krylovVec_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← hbeta_sym i, show lam i.rev = -lam i by rw [hlam_sym i, neg_neg], neg_eq_neg_one_mul,
    mul_pow]; ring

private lemma krylovVec_linearIndependent {n : ℕ} {lam beta : Fin n → ℝ} (hlam : StrictMono lam)
    (hbeta : ∀ i, 0 < beta i) : LinearIndependent ℝ (krylovVec lam beta) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : ℝ[X] := ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ k.1
  have hP_eval : ∀ i : Fin n, P.eval (lam i) = 0 := fun i ↦ by
    have hci := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hc
    simp only [PiLp.zero_apply] at hci
    have hsum_apply : (∑ k : Fin n, c k • krylovVec lam beta k) i =
        ∑ k : Fin n, c k * (lam i ^ k.1 * Real.sqrt (beta i)) := by
      let ev : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ v i
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      change ev (∑ k : Fin n, c k • krylovVec lam beta k) =
        ∑ k : Fin n, c k * (lam i ^ k.1 * Real.sqrt (beta i))
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, smul_eq_mul]; rfl
    rw [hsum_apply] at hci
    simp_rw [← mul_assoc, ← Finset.sum_mul] at hci
    have hsum0 : ∑ k : Fin n, c k * lam i ^ k.1 = 0 :=
      (mul_eq_zero.mp hci).resolve_right (Real.sqrt_pos.mpr (hbeta i)).ne'
    rw [← hsum0]
    exact (map_sum (Polynomial.evalRingHom (lam i)) _ Finset.univ).trans
      (Finset.sum_congr rfl fun k _ ↦ by simp)
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg_le : P.natDegree < n := by
      by_cases hn0 : n = 0
      · subst hn0; exfalso; apply hne; simp [P]
      · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        exact (Finset.sup_le fun k _ ↦ (Polynomial.natDegree_C_mul_X_pow_le (c k) k.1).trans
          (Nat.le_sub_one_of_lt k.2)).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos)
    have hsub : Finset.univ.image lam ⊆ P.roots.toFinset := fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hP_eval i))
    have hcard : n ≤ P.roots.card := by
      have h1 := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
      rwa [Finset.card_image_of_injective _ hlam.injective, Finset.card_fin] at h1
    exact absurd (hcard.trans (Polynomial.card_roots' P)) (not_le.mpr hdeg_le)
  intro k
  have hk := congrArg (fun q : ℝ[X] ↦ Polynomial.lcoeff ℝ k.1 q) hP_zero
  simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, map_zero, mul_ite, mul_one, mul_zero] at hk
  rw [Finset.sum_eq_single k] at hk
  · simpa using hk
  · intro j _ hjk; rw [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hjk
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

private lemma revOp_gramSchmidt {n : ℕ} {lam beta : Fin n → ℝ}
    (hlam_sym : ∀ i, lam i = -lam i.rev) (hbeta_sym : ∀ i, beta i = beta i.rev) :
    ∀ k : ℕ, (hk : k < n) →
      revOp n (InnerProductSpace.gramSchmidt ℝ (krylovVec lam beta) ⟨k, hk⟩) =
        (-1 : ℝ) ^ k • InnerProductSpace.gramSchmidt ℝ (krylovVec lam beta) ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    let f := krylovVec lam beta
    let g := InnerProductSpace.gramSchmidt ℝ f
    change revOp n (g ⟨k, hk⟩) = (-1 : ℝ) ^ k • g ⟨k, hk⟩
    have hgs : g ⟨k, hk⟩ =
        f ⟨k, hk⟩ - ∑ m ∈ Finset.Iio ⟨k, hk⟩, (ℝ ∙ g m).starProjection (f ⟨k, hk⟩) :=
      InnerProductSpace.gramSchmidt_def ℝ f ⟨k, hk⟩
    rw [hgs, map_sub, map_sum, revOp_krylovVec hlam_sym hbeta_sym ⟨k, hk⟩]
    have hterms : ∑ m ∈ Finset.Iio ⟨k, hk⟩,
        revOp n ((ℝ ∙ g m).starProjection (f ⟨k, hk⟩)) =
        (-1 : ℝ) ^ k • ∑ m ∈ Finset.Iio ⟨k, hk⟩, (ℝ ∙ g m).starProjection (f ⟨k, hk⟩) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hgm : revOp n (g m) = (-1 : ℝ) ^ m.1 • g m :=
        ih m.1 (Finset.mem_Iio.mp hm : m < ⟨k, hk⟩) m.2
      rw [Submodule.starProjection_singleton, map_smul, hgm, smul_comm]
      have hinner : ⟪g m, f ⟨k, hk⟩⟫_ℝ =
          (-1 : ℝ) ^ m.1 * (-1 : ℝ) ^ k * ⟪g m, f ⟨k, hk⟩⟫_ℝ := by
        calc ⟪g m, f ⟨k, hk⟩⟫_ℝ
            = ⟪revOp n (g m), revOp n (f ⟨k, hk⟩)⟫_ℝ := (inner_revOp _ _).symm
          _ = ⟪(-1 : ℝ) ^ m.1 • g m, (-1 : ℝ) ^ k • f ⟨k, hk⟩⟫_ℝ := by
              rw [hgm, revOp_krylovVec hlam_sym hbeta_sym ⟨k, hk⟩]
          _ = (-1 : ℝ) ^ m.1 * (-1 : ℝ) ^ k * ⟪g m, f ⟨k, hk⟩⟫_ℝ := by
              rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
      have hcoeff : (-1 : ℝ) ^ m.1 * (⟪g m, f ⟨k, hk⟩⟫_ℝ / (RCLike.ofReal (‖g m‖ ^ 2) : ℝ)) =
          (-1 : ℝ) ^ k * (⟪g m, f ⟨k, hk⟩⟫_ℝ / (RCLike.ofReal (‖g m‖ ^ 2) : ℝ)) := by
        calc (-1 : ℝ) ^ m.1 * (⟪g m, f ⟨k, hk⟩⟫_ℝ / (RCLike.ofReal (‖g m‖ ^ 2) : ℝ))
            = (-1 : ℝ) ^ m.1 * (((-1 : ℝ) ^ m.1 * (-1 : ℝ) ^ k * ⟪g m, f ⟨k, hk⟩⟫_ℝ) /
                (RCLike.ofReal (‖g m‖ ^ 2) : ℝ)) := by
              conv_lhs => rw [hinner]
          _ = (-1 : ℝ) ^ k * (((-1 : ℝ) ^ m.1 * (-1 : ℝ) ^ m.1) *
                (⟪g m, f ⟨k, hk⟩⟫_ℝ / (RCLike.ofReal (‖g m‖ ^ 2) : ℝ))) := by ring
          _ = (-1 : ℝ) ^ k * (⟪g m, f ⟨k, hk⟩⟫_ℝ / (RCLike.ofReal (‖g m‖ ^ 2) : ℝ)) := by
              rw [neg_one_pow_sq, one_mul]
      rw [smul_smul, hcoeff, ← smul_smul]
    rw [hterms, ← smul_sub]

private lemma krylov_gramSchmidt_tridiag_zero_diag_pos {n : ℕ} (hn : 0 < n) {lam beta : Fin n → ℝ}
    (hlam : StrictMono lam) (hlam_sym : ∀ i, lam i = -lam i.rev)
    (hbeta_pos : ∀ i, 0 < beta i) (hbeta_sum : ∑ i, beta i = 1)
    (hbeta_sym : ∀ i, beta i = beta i.rev) :
    ∃ b : Fin (n - 1) → ℝ, (∀ k, 0 < b k) ∧
      (∀ i : Fin n,
        (isHermitian_symTridiag n 0 b).eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) =
          lam i) ∧
      jacobiOrderedNormalizingNumbers hn 0 b = beta := by
  let f := krylovVec lam beta
  have hlin : LinearIndependent ℝ f := krylovVec_linearIndependent hlam hbeta_pos
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  have he_norm : ∀ k : Fin n, e k = InnerProductSpace.gramSchmidtNormed ℝ f k := fun k ↦ by
    refine InnerProductSpace.gramSchmidtOrthonormalBasis_apply _ fun h0 ↦ ?_
    have h1 := InnerProductSpace.gramSchmidtNormed_unit_length k hlin
    rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hgs_ne : ∀ k : Fin n, InnerProductSpace.gramSchmidt ℝ f k ≠ 0 :=
    fun k ↦ InnerProductSpace.gramSchmidt_ne_zero k hlin
  have he_mem_span : ∀ k : Fin n, e k ∈ Submodule.span ℝ (f '' Set.Iic k) := fun k ↦ by
    rw [he_norm k, InnerProductSpace.gramSchmidtNormed]
    exact Submodule.smul_mem _ _ (InnerProductSpace.gramSchmidt_mem_span ℝ f le_rfl)
  have hinner_tri : ∀ {j k : Fin n}, j < k → ⟪e k, f j⟫_ℝ = 0 := fun hjk ↦
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ f hjk
  have hinner_span : ∀ {k : Fin n} {x : EuclideanSpace ℝ (Fin n)},
      x ∈ Submodule.span ℝ (f '' Set.Iio k) → ⟪e k, x⟫_ℝ = 0 := fun {k x} hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ hy => obtain ⟨j, hjk, rfl⟩ := hy; exact hinner_tri hjk
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
    | smul _ _ _ ih => rw [inner_smul_right, ih, mul_zero]
  have he_off_zero : ∀ {j k : Fin n}, j.1 + 1 < k.1 → ⟪e k, diagOp lam (e j)⟫_ℝ = 0 :=
    fun {j k} hjk ↦ hinner_span (by
      have hmap : diagOp lam (e j) ∈ Submodule.span ℝ (diagOp lam '' (f '' Set.Iic j)) := by
        rw [← Submodule.map_span]; exact Submodule.mem_map_of_mem (he_mem_span j)
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      have hm_le : m.1 ≤ j.1 := hm
      have hm1 : m.1 + 1 < n := by omega
      exact ⟨⟨m.1 + 1, hm1⟩, show m.1 + 1 < k.1 by omega, (diagOp_krylovVec lam beta hm1).symm⟩)
  have he_rev : ∀ k : Fin n, revOp n (e k) = (-1 : ℝ) ^ k.1 • e k := fun k ↦ by
    rw [he_norm k, InnerProductSpace.gramSchmidtNormed, map_smul,
      revOp_gramSchmidt hlam_sym hbeta_sym k.1 k.2, smul_comm]
  have he_diag_zero : ∀ k : Fin n, ⟪e k, diagOp lam (e k)⟫_ℝ = 0 := fun k ↦ by
    have h : ⟪e k, diagOp lam (e k)⟫_ℝ = -⟪e k, diagOp lam (e k)⟫_ℝ := by
      calc ⟪e k, diagOp lam (e k)⟫_ℝ
          = ⟪revOp n (e k), revOp n (diagOp lam (e k))⟫_ℝ := (inner_revOp _ _).symm
        _ = ⟪(-1 : ℝ) ^ k.1 • e k, -(diagOp lam ((-1 : ℝ) ^ k.1 • e k))⟫_ℝ := by
            rw [revOp_diagOp hlam_sym, he_rev k]
        _ = -(((-1 : ℝ) ^ k.1 * (-1 : ℝ) ^ k.1) * ⟪e k, diagOp lam (e k)⟫_ℝ) := by
            rw [map_smul, inner_neg_right, inner_smul_left, inner_smul_right, conj_trivial]; ring
        _ = -⟪e k, diagOp lam (e k)⟫_ℝ := by rw [neg_one_pow_sq, one_mul]
    linarith
  have he_diag_pos : ∀ k : Fin n, 0 < ⟪e k, f k⟫_ℝ := fun k ↦ by
    have hdiff : f k - InnerProductSpace.gramSchmidt ℝ f k ∈ Submodule.span ℝ (f '' Set.Iio k) := by
      rw [InnerProductSpace.gramSchmidt_def ℝ f k, sub_sub_cancel]
      exact Submodule.sum_mem _ fun m hm ↦ by
        rw [Submodule.starProjection_singleton]
        exact Submodule.smul_mem _ _ (Submodule.span_mono
          (Set.image_mono fun _ hx ↦ lt_of_le_of_lt hx (Finset.mem_Iio.mp hm))
          (InnerProductSpace.gramSchmidt_mem_span ℝ f le_rfl))
    have hinner_eq : ⟪e k, f k⟫_ℝ = ⟪e k, InnerProductSpace.gramSchmidt ℝ f k⟫_ℝ := by
      have hz := hinner_span hdiff; rwa [inner_sub_right, sub_eq_zero] at hz
    rw [hinner_eq, he_norm k, InnerProductSpace.gramSchmidtNormed, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℝ f k‖ := norm_pos_iff.mpr (hgs_ne k)
    positivity
  have he_subdiag_pos : ∀ k : Fin (n - 1),
      0 < ⟪e ⟨k.1 + 1, by omega⟩, diagOp lam (e ⟨k.1, by omega⟩)⟫_ℝ := fun k ↦ by
    let kc : Fin n := ⟨k.1, by omega⟩
    let ks : Fin n := ⟨k.1 + 1, by omega⟩
    have hprod : ⟪e ks, f ks⟫_ℝ = ⟪e kc, f kc⟫_ℝ * ⟪e ks, diagOp lam (e kc)⟫_ℝ := by
      calc ⟪e ks, f ks⟫_ℝ
          = ⟪e ks, diagOp lam (f kc)⟫_ℝ := by rw [diagOp_krylovVec lam beta (by omega)]
        _ = ⟪e ks, diagOp lam (∑ m : Fin n, ⟪e m, f kc⟫_ℝ • e m)⟫_ℝ := by rw [e.sum_repr']
        _ = ∑ m : Fin n, ⟪e m, f kc⟫_ℝ * ⟪e ks, diagOp lam (e m)⟫_ℝ := by
            rw [map_sum, inner_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, inner_smul_right]
        _ = ⟪e kc, f kc⟫_ℝ * ⟪e ks, diagOp lam (e kc)⟫_ℝ := by
            rw [Finset.sum_eq_single kc]
            · intro m _ hmkc
              rcases lt_or_gt_of_ne hmkc with hlt | hgt
              · have hm_lt : m.1 < kc.1 := hlt
                rw [he_off_zero (show m.1 + 1 < ks.1 by dsimp [ks, kc] at *; omega), mul_zero]
              · rw [hinner_tri hgt, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ kc) hmem
    exact pos_of_mul_pos_right (hprod ▸ he_diag_pos ks) (he_diag_pos kc).le
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ e j i
  have hQ_orth : Qᵀ * Q = 1 := by
    ext j k; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Q, Matrix.transpose_apply,
      Matrix.of_apply]
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
      e.inner_eq_ite j k
  have hQQ_orth : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_orth
  let Λ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  let J : Matrix (Fin n) (Fin n) ℝ := Qᵀ * Λ * Q
  have hJ_entry : ∀ j k : Fin n, J j k = ⟪e j, diagOp lam (e k)⟫_ℝ := fun j k ↦ by
    dsimp only [J, Λ]
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Q, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, diagOp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diagonal_apply, mul_comm, mul_left_comm]
  let b : Fin (n - 1) → ℝ := fun k ↦ J ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩
  have hb_pos : ∀ k, 0 < b k := fun k ↦ by dsimp [b]; rw [hJ_entry]; exact he_subdiag_pos k
  have hJ_eq : J = symTridiag n 0 b := by
    ext j k
    rcases eq_or_ne j k with rfl | hjk
    · rw [symTridiag_apply_self, hJ_entry, he_diag_zero]; rfl
    · by_cases h1 : j.1 + 1 = k.1
      · have hk : (⟨j.1 + 1, by omega⟩ : Fin n) = k := Fin.ext h1
        have hsucc := symTridiag_succ (0 : Fin n → ℝ) b ⟨j.1, by omega⟩
        rw [hk] at hsucc; rw [hsucc]
        dsimp [b]; rw [hJ_entry, hJ_entry, inner_diagOp_comm, real_inner_comm, hk]
      · by_cases h2 : k.1 + 1 = j.1
        · have hj : (⟨k.1 + 1, by omega⟩ : Fin n) = j := Fin.ext h2
          have hpred := symTridiag_pred (0 : Fin n → ℝ) b ⟨k.1, by omega⟩
          rw [hj] at hpred; rw [hpred]; dsimp [b]; rw [hj]
        · rw [symTridiag_eq_zero_of_dist_gt_one _ _ hjk h1 h2, hJ_entry]
          rcases Nat.lt_trichotomy j.1 k.1 with hlt | heq | hgt
          · rw [inner_diagOp_comm, real_inner_comm]
            exact he_off_zero (by omega)
          · exact absurd (Fin.ext heq) hjk
          · exact he_off_zero (by omega)
  let v : Fin n → Fin n → ℝ := fun i ↦ Qᵀ *ᵥ Pi.single i 1
  have hv_unit : ∀ i : Fin n, v i ⬝ᵥ v i = 1 := fun i ↦ by
    dsimp only [v]
    calc (Qᵀ *ᵥ Pi.single i 1) ⬝ᵥ (Qᵀ *ᵥ Pi.single i 1)
        = (Qᵀ *ᵥ Pi.single i 1) ᵥ* Qᵀ ⬝ᵥ Pi.single i 1 := by
          rw [dotProduct_mulVec]
      _ = (Q *ᵥ (Qᵀ *ᵥ Pi.single i 1)) ⬝ᵥ Pi.single i 1 := by
          rw [← mulVec_transpose, transpose_transpose]
      _ = 1 := by
          rw [Matrix.mulVec_mulVec, hQQ_orth, Matrix.one_mulVec, dotProduct_single, mul_one,
            Pi.single_eq_same]
  have hv_eig : ∀ i : Fin n, symTridiag n 0 b *ᵥ v i = lam i • v i := fun i ↦ by
    rw [← hJ_eq]
    calc (Qᵀ * Λ * Q) *ᵥ (Qᵀ *ᵥ Pi.single i 1)
        = (Qᵀ * Λ) *ᵥ ((Q * Qᵀ) *ᵥ Pi.single i 1) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Qᵀ *ᵥ (Λ *ᵥ Pi.single i 1) := by
          rw [hQQ_orth, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = lam i • v i := by
          simp only [Λ, Matrix.diagonal_mulVec_single, mul_one]
          rw [show Pi.single i (lam i) = lam i • Pi.single i 1 by
            ext k; simp [Pi.single_apply], Matrix.mulVec_smul]
  have he0_eq : e ⟨0, hn⟩ = f ⟨0, hn⟩ := by
    have hgs0 : InnerProductSpace.gramSchmidt ℝ f ⟨0, hn⟩ = f ⟨0, hn⟩ := by
      rw [InnerProductSpace.gramSchmidt_def]
      have hIio : Finset.Iio (⟨0, hn⟩ : Fin n) = ∅ := by ext m; simp [Fin.lt_def]
      rw [hIio, Finset.sum_empty, sub_zero]
    rw [he_norm ⟨0, hn⟩, InnerProductSpace.gramSchmidtNormed, hgs0]
    have hnorm0 : ‖f ⟨0, hn⟩‖ = 1 := by
      have hsq : ‖f ⟨0, hn⟩‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin n, (f ⟨0, hn⟩ i) ^ 2 = ∑ i : Fin n, beta i :=
              Finset.sum_congr rfl fun i _ ↦ by
                simp [f, krylovVec_apply, Real.sq_sqrt (hbeta_pos i).le]
          _ = 1 := hbeta_sum
      nlinarith [norm_nonneg (f ⟨0, hn⟩)]
    simp [hnorm0]
  have hv0 : ∀ i : Fin n, (v i ⟨0, hn⟩) ^ 2 = beta i := fun i ↦ by
    have hvi0 : v i ⟨0, hn⟩ = e ⟨0, hn⟩ i := by simp [v, Q]
    rw [hvi0, he0_eq, krylovVec_apply]
    simp [Real.sq_sqrt (hbeta_pos i).le]
  obtain ⟨heig_eq, hnorm_eq⟩ := jacobiOrderedNormalizingNumbers_eq_of_eigenvectors hn 0
    (fun k ↦ (hb_pos k).ne') hlam hv_unit hv_eig
  exact ⟨b, hb_pos, heig_eq, funext fun i ↦ (hnorm_eq i).trans (hv0 i)⟩

/-- **Aydin-Guseinov theorem (ordered paired form, repaired with zero diagonal)**:
for `n ≥ 1`, a strictly increasing eigenvalue tuple `lam : Fin n → ℝ` and weight vector
`beta : Fin n → ℝ` are realized by a zero-diagonal Jacobi matrix `symTridiag n 0 b` (`b > 0`) if
and only if `lam` is skew-symmetric (`lam i = -lam i.rev`) and `beta` is positive, sums to `1`,
and is symmetric (`beta i = beta i.rev`). -/
theorem ag15_paired_iff {n : ℕ} (hn : 0 < n) (lam beta : Fin n → ℝ) :
    (∃ b : Fin (n - 1) → ℝ, (∀ k, 0 < b k) ∧
      (∀ i : Fin n,
        (isHermitian_symTridiag n 0 b).eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) =
          lam i) ∧
      jacobiOrderedNormalizingNumbers hn 0 b = beta) ↔
    StrictMono lam ∧ (∀ i : Fin n, lam i = -lam i.rev) ∧
      (∀ i : Fin n, 0 < beta i) ∧ (∑ i : Fin n, beta i = 1) ∧
      (∀ i : Fin n, beta i = beta i.rev) := by
  constructor
  · rintro ⟨b, hb, hlam, rfl⟩
    have hb_ne : ∀ k, b k ≠ 0 := fun k ↦ (hb k).ne'
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_,
      jacobiOrderedNormalizingNumbers_pos_of_ne_zero hn 0 hb_ne,
      sum_jacobiOrderedNormalizingNumbers hn 0 b,
      jacobiOrderedNormalizingNumbers_rev_of_zero_diag hn hb_ne⟩
    · rw [← hlam i, ← hlam j]
      exact strictMono_eigenvaluesInc_symTridiag 0 hb_ne (Fin.cast_strictMono _ hij)
    · rw [← hlam i, ← hlam i.rev]
      exact eigenvaluesInc_rev_eq_neg_of_zero_diag hb_ne i
  · rintro ⟨hlam, hlam_sym, hbeta_pos, hbeta_sum, hbeta_sym⟩
    exact krylov_gramSchmidt_tridiag_zero_diag_pos hn hlam hlam_sym hbeta_pos hbeta_sum hbeta_sym

/-- Any sequence `lam : Fin n → ℝ` satisfying `∀ i, lam i = -lam i.rev` vanishes at the middle
index when `n` is odd. -/
theorem odd_mid_eq_zero_of_eq_neg_rev {n : ℕ} {lam : Fin n → ℝ}
    (hlam_sym : ∀ i : Fin n, lam i = -lam i.rev) (hodd : Odd n) :
    lam ⟨n / 2, Nat.div_lt_self hodd.pos (by decide)⟩ = 0 := by
  let mid : Fin n := ⟨n / 2, Nat.div_lt_self hodd.pos (by decide)⟩
  obtain ⟨m, hm⟩ := hodd
  have hrev : mid.rev = mid := Fin.ext (by dsimp [mid]; omega)
  have h := hlam_sym mid
  rw [hrev] at h
  linarith

/-- **Aydin-Guseinov theorem (repaired multiset form)**: for `n ≥ 1`, multisets `S, T` of real
numbers are the spectrum and normalizing numbers of a zero-diagonal symmetric tridiagonal matrix
`symTridiag n 0 b` with positive off-diagonals `b > 0` if and only if `S` admits a strictly
increasing origin-symmetric ordering and `T` admits a positive, unit-sum, palindromic ordering.
-/
theorem ag15_theorem {n : ℕ} (hn : 0 < n) (S T : Multiset ℝ) :
    (∃ b : Fin (n - 1) → ℝ, (∀ k, 0 < b k) ∧
      symmSpectrum (symTridiag n 0 b) = S ∧ jacobiNormalizingNumbers 0 b = T) ↔
    (∃ lam : Fin n → ℝ, StrictMono lam ∧ S = Finset.univ.val.map lam ∧
      (∀ i : Fin n, lam i = -lam i.rev) ∧
      (∀ hodd : Odd n, lam ⟨n / 2, Nat.div_lt_self hodd.pos (by decide)⟩ = 0)) ∧
    (∃ beta : Fin n → ℝ, (∀ i : Fin n, 0 < beta i) ∧ ∑ i : Fin n, beta i = 1 ∧
      (∀ i : Fin n, beta i = beta i.rev) ∧ T = Finset.univ.val.map beta) := by
  constructor
  · rintro ⟨b, hb, hS, hT⟩
    let lam : Fin n → ℝ := fun i ↦
      (isHermitian_symTridiag n 0 b).eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)
    let beta : Fin n → ℝ := jacobiOrderedNormalizingNumbers hn 0 b
    obtain ⟨hlam, hlam_sym, hbeta_pos, hbeta_sum, hbeta_sym⟩ :=
      (ag15_paired_iff hn lam beta).mp ⟨b, hb, fun _ ↦ rfl, rfl⟩
    refine ⟨⟨lam, hlam, ?_, hlam_sym, odd_mid_eq_zero_of_eq_neg_rev hlam_sym⟩,
      ⟨beta, hbeta_pos, hbeta_sum, hbeta_sym, ?_⟩⟩
    · rw [← hS, map_cast_eigenvaluesInc (symTridiag n 0 b) (isHermitian_symTridiag n 0 b)]
    · rw [← hT, map_jacobiOrderedNormalizingNumbers hn]
  · rintro ⟨⟨lam, hlam, hS, hlam_sym, _⟩, ⟨beta, hbeta_pos, hbeta_sum, hbeta_sym, hT⟩⟩
    obtain ⟨b, hb, heig, hord⟩ :=
      (ag15_paired_iff hn lam beta).mpr ⟨hlam, hlam_sym, hbeta_pos, hbeta_sum, hbeta_sym⟩
    refine ⟨b, hb, ?_, ?_⟩
    · rw [hS, ← map_cast_eigenvaluesInc (symTridiag n 0 b) (isHermitian_symTridiag n 0 b)]
      exact congrArg (Multiset.map · Finset.univ.val) (funext heig)
    · rw [hT, ← map_jacobiOrderedNormalizingNumbers hn, hord]

/-- **Counterexample to un-repaired `[AG15]`**: without the zero-diagonal assumption, the `2 × 2`
symmetric tridiagonal matrix `!![1, 1; 1, 1]` has positive off-diagonals `1 > 0`, yet its
spectrum `{0, 2}` is not symmetric about `0`. -/
theorem ag15_unrepaired_counterexample :
    let a : Fin 2 → ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let J := symTridiag 2 a b
    J = !![1, 1; 1, 1] ∧ (∀ k : Fin 1, 0 < b k) ∧
      symmSpectrum J = ({0, 2} : Multiset ℝ) ∧
      ¬ (∃ lam : Fin 2 → ℝ, StrictMono lam ∧ symmSpectrum J = Finset.univ.val.map lam ∧
        ∀ i : Fin 2, lam i = -lam i.rev) := by
  dsimp only
  let a : Fin 2 → ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let J := symTridiag 2 a b
  have hJ_mat : J = !![1, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [J, symTridiag_apply_self, a]
    · have h := symTridiag_succ a b 0; simpa [J, b] using h
    · have h := symTridiag_pred a b 0; simpa [J, b] using h
    · simp [J, symTridiag_apply_self, a]
  have hchar : J.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
    rw [Matrix.charpoly, hJ_mat, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_one]
    rw [map_ofNat Polynomial.C 2]
    ring
  have hspec : symmSpectrum J = ({0, 2} : Multiset ℝ) := by
    rw [symmSpectrum_eq_charpoly_roots, hchar,
      Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 2)),
      Polynomial.roots_X, Polynomial.roots_X_sub_C]
    rfl
  refine ⟨hJ_mat, fun _ ↦ zero_lt_one, hspec, ?_⟩
  rintro ⟨lam, _, hmap, hsym⟩
  have hsum_zero : (symmSpectrum J).sum = 0 := by
    have h1 : ∑ i : Fin 2, lam i = -∑ i : Fin 2, lam i.rev := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hsym i
    change ∑ i : Fin 2, lam i = -∑ i : Fin 2, lam (Fin.revPerm i) at h1
    rw [Equiv.sum_comp Fin.revPerm lam] at h1
    rw [hmap, ← Finset.sum_eq_multiset_sum]; linarith
  rw [hspec] at hsum_zero; norm_num at hsum_zero

end AG15

/-! ### 5. Hollow Inverse Eigenvalue Problem for Path Graphs -/

section PathHIEPG

/-- **Hollow inverse eigenvalue problem for `pathGraph n`**: a multiset `S` of `n` real numbers
is the spectrum of some `B ∈ hollowSymmPattern (pathGraph n) ℝ` if and only if `S` has distinct
entries (`S.Nodup`) and is symmetric about `0` (`S.map Neg.neg = S`). -/
theorem exists_mem_hollowSymmPattern_pathGraph_iff {n : ℕ} {S : Multiset ℝ} (hS : S.card = n) :
    (∃ B ∈ hollowSymmPattern (pathGraph n) ℝ, symmSpectrum B = S) ↔
      S.Nodup ∧ S.map Neg.neg = S := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨nodup_symmSpectrum_of_mem_hollowSymmPattern_pathGraph hB,
      (symmSpectrum_neg_eq_of_mem_hollowSymmPattern_pathGraph hB).symm⟩
  · rintro ⟨hnodup, hneg⟩
    by_cases hn : 0 < n
    · have hl_mem : ((S.toFinset.sort (· ≤ ·) : List ℝ) : Multiset ℝ) = S := by
        rw [Finset.sort_eq, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      have hl_len : (S.toFinset.sort (· ≤ ·)).length = n := by
        rw [← Multiset.coe_card, hl_mem, hS]
      let lam : Fin n → ℝ := fun i ↦ (S.toFinset.sort (· ≤ ·))[i.1]'(hl_len ▸ i.2)
      have hlam : StrictMono lam := fun i j hij ↦ List.pairwise_iff_getElem.mp
        (Finset.sortedLT_sort S.toFinset).pairwise i.1 j.1 (hl_len ▸ i.2) (hl_len ▸ j.2) hij
      have hofFn : List.ofFn lam = S.toFinset.sort (· ≤ ·) :=
        List.ext_getElem (by simp [hl_len]) fun i _ _ ↦ by simp [lam]
      have hmap : Finset.univ.val.map lam = S := by
        rw [Fin.univ_val_map, hofFn, hl_mem]
      let lam' : Fin n → ℝ := fun i ↦ -lam i.rev
      have hlam' : StrictMono lam' := fun _ _ hij ↦ neg_lt_neg (hlam (Fin.rev_lt_rev.mpr hij))
      have hmap' : Finset.univ.val.map lam = Finset.univ.val.map lam' := by
        calc Finset.univ.val.map lam = S := hmap
          _ = S.map Neg.neg := hneg.symm
          _ = (Finset.univ.val.map fun i : Fin n ↦ lam i.rev).map Neg.neg := by
              rw [map_rev_eq_self, hmap]
          _ = Finset.univ.val.map lam' := by rw [Multiset.map_map]; rfl
      have hlam_sym := congrFun (strictMono_eq_of_map_eq hlam hlam' hmap')
      let beta : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      obtain ⟨b, hb, hspec, _⟩ := (ag15_theorem hn S (Finset.univ.val.map beta)).mpr
        ⟨⟨lam, hlam, hmap.symm, hlam_sym, odd_mid_eq_zero_of_eq_neg_rev hlam_sym⟩,
          ⟨beta, fun _ ↦ inv_pos.mpr hn_pos, by simp [beta, mul_inv_cancel₀ hn_pos.ne'],
            fun _ ↦ rfl, rfl⟩⟩
      exact ⟨symTridiag n 0 b,
        (symTridiag_mem_hollowSymmPattern_pathGraph_iff b).mpr fun k ↦ (hb k).ne', hspec⟩
    · have hn0 : n = 0 := by omega
      subst hn0
      refine ⟨0, ?_, ?_⟩
      · rw [mem_hollowSymmPattern_iff, SimpleGraph.mem_symmPattern_iff, isHollow_iff]
        exact ⟨⟨isSymm_zero, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩
      · rw [symmSpectrum_zero, Fintype.card_fin, Multiset.replicate_zero,
          Multiset.card_eq_zero.mp hS]

private lemma orderedMultiplicityList_eq_replicate_one_of_mem {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ hollowSymmPattern (pathGraph n) ℝ) :
    orderedMultiplicityList B = List.replicate n 1 := by
  have hnodup := nodup_symmSpectrum_of_mem_hollowSymmPattern_pathGraph hB
  have hsym := (mem_hollowSymmPattern_iff.mp hB).1.1
  have hlen : (distinctEigenvalues B).length = n := by
    rw [length_distinctEigenvalues, distinctEigenvalueCount_def,
      Multiset.toFinset_card_of_nodup hnodup, card_symmSpectrum hsym, Fintype.card_fin]
  rw [orderedMultiplicityList_def]
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
  have hi' : i < (distinctEigenvalues B).length := by simpa using hi
  rw [List.getElem_map, List.getElem_replicate, eigenvalueMultiplicity_def]
  have hmem := mem_distinctEigenvalues_iff.mp (List.getElem_mem hi')
  exact (Multiset.nodup_iff_count_le_one.mp hnodup _).antisymm (Multiset.count_pos.mpr hmem)

/-- The only hollow ordered multiplicity list of `pathGraph n` is `List.replicate n 1`. -/
theorem hollowOrderedMultiplicityLists_pathGraph (n : ℕ) :
    hollowOrderedMultiplicityLists (pathGraph n) = {List.replicate n 1} := by
  ext m
  rw [mem_hollowOrderedMultiplicityLists_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hB, hm⟩ ↦ hm ▸ orderedMultiplicityList_eq_replicate_one_of_mem hB,
    fun hm ↦ let ⟨B, hB⟩ := nonempty_hollowSymmPattern (pathGraph n) ℝ
      ⟨B, hB, (orderedMultiplicityList_eq_replicate_one_of_mem hB).trans hm.symm⟩⟩

/-- The ordered multiplicity list `List.replicate n 1` is bipartite spectrally arbitrary for
`pathGraph n`. -/
theorem isBipartiteSpectrallyArbitrary_pathGraph (n : ℕ) :
    IsBipartiteSpectrallyArbitrary (pathGraph n) (List.replicate n 1) := by
  rw [isBipartiteSpectrallyArbitrary_iff_bipartiteSymmMultiset]
  refine ⟨by rw [hollowOrderedMultiplicityLists_pathGraph]; rfl, List.reverse_replicate, ?_⟩
  intro μ hμ hneg
  let m := List.replicate n 1
  have hlen : m.length = n := List.length_replicate
  let L : Multiset ℝ := ∑ i : Fin (m.length / 2),
    Multiset.replicate (m[i.1]'(by have := i.2; omega)) (μ i)
  let M : Multiset ℝ := if h : m.length % 2 = 1 then
    Multiset.replicate (m[m.length / 2]'(by omega)) 0 else 0
  let R : Multiset ℝ := ∑ i : Fin (m.length / 2),
    Multiset.replicate (m[i.1]'(by have := i.2; omega)) (-μ i)
  have hL_eq : L = Finset.univ.val.map μ := by
    dsimp only [L]
    have h1 : (∑ i : Fin (m.length / 2), Multiset.replicate (m[i.1]'(by have := i.2; omega))
        (μ i)) = ∑ i : Fin (m.length / 2), ({μ i} : Multiset ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [m, List.getElem_replicate]
    rw [h1, Finset.sum_eq_multiset_sum]
    calc (Finset.univ.val.map fun i ↦ ({μ i} : Multiset ℝ)).sum
        = ((Finset.univ.val.map μ).map fun x ↦ ({x} : Multiset ℝ)).sum := by
          rw [Multiset.map_map]; rfl
      _ = Finset.univ.val.map μ := Multiset.sum_map_singleton _
  have hR_eq : R = Finset.univ.val.map fun i ↦ -μ i := by
    dsimp only [R]
    have h1 : (∑ i : Fin (m.length / 2), Multiset.replicate (m[i.1]'(by have := i.2; omega))
        (-μ i)) = ∑ i : Fin (m.length / 2), ({-μ i} : Multiset ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [m, List.getElem_replicate]
    rw [h1, Finset.sum_eq_multiset_sum]
    calc (Finset.univ.val.map fun i ↦ ({-μ i} : Multiset ℝ)).sum
        = ((Finset.univ.val.map fun i ↦ -μ i).map fun x ↦ ({x} : Multiset ℝ)).sum := by
          rw [Multiset.map_map]; rfl
      _ = Finset.univ.val.map fun i ↦ -μ i := Multiset.sum_map_singleton _
  have hM_eq : M = if n % 2 = 1 then ({0} : Multiset ℝ) else 0 := by
    dsimp only [M]
    by_cases hodd : m.length % 2 = 1
    · rw [dite_eq_left hodd, ite_eq_left_iff.mpr fun h ↦ absurd (hlen ▸ hodd) h]
      simp [m, List.getElem_replicate]
    · rw [dite_eq_right hodd, ite_eq_right_iff.mpr fun h ↦ absurd (hlen.symm ▸ h) hodd]
  let S : Multiset ℝ := bipartiteSymmMultiset m μ
  have hS_eq : S = L + M + R := by dsimp only [S, L, M, R]; exact bipartiteSymmMultiset_def m μ
  have hS_card : S.card = n := by
    rw [hS_eq, Multiset.card_add, Multiset.card_add, hL_eq, hR_eq, hM_eq,
      Multiset.card_map, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      hlen]
    split_ifs with hodd <;> simp only [Multiset.card_singleton, Multiset.card_zero] <;> omega
  have hS_neg : S.map Neg.neg = S := by
    have hLR : L.map Neg.neg = R := by
      rw [hL_eq, hR_eq, Multiset.map_map]; rfl
    have hRL : R.map Neg.neg = L := by
      rw [hL_eq, hR_eq, Multiset.map_map]; simp
    have hMM : M.map Neg.neg = M := by
      rw [hM_eq]; split_ifs <;> simp
    rw [hS_eq, Multiset.map_add, Multiset.map_add, hLR, hRL, hMM]; abel
  have hS_nodup : S.Nodup := by
    rw [hS_eq, Multiset.nodup_add, Multiset.nodup_add]
    have hL_nodup : L.Nodup := hL_eq ▸ Multiset.Nodup.map hμ.injective Finset.univ.nodup
    have hR_nodup : R.Nodup :=
      hR_eq ▸ Multiset.Nodup.map (neg_injective.comp hμ.injective) Finset.univ.nodup
    have hM_nodup : M.Nodup := by rw [hM_eq]; split_ifs <;> simp
    have hL_neg : ∀ x ∈ L, x < 0 := fun x hx ↦ by
      rw [hL_eq, Multiset.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact hneg i
    have hR_pos : ∀ x ∈ R, 0 < x := fun x hx ↦ by
      rw [hR_eq, Multiset.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact neg_pos.mpr (hneg i)
    have hM_zero : ∀ x ∈ M, x = 0 := fun x hx ↦ by
      rw [hM_eq] at hx
      split_ifs at hx
      · exact Multiset.mem_singleton.mp hx
      · exact absurd hx (by simp)
    refine ⟨⟨hL_nodup, hM_nodup, Multiset.disjoint_left.mpr fun {x} hxL hxM ↦
        (hL_neg x hxL).ne (hM_zero x hxM)⟩,
      hR_nodup, Multiset.disjoint_left.mpr fun {x} hxLM hxR ↦ ?_⟩
    rcases Multiset.mem_add.mp hxLM with hxL | hxM
    · linarith [hL_neg x hxL, hR_pos x hxR]
    · linarith [hM_zero x hxM, hR_pos x hxR]
  exact (exists_mem_hollowSymmPattern_pathGraph_iff hS_card).mpr ⟨hS_nodup, hS_neg⟩

/-- Every matrix `A ∈ (pathGraph n).symmPattern ℝ` has all eigenvalues simple (`symmSpectrum` is
`Nodup`). -/
theorem nodup_symmSpectrum_of_mem_symmPattern_pathGraph {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ (pathGraph n).symmPattern ℝ) : (symmSpectrum A).Nodup := by
  have hA_eq : A = symTridiag n A.diag
      (fun k : Fin (n - 1) ↦ A ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [symTridiag_apply_self]
    · by_cases h1 : i.1 + 1 = j.1
      · have hsucc := symTridiag_succ A.diag
          (fun k : Fin (n - 1) ↦ A ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) ⟨i.1, by omega⟩
        rw [show (⟨i.1 + 1, by omega⟩ : Fin n) = j from Fin.ext h1] at hsucc
        rw [hsucc]
      · by_cases h2 : j.1 + 1 = i.1
        · have hpred := symTridiag_pred A.diag
            (fun k : Fin (n - 1) ↦ A ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) ⟨j.1, by omega⟩
          rw [show (⟨j.1 + 1, by omega⟩ : Fin n) = i from Fin.ext h2] at hpred
          rw [hpred, hA.1.apply j i]
        · have hnadj : ¬ (pathGraph n).Adj i j := by rw [pathGraph_adj]; tauto
          rw [not_ne_iff.mp ((hA.2 i j hij).not.mpr hnadj),
            symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2]
  have hb : ∀ k : Fin (n - 1), A ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ ≠ 0 := fun k ↦ by
    have hne : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨k.1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hadj : (pathGraph n).Adj ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
      rw [pathGraph_adj]; left; rfl
    exact (hA.2 _ _ hne).mpr hadj
  rw [hA_eq]
  exact nodup_symmSpectrum_symTridiag A.diag hb

/-- For `n ≥ 1`, `maxMultiplicity (pathGraph n) = 1` (`main.tex:418`). -/
theorem maxMultiplicity_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    maxMultiplicity (pathGraph n) = 1 := by
  refine le_antisymm (maxMultiplicity_le_iff.mpr fun A hA μ ↦ ?_) (le_maxMultiplicity_iff.mpr ?_)
  · rw [eigenvalueMultiplicity_def]
    exact Multiset.nodup_iff_count_le_one.mp
      (nodup_symmSpectrum_of_mem_symmPattern_pathGraph hA) μ
  · obtain ⟨A, hA⟩ := (pathGraph n).nonempty_symmPattern ℝ
    have hcard : 0 < (symmSpectrum A).card := by
      rw [card_symmSpectrum hA.1, Fintype.card_fin]; exact hn
    obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    exact ⟨A, hA, μ, eigenvalueMultiplicity_pos_iff.mpr hμ⟩

/-- For `n ≥ 1`, `maxHollowMultiplicity (pathGraph n) = 1` (`main.tex:418`). -/
theorem maxHollowMultiplicity_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    maxHollowMultiplicity (pathGraph n) = 1 := by
  refine le_antisymm
    ((maxHollowMultiplicity_le_maxMultiplicity (pathGraph n)).trans_eq
      (maxMultiplicity_pathGraph hn))
    (le_maxHollowMultiplicity_iff.mpr ?_)
  obtain ⟨B, hB⟩ := nonempty_hollowSymmPattern (pathGraph n) ℝ
  have hcard : 0 < (symmSpectrum B).card := by
    rw [card_symmSpectrum (mem_hollowSymmPattern_iff.mp hB).1.1, Fintype.card_fin]; exact hn
  obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  exact ⟨B, hB, μ, eigenvalueMultiplicity_pos_iff.mpr hμ⟩

/-- For every `n`, `minHollowDistinctEigenvalues (pathGraph n) = n` (`main.tex:418`). -/
theorem minHollowDistinctEigenvalues_pathGraph (n : ℕ) :
    minHollowDistinctEigenvalues (pathGraph n) = n := by
  obtain ⟨B, hB, hq⟩ := exists_mem_hollowSymmPattern_distinctEigenvalueCount_eq (pathGraph n)
  rw [← hq, ← length_orderedMultiplicityList, orderedMultiplicityList_eq_replicate_one_of_mem hB,
    List.length_replicate]

end PathHIEPG

end Papers.arxiv_2202_02633
