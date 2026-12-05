module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Chen, Per-Gunnar Martinsson, "Solving
   Linear Systems on a GPU with Hierarchically Off-Diagonal Low-Rank Approximations",
   arXiv:2208.06290 (v1), https://arxiv.org/abs/2208.06290. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06290.Complexity
public import Papers.arxiv_2208_06290.LevelFactorization
public import Papers.arxiv_2208_06290.NonrecursiveSolver

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multilevel Factorization Equivalence (Theorem 5) and Multi-Level HODLR Witness

Capstone synthesis for Chao Chen and Per-Gunnar Martinsson, *Solving Linear Systems on a GPU with
Hierarchically Off-Diagonal Low-Rank Approximations* (`arXiv:2208.06290v1`), Section III.E and
end-to-end solver verification:

1. **Multilevel factorization and inverse-application equivalence (Theorem 5, Section III.E)**:
   unites the loop invariants of `NonrecursiveSolver` (`mul_nonrecFactorize_colSlice_eq_leftBasis`)
   with the level-factor telescoping and inverse identities of `LevelFactorization` and the GPU
   equivalences of `BatchedGPU`, proving unconditionally under `IsFactorizableHODLR F` (or
   equivalently `IsAllNodesInvertible F`) that Algorithm 1 (`nonrecFactorize` / `gpuFactorize`)
   computes $A = A^{(L+1)} A^{(L)} \cdots A^{(1)}$ (`hodlrFactoredMatrix`), Algorithm 2
   (`nonrecSolve` / `gpuSolve`) computes $(A^{(1)})^{-1} \cdots (A^{(L+1)})^{-1} b$, and the
   determinant of `F.toMatrix` factors across leaf blocks and parent coupling matrices.
2. **End-to-end matrix-level theorem (`hodlr_matrix_solver_complete`)**: connects Definition 2
   (`Matrix.ClusterTree.IsHODLRMatrix`) over any star field `K` directly to factorized
   reconstruction, multilevel factorization, and exact solution across recursive, nonrecursive,
   and batched GPU algorithms.
3. **Genuine 3-level (`L = 2, m = 1, N = 4, r = 1`) real non-vacuity witness**: constructs a
   strictly diagonally dominant `4 × 4` real HODLR matrix of exact rank `r = 1` over
   `uniformClusterTree 1 2 Nat.one_pos` that simultaneously inhabits all hypotheses of Theorems 1–5
   and Examples 1–2.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_06290.isSolvedOffDiagBases_nonrecFactorize`.
- `Papers.arxiv_2208_06290.toMatrix_eq_hodlrFactoredMatrix_nonrecFactorize`,
  `Papers.arxiv_2208_06290.factorization_and_solve_equivalence`,
  `Papers.arxiv_2208_06290.det_toMatrix_eq_prod_nonrecFactorize`,
  `Papers.arxiv_2208_06290.example2_nonrecFactorize_three_level`.
- `Papers.arxiv_2208_06290.hodlr_matrix_solver_complete`.
- `Papers.arxiv_2208_06290.threeLevelWitnessFactors`,
  `Papers.arxiv_2208_06290.exists_three_level_hodlr_witness`.

## Source correspondence

- `main.tex` (`arXiv:2208.06290v1`):
  - Example 2 and Theorem (`main.tex`, lines 1329–1394):
    `toMatrix_eq_hodlrFactoredMatrix_nonrecFactorize`, `factorization_and_solve_equivalence`,
    `det_toMatrix_eq_prod_nonrecFactorize`, `example2_nonrecFactorize_three_level`.
  - End-to-end synthesis of Definition 2 (lines 357–360), Theorem 1,
    Algorithms 1–4, and
    Theorems 2–4: `hodlr_matrix_solver_complete`, `exists_three_level_hodlr_witness`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section III.D complexity notes).
-/

public section

namespace Papers.arxiv_2208_06290

open Matrix

/-! ### 1. Theorem 5 synthesis: equivalence of Algorithms 1–4 with multilevel factorization -/

section Theorem5Synthesis

variable {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R] [StarRing R]

/-- Under `IsFactorizableHODLR F`, Algorithm 1's output `nonrecFactorize F` satisfies the exact
off-diagonal basis equation `A_α * Y_α = U_α` (`IsSolvedOffDiagBases`) across all tree levels. -/
theorem isSolvedOffDiagBases_nonrecFactorize {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) :
    IsSolvedOffDiagBases F (nonrecFactorize F) := by
  rw [isSolvedOffDiagBases_def]
  exact mul_nonrecFactorize_colSlice_eq_leftBasis hFac

/-- **Theorem 5, Factorization Part (`main.tex`, lines 1384–1386)**: under `IsFactorizableHODLR F`,
`F.toMatrix` equals the multilevel matrix product `hodlrFactoredMatrix F (nonrecFactorize F)`
($A = A^{(L+1)} A^{(L)} \cdots A^{(1)}$) computed from Algorithm 1's output. -/
theorem toMatrix_eq_hodlrFactoredMatrix_nonrecFactorize {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) :
    F.toMatrix = hodlrFactoredMatrix F (nonrecFactorize F) := by
  exact toMatrix_eq_hodlrFactoredMatrix_of_solved (isSolvedOffDiagBases_nonrecFactorize hFac)

/-- **Theorem 5 (`main.tex`, lines 1384–1386)**: under `IsFactorizableHODLR F`, Algorithms 1 & 2
(`nonrecFactorize`, `nonrecSolve`) and their batched GPU counterparts Algorithms 3 & 4
(`gpuFactorize`, `gpuSolve`) are equivalent to computing the multilevel factorization
`F.toMatrix = hodlrFactoredMatrix F (nonrecFactorize F)` and applying its factored inverse
`(hodlrFactoredMatrix F (nonrecFactorize F))⁻¹` to any right-hand side `b`. -/
theorem factorization_and_solve_equivalence {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) :
    F.toMatrix = hodlrFactoredMatrix F (nonrecFactorize F) ∧
      (∀ b : Fin N → R,
        nonrecSolve F (nonrecFactorize F) b =
          (hodlrFactoredMatrix F (nonrecFactorize F))⁻¹ *ᵥ b) ∧
      (∀ b : Fin N → R, F.toMatrix *ᵥ nonrecSolve F (nonrecFactorize F) b = b) ∧
      F.toMatrix = hodlrFactoredMatrix F (gpuFactorize F) ∧
      (∀ b : Fin N → R,
        gpuSolve F (gpuFactorize F) b =
          (hodlrFactoredMatrix F (gpuFactorize F))⁻¹ *ᵥ b) := by
  have hmat := toMatrix_eq_hodlrFactoredMatrix_nonrecFactorize hFac
  refine ⟨hmat, nonrecSolve_nonrecFactorize_eq_inv_hodlrFactoredMatrix_mulVec hFac,
    fun b ↦ (nonrecSolve_spec hFac b).1, ?_, ?_⟩
  · rwa [gpuFactorize_eq_nonrecFactorize]
  · intro b
    rw [gpuFactorize_eq_nonrecFactorize, gpuSolve_eq_nonrecSolve]
    exact nonrecSolve_nonrecFactorize_eq_inv_hodlrFactoredMatrix_mulVec hFac b

/-- **Sylvester determinant product formula for Algorithm 1 (`main.tex`, lines 1389–1394)**:
under `IsFactorizableHODLR F`, `F.toMatrix.det` equals the product of all leaf diagonal
determinants and signed coupling determinants
`(-1) ^ r * (nonrecCoupling F (nonrecFactorize F) ℓ γ).det`. -/
theorem det_toMatrix_eq_prod_nonrecFactorize {F : HODLRFactors T (fun _ _ ↦ r) R}
    (hFac : IsFactorizableHODLR F) :
    F.toMatrix.det = (∏ α : Fin (2 ^ L), (F.leafDiag α).det) *
      ∏ ℓ : Fin L,
        ∏ γ : Fin (2 ^ ℓ.val), ((-1 : R) ^ r * (nonrecCoupling F (nonrecFactorize F) ℓ γ).det) := by
  exact det_toMatrix_eq_prod_of_solved (isSolvedOffDiagBases_nonrecFactorize hFac)

/-- **Example 2 complete synthesis (`main.tex`, lines 1329–1394)**: for any 3-level (`L = 2`)
factorizable HODLR representation `F`, Algorithm 1 produces $A = A^{(3)} A^{(2)} A^{(1)}$,
Algorithm 2 applies $(A^{(1)})^{-1} (A^{(2)})^{-1} (A^{(3)})^{-1} b$, and
$\det(A) = \det(A^{(1)}) \det(A^{(2)}) \det(A^{(3)})$. -/
theorem example2_nonrecFactorize_three_level {N r : ℕ} {T : ClusterTree N 2}
    {F : HODLRFactors T (fun _ _ ↦ r) R} (hFac : IsFactorizableHODLR F) :
    let Y := nonrecFactorize F
    F.toMatrix = leafLevelFactor F * internalLevelFactor F Y 1 * internalLevelFactor F Y 0 ∧
      (∀ b : Fin N → R,
        nonrecSolve F Y b =
          (internalLevelFactor F Y 0)⁻¹ *ᵥ
            ((internalLevelFactor F Y 1)⁻¹ *ᵥ ((leafLevelFactor F)⁻¹ *ᵥ b))) ∧
      F.toMatrix.det =
        (internalLevelFactor F Y 0).det * (internalLevelFactor F Y 1).det *
          (leafLevelFactor F).det := by
  have hSol := isSolvedOffDiagBases_nonrecFactorize hFac
  rcases (isFactorizableHODLR_def F).mp hFac with ⟨hD, hK⟩
  exact ⟨example2_three_level_factorization hSol,
    example2_nonrecSolve_eq_inv_factors_mulVec hD hK,
    example2_det_eq_prod hSol⟩

end Theorem5Synthesis

/-! ### 2. End-to-end matrix-level theorem on `Matrix.ClusterTree.IsHODLRMatrix` -/

/-- **End-to-end HODLR linear-system theorem**: over any star field `K`, every matrix
`A : Matrix (Fin N) (Fin N) K` satisfying `T.IsHODLRMatrix A r` whose node submatrices are units
admits a uniform-rank factorization `F : HODLRFactors T (fun _ _ ↦ r) K` that reconstructs `A`,
satisfies `IsFactorizableHODLR F`, factors `A = hodlrFactoredMatrix F (nonrecFactorize F)`, and
solves `A *ᵥ x = b` identically via `recursiveSolve`, `nonrecSolve`, and `gpuSolve`. -/
theorem hodlr_matrix_solver_complete {N L r : ℕ} (T : ClusterTree N L)
    {K : Type*} [Field K] [StarRing K] {A : Matrix (Fin N) (Fin N) K}
    (hHODLR : T.IsHODLRMatrix A r)
    (hNodes : ∀ (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val)), IsUnit (T.nodeSubmatrix A ℓ j)) :
    ∃ F : HODLRFactors T (fun _ _ ↦ r) K,
      F.RepresentsOffDiag A ∧
      A = F.toMatrix ∧
      IsFactorizableHODLR F ∧
      A = hodlrFactoredMatrix F (nonrecFactorize F) ∧
      ∀ b : Fin N → K,
        A *ᵥ nonrecSolve F (nonrecFactorize F) b = b ∧
        A *ᵥ gpuSolve F (gpuFactorize F) b = b ∧
        A *ᵥ recursiveSolve F b = b := by
  obtain ⟨F, hRep, hA⟩ := Matrix.exists_hodlrFactors_of_isHODLRMatrix hHODLR
  have hInv : IsAllNodesInvertible F := by
    rw [isAllNodesInvertible_def]
    simpa [← hA] using hNodes
  have hFac : IsFactorizableHODLR F := (isAllNodesInvertible_iff_isFactorizableHODLR F).mp hInv
  refine ⟨F, hRep, hA, hFac, ?_, fun b ↦ ?_⟩
  · rw [hA]
    exact toMatrix_eq_hodlrFactoredMatrix_nonrecFactorize hFac
  · rw [hA]
    exact ⟨(nonrecSolve_spec hFac b).1, (gpuSolve_spec hFac b).1, (recursiveSolve_spec hInv b).1⟩

/-! ### 3. Genuine 3-level (`L = 2, m = 1, N = 4, r = 1`) real non-vacuity witness -/

section NonVacuityWitness

/-- Concrete 3-level (`L = 2, m = 1, N = 4, r = 1`) real HODLR factors on
`uniformClusterTree 1 2 Nat.one_pos` with diagonal entries `4` and unit rank-`1` off-diagonal
bases, assembling `3 • I_4 + J_4`. -/
def threeLevelWitnessFactors :
    HODLRFactors (uniformClusterTree 1 2 Nat.one_pos) (fun _ _ ↦ 1) ℝ :=
  HODLRFactors.ofUniform
    (fun α ↦ (4 : ℝ) • (1 : Matrix
      ((uniformClusterTree 1 2 Nat.one_pos).nodes ⟨2, Nat.lt_succ_self 2⟩ α)
      ((uniformClusterTree 1 2 Nat.one_pos).nodes ⟨2, Nat.lt_succ_self 2⟩ α) ℝ))
    (fun _ _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ))
    (fun _ _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ))

private lemma toMatrix_threeLevelWitnessFactors :
    threeLevelWitnessFactors.toMatrix =
      Matrix.of (fun i j : Fin (1 * 2 ^ 2) ↦ if i = j then (4 : ℝ) else 1) := by
  symm
  apply HODLRFactors.eq_toMatrix_of_representsOffDiag
  rw [HODLRFactors.representsOffDiag_def]
  refine ⟨fun α ↦ ?_, fun ℓ α ↦ ?_⟩
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [ClusterTree.leafBlock_apply, threeLevelWitnessFactors, HODLRFactors.ofUniform_leafDiag]
    rw [uniformClusterTree_nodes, mem_uniformClusterNodes_iff] at hi hj
    have hij : i = j := by ext; simp at hi hj; omega
    subst hij
    simp
  · ext x y
    have hdisj := (uniformClusterTree 1 2 Nat.one_pos).level_pairwiseDisjoint (ℓ.val + 1)
      (Nat.succ_le_of_lt ℓ.isLt) (Set.mem_univ α) (Set.mem_univ (siblingNode α))
      (siblingNode_ne α).symm
    have hne : x.val ≠ y.val := fun hxy ↦
      (Finset.disjoint_left.mp hdisj x.property) (hxy ▸ y.property)
    rw [ClusterTree.offDiagBlock_apply, threeLevelWitnessFactors,
      HODLRFactors.ofUniform_leftBasis, HODLRFactors.ofUniform_rightBasis]
    simp [hne, Matrix.mul_apply]

private lemma isUnit_three_smul_one_add_ones {α : Type*} [Fintype α] [DecidableEq α] :
    IsUnit ((3 : ℝ) • (1 : Matrix α α ℝ) + Matrix.of (fun _ _ : α ↦ (1 : ℝ))) := by
  let J : Matrix α α ℝ := Matrix.of (fun _ _ ↦ 1)
  let k : ℝ := (Fintype.card α : ℝ)
  have hJJ : J * J = k • J := by
    ext x y
    simp [J, k, Matrix.mul_apply]
  let c : ℝ := (3 * (3 + k))⁻¹
  have hc_pos : 0 < 3 * (3 + k) := by positivity
  have hc : (3 * (3 + k)) * c = 1 := mul_inv_cancel₀ hc_pos.ne'
  let B : Matrix α α ℝ := c • ((3 + k) • (1 : Matrix α α ℝ) - J)
  have hmul₁ : ((3 : ℝ) • (1 : Matrix α α ℝ) + J) * B = 1 := by
    dsimp only [B]
    rw [Matrix.mul_smul]
    have hinner : ((3 : ℝ) • (1 : Matrix α α ℝ) + J) * ((3 + k) • (1 : Matrix α α ℝ) - J) =
        (3 * (3 + k)) • (1 : Matrix α α ℝ) := by
      ext x y
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hJJ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hinner, smul_smul, mul_comm c, hc, one_smul]
  have hmul₂ : B * ((3 : ℝ) • (1 : Matrix α α ℝ) + J) = 1 := by
    dsimp only [B]
    rw [Matrix.smul_mul]
    have hinner : ((3 + k) • (1 : Matrix α α ℝ) - J) * ((3 : ℝ) • (1 : Matrix α α ℝ) + J) =
        (3 * (3 + k)) • (1 : Matrix α α ℝ) := by
      ext x y
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hJJ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hinner, smul_smul, mul_comm c, hc, one_smul]
  exact ⟨⟨(3 : ℝ) • 1 + J, B, hmul₁, hmul₂⟩, rfl⟩

/-- **Joint multi-level non-vacuity witness**: on the 3-level (`L = 2, m = 1, N = 4`) uniform
cluster tree `T = uniformClusterTree 1 2 Nat.one_pos`, `threeLevelWitnessFactors` defines a
`4 × 4` real matrix of exact HODLR rank `r = 1` that simultaneously satisfies
`IsAllNodesInvertible`, `IsFactorizableHODLR`, the 3-level factorization
$A = A^{(3)} A^{(2)} A^{(1)}$, exact linear-system solution across `recursiveSolve`, `nonrecSolve`,
and `gpuSolve`, repaired Theorem 2 storage `20`, and Theorem 4 flop count `40 = 2 * 20`. -/
theorem exists_three_level_hodlr_witness :
    let T := uniformClusterTree 1 2 Nat.one_pos
    ∃ F : HODLRFactors T (fun _ _ ↦ 1) ℝ,
      HasExactHODLRRank T F.toMatrix 1 ∧
      IsAllNodesInvertible F ∧
      IsFactorizableHODLR F ∧
      F.toMatrix =
        leafLevelFactor F * internalLevelFactor F (nonrecFactorize F) 1 *
          internalLevelFactor F (nonrecFactorize F) 0 ∧
      (∀ b : Fin (1 * 2 ^ 2) → ℝ,
        F.toMatrix *ᵥ gpuSolve F (gpuFactorize F) b = b ∧
        gpuSolve F (gpuFactorize F) b = nonrecSolve F (nonrecFactorize F) b ∧
        nonrecSolve F (nonrecFactorize F) b = recursiveSolve F b) ∧
      hodlrStorageEntries T 1 = 20 ∧
      solutionDominantFlops T 1 = 40 := by
  let T := uniformClusterTree 1 2 Nat.one_pos
  have hInv : IsAllNodesInvertible threeLevelWitnessFactors := by
    rw [isAllNodesInvertible_def]
    intro ℓ j
    have hsub : T.nodeSubmatrix threeLevelWitnessFactors.toMatrix ℓ j =
        (3 : ℝ) • (1 : Matrix (T.nodes ℓ j) (T.nodes ℓ j) ℝ) +
          Matrix.of (fun _ _ : T.nodes ℓ j ↦ (1 : ℝ)) := by
      ext x y
      rw [ClusterTree.nodeSubmatrix_apply, toMatrix_threeLevelWitnessFactors]
      by_cases hxy : x = y
      · subst hxy; simp; norm_num
      · have hval : x.val ≠ y.val := fun hv ↦ hxy (Subtype.ext hv)
        simp [hxy, hval]
    rw [hsub]
    exact isUnit_three_smul_one_add_ones
  have hFac : IsFactorizableHODLR threeLevelWitnessFactors :=
    (isAllNodesInvertible_iff_isFactorizableHODLR threeLevelWitnessFactors).mp hInv
  have hRank : HasExactHODLRRank T threeLevelWitnessFactors.toMatrix 1 := by
    rw [hasExactHODLRRank_iff]
    refine ⟨HODLRFactors.isHODLRMatrix_toMatrix_uniform threeLevelWitnessFactors, ?_⟩
    intro r' hr' h0
    obtain rfl : r' = 0 := by omega
    obtain ⟨F₀, hRep₀, _⟩ := Matrix.exists_hodlrFactors_of_isHODLRMatrix h0
    have hoff := (HODLRFactors.representsOffDiag_def F₀ _).mp hRep₀ |>.2 0 0
    have h0_mem : (⟨0, by decide⟩ : Fin (1 * 2 ^ 2)) ∈ T.nodes ⟨1, by decide⟩ 0 := by
      rw [uniformClusterTree_nodes, mem_uniformClusterNodes_iff]; decide
    have h2_mem : (⟨2, by decide⟩ : Fin (1 * 2 ^ 2)) ∈
        T.nodes ⟨1, by decide⟩ (siblingNode (0 : Fin (2 ^ 1))) := by
      have hl : leftChild (0 : Fin (2 ^ 0)) = 0 := by ext; simp
      have hr : rightChild (0 : Fin (2 ^ 0)) = 1 := by ext; simp
      have hsib : siblingNode (0 : Fin (2 ^ 1)) = 1 := by
        rw [← hl, siblingNode_leftChild, hr]
      rw [hsib, uniformClusterTree_nodes, mem_uniformClusterNodes_iff]; decide
    have hentry := congrFun (congrFun hoff ⟨⟨0, by decide⟩, h0_mem⟩) ⟨⟨2, by decide⟩, h2_mem⟩
    rw [ClusterTree.offDiagBlock_apply, toMatrix_threeLevelWitnessFactors] at hentry
    simp [Matrix.mul_apply] at hentry
  refine ⟨threeLevelWitnessFactors, hRank, hInv, hFac,
    (example2_nonrecFactorize_three_level hFac).1, fun b ↦ ?_, ?_, ?_⟩
  · exact ⟨(gpuSolve_spec hFac b).1,
      by rw [gpuFactorize_eq_nonrecFactorize, gpuSolve_eq_nonrecSolve],
      nonrecSolve_eq_recursiveSolve hFac b⟩
  · rw [hodlrStorageEntries_uniform_eq 1 2 1 Nat.one_pos]; norm_num
  · rw [solutionDominantFlops_uniform_eq 1 2 1 Nat.one_pos]; norm_num

end NonVacuityWitness

end Papers.arxiv_2208_06290
