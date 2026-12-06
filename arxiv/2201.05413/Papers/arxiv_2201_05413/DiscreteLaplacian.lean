module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Galizia,
   Simone Cammarasana, Andrea Clematis, and Giuseppe Patanè,
   "Evaluating Accuracy and Efficiency of HPC Solvers for Sparse Linear Systems
   with Applications to PDEs", arXiv:2201.05413 (v1),
   https://arxiv.org/abs/2201.05413v1. Original paper copyright (c) 2022
   Antonella Galizia, Simone Cammarasana, Andrea Clematis, and Giuseppe Patanè,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.LumpedMassGershgorin.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Papers.arxiv_2201_05413.DirectPreconditioning

import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Discrete Laplace–Beltrami Operators, Regular Cube Stencils, and Polynomial FEM Hierarchy

Formalization under standard Lean axioms of the discrete Laplace–Beltrami operators, lumped-mass
tetrahedral cotangent discretizations, 3D regular cube Dirichlet stencils and sparsity densities,
and simplicial Lagrange polynomial basis hierarchy from Sections 2.2 (Table 1) and 4.2 (Table 7)
of Galizia, Cammarasana, Clematis, and Patanè, *Evaluating Accuracy and Efficiency of HPC Solvers
for Sparse Linear Systems with Applications to PDEs* (`arXiv:2201.05413v1`,
`HPC-PDE-PAPER.tex`).

## Main declarations

- **Weighted Discrete Laplace–Beltrami Matrix and Cotangent Weights**: `meshLaplacian`,
  `sum_meshLaplacian_row`, `meshLaplacian_mulVec_const_eq_zero`, `isSymm_meshLaplacian_iff`,
  `dotProduct_neg_meshLaplacian_mulVec`, `posSemidef_neg_meshLaplacian`,
  `dotProduct_meshLaplacian_mulVec_nonpos`, `unitEdgeWeights`,
  `posSemidef_neg_meshLaplacian_unitEdge`, `not_posSemidef_meshLaplacian_unitEdge`,
  `cotangentEdgeWeight`, `cotangentEdgeWeight_nonneg`, `cotangentEdgeWeight_pos`.
- **Lumped-Mass Tetrahedral Star-Laplacian `B⁻¹ L`**: `lumpedInvStiffness_meshLaplacian_eq`,
  `isSymm_lumpedInvStiffness_meshLaplacian_iff`,
  `isSymm_lumpedInvStiffness_neg_meshLaplacian_iff`,
  `lumpedMassInner_lumpedInvStiffness_neg_meshLaplacian_symm`,
  `lumpedMassInner_self_lumpedInvStiffness_neg_meshLaplacian_nonneg`,
  `diagonal_sqrt_mul_lumpedInvStiffness_mul_diagonal_invSqrt`,
  `posSemidef_invSqrt_conj_neg_meshLaplacian`,
  `eigenvalue_nonneg_of_lumpedInvStiffness_neg_meshLaplacian`, `unequalVertexVolumes`,
  `unequalVertexVolumes_pos`,
  `exists_dotProduct_lumpedInvStiffness_neg_meshLaplacian_lt_zero`.
- **3D Regular Cube Dirichlet Stencils, Non-Zero Density, and Table 1 Benchmarks**:
  `cube3DInteriorLaplacian`, `isSymm_cube3DInteriorLaplacian`, `posDef_cube3DInteriorLaplacian`,
  `existsUnique_cube3DInteriorLaplacian_mulVec`, `isCube3DBoundary`, `areCube3DGridNeighbors`,
  `cube3DDirichletMatrix`, `isRowDiagDominant_cube3DDirichletMatrix`,
  `isUnit_cube3DDirichletMatrix`, `existsUnique_cube3DDirichletMatrix_mulVec`,
  `nnz_cube3DDirichletMatrix`, `cube1_table1_exact`, `cube2_table1_exact`, `cube3_table1_exact`,
  `nnzDensity`, `nnzPercentage`, `nnzDensity_nonneg`, `nnzDensity_le_one`,
  `nnzDensity_submatrix_id_perm`, `nnzDensity_blockJacobiPrecond_le`,
  `nnzPercentage_blockJacobiPrecond_le`, `nnzDensity_cube3DDirichletMatrix_le_seven_div`,
  `tendsto_nnzDensity_cube3DDirichletMatrix`.
- **Polynomial FEM Basis Hierarchy `P_1 ⊂ P_2 ⊂ P_3 ⊂ P_4`**:
  `card_principalLattice_strictMono`, `triangularLagrange_dof_p1_to_p4`,
  `tetrahedralLagrange_dof_p1_to_p4`, `globalTriangularLagrangeDof`,
  `globalTriangularLagrangeDof_single_triangle`, `globalTriangularLagrangeDof_mono`,
  `globalTriangularLagrangeDof_strictMono`, `table7_2d_lagrange_dof_exact`,
  `polyFunSubmodule_mono`, `polyFunSubmodule_strictMono`, `infDist_subspace_anti`,
  `norm_sub_galerkinProjector_le_mul_infDist_of_le`,
  `norm_sub_galerkinProjector_le_sqrt_mul_infDist_of_le`,
  `apply_sub_galerkinProjector_anti_subspace`,
  `dirichletEnergy_galerkinSolution_sub_of_le`,
  `dirichletEnergy_galerkinSolution_anti_subspace`.

## Source correspondence

- Section 2.2 (`HPC-PDE-PAPER.tex:108-153`) and Table 1 (`HPC-PDE-PAPER.tex:134-152`): weighted
  discrete Laplace–Beltrami operator, tetrahedral cotangent edge weights, lumped-mass tetrahedral
  operator `B⁻¹ L`, 3D regular cube interior Kronecker-sum and full Dirichlet-identity-row 7-point
  matrices (`Cube 1`–`Cube 3`), and matrix non-zero density percentage.
- Section 4.2 (`HPC-PDE-PAPER.tex:363-383`) and Table 7 (`HPC-PDE-PAPER.tex:366-380`):
  global 2D triangular Lagrange degree-of-freedom counts (`86425, 344697, 774817, 1376785`, matching
  the `Elem.` / matrix-size column of Table 7 for `V = 86425` vertices, `E = 258272` edges, and
  `F = 171848` triangles), local 2D triangular (`3, 6, 10, 15`) and 3D tetrahedral
  (`4, 10, 20, 35`) simplicial Lagrange DOF counts, nested polynomial function spaces,
  best-approximation distance monotonicity, Céa Galerkin error bound monotonicity, and symmetric
  Ritz–Galerkin Dirichlet energy monotonicity.

## Formalization Notes

Section 2.2 (lines 109–121) of `arXiv:2201.05413v1` involves two formalization notes regarding
operator signs and inner-product weighting:

1. **Sign convention on lines 111–121**: The displayed matrix on lines 111–119 sets `A(i, j) =
   w(i, j)` off the diagonal and `A(i, i) = -∑_k w(i, k)` on the diagonal (with `w(i, j) := 1` on
   regular grids, line 109), and line 121 describes this operator as positive semi-definite. Under
   positive edge weights, `meshLaplacian w` is negative semi-definite
   (`dotProduct_meshLaplacian_mulVec_nonpos` and `not_posSemidef_meshLaplacian_unitEdge`), whereas
   its negation `-meshLaplacian w` is positive semi-definite (`posSemidef_neg_meshLaplacian` and
   `posSemidef_neg_meshLaplacian_unitEdge`).
2. **`B`-weighted inner product for lumped-mass tetrahedral operators**: For irregular tetrahedral
   meshes with unequal incident vertex volumes `B = diag(b_i)`, the lumped-mass operator
   `B⁻¹ (-L)` is non-symmetric whenever an active edge connects vertices of distinct lumped
   volumes (`isSymm_lumpedInvStiffness_neg_meshLaplacian_iff`) and need not be positive
   semi-definite in the unweighted Euclidean inner product
   (`exists_dotProduct_lumpedInvStiffness_neg_meshLaplacian_lt_zero`). Instead, `B⁻¹ (-L)` is
   self-adjoint and positive semi-definite with respect to the `B`-weighted inner product
   `Matrix.lumpedMassInner` and is similar via `B^{1/2}` to the symmetric positive semi-definite
   matrix `B^{-1/2} (-L) B^{-1/2}`, ensuring nonnegative real eigenvalues
   (`lumpedMassInner_lumpedInvStiffness_neg_meshLaplacian_symm`,
   `lumpedMassInner_self_lumpedInvStiffness_neg_meshLaplacian_nonneg`,
   `diagonal_sqrt_mul_lumpedInvStiffness_mul_diagonal_invSqrt`, and
   `eigenvalue_nonneg_of_lumpedInvStiffness_neg_meshLaplacian`).
-/

public section

namespace Papers.arxiv_2201_05413

open Matrix
open scoped Kronecker

/-! ### 1. Weighted Discrete Laplace–Beltrami Matrix and Cotangent Tetrahedral Weights -/

section MeshLaplacian
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Weighted discrete Laplace–Beltrami matrix with off-diagonal edge weights `w i j` (`i ≠ j`) and
row-sum-zero diagonal `-∑ k ∈ Finset.univ.erase i, w i k`. -/
def meshLaplacian (w : I → I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, w i k else w i j

theorem meshLaplacian_def (w : I → I → ℝ) :
    meshLaplacian w =
      Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, w i k else w i j := by rfl

@[grind =] theorem meshLaplacian_apply (w : I → I → ℝ) (i j : I) :
    meshLaplacian w i j = if i = j then -∑ k ∈ Finset.univ.erase i, w i k else w i j := by rfl

@[simp, grind =] theorem meshLaplacian_apply_self (w : I → I → ℝ) (i : I) :
    meshLaplacian w i i = -∑ k ∈ Finset.univ.erase i, w i k := by
  rw [meshLaplacian_apply, ite_eq_left rfl]

@[simp, grind =] theorem meshLaplacian_apply_of_ne (w : I → I → ℝ) {i j : I} (hij : i ≠ j) :
    meshLaplacian w i j = w i j := by
  rw [meshLaplacian_apply, ite_eq_right hij]

/-- Every row of `meshLaplacian w` sums to zero. -/
theorem sum_meshLaplacian_row (w : I → I → ℝ) (i : I) : ∑ j : I, meshLaplacian w i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ meshLaplacian w i j) (Finset.mem_univ i),
    meshLaplacian_apply_self]
  have hoff : ∑ j ∈ Finset.univ.erase i, meshLaplacian w i j = ∑ j ∈ Finset.univ.erase i, w i j :=
    Finset.sum_congr rfl fun j hj ↦ meshLaplacian_apply_of_ne w (Finset.ne_of_mem_erase hj).symm
  rw [hoff, neg_add_cancel]

/-- Harmonic constant kernel property: `meshLaplacian w` annihilates every constant vector. -/
@[simp, grind =] theorem meshLaplacian_mulVec_const_eq_zero (w : I → I → ℝ) (c : ℝ) :
    meshLaplacian w *ᵥ Function.const I c = 0 := by
  ext i
  simp only [mulVec, dotProduct, Function.const_apply, ← Finset.sum_mul, sum_meshLaplacian_row,
    zero_mul, Pi.zero_apply]

/-- `meshLaplacian w` is symmetric if and only if the off-diagonal weights `w` are symmetric. -/
theorem isSymm_meshLaplacian_iff {w : I → I → ℝ} :
    (meshLaplacian w).IsSymm ↔ ∀ i j, i ≠ j → w i j = w j i := by
  refine ⟨fun h i j hij ↦ ?_, fun hw ↦ Matrix.IsSymm.ext fun i j ↦ ?_⟩
  · have hji := h.apply j i
    rwa [meshLaplacian_apply_of_ne w hij, meshLaplacian_apply_of_ne w (Ne.symm hij)] at hji
  · by_cases hij : i = j
    · subst hij; rfl
    · rw [meshLaplacian_apply_of_ne w hij, meshLaplacian_apply_of_ne w (Ne.symm hij), hw i j hij]

private lemma neg_meshLaplacian_mulVec_apply (w : I → I → ℝ) (u : I → ℝ) (i : I) :
    ((-meshLaplacian w) *ᵥ u) i = ∑ j ∈ Finset.univ.erase i, w i j * (u i - u j) := by
  rw [neg_mulVec, Pi.neg_apply, mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ meshLaplacian w i j * u j) (Finset.mem_univ i),
    meshLaplacian_apply_self]
  have hoff : ∑ j ∈ Finset.univ.erase i, meshLaplacian w i j * u j =
      ∑ j ∈ Finset.univ.erase i, w i j * u j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [meshLaplacian_apply_of_ne w (Finset.ne_of_mem_erase hj).symm]
  rw [hoff, neg_mul, neg_add_rev, neg_neg, Finset.sum_mul]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, add_comm, sub_eq_add_neg]

/-- Exact Dirichlet quadratic form identity for `-meshLaplacian w` under symmetric off-diagonal
weights: `u ⬝ᵥ ((-meshLaplacian w) *ᵥ u) = (1 / 2) * ∑ i, ∑ j ≠ i, w i j * (u i - u j)²`. -/
theorem dotProduct_neg_meshLaplacian_mulVec {w : I → I → ℝ}
    (hw : ∀ i j, i ≠ j → w i j = w j i) (u : I → ℝ) :
    dotProduct u ((-meshLaplacian w) *ᵥ u) =
      (1 / 2 : ℝ) * ∑ i : I, ∑ j ∈ Finset.univ.erase i, w i j * (u i - u j) ^ 2 := by
  let w₀ : I → I → ℝ := fun i j ↦ if i = j then 0 else w i j
  have hw₀_symm : ∀ i j : I, w₀ i j = w₀ j i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [w₀, ite_eq_right hij, ite_eq_right (Ne.symm hij), hw i j hij]
  have hlhs : dotProduct u ((-meshLaplacian w) *ᵥ u) =
      ∑ i : I, ∑ j : I, w₀ i j * (u i * (u i - u j)) := by
    rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_meshLaplacian_mulVec_apply, Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ w₀ i j * (u i * (u i - u j)))
        (Finset.mem_univ i)]
    simp only [w₀, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]; ring
  have hrhs : (∑ i : I, ∑ j ∈ Finset.univ.erase i, w i j * (u i - u j) ^ 2) =
      ∑ i : I, ∑ j : I, w₀ i j * (u i - u j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w₀ i j * (u i - u j) ^ 2) (Finset.mem_univ i)]
    simp only [w₀, ↓reduceIte, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
  have hswap : (∑ i : I, ∑ j : I, w₀ i j * (u i * (u i - u j))) =
      ∑ i : I, ∑ j : I, w₀ i j * (-(u j * (u i - u j))) := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hw₀_symm j i]; ring
  have hdouble : 2 * (∑ i : I, ∑ j : I, w₀ i j * (u i * (u i - u j))) =
      ∑ i : I, ∑ j : I, w₀ i j * (u i - u j) ^ 2 := by
    calc 2 * (∑ i : I, ∑ j : I, w₀ i j * (u i * (u i - u j)))
        = (∑ i : I, ∑ j : I, w₀ i j * (u i * (u i - u j))) +
            ∑ i : I, ∑ j : I, w₀ i j * (-(u j * (u i - u j))) := by rw [← hswap]; ring
      _ = ∑ i : I, ∑ j : I, w₀ i j * (u i - u j) ^ 2 := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, hrhs, ← hdouble]; ring

/-- When off-diagonal edge weights are symmetric and nonnegative, `-meshLaplacian w` is symmetric
positive semi-definite. -/
theorem posSemidef_neg_meshLaplacian {w : I → I → ℝ}
    (hw_symm : ∀ i j, i ≠ j → w i j = w j i) (hw_nonneg : ∀ i j, i ≠ j → 0 ≤ w i j) :
    (-meshLaplacian w).PosSemidef := by
  have hHerm : (-meshLaplacian w).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_meshLaplacian_iff.mpr hw_symm).neg
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u ↦ ?_
  rw [star_trivial, dotProduct_neg_meshLaplacian_mulVec hw_symm u]
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hw_nonneg i j (Finset.ne_of_mem_erase hj).symm) (sq_nonneg _)

/-- Under symmetric nonnegative off-diagonal weights, `meshLaplacian w` is negative semi-definite:
`u ⬝ᵥ (meshLaplacian w *ᵥ u) ≤ 0` for every `u : I → ℝ`. -/
theorem dotProduct_meshLaplacian_mulVec_nonpos {w : I → I → ℝ}
    (hw_symm : ∀ i j, i ≠ j → w i j = w j i) (hw_nonneg : ∀ i j, i ≠ j → 0 ≤ w i j)
    (u : I → ℝ) : dotProduct u (meshLaplacian w *ᵥ u) ≤ 0 := by
  have hnonneg := (posSemidef_neg_meshLaplacian hw_symm hw_nonneg).dotProduct_mulVec_nonneg u
  rw [star_trivial, neg_mulVec, dotProduct_neg] at hnonneg; linarith

end MeshLaplacian

section UnitEdgeAndCotangent

/-- Regular 2-vertex unit-edge weight `w(i, j) = 1` for `i ≠ j` and `0` on the diagonal. -/
def unitEdgeWeights (i j : Fin 2) : ℝ := if i = j then 0 else 1

theorem unitEdgeWeights_def (i j : Fin 2) : unitEdgeWeights i j = if i = j then 0 else 1 := by rfl

@[simp, grind =] theorem unitEdgeWeights_apply (i j : Fin 2) :
    unitEdgeWeights i j = if i = j then 0 else 1 := by rfl

/-- The negated unit-edge Laplacian `-meshLaplacian unitEdgeWeights` on `Fin 2` is positive
semi-definite. -/
theorem posSemidef_neg_meshLaplacian_unitEdge : (-meshLaplacian unitEdgeWeights).PosSemidef :=
  posSemidef_neg_meshLaplacian (fun i j hij ↦ by simp [unitEdgeWeights_apply, hij, Ne.symm hij])
    (fun i j hij ↦ by simp [unitEdgeWeights_apply, hij])

/-- Sign-convention witness: `meshLaplacian unitEdgeWeights` on `Fin 2` (with positive unit edge
weight `1` off the diagonal and `-1` on the diagonal) is not positive semi-definite. -/
theorem not_posSemidef_meshLaplacian_unitEdge : ¬ (meshLaplacian unitEdgeWeights).PosSemidef := by
  intro hpsd
  have h0 := hpsd.dotProduct_mulVec_nonneg ![1, 0]
  have hval : dotProduct (star (![1, 0] : Fin 2 → ℝ))
      (meshLaplacian unitEdgeWeights *ᵥ ![1, 0]) = -1 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, meshLaplacian_apply]
  linarith

/-- Tetrahedral cotangent edge weight `(1 / 6) * ∑ k, edgeLen k * Real.cot (dihedralAngle k)`
summed over the `m` tetrahedra incident to a mesh edge. -/
noncomputable def cotangentEdgeWeight {m : ℕ} (edgeLen dihedralAngle : Fin m → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ k : Fin m, edgeLen k * Real.cot (dihedralAngle k)

theorem cotangentEdgeWeight_def {m : ℕ} (edgeLen dihedralAngle : Fin m → ℝ) :
    cotangentEdgeWeight edgeLen dihedralAngle =
      (1 / 6 : ℝ) * ∑ k : Fin m, edgeLen k * Real.cot (dihedralAngle k) := by rfl

/-- Nonnegativity of `cotangentEdgeWeight` when all edge lengths are nonnegative and all opposite
dihedral angles lie in `(0, π / 2]`. -/
theorem cotangentEdgeWeight_nonneg {m : ℕ} {edgeLen dihedralAngle : Fin m → ℝ}
    (hlen : ∀ k, 0 ≤ edgeLen k) (hpos : ∀ k, 0 < dihedralAngle k)
    (hle : ∀ k, dihedralAngle k ≤ Real.pi / 2) :
    0 ≤ cotangentEdgeWeight edgeLen dihedralAngle := by
  rw [cotangentEdgeWeight_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlen k) ?_)
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hpos k], hle k⟩)
    (Real.sin_pos_of_pos_of_lt_pi (hpos k) (by linarith [Real.pi_pos, hle k])).le

/-- Strict positivity of `cotangentEdgeWeight` on a nonempty edge star (`0 < m`) with strictly
positive edge lengths and acute dihedral angles in `(0, π / 2)`. -/
theorem cotangentEdgeWeight_pos {m : ℕ} (hm : 0 < m) {edgeLen dihedralAngle : Fin m → ℝ}
    (hlen : ∀ k, 0 < edgeLen k) (hpos : ∀ k, 0 < dihedralAngle k)
    (hlt : ∀ k, dihedralAngle k < Real.pi / 2) :
    0 < cotangentEdgeWeight edgeLen dihedralAngle := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [cotangentEdgeWeight_def]
  refine mul_pos (by positivity)
    (Finset.sum_pos (fun k _ ↦ mul_pos (hlen k) ?_) Finset.univ_nonempty)
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hpos k], hlt k⟩)
    (Real.sin_pos_of_pos_of_lt_pi (hpos k) (by linarith [Real.pi_pos, hlt k]))

end UnitEdgeAndCotangent

/-! ### 2. Lumped-Mass Tetrahedral Star-Laplacian `A := B⁻¹ L` -/

section LumpedStarLaplacian
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Unification of the lumped-mass star-Laplacian `B⁻¹ L` with a row-rescaled `meshLaplacian`. -/
theorem lumpedInvStiffness_meshLaplacian_eq (b : I → ℝ) (w : I → I → ℝ) :
    Matrix.lumpedInvStiffness b (meshLaplacian w) =
      meshLaplacian (fun i j ↦ (b i)⁻¹ * w i j) := by
  ext i j; rw [Matrix.lumpedInvStiffness_apply]
  by_cases hij : i = j
  · subst hij; rw [meshLaplacian_apply_self, meshLaplacian_apply_self, mul_neg, Finset.mul_sum]
  · rw [meshLaplacian_apply_of_ne _ hij, meshLaplacian_apply_of_ne _ hij]

/-- For strictly positive vertex volumes `b` and symmetric off-diagonal weights `w`, the
lumped-mass Laplacian `Matrix.lumpedInvStiffness b (meshLaplacian w)` is symmetric in the
unweighted sense if and only if every active edge `w i j ≠ 0` (`i ≠ j`) connects vertices of
equal volume `b i = b j`. -/
theorem isSymm_lumpedInvStiffness_meshLaplacian_iff {b : I → ℝ} (hb : ∀ i, 0 < b i)
    {w : I → I → ℝ} (hw : ∀ i j, i ≠ j → w i j = w j i) :
    (Matrix.lumpedInvStiffness b (meshLaplacian w)).IsSymm ↔
      ∀ i j, i ≠ j → w i j ≠ 0 → b i = b j := by
  rw [lumpedInvStiffness_meshLaplacian_eq, isSymm_meshLaplacian_iff]
  refine ⟨fun h i j hij hwij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have heq := h i j hij; rw [← hw i j hij] at heq
    have _ := (hb i).ne'; have _ := (hb j).ne'
    exact inv_inj.mp (mul_right_cancel₀ hwij heq)
  · rw [← hw i j hij]
    by_cases hwij : w i j = 0 <;> [rw [hwij, mul_zero, mul_zero]; rw [h i j hij hwij]]

omit [Fintype I] [DecidableEq I] in
private lemma lumpedInvStiffness_neg (b : I → ℝ) (K : Matrix I I ℝ) :
    Matrix.lumpedInvStiffness b (-K) = -Matrix.lumpedInvStiffness b K := by
  ext i j; simp [Matrix.lumpedInvStiffness_apply]

/-- Symmetry criterion for the negated lumped-mass Laplacian
`Matrix.lumpedInvStiffness b (-meshLaplacian w)`. -/
theorem isSymm_lumpedInvStiffness_neg_meshLaplacian_iff {b : I → ℝ} (hb : ∀ i, 0 < b i)
    {w : I → I → ℝ} (hw : ∀ i j, i ≠ j → w i j = w j i) :
    (Matrix.lumpedInvStiffness b (-meshLaplacian w)).IsSymm ↔
      ∀ i j, i ≠ j → w i j ≠ 0 → b i = b j := by
  rw [lumpedInvStiffness_neg, Matrix.isSymm_neg_iff,
    isSymm_lumpedInvStiffness_meshLaplacian_iff hb hw]

/-- `B`-weighted self-adjointness: for positive vertex volumes `b` and symmetric off-diagonal
weights `w`, `Matrix.lumpedInvStiffness b (-meshLaplacian w)` is self-adjoint with respect to
`Matrix.lumpedMassInner b`. -/
theorem lumpedMassInner_lumpedInvStiffness_neg_meshLaplacian_symm {b : I → ℝ} (hb : ∀ i, 0 < b i)
    {w : I → I → ℝ} (hw : ∀ i j, i ≠ j → w i j = w j i) (u v : I → ℝ) :
    Matrix.lumpedMassInner b u (Matrix.lumpedInvStiffness b (-meshLaplacian w) *ᵥ v) =
      Matrix.lumpedMassInner b (Matrix.lumpedInvStiffness b (-meshLaplacian w) *ᵥ u) v := by
  have hb_ne : ∀ i, b i ≠ 0 := fun i ↦ (hb i).ne'
  have hsymm : (-meshLaplacian w).IsSymm := (isSymm_meshLaplacian_iff.mpr hw).neg
  rw [Matrix.lumpedMassInner_lumpedInvStiffness_mulVec hb_ne, Matrix.lumpedMassInner_comm b _ v,
    Matrix.lumpedMassInner_lumpedInvStiffness_mulVec hb_ne, hsymm.dotProduct_mulVec_comm,
    dotProduct_comm]

/-- `B`-weighted positive semi-definiteness: for positive vertex volumes `b` and symmetric
nonnegative off-diagonal weights `w`, the `B`-weighted quadratic form of
`Matrix.lumpedInvStiffness b (-meshLaplacian w)` is nonnegative. -/
theorem lumpedMassInner_self_lumpedInvStiffness_neg_meshLaplacian_nonneg {b : I → ℝ}
    (hb : ∀ i, 0 < b i) {w : I → I → ℝ} (hw_symm : ∀ i j, i ≠ j → w i j = w j i)
    (hw_nonneg : ∀ i j, i ≠ j → 0 ≤ w i j) (u : I → ℝ) :
    0 ≤ Matrix.lumpedMassInner b u (Matrix.lumpedInvStiffness b (-meshLaplacian w) *ᵥ u) := by
  rw [Matrix.lumpedMassInner_lumpedInvStiffness_mulVec (fun i ↦ (hb i).ne')]
  simpa using (posSemidef_neg_meshLaplacian hw_symm hw_nonneg).dotProduct_mulVec_nonneg u

/-- Spectral similarity identity conjugating `Matrix.lumpedInvStiffness b (-meshLaplacian w)` by
`B^{1/2}` into the congruent operator `B^{-1/2} (-meshLaplacian w) B^{-1/2}`. -/
theorem diagonal_sqrt_mul_lumpedInvStiffness_mul_diagonal_invSqrt {b : I → ℝ}
    (hb : ∀ i, 0 < b i) (w : I → I → ℝ) :
    Matrix.diagonal (fun i ↦ Real.sqrt (b i)) *
        Matrix.lumpedInvStiffness b (-meshLaplacian w) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (b i))⁻¹) =
      Matrix.diagonal (fun i ↦ (Real.sqrt (b i))⁻¹) * (-meshLaplacian w) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (b i))⁻¹) := by
  rw [Matrix.lumpedInvStiffness_eq_diagonal_inv_mul,
    ← Matrix.mul_assoc (Matrix.diagonal fun i ↦ Real.sqrt (b i)), Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i ↦ Real.sqrt (b i) * (b i)⁻¹) = fun i ↦ (Real.sqrt (b i))⁻¹ := by
    ext i; nth_rw 2 [← Real.mul_self_sqrt (hb i).le]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hb i)).ne', one_mul]
  rw [hdiag]

/-- The symmetrically scaled Laplacian `B^{-1/2} (-meshLaplacian w) B^{-1/2}` is symmetric positive
semi-definite whenever off-diagonal weights `w` are symmetric and nonnegative. -/
theorem posSemidef_invSqrt_conj_neg_meshLaplacian (b : I → ℝ) {w : I → I → ℝ}
    (hw_symm : ∀ i j, i ≠ j → w i j = w j i) (hw_nonneg : ∀ i j, i ≠ j → 0 ≤ w i j) :
    (Matrix.diagonal (fun i ↦ (Real.sqrt (b i))⁻¹) * (-meshLaplacian w) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (b i))⁻¹)).PosSemidef := by
  have hD : (Matrix.diagonal fun i ↦ (Real.sqrt (b i))⁻¹)ᴴ =
      Matrix.diagonal fun i ↦ (Real.sqrt (b i))⁻¹ := by rw [Matrix.diagonal_conjTranspose]; rfl
  simpa only [hD] using
    (posSemidef_neg_meshLaplacian hw_symm hw_nonneg).conjTranspose_mul_mul_same
      (Matrix.diagonal fun i ↦ (Real.sqrt (b i))⁻¹)

/-- Every real eigenvalue `μ` of `Matrix.lumpedInvStiffness b (-meshLaplacian w)` for positive
vertex volumes `b` and symmetric nonnegative weights `w` satisfies `0 ≤ μ`. -/
theorem eigenvalue_nonneg_of_lumpedInvStiffness_neg_meshLaplacian {b : I → ℝ}
    (hb : ∀ i, 0 < b i) {w : I → I → ℝ} (hw_symm : ∀ i j, i ≠ j → w i j = w j i)
    (hw_nonneg : ∀ i j, i ≠ j → 0 ≤ w i j) {v : I → ℝ} (hv : v ≠ 0) {μ : ℝ}
    (heig : Matrix.lumpedInvStiffness b (-meshLaplacian w) *ᵥ v = μ • v) : 0 ≤ μ := by
  have hquad :=
    lumpedMassInner_self_lumpedInvStiffness_neg_meshLaplacian_nonneg hb hw_symm hw_nonneg v
  rw [heig, Matrix.lumpedMassInner_smul_right] at hquad
  have hv_pos : 0 < Matrix.lumpedMassInner b v v :=
    lt_of_le_of_ne (Matrix.lumpedMassInner_self_nonneg (fun i ↦ (hb i).le) v)
      (Ne.symm ((Matrix.lumpedMassInner_self_eq_zero_iff hb).not.mpr hv))
  exact nonneg_of_mul_nonneg_left hquad hv_pos

end LumpedStarLaplacian

section UnequalVolumeCounterexample

/-- Strictly positive unequal vertex volumes `![1, 4]` on `Fin 2` modeling an irregular mesh edge
whose endpoints have distinct incident tetrahedral volumes. -/
def unequalVertexVolumes : Fin 2 → ℝ := ![1, 4]

theorem unequalVertexVolumes_def : unequalVertexVolumes = ![1, 4] := by rfl

/-- Both vertex volumes in `unequalVertexVolumes` are strictly positive. -/
theorem unequalVertexVolumes_pos (i : Fin 2) : 0 < unequalVertexVolumes i := by
  fin_cases i <;> norm_num [unequalVertexVolumes]

/-- Counterexample to unweighted Euclidean positive semi-definiteness of `B⁻¹ (-L)`: for
`unequalVertexVolumes = ![1, 4]` and `unitEdgeWeights`, the Euclidean Rayleigh pairing at `![1, 2]`
equals `-1 / 2 < 0` (so `B⁻¹ (-L)` is not Euclidean `PosSemidef`), whereas the `B`-weighted
pairing `Matrix.lumpedMassInner` at `![1, 2]` equals `1 > 0`. -/
theorem exists_dotProduct_lumpedInvStiffness_neg_meshLaplacian_lt_zero :
    dotProduct (![1, 2] : Fin 2 → ℝ)
        (Matrix.lumpedInvStiffness unequalVertexVolumes (-meshLaplacian unitEdgeWeights) *ᵥ
          ![1, 2]) = -1 / 2 ∧
      Matrix.lumpedMassInner unequalVertexVolumes (![1, 2] : Fin 2 → ℝ)
        (Matrix.lumpedInvStiffness unequalVertexVolumes (-meshLaplacian unitEdgeWeights) *ᵥ
          ![1, 2]) = 1 ∧
      ¬ (Matrix.lumpedInvStiffness unequalVertexVolumes
          (-meshLaplacian unitEdgeWeights)).PosSemidef := by
  have hdot : dotProduct (![1, 2] : Fin 2 → ℝ)
      (Matrix.lumpedInvStiffness unequalVertexVolumes (-meshLaplacian unitEdgeWeights) *ᵥ
        ![1, 2]) = -1 / 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, unequalVertexVolumes, meshLaplacian_apply]; norm_num
  have hlumped : Matrix.lumpedMassInner unequalVertexVolumes (![1, 2] : Fin 2 → ℝ)
      (Matrix.lumpedInvStiffness unequalVertexVolumes (-meshLaplacian unitEdgeWeights) *ᵥ
        ![1, 2]) = 1 := by
    rw [Matrix.lumpedMassInner_def]
    simp [mulVec, dotProduct, Fin.sum_univ_two, unequalVertexVolumes, meshLaplacian_apply]; norm_num
  refine ⟨hdot, hlumped, fun hpsd ↦ ?_⟩
  have hnonneg := hpsd.dotProduct_mulVec_nonneg ![1, 2]
  rw [star_trivial, hdot] at hnonneg; linarith

end UnequalVolumeCounterexample

/-! ### 3. 3D Regular Cube Dirichlet Stencils, Non-Zero Density, and Table 1 Benchmarks -/

section Cube3DInterior

private lemma posDef_kroneckerSum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.kroneckerSum A B).PosDef := by
  rw [Matrix.kroneckerSum_def, ← Matrix.submatrix_swap_kronecker (1 : Matrix β β ℝ) A]
  exact (hA.one_kronecker.submatrix Prod.swap_injective).add hB.one_kronecker

/-- Unscaled 3D interior finite-difference Dirichlet Laplacian `T_m ⊕ T_m ⊕ T_m` on an
`m × m × m` interior Cartesian grid `(Fin m × Fin m) × Fin m`. -/
def cube3DInteriorLaplacian (m : ℕ) :
    Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ :=
  Matrix.kroneckerSum3 (Matrix.poissonTridiag m) (Matrix.poissonTridiag m) (Matrix.poissonTridiag m)

theorem cube3DInteriorLaplacian_def (m : ℕ) :
    cube3DInteriorLaplacian m =
      Matrix.kroneckerSum3 (Matrix.poissonTridiag m) (Matrix.poissonTridiag m)
        (Matrix.poissonTridiag m) := by rfl

/-- `cube3DInteriorLaplacian m` is symmetric for every `m : ℕ`. -/
theorem isSymm_cube3DInteriorLaplacian (m : ℕ) : (cube3DInteriorLaplacian m).IsSymm :=
  (Matrix.isSymm_poissonTridiag m).kroneckerSum3 (Matrix.isSymm_poissonTridiag m)
    (Matrix.isSymm_poissonTridiag m)

/-- `cube3DInteriorLaplacian m` is symmetric positive definite for every `m : ℕ`. -/
theorem posDef_cube3DInteriorLaplacian (m : ℕ) : (cube3DInteriorLaplacian m).PosDef := by
  rw [cube3DInteriorLaplacian_def, Matrix.kroneckerSum3_def]
  exact posDef_kroneckerSum
    (posDef_kroneckerSum (Matrix.posDef_poissonTridiag m) (Matrix.posDef_poissonTridiag m))
    (Matrix.posDef_poissonTridiag m)

private lemma existsUnique_mulVec_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : IsUnit A) (b : α → ℝ) : ∃! u : α → ℝ, A *ᵥ u = b :=
  Function.Bijective.existsUnique
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hA, Matrix.mulVec_surjective_iff_isUnit.mpr hA⟩ b

/-- Unique solvability of the 3D interior Dirichlet Poisson system
`cube3DInteriorLaplacian m *ᵥ u = b`. -/
theorem existsUnique_cube3DInteriorLaplacian_mulVec (m : ℕ)
    (b : (Fin m × Fin m) × Fin m → ℝ) :
    ∃! u : (Fin m × Fin m) × Fin m → ℝ, cube3DInteriorLaplacian m *ᵥ u = b :=
  existsUnique_mulVec_of_isUnit (posDef_cube3DInteriorLaplacian m).isUnit b

end Cube3DInterior

section Cube3DDirichletFull

/-- Boundary node predicate on the `k × k × k` Cartesian grid `(Fin k × Fin k) × Fin k`: a node
lies on the boundary when at least one coordinate equals `0` or `k - 1` (`c + 1 = k`). -/
def isCube3DBoundary {k : ℕ} (p : (Fin k × Fin k) × Fin k) : Prop :=
  p.1.1.1 = 0 ∨ p.1.1.1 + 1 = k ∨ p.1.2.1 = 0 ∨ p.1.2.1 + 1 = k ∨ p.2.1 = 0 ∨ p.2.1 + 1 = k

theorem isCube3DBoundary_def {k : ℕ} (p : (Fin k × Fin k) × Fin k) :
    isCube3DBoundary p ↔
      p.1.1.1 = 0 ∨ p.1.1.1 + 1 = k ∨ p.1.2.1 = 0 ∨ p.1.2.1 + 1 = k ∨
        p.2.1 = 0 ∨ p.2.1 + 1 = k := by exact Iff.rfl

@[simp, grind =] theorem isCube3DBoundary_iff {k : ℕ} {p : (Fin k × Fin k) × Fin k} :
    isCube3DBoundary p ↔
      p.1.1.1 = 0 ∨ p.1.1.1 + 1 = k ∨ p.1.2.1 = 0 ∨ p.1.2.1 + 1 = k ∨
        p.2.1 = 0 ∨ p.2.1 + 1 = k := by exact Iff.rfl

/-- Computable decidability of `isCube3DBoundary`. -/
instance instDecidableIsCube3DBoundary {k : ℕ} (p : (Fin k × Fin k) × Fin k) :
    Decidable (isCube3DBoundary p) := decidable_of_iff _ isCube3DBoundary_iff.symm

/-- Six-point Cartesian grid neighbor relation on `(Fin k × Fin k) × Fin k`: two nodes are grid
neighbors when two coordinates coincide and the remaining coordinate differs by `1`. -/
def areCube3DGridNeighbors {k : ℕ} (p q : (Fin k × Fin k) × Fin k) : Prop :=
  ((p.1.1.1 + 1 = q.1.1.1 ∨ q.1.1.1 + 1 = p.1.1.1) ∧ p.1.2 = q.1.2 ∧ p.2 = q.2) ∨
    (p.1.1 = q.1.1 ∧ (p.1.2.1 + 1 = q.1.2.1 ∨ q.1.2.1 + 1 = p.1.2.1) ∧ p.2 = q.2) ∨
    (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1))

theorem areCube3DGridNeighbors_def {k : ℕ} (p q : (Fin k × Fin k) × Fin k) :
    areCube3DGridNeighbors p q ↔
      ((p.1.1.1 + 1 = q.1.1.1 ∨ q.1.1.1 + 1 = p.1.1.1) ∧ p.1.2 = q.1.2 ∧ p.2 = q.2) ∨
        (p.1.1 = q.1.1 ∧ (p.1.2.1 + 1 = q.1.2.1 ∨ q.1.2.1 + 1 = p.1.2.1) ∧ p.2 = q.2) ∨
        (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) := by
  exact Iff.rfl

@[simp, grind =] theorem areCube3DGridNeighbors_iff {k : ℕ} {p q : (Fin k × Fin k) × Fin k} :
    areCube3DGridNeighbors p q ↔
      ((p.1.1.1 + 1 = q.1.1.1 ∨ q.1.1.1 + 1 = p.1.1.1) ∧ p.1.2 = q.1.2 ∧ p.2 = q.2) ∨
        (p.1.1 = q.1.1 ∧ (p.1.2.1 + 1 = q.1.2.1 ∨ q.1.2.1 + 1 = p.1.2.1) ∧ p.2 = q.2) ∨
        (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) := by
  exact Iff.rfl

/-- Computable decidability of `areCube3DGridNeighbors`. -/
instance instDecidableAreCube3DGridNeighbors {k : ℕ} (p q : (Fin k × Fin k) × Fin k) :
    Decidable (areCube3DGridNeighbors p q) := decidable_of_iff _ areCube3DGridNeighbors_iff.symm

private lemma not_areCube3DGridNeighbors_self {k : ℕ} (p : (Fin k × Fin k) × Fin k) :
    ¬ areCube3DGridNeighbors p p := by rw [areCube3DGridNeighbors_iff]; omega

/-- Full `(k × k × k)` regular-grid 7-point Dirichlet matrix with identity rows on boundary nodes
(`isCube3DBoundary p`) and the 7-point discrete Laplace stencil (`6` on the diagonal, `-1` on the
6 Cartesian neighbors) on interior nodes (`¬ isCube3DBoundary p`). -/
def cube3DDirichletMatrix (k : ℕ) :
    Matrix ((Fin k × Fin k) × Fin k) ((Fin k × Fin k) × Fin k) ℝ :=
  Matrix.of fun p q ↦
    if isCube3DBoundary p then (if p = q then 1 else 0)
    else if p = q then 6 else if areCube3DGridNeighbors p q then -1 else 0

theorem cube3DDirichletMatrix_def (k : ℕ) :
    cube3DDirichletMatrix k = Matrix.of fun p q ↦
      if isCube3DBoundary p then (if p = q then 1 else 0)
      else if p = q then 6 else if areCube3DGridNeighbors p q then -1 else 0 := by rfl

@[simp, grind =] theorem cube3DDirichletMatrix_apply (k : ℕ) (p q : (Fin k × Fin k) × Fin k) :
    cube3DDirichletMatrix k p q =
      if isCube3DBoundary p then (if p = q then 1 else 0)
      else if p = q then 6 else if areCube3DGridNeighbors p q then -1 else 0 := by rfl

private lemma cube3DDirichletMatrix_apply_of_boundary {k : ℕ} {p : (Fin k × Fin k) × Fin k}
    (hp : isCube3DBoundary p) (q : (Fin k × Fin k) × Fin k) :
    cube3DDirichletMatrix k p q = if p = q then 1 else 0 := by
  rw [cube3DDirichletMatrix_apply, ite_eq_left hp]

private lemma cube3DDirichletMatrix_apply_of_not_boundary {k : ℕ} {p : (Fin k × Fin k) × Fin k}
    (hp : ¬ isCube3DBoundary p) (q : (Fin k × Fin k) × Fin k) :
    cube3DDirichletMatrix k p q =
      if p = q then 6 else if areCube3DGridNeighbors p q then -1 else 0 := by
  rw [cube3DDirichletMatrix_apply, ite_eq_right hp]

private lemma card_filter_areCube3DGridNeighbors_of_not_boundary {k : ℕ}
    {p : (Fin k × Fin k) × Fin k} (hp : ¬ isCube3DBoundary p) :
    (Finset.univ.filter (areCube3DGridNeighbors p)).card = 6 := by
  rw [isCube3DBoundary_iff] at hp; push Not at hp
  rcases hp with ⟨hx0, hxk, hy0, hyk, hz0, hzk⟩
  have hxl := p.1.1.isLt; have hyl := p.1.2.isLt; have hzl := p.2.isLt
  let nbr : Fin 6 → (Fin k × Fin k) × Fin k := fun r ↦
    match r with
    | ⟨0, _⟩ => ((⟨p.1.1.1 - 1, by omega⟩, p.1.2), p.2)
    | ⟨1, _⟩ => ((⟨p.1.1.1 + 1, by omega⟩, p.1.2), p.2)
    | ⟨2, _⟩ => ((p.1.1, ⟨p.1.2.1 - 1, by omega⟩), p.2)
    | ⟨3, _⟩ => ((p.1.1, ⟨p.1.2.1 + 1, by omega⟩), p.2)
    | ⟨4, _⟩ => ((p.1.1, p.1.2), ⟨p.2.1 - 1, by omega⟩)
    | ⟨5, _⟩ => ((p.1.1, p.1.2), ⟨p.2.1 + 1, by omega⟩)
  have hinj : Function.Injective nbr := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [nbr, Prod.ext_iff, Fin.ext_iff] at hab ⊢ <;> omega
  have hset : Finset.univ.filter (areCube3DGridNeighbors p) = Finset.univ.image nbr := by
    ext ⟨⟨qx, qy⟩, qz⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      areCube3DGridNeighbors_iff]
    refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · rcases h with ⟨hx, rfl, rfl⟩ | ⟨rfl, hy, rfl⟩ | ⟨rfl, rfl, hz⟩
      · rcases hx with hxp | hxm
        · refine ⟨1, ?_⟩; simp [nbr, Prod.ext_iff, Fin.ext_iff]; omega
        · refine ⟨0, ?_⟩; simp [nbr, Prod.ext_iff, Fin.ext_iff]; omega
      · rcases hy with hyp | hym
        · refine ⟨3, ?_⟩; simp [nbr, Prod.ext_iff, Fin.ext_iff]; omega
        · refine ⟨2, ?_⟩; simp [nbr, Prod.ext_iff, Fin.ext_iff]; omega
      · rcases hz with hzp | hzm
        · refine ⟨5, ?_⟩; simp [nbr, Prod.ext_iff, Fin.ext_iff]; omega
        · refine ⟨4, ?_⟩; simp [nbr, Prod.ext_iff, Fin.ext_iff]; omega
    · fin_cases r <;> simp [nbr, Prod.ext_iff, Fin.ext_iff] at hr <;> omega
  rw [hset, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]

private lemma offDiagRowSum_cube3DDirichletMatrix_of_boundary {k : ℕ}
    {p : (Fin k × Fin k) × Fin k} (hp : isCube3DBoundary p) :
    (cube3DDirichletMatrix k).offDiagRowSum p = 0 := by
  rw [Matrix.offDiagRowSum_def]
  exact Finset.sum_eq_zero fun q hq ↦ by
    rw [cube3DDirichletMatrix_apply_of_boundary hp, ite_eq_right (Finset.ne_of_mem_erase hq).symm,
      norm_zero]

private lemma offDiagRowSum_cube3DDirichletMatrix_of_not_boundary {k : ℕ}
    {p : (Fin k × Fin k) × Fin k} (hp : ¬ isCube3DBoundary p) :
    (cube3DDirichletMatrix k).offDiagRowSum p = 6 := by
  rw [Matrix.offDiagRowSum_def]
  have hsum_erase : (∑ q ∈ Finset.univ.erase p, ‖cube3DDirichletMatrix k p q‖) =
      ∑ q : (Fin k × Fin k) × Fin k, if areCube3DGridNeighbors p q then (1 : ℝ) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun q ↦ if areCube3DGridNeighbors p q then (1 : ℝ) else 0) (Finset.mem_univ p),
      ite_eq_right (not_areCube3DGridNeighbors_self p), zero_add]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [cube3DDirichletMatrix_apply_of_not_boundary hp,
      ite_eq_right (Finset.ne_of_mem_erase hq).symm]
    by_cases hnbr : areCube3DGridNeighbors p q
    · rw [ite_eq_left hnbr, ite_eq_left hnbr]; norm_num
    · rw [ite_eq_right hnbr, ite_eq_right hnbr]; norm_num
  rw [hsum_erase, Finset.sum_boole, card_filter_areCube3DGridNeighbors_of_not_boundary hp]; norm_num

/-- Every row of `cube3DDirichletMatrix k` is weakly diagonally dominant (strictly on boundary
rows with margin `1`, and balanced `6 = 6` on interior rows). -/
theorem isRowDiagDominant_cube3DDirichletMatrix (k : ℕ) :
    (cube3DDirichletMatrix k).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]; intro p
  by_cases hp : isCube3DBoundary p
  · rw [offDiagRowSum_cube3DDirichletMatrix_of_boundary hp,
      cube3DDirichletMatrix_apply_of_boundary hp, ite_eq_left rfl]; norm_num
  · rw [offDiagRowSum_cube3DDirichletMatrix_of_not_boundary hp,
      cube3DDirichletMatrix_apply_of_not_boundary hp, ite_eq_left rfl]; norm_num

/-- Nonsingularity of the full 3D Dirichlet matrix `cube3DDirichletMatrix k` for every `k : ℕ`,
established via Taussky directed reachability from interior nodes along decreasing first
coordinate to the strictly dominant `x = 0` boundary face. -/
theorem isUnit_cube3DDirichletMatrix (k : ℕ) : IsUnit (cube3DDirichletMatrix k) := by
  refine Matrix.isUnit_of_isRowDiagDominant_of_reachable
    (isRowDiagDominant_cube3DDirichletMatrix k) fun p ↦ ?_
  suffices h : ∀ n : ℕ, ∀ q : (Fin k × Fin k) × Fin k, q.1.1.1 = n →
      ∃ r : (Fin k × Fin k) × Fin k,
        Relation.ReflTransGen (cube3DDirichletMatrix k).OffDiagAdj q r ∧
          (cube3DDirichletMatrix k).offDiagRowSum r < ‖cube3DDirichletMatrix k r r‖ from
    h p.1.1.1 p rfl
  intro n; induction n with
  | zero =>
    intro q hq0
    have hqb : isCube3DBoundary q := isCube3DBoundary_iff.mpr (Or.inl hq0)
    refine ⟨q, Relation.ReflTransGen.refl, ?_⟩
    rw [offDiagRowSum_cube3DDirichletMatrix_of_boundary hqb,
      cube3DDirichletMatrix_apply_of_boundary hqb, ite_eq_left rfl]; norm_num
  | succ m ih =>
    intro q hqm
    by_cases hqb : isCube3DBoundary q
    · refine ⟨q, Relation.ReflTransGen.refl, ?_⟩
      rw [offDiagRowSum_cube3DDirichletMatrix_of_boundary hqb,
        cube3DDirichletMatrix_apply_of_boundary hqb, ite_eq_left rfl]; norm_num
    · have hql : q.1.1.1 < k := q.1.1.isLt
      let q' : (Fin k × Fin k) × Fin k := ((⟨m, by omega⟩, q.1.2), q.2)
      have hne : q ≠ q' := fun h ↦ by
        have hv : q.1.1.1 = m := congrArg (fun x : (Fin k × Fin k) × Fin k ↦ x.1.1.1) h; omega
      have hnbr : areCube3DGridNeighbors q q' :=
        areCube3DGridNeighbors_iff.mpr (Or.inl ⟨Or.inr (by dsimp [q']; omega), rfl, rfl⟩)
      have hadj : (cube3DDirichletMatrix k).OffDiagAdj q q' := by
        rw [Matrix.offDiagAdj_iff]; refine ⟨hne, ?_⟩
        rw [cube3DDirichletMatrix_apply_of_not_boundary hqb, ite_eq_right hne, ite_eq_left hnbr]
        norm_num
      obtain ⟨r, hpath, hstrict⟩ := ih q' rfl
      exact ⟨r, Relation.ReflTransGen.head hadj hpath, hstrict⟩

/-- Unique solvability of the full 3D regular-grid Dirichlet system
`cube3DDirichletMatrix k *ᵥ u = b`. -/
theorem existsUnique_cube3DDirichletMatrix_mulVec (k : ℕ) (b : (Fin k × Fin k) × Fin k → ℝ) :
    ∃! u : (Fin k × Fin k) × Fin k → ℝ, cube3DDirichletMatrix k *ᵥ u = b :=
  existsUnique_mulVec_of_isUnit (isUnit_cube3DDirichletMatrix k) b

private lemma card_filter_not_isCube3DBoundary {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter (fun p : (Fin k × Fin k) × Fin k ↦ ¬ isCube3DBoundary p)).card =
      (k - 2) ^ 3 := by
  let emb : ((Fin (k - 2) × Fin (k - 2)) × Fin (k - 2)) → (Fin k × Fin k) × Fin k :=
    fun ⟨⟨a, b⟩, c⟩ ↦ ((⟨a.1 + 1, by omega⟩, ⟨b.1 + 1, by omega⟩), ⟨c.1 + 1, by omega⟩)
  have hinj : Function.Injective emb := by
    rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ h
    simp only [emb, Prod.mk.injEq, Fin.ext_iff] at h; ext <;> dsimp <;> omega
  have hset : Finset.univ.filter (fun p : (Fin k × Fin k) × Fin k ↦ ¬ isCube3DBoundary p) =
      Finset.univ.image emb := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      isCube3DBoundary_iff]
    refine ⟨fun h ↦ ?_, fun ⟨⟨⟨a, b⟩, c⟩, habc⟩ ↦ ?_⟩
    · push Not at h; rcases h with ⟨hx0, hxk, hy0, hyk, hz0, hzk⟩
      have hxl := x.isLt; have hyl := y.isLt; have hzl := z.isLt
      refine ⟨((⟨x.1 - 1, by omega⟩, ⟨y.1 - 1, by omega⟩), ⟨z.1 - 1, by omega⟩), ?_⟩
      simp only [emb, Prod.mk.injEq, Fin.ext_iff]; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [emb, Prod.mk.injEq, Fin.ext_iff] at habc
      have hal := a.isLt; have hbl := b.isLt; have hcl := c.isLt; omega
  rw [hset, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring

/-- Exact closed-form nonzero count for `cube3DDirichletMatrix k` (`k ≥ 2`): each of the `k³`
rows carries a nonzero diagonal entry and each of the `(k - 2)³` interior rows carries `6`
additional off-diagonal neighbor entries, giving `nnz = k³ + 6 (k - 2)³`. -/
theorem nnz_cube3DDirichletMatrix {k : ℕ} (hk : 2 ≤ k) :
    (cube3DDirichletMatrix k).nnz = k ^ 3 + 6 * (k - 2) ^ 3 := by
  let V := (Fin k × Fin k) × Fin k
  have hncard : (cube3DDirichletMatrix k).nnz =
      ((Finset.univ : Finset (V × V)).filter
        fun pq ↦ cube3DDirichletMatrix k pq.1 pq.2 ≠ 0).card := by
    rw [Matrix.nnz_def, ← Set.ncard_coe_finset]; congr 1; ext ⟨p, q⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Matrix.mem_supportPattern_iff]
  have hprod : ((Finset.univ : Finset (V × V)).filter
        fun pq ↦ cube3DDirichletMatrix k pq.1 pq.2 ≠ 0).card =
      ∑ p : V, (Finset.univ.filter fun q : V ↦ cube3DDirichletMatrix k p q ≠ 0).card := by
    rw [← Finset.univ_product_univ, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  have hrow : ∀ p : V, (Finset.univ.filter fun q : V ↦ cube3DDirichletMatrix k p q ≠ 0).card =
      1 + if ¬ isCube3DBoundary p then 6 else 0 := fun p ↦ by
    by_cases hp : isCube3DBoundary p
    · have hf : (Finset.univ.filter fun q : V ↦ cube3DDirichletMatrix k p q ≠ 0) = {p} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [cube3DDirichletMatrix_apply_of_boundary hp]
        by_cases hpq : p = q
        · subst hpq; simp
        · rw [ite_eq_right hpq]; exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hpq h.symm).elim⟩
      rw [hf, Finset.card_singleton, ite_eq_right (not_not.mpr hp), add_zero]
    · have hf : (Finset.univ.filter fun q : V ↦ cube3DDirichletMatrix k p q ≠ 0) =
          insert p (Finset.univ.filter (areCube3DGridNeighbors p)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [cube3DDirichletMatrix_apply_of_not_boundary hp]
        by_cases hpq : p = q
        · subst hpq; simp
        · rw [ite_eq_right hpq]
          by_cases hnbr : areCube3DGridNeighbors p q
          · rw [ite_eq_left hnbr]; exact ⟨fun _ ↦ Or.inr hnbr, fun _ ↦ by norm_num⟩
          · rw [ite_eq_right hnbr]
            exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (h.elim (fun hqp ↦ hpq hqp.symm) hnbr).elim⟩
      have hp_not_mem : p ∉ Finset.univ.filter (areCube3DGridNeighbors p) := fun hmem ↦
        not_areCube3DGridNeighbors_self p (Finset.mem_filter.mp hmem).2
      rw [hf, Finset.card_insert_of_notMem hp_not_mem,
        card_filter_areCube3DGridNeighbors_of_not_boundary hp, ite_eq_left hp]
  rw [hncard, hprod]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  dsimp [V]
  rw [card_filter_not_isCube3DBoundary hk, mul_comm _ 6, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin]; ring

/-- Exact verification of the `Cube 1` (`128 × 128 × 128`) matrix dimension and nonzero count:
`2,097,152` rows and `14,099,408` nonzeros. -/
theorem cube1_table1_exact :
    Fintype.card ((Fin 128 × Fin 128) × Fin 128) = 2097152 ∧
      (cube3DDirichletMatrix 128).nnz = 14099408 := by
  refine ⟨by simp [Fintype.card_prod], ?_⟩
  rw [nnz_cube3DDirichletMatrix (by norm_num : 2 ≤ 128)]; norm_num

/-- Exact verification of the `Cube 2` (`256 × 256 × 256`) matrix dimension and nonzero count:
`16,777,216` rows and `115,099,600` nonzeros. -/
theorem cube2_table1_exact :
    Fintype.card ((Fin 256 × Fin 256) × Fin 256) = 16777216 ∧
      (cube3DDirichletMatrix 256).nnz = 115099600 := by
  refine ⟨by simp [Fintype.card_prod], ?_⟩
  rw [nnz_cube3DDirichletMatrix (by norm_num : 2 ≤ 256)]; norm_num

/-- Exact verification of the `Cube 3` (`512 × 512 × 512`) matrix dimension and nonzero count:
`134,217,728` rows and `930,123,728` nonzeros. -/
theorem cube3_table1_exact :
    Fintype.card ((Fin 512 × Fin 512) × Fin 512) = 134217728 ∧
      (cube3DDirichletMatrix 512).nnz = 930123728 := by
  refine ⟨by simp [Fintype.card_prod], ?_⟩
  rw [nnz_cube3DDirichletMatrix (by norm_num : 2 ≤ 512)]; norm_num

end Cube3DDirichletFull

section NnzDensity

/-- Non-zero density `nnz(A) / |I|²` of a finite square matrix `A : Matrix I I R`. -/
noncomputable def nnzDensity {I R : Type*} [Fintype I] [Zero R] (A : Matrix I I R) : ℝ :=
  (A.nnz : ℝ) / ((Fintype.card I : ℝ) ^ 2)

theorem nnzDensity_def {I R : Type*} [Fintype I] [Zero R] (A : Matrix I I R) :
    nnzDensity A = (A.nnz : ℝ) / ((Fintype.card I : ℝ) ^ 2) := by rfl

/-- Non-zero density percentage `100 * nnzDensity A` of a finite square matrix `A`. -/
noncomputable def nnzPercentage {I R : Type*} [Fintype I] [Zero R] (A : Matrix I I R) : ℝ :=
  100 * nnzDensity A

theorem nnzPercentage_def {I R : Type*} [Fintype I] [Zero R] (A : Matrix I I R) :
    nnzPercentage A = 100 * nnzDensity A := by rfl

@[simp, grind =] theorem nnzDensity_zero {I R : Type*} [Fintype I] [Zero R] :
    nnzDensity (0 : Matrix I I R) = 0 := by simp [nnzDensity_def]

@[simp, grind =] theorem nnzPercentage_zero {I R : Type*} [Fintype I] [Zero R] :
    nnzPercentage (0 : Matrix I I R) = 0 := by simp [nnzPercentage_def]

@[simp, grind =] theorem nnzDensity_neg {I R : Type*} [Fintype I] [AddGroup R]
    (A : Matrix I I R) : nnzDensity (-A) = nnzDensity A := by simp [nnzDensity_def]

@[simp, grind =] theorem nnzDensity_transpose {I R : Type*} [Fintype I] [Zero R]
    (A : Matrix I I R) : nnzDensity Aᵀ = nnzDensity A := by simp [nnzDensity_def]

/-- Every matrix non-zero density lies in `[0, ∞)`. -/
theorem nnzDensity_nonneg {I R : Type*} [Fintype I] [Zero R] (A : Matrix I I R) :
    0 ≤ nnzDensity A := by rw [nnzDensity_def]; positivity

/-- Every matrix non-zero density is bounded above by `1`. -/
theorem nnzDensity_le_one {I R : Type*} [Fintype I] [Zero R] (A : Matrix I I R) :
    nnzDensity A ≤ 1 := by
  rw [nnzDensity_def]; refine div_le_one_of_le₀ ?_ (sq_nonneg _)
  have hle : (A.nnz : ℝ) ≤ ((Fintype.card I * Fintype.card I : ℕ) : ℝ) := by
    exact_mod_cast A.nnz_le_card_mul
  simpa [sq] using hle

/-- Column permutations preserve `nnzDensity`. -/
@[simp, grind =] theorem nnzDensity_submatrix_id_perm {I R : Type*} [Fintype I] [Zero R]
    (A : Matrix I I R) (σ : Equiv.Perm I) : nnzDensity (A.submatrix id σ) = nnzDensity A := by
  rw [nnzDensity_def, nnzDensity_def, nnz_submatrix_id_perm]

/-- Block-Jacobi preconditioning never increases `nnzDensity`. -/
theorem nnzDensity_blockJacobiPrecond_le {I β R : Type*} [Fintype I] [Zero R] [DecidableEq β]
    (p : I → β) (A : Matrix I I R) : nnzDensity (blockJacobiPrecond p A) ≤ nnzDensity A := by
  rw [nnzDensity_def, nnzDensity_def]; gcongr; exact nnz_blockJacobiPrecond_le p A

/-- Block-Jacobi preconditioning never increases `nnzPercentage`. -/
theorem nnzPercentage_blockJacobiPrecond_le {I β R : Type*} [Fintype I] [Zero R] [DecidableEq β]
    (p : I → β) (A : Matrix I I R) :
    nnzPercentage (blockJacobiPrecond p A) ≤ nnzPercentage A := by
  rw [nnzPercentage_def, nnzPercentage_def]
  exact mul_le_mul_of_nonneg_left (nnzDensity_blockJacobiPrecond_le p A) (by positivity)

/-- Explicit `O(k⁻³)` sparsity bound `nnzDensity (cube3DDirichletMatrix k) ≤ 7 / k³` for `k ≥ 2`.
-/
theorem nnzDensity_cube3DDirichletMatrix_le_seven_div {k : ℕ} (hk : 2 ≤ k) :
    nnzDensity (cube3DDirichletMatrix k) ≤ 7 / ((k : ℝ) ^ 3) := by
  rw [nnzDensity_def, nnz_cube3DDirichletMatrix hk]
  have hcard : (Fintype.card ((Fin k × Fin k) × Fin k) : ℝ) = (k : ℝ) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  have hnnz_le : ((k ^ 3 + 6 * (k - 2) ^ 3 : ℕ) : ℝ) ≤ 7 * (k : ℝ) ^ 3 := by
    have hsub : (k - 2) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (Nat.sub_le k 2) 3
    exact_mod_cast (by omega : k ^ 3 + 6 * (k - 2) ^ 3 ≤ 7 * k ^ 3)
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  rw [hcard]
  calc ((k ^ 3 + 6 * (k - 2) ^ 3 : ℕ) : ℝ) / (((k : ℝ) ^ 3) ^ 2)
      ≤ (7 * (k : ℝ) ^ 3) / (((k : ℝ) ^ 3) ^ 2) :=
        div_le_div_of_nonneg_right hnnz_le (sq_nonneg _)
    _ = 7 / ((k : ℝ) ^ 3) := by rw [sq, mul_div_mul_right 7 ((k : ℝ) ^ 3) hk_pos.ne']

/-- Asymptotic sparsity limit: `nnzDensity (cube3DDirichletMatrix k) → 0` as `k → ∞`. -/
theorem tendsto_nnzDensity_cube3DDirichletMatrix :
    Filter.Tendsto (fun k : ℕ ↦ nnzDensity (cube3DDirichletMatrix k)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨max 2 (⌈7 / ε⌉₊ + 1), fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk_gt : 7 / ε < (k : ℝ) := by
    have hk_cast : ((⌈7 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) :=
      by exact_mod_cast (le_max_right _ _).trans hk
    push_cast at hk_cast; linarith [Nat.le_ceil (7 / ε)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk3_ge : (k : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num : 3 ≠ 0) k
  have hdiv_le : 7 / ((k : ℝ) ^ 3) ≤ 7 / (k : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hk_pos hk3_ge
  have hdiv_lt : 7 / (k : ℝ) < ε := (div_lt_iff₀ hk_pos).mpr <| by
    have := (div_lt_iff₀ hε).mp hk_gt; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nnzDensity_nonneg _)]
  exact ((nnzDensity_cube3DDirichletMatrix_le_seven_div hk2).trans hdiv_le).trans_lt hdiv_lt

end NnzDensity

/-! ### 4. Polynomial FEM Basis Hierarchy `P_1 ⊂ P_2 ⊂ P_3 ⊂ P_4` -/

section PolynomialFEMHierarchy

/-- Strict monotonicity of the local simplicial Lagrange degree-of-freedom count
`p ↦ Fintype.card (MvPolynomial.PrincipalLattice d p)` in positive spatial dimension `d ≥ 1`. -/
theorem card_principalLattice_strictMono {d : ℕ} (hd : 1 ≤ d) :
    StrictMono (fun p : ℕ ↦ Fintype.card (MvPolynomial.PrincipalLattice d p)) := by
  refine strictMono_nat_of_lt_succ fun p ↦ ?_
  rw [MvPolynomial.card_principalLattice, MvPolynomial.card_principalLattice,
    show d + (p + 1) = (d + p) + 1 by omega, Nat.choose_succ_succ]
  linarith [Nat.choose_pos (by omega : p + 1 ≤ d + p)]

/-- Exact 2D triangular (`d = 2`) local Lagrange degree-of-freedom counts `(3, 6, 10, 15)` for
polynomial degrees `p = 1, 2, 3, 4`. -/
theorem triangularLagrange_dof_p1_to_p4 :
    Fintype.card (MvPolynomial.PrincipalLattice 2 1) = 3 ∧
      Fintype.card (MvPolynomial.PrincipalLattice 2 2) = 6 ∧
      Fintype.card (MvPolynomial.PrincipalLattice 2 3) = 10 ∧
      Fintype.card (MvPolynomial.PrincipalLattice 2 4) = 15 := by
  simp only [MvPolynomial.card_principalLattice]; decide

/-- Exact 3D tetrahedral (`d = 3`) local Lagrange degree-of-freedom counts `(4, 10, 20, 35)` for
polynomial degrees `p = 1, 2, 3, 4` (relevant to the 3D tetrahedral meshes of Section 2.2, rather
than the global 2D mesh counts reported in Table 7). -/
theorem tetrahedralLagrange_dof_p1_to_p4 :
    Fintype.card (MvPolynomial.PrincipalLattice 3 1) = 4 ∧
      Fintype.card (MvPolynomial.PrincipalLattice 3 2) = 10 ∧
      Fintype.card (MvPolynomial.PrincipalLattice 3 3) = 20 ∧
      Fintype.card (MvPolynomial.PrincipalLattice 3 4) = 35 := by
  simp only [MvPolynomial.card_principalLattice]; decide

/-- Global degree-of-freedom count `V + (p - 1) * E + ((p - 1) * (p - 2) / 2) * F` for a
conforming `P_p` (`1 ≤ p`) simplicial Lagrange finite element space on a 2D triangular mesh with
`V` vertices, `E` edges, and `F` triangles. -/
def globalTriangularLagrangeDof (V E F p : ℕ) : ℕ :=
  V + (p - 1) * E + ((p - 1) * (p - 2) / 2) * F

theorem globalTriangularLagrangeDof_def (V E F p : ℕ) :
    globalTriangularLagrangeDof V E F p = V + (p - 1) * E + ((p - 1) * (p - 2) / 2) * F := by rfl

/-- On a single triangle (`V = 3`, `E = 3`, `F = 1`), `globalTriangularLagrangeDof` agrees with
the local 2D simplicial Lagrange count `Fintype.card (MvPolynomial.PrincipalLattice 2 p)` for
every polynomial degree `1 ≤ p`. -/
theorem globalTriangularLagrangeDof_single_triangle {p : ℕ} (hp : 1 ≤ p) :
    globalTriangularLagrangeDof 3 3 1 p = Fintype.card (MvPolynomial.PrincipalLattice 2 p) := by
  rw [globalTriangularLagrangeDof_def, MvPolynomial.card_principalLattice,
    ← Nat.choose_symm (by omega : p ≤ 2 + p), show 2 + p - p = 2 by omega, mul_one]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [show 2 + (q + 1) = q + 3 by omega, show q + 1 - 1 = q by omega,
    show q + 1 - 2 = q - 1 by omega, ← Nat.choose_two_right q]
  simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
  have h2 : q.choose (Nat.succ 1) = q.choose 2 := rfl
  omega

/-- Monotonicity of the global 2D triangular Lagrange DOF count in polynomial degree `p₁ ≤ p₂`. -/
theorem globalTriangularLagrangeDof_mono (V E F : ℕ) {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    globalTriangularLagrangeDof V E F p₁ ≤ globalTriangularLagrangeDof V E F p₂ := by
  simp only [globalTriangularLagrangeDof_def]
  have hEdge : (p₁ - 1) * E ≤ (p₂ - 1) * E := Nat.mul_le_mul_right E (by omega)
  have hFace : ((p₁ - 1) * (p₁ - 2) / 2) * F ≤ ((p₂ - 1) * (p₂ - 2) / 2) * F :=
    Nat.mul_le_mul_right F (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
  omega

/-- Strict monotonicity of the global 2D triangular Lagrange DOF count in polynomial degree
`1 ≤ p₁ < p₂` whenever the mesh has at least one edge (`0 < E`). -/
theorem globalTriangularLagrangeDof_strictMono {V E F : ℕ} (hE : 0 < E)
    {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hlt : p₁ < p₂) :
    globalTriangularLagrangeDof V E F p₁ < globalTriangularLagrangeDof V E F p₂ := by
  simp only [globalTriangularLagrangeDof_def]
  have hEdgeLt : (p₁ - 1) * E < (p₂ - 1) * E := Nat.mul_lt_mul_of_pos_right (by omega) hE
  have hFace : ((p₁ - 1) * (p₁ - 2) / 2) * F ≤ ((p₂ - 1) * (p₂ - 2) / 2) * F :=
    Nat.mul_le_mul_right F (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
  omega

/-- Exact verification of Table 7 (`HPC-PDE-PAPER.tex:374-377`): on a planar triangular mesh with
`V = 86425` vertices, `E = 258272` edges, and `F = 171848` triangles (Euler characteristic
`V - E + F = 1`, `1000` boundary edges `2 * E - 3 * F = 1000`, and `P_1` matrix nonzeros
`V + 2 * E = 602969`), the global 2D `P_p` Lagrange degree-of-freedom counts for `p = 1, 2, 3, 4`
equal `(86425, 344697, 774817, 1376785)`, matching the quadratic `O(p²)` growth in the `Elem.` /
matrix-dimension column of Table 7. -/
theorem table7_2d_lagrange_dof_exact :
    (86425 : ℤ) - 258272 + 171848 = 1 ∧
      2 * 258272 - 3 * 171848 = 1000 ∧
      86425 + 2 * 258272 = 602969 ∧
      globalTriangularLagrangeDof 86425 258272 171848 1 = 86425 ∧
      globalTriangularLagrangeDof 86425 258272 171848 2 = 344697 ∧
      globalTriangularLagrangeDof 86425 258272 171848 3 = 774817 ∧
      globalTriangularLagrangeDof 86425 258272 171848 4 = 1376785 := by
  simp only [globalTriangularLagrangeDof_def]; norm_num

/-- Nested polynomial subspace inclusion
`Module.polyFunSubmodule E p₁ ≤ Module.polyFunSubmodule E p₂` for `p₁ ≤ p₂` on any
finite-dimensional real vector space `E`. -/
theorem polyFunSubmodule_mono (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    Module.polyFunSubmodule E p₁ ≤ Module.polyFunSubmodule E p₂ :=
  Module.polyFunSubmodule_mono hp

/-- Strict polynomial subspace hierarchy `p₁ < p₂ → Module.polyFunSubmodule E p₁ <
Module.polyFunSubmodule E p₂` on any nontrivial finite-dimensional real vector space `E`. -/
theorem polyFunSubmodule_strictMono (E : Type*) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] : StrictMono (Module.polyFunSubmodule E) := by
  intro p₁ p₂ hp
  refine lt_of_le_of_ne (Module.polyFunSubmodule_mono hp.le) fun heq ↦ ?_
  have hlt : Fintype.card (MvPolynomial.PrincipalLattice (Module.finrank ℝ E) p₁) <
      Fintype.card (MvPolynomial.PrincipalLattice (Module.finrank ℝ E) p₂) :=
    card_principalLattice_strictMono Module.finrank_pos hp
  rw [MvPolynomial.card_principalLattice, MvPolynomial.card_principalLattice,
    ← Module.finrank_polyFunSubmodule p₁, ← Module.finrank_polyFunSubmodule p₂, heq] at hlt
  exact lt_irrefl _ hlt

/-- Best-approximation distance antitonicity on nested subspaces: if `W₁ ≤ W₂`, then
`Metric.infDist u W₂ ≤ Metric.infDist u W₁`. -/
theorem infDist_subspace_anti {V : Type*} [SeminormedAddCommGroup V] [Module ℝ V] (u : V)
    {W₁ W₂ : Submodule ℝ V} (hW : W₁ ≤ W₂) :
    Metric.infDist u (W₂ : Set V) ≤ Metric.infDist u (W₁ : Set V) :=
  Metric.infDist_le_infDist_of_subset hW ⟨0, W₁.zero_mem⟩

/-- Céa Galerkin projection error bound monotonicity across nested subspaces `W₁ ≤ W₂`. -/
theorem norm_sub_galerkinProjector_le_mul_infDist_of_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {W₁ W₂ : Submodule ℝ V} [CompleteSpace W₂] (hW : W₁ ≤ W₂)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (u : V) :
    ‖u - hB.galerkinProjector W₂ u‖ ≤ (‖B‖ / α) * Metric.infDist u (W₁ : Set V) :=
  (hB.norm_sub_galerkinProjector_le_mul_infDist W₂ hα hcoer u).trans
    (mul_le_mul_of_nonneg_left (infDist_subspace_anti u hW) (div_nonneg (norm_nonneg B) hα.le))

/-- Symmetric Céa Galerkin projection error bound monotonicity with improved constant `√(‖B‖ / α)`
across nested subspaces `W₁ ≤ W₂`. -/
theorem norm_sub_galerkinProjector_le_sqrt_mul_infDist_of_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {W₁ W₂ : Submodule ℝ V} [CompleteSpace W₂] (hW : W₁ ≤ W₂)
    (hSymm : ∀ x y : V, B x y = B y x) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (u : V) :
    ‖u - hB.galerkinProjector W₂ u‖ ≤ Real.sqrt (‖B‖ / α) * Metric.infDist u (W₁ : Set V) :=
  (hB.norm_sub_galerkinProjector_le_sqrt_mul_infDist W₂ hSymm hα hcoer u).trans
    (mul_le_mul_of_nonneg_left (infDist_subspace_anti u hW) (Real.sqrt_nonneg _))

/-- Exact `B`-energy error monotonicity for Galerkin projections onto nested subspaces `W₁ ≤ W₂`
under a symmetric coercive bilinear form `B`. -/
theorem apply_sub_galerkinProjector_anti_subspace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {W₁ W₂ : Submodule ℝ V} [CompleteSpace W₁] [CompleteSpace W₂] (hW : W₁ ≤ W₂)
    (hSymm : ∀ x y : V, B x y = B y x) (u : V) :
    B (u - hB.galerkinProjector W₂ u) (u - hB.galerkinProjector W₂ u) ≤
      B (u - hB.galerkinProjector W₁ u) (u - hB.galerkinProjector W₁ u) :=
  hB.apply_sub_galerkinProjector_self_le W₂ hSymm u (hW (hB.galerkinProjector_mem W₁ u))

/-- Exact quadratic Dirichlet energy drop identity between discrete Ritz–Galerkin solutions on
nested complete subspaces `W₁ ≤ W₂`. -/
theorem dirichletEnergy_galerkinSolution_sub_of_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {W₁ W₂ : Submodule ℝ V} [CompleteSpace W₁] [CompleteSpace W₂] (hW : W₁ ≤ W₂)
    (hSymm : ∀ x y : V, B x y = B y x) (ℓ : StrongDual ℝ V) :
    B.dirichletEnergy ℓ (hB.galerkinSolution W₁ ℓ) -
        B.dirichletEnergy ℓ (hB.galerkinSolution W₂ ℓ) =
      (1 / 2 : ℝ) *
        B ((hB.galerkinSolution W₁ ℓ : V) - hB.galerkinSolution W₂ ℓ)
          ((hB.galerkinSolution W₁ ℓ : V) - hB.galerkinSolution W₂ ℓ) :=
  hB.dirichletEnergy_sub_galerkinSolution W₂ hSymm ℓ (hW (hB.galerkinSolution W₁ ℓ).2)

/-- Symmetric Ritz–Galerkin Dirichlet energy antitonicity on nested complete subspaces `W₁ ≤ W₂`:
enriching the finite element space decreases or preserves the discrete Dirichlet energy. -/
theorem dirichletEnergy_galerkinSolution_anti_subspace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {W₁ W₂ : Submodule ℝ V} [CompleteSpace W₁] [CompleteSpace W₂] (hW : W₁ ≤ W₂)
    (hSymm : ∀ x y : V, B x y = B y x) (ℓ : StrongDual ℝ V) :
    B.dirichletEnergy ℓ (hB.galerkinSolution W₂ ℓ) ≤
      B.dirichletEnergy ℓ (hB.galerkinSolution W₁ ℓ) :=
  hB.dirichletEnergy_galerkinSolution_le W₂ hSymm ℓ (hW (hB.galerkinSolution W₁ ℓ).2)

end PolynomialFEMHierarchy

end Papers.arxiv_2201_05413
