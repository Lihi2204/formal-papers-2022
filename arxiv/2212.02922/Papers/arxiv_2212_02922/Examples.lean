module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Sevim and Leyla Goren-Sumer, "Consensus of Double Integrator Multiagent Systems under
Nonuniform Sampling and Changing Topology", arXiv:2212.02922 (2022-12-06),
https://arxiv.org/abs/2212.02922. Original paper copyright © 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_02922.GeneralConsensus
public import Papers.arxiv_2212_02922.BalancedConsensus
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Numerical Example Topologies and End-to-End Double Integrator Witnesses

Formalizes the three 6-vertex balanced topologies from Section 5 (`example.tex` lines 19–32 and
`graphs.png`) of Ufuk Sevim and Leyla Goren-Sumer, *Consensus of Double Integrator Multiagent
Systems under Nonuniform Sampling and Changing Topology* (`arXiv:2212.02922v1`), together with
end-to-end asymptotic consensus results and non-vacuity witnesses for Theorem 4, Algorithm 1, and
Theorem 3, proved under standard Lean axioms.

## Main declarations

- **Example 1 balanced 6-agent graphs (`graphs.png`)**: `example1Graph3`, `example1Graph2`,
  `example1Graph1` (with `_def` and `@[simp, grind =]` `_apply` lemmas).
- **Structural and spectral bounds**: `isSimpleWeightedGraph_example1Graph{1,2,3}`,
  `isSymm_example1Graph{1,2,3}`, `hasDirectedSpanningTree_example1Graph{1,2,3}`,
  `spectral_bounds_example1Graph{1,2,3}`.
- **End-to-end consensus and trajectory witnesses**: `example1_graphs_solvesAsymptoticConsensus`,
  `example1_end_to_end_witness`, `thm_main_general_doubleIntegrator_witness`.
-/

public section

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2212_02922

/-! ### 1. Example 1 Balanced 6-Vertex Topologies (`graphs.png`) -/

section Example1Graphs

/-- Symmetric unit-weight adjacency matrix on `Fin 6` of the right-hand 6-vertex spanning tree in
`graphs.png` (Example 1) with 5 undirected edges `{0-1, 1-4, 3-4, 4-5, 2-5}`. -/
@[expose] def example1Graph3 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0]]

/-- Definitional expansion of `example1Graph3`. -/
theorem example1Graph3_def : example1Graph3 =
    Matrix.of ![![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0]] := rfl

@[simp, grind =] theorem example1Graph3_apply (i j : Fin 6) : example1Graph3 i j =
    (![![(0 : ℝ), 1, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
       ![0, 0, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0]] :
      Fin 6 → Fin 6 → ℝ) i j := rfl

/-- Symmetric unit-weight adjacency matrix on `Fin 6` of the middle `2 × 3` grid in `graphs.png`
(Example 1) with 7 undirected edges `{0-1, 1-2, 3-4, 4-5, 0-3, 1-4, 2-5}`. -/
@[expose] def example1Graph2 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 1],
    ![1, 0, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0]]

/-- Definitional expansion of `example1Graph2`. -/
theorem example1Graph2_def : example1Graph2 =
    Matrix.of ![![0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 1],
      ![1, 0, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0]] := rfl

@[simp, grind =] theorem example1Graph2_apply (i j : Fin 6) : example1Graph2 i j =
    (![![(0 : ℝ), 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 1],
       ![1, 0, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0]] :
      Fin 6 → Fin 6 → ℝ) i j := rfl

/-- Symmetric unit-weight adjacency matrix on `Fin 6` of the left-hand `2 × 3` grid with diagonals
in `graphs.png` (Example 1) with 11 undirected edges
`{0-1, 1-2, 3-4, 4-5, 0-3, 1-4, 2-5, 0-4, 1-3, 1-5, 2-4}`. -/
@[expose] def example1Graph1 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![0, 1, 0, 1, 1, 0], ![1, 0, 1, 1, 1, 1], ![0, 1, 0, 0, 1, 1],
    ![1, 1, 0, 0, 1, 0], ![1, 1, 1, 1, 0, 1], ![0, 1, 1, 0, 1, 0]]

/-- Definitional expansion of `example1Graph1`. -/
theorem example1Graph1_def : example1Graph1 =
    Matrix.of ![![0, 1, 0, 1, 1, 0], ![1, 0, 1, 1, 1, 1], ![0, 1, 0, 0, 1, 1],
      ![1, 1, 0, 0, 1, 0], ![1, 1, 1, 1, 0, 1], ![0, 1, 1, 0, 1, 0]] := rfl

@[simp, grind =] theorem example1Graph1_apply (i j : Fin 6) : example1Graph1 i j =
    (![![(0 : ℝ), 1, 0, 1, 1, 0], ![1, 0, 1, 1, 1, 1], ![0, 1, 0, 0, 1, 1],
       ![1, 1, 0, 0, 1, 0], ![1, 1, 1, 1, 0, 1], ![0, 1, 1, 0, 1, 0]] :
      Fin 6 → Fin 6 → ℝ) i j := rfl

private theorem example1Graph3_le_example1Graph2 (i j : Fin 6) :
    example1Graph3 i j ≤ example1Graph2 i j := by fin_cases i <;> fin_cases j <;> norm_num

private theorem example1Graph2_le_example1Graph1 (i j : Fin 6) :
    example1Graph2 i j ≤ example1Graph1 i j := by fin_cases i <;> fin_cases j <;> norm_num

private theorem example1Graph1_le_one (i j : Fin 6) :
    example1Graph1 i j ≤ 1 := by fin_cases i <;> fin_cases j <;> norm_num

end Example1Graphs

/-! ### 2. Structural and Spectral Properties of Example 1 Topologies -/

section Example1SpectralBounds

private theorem hasDirectedSpanningTree_mono {V : Type*} {W₁ W₂ : Matrix V V ℝ}
    (hle : ∀ i j, W₁ i j ≤ W₂ i j) (h : HasDirectedSpanningTree W₁) :
    HasDirectedSpanningTree W₂ := by
  obtain ⟨T, hTle, hTtree⟩ := h
  exact ⟨T, fun u v huv ↦ lt_of_lt_of_le (hTle huv) (hle v u), hTtree⟩

/-- `example1Graph3` is a simple weighted graph. -/
theorem isSimpleWeightedGraph_example1Graph3 : IsSimpleWeightedGraph example1Graph3 :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, fun i ↦ by fin_cases i <;> rfl⟩

/-- `example1Graph2` is a simple weighted graph. -/
theorem isSimpleWeightedGraph_example1Graph2 : IsSimpleWeightedGraph example1Graph2 :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, fun i ↦ by fin_cases i <;> rfl⟩

/-- `example1Graph1` is a simple weighted graph. -/
theorem isSimpleWeightedGraph_example1Graph1 : IsSimpleWeightedGraph example1Graph1 :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, fun i ↦ by fin_cases i <;> rfl⟩

/-- `example1Graph3` is symmetric (weight-balanced). -/
theorem isSymm_example1Graph3 : example1Graph3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `example1Graph2` is symmetric (weight-balanced). -/
theorem isSymm_example1Graph2 : example1Graph2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `example1Graph1` is symmetric (weight-balanced). -/
theorem isSymm_example1Graph1 : example1Graph1.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `example1Graph3` has a directed spanning tree. -/
theorem hasDirectedSpanningTree_example1Graph3 : HasDirectedSpanningTree example1Graph3 := by
  rw [hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm isSymm_example1Graph3]
  have hto4 : ∀ v : Fin 6, Relation.ReflTransGen example1Graph3.supportDigraph.Adj v 4 := by
    intro v; fin_cases v
    · exact .head (by simp) (.single (by simp : example1Graph3.supportDigraph.Adj 1 4))
    · exact .single (by simp)
    · exact .head (by simp) (.single (by simp : example1Graph3.supportDigraph.Adj 5 4))
    · exact .single (by simp)
    · exact .refl
    · exact .single (by simp)
  have hrev : ∀ {u v : Fin 6}, Relation.ReflTransGen example1Graph3.supportDigraph.Adj u v →
      Relation.ReflTransGen example1Graph3.supportDigraph.Adj v u := by
    intro u v huv; induction huv with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      have hcb : example1Graph3.supportDigraph.Adj c b := by
        rw [Matrix.supportDigraph_adj, isSymm_example1Graph3.apply b c]; exact hbc
      exact (Relation.ReflTransGen.single hcb).trans ih
  exact fun u v ↦ (hto4 u).trans (hrev (hto4 v))

/-- `example1Graph2` has a directed spanning tree (by edge monotonicity from `example1Graph3`). -/
theorem hasDirectedSpanningTree_example1Graph2 : HasDirectedSpanningTree example1Graph2 :=
  hasDirectedSpanningTree_mono example1Graph3_le_example1Graph2
    hasDirectedSpanningTree_example1Graph3

/-- `example1Graph1` has a directed spanning tree (by edge monotonicity from `example1Graph2`). -/
theorem hasDirectedSpanningTree_example1Graph1 : HasDirectedSpanningTree example1Graph1 :=
  hasDirectedSpanningTree_mono example1Graph2_le_example1Graph1
    hasDirectedSpanningTree_example1Graph2

private theorem dotProduct_outLaplacian_mulVec_mono {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : Matrix V V ℝ} (h1 : W₁.IsSymm) (h2 : W₂.IsSymm) (hle : ∀ i j, W₁ i j ≤ W₂ i j)
    (v : V → ℝ) : v ⬝ᵥ (W₁.outLaplacian *ᵥ v) ≤ v ⬝ᵥ (W₂.outLaplacian *ᵥ v) := by
  rw [Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet h1.isWeightBalanced,
    Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet h2.isWeightBalanced]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (sq_nonneg _)) (by norm_num)

private theorem dotProduct_outLaplacian_mulVec_le_six {W : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : W.IsSymm) (hle1 : ∀ i j, W i j ≤ 1) (v : Fin 6 → ℝ) :
    v ⬝ᵥ (W.outLaplacian *ᵥ v) ≤ 6 * (v ⬝ᵥ v) := by
  rw [Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hsymm.isWeightBalanced]
  have hsum : ∑ i : Fin 6, ∑ j : Fin 6, W i j * (v i - v j) ^ 2 ≤
      ∑ i : Fin 6, ∑ j : Fin 6, (v i - v j) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_left (sq_nonneg _) (hle1 i j)
  have hid : (2 : ℝ)⁻¹ * (∑ i : Fin 6, ∑ j : Fin 6, (v i - v j) ^ 2) +
      (∑ i : Fin 6, v i) ^ 2 = 6 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Fin.sum_univ_six]; ring
  linarith [sq_nonneg (∑ i : Fin 6, v i)]

private theorem example1Graph3_rayleigh_lower_bound {v : Fin 6 → ℝ} (hv : ∑ i, v i = 0) :
    (3 / 10 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (example1Graph3.outLaplacian *ᵥ v) := by
  rw [Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet isSymm_example1Graph3.isWeightBalanced]
  have hsum0 : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = 0 := by
    simpa [Fin.sum_univ_six, add_assoc] using hv
  have hquad :
      (2 : ℝ)⁻¹ * ∑ i : Fin 6, ∑ j : Fin 6, example1Graph3 i j * (v i - v j) ^ 2 =
        (v 0 - v 1) ^ 2 + (v 1 - v 4) ^ 2 + (v 3 - v 4) ^ 2 +
          (v 4 - v 5) ^ 2 + (v 2 - v 5) ^ 2 := by
    simp only [Fin.sum_univ_six, example1Graph3_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hsos : (0 : ℝ) ≤ (17 / 10 : ℝ) * (v 0 + (10 / 17) * v 2 + (10 / 17) * v 3 +
        (10 / 17) * v 4 + (10 / 17) * v 5) ^ 2 +
      (27 / 10) * (v 1 + (10 / 27) * v 2 + (10 / 27) * v 3 + (10 / 27) * v 5) ^ 2 +
      (3403 / 4590) * (v 2 + (190 / 3403) * v 3 + (1890 / 3403) * v 4 -
        (4400 / 3403) * v 5) ^ 2 +
      (25151 / 34030) * (v 3 - (20800 / 25151) * v 4 + (3230 / 25151) * v 5) ^ 2 +
      (597987 / 251510) * (v 4 + (100 / 10491) * v 5) ^ 2 + (17119 / 34970) * v 5 ^ 2 := by
    positivity
  have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_six]; ring
  rw [hquad, hvv]
  linarith [hsos, show (v 0 - v 1) ^ 2 + (v 1 - v 4) ^ 2 + (v 3 - v 4) ^ 2 +
    (v 4 - v 5) ^ 2 + (v 2 - v 5) ^ 2 + (v 0 + v 1 + v 2 + v 3 + v 4 + v 5) ^ 2 -
    (3 / 10 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2) =
    (17 / 10 : ℝ) * (v 0 + (10 / 17) * v 2 + (10 / 17) * v 3 +
      (10 / 17) * v 4 + (10 / 17) * v 5) ^ 2 +
    (27 / 10) * (v 1 + (10 / 27) * v 2 + (10 / 27) * v 3 + (10 / 27) * v 5) ^ 2 +
    (3403 / 4590) * (v 2 + (190 / 3403) * v 3 + (1890 / 3403) * v 4 -
      (4400 / 3403) * v 5) ^ 2 +
    (25151 / 34030) * (v 3 - (20800 / 25151) * v 4 + (3230 / 25151) * v 5) ^ 2 +
    (597987 / 251510) * (v 4 + (100 / 10491) * v 5) ^ 2 + (17119 / 34970) * v 5 ^ 2 by ring,
    show (v 0 + v 1 + v 2 + v 3 + v 4 + v 5) ^ 2 = 0 by rw [hsum0]; ring]

private theorem eigenvectorBasis_rayleigh {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (k : Fin n) :
    (⇑(hS.eigenvectorBasis k) : Fin n → ℝ) ⬝ᵥ ⇑(hS.eigenvectorBasis k) = 1 ∧
    (⇑(hS.eigenvectorBasis k) : Fin n → ℝ) ⬝ᵥ (S *ᵥ ⇑(hS.eigenvectorBasis k)) =
      hS.eigenvalues k := by
  have hu : (⇑(hS.eigenvectorBasis k) : Fin n → ℝ) ⬝ᵥ ⇑(hS.eigenvectorBasis k) = 1 := by
    have h : ‖hS.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hS.eigenvectorBasis.orthonormal.1 k, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h; simpa [dotProduct, sq] using h
  exact ⟨hu, by rw [hS.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hu, mul_one]⟩

private theorem largestEigenvalue_outLaplacian_le_six {W : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : W.IsSymm) (hle1 : ∀ i j, W i j ≤ 1) :
    Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) ≤ 6 := by
  let hL := isHermitian_outLaplacian_of_isSymm hsymm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 6)))
  obtain ⟨hu, hdot⟩ := eigenvectorBasis_rayleigh hL (e ⟨0, by decide⟩)
  have hu_eig : hL.eigenvalues (e ⟨0, by decide⟩) = Matrix.largestEigenvalue hL := by
    simp [e, Matrix.largestEigenvalue_def, Matrix.IsHermitian.eigenvalues]
  linarith [dotProduct_outLaplacian_mulVec_le_six hsymm hle1 ⇑(hL.eigenvectorBasis (e ⟨0,
    by decide⟩))]

private theorem secondSmallestEigenvalue_outLaplacian_ge_three_tenths
    {W : Matrix (Fin 6) (Fin 6) ℝ} (hW : IsSimpleWeightedGraph W)
    (hsymm : W.IsSymm) (htree : HasDirectedSpanningTree W)
    (hle3 : ∀ i j, example1Graph3 i j ≤ W i j) :
    (3 / 10 : ℝ) ≤
      Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) (by decide) := by
  let hL := isHermitian_outLaplacian_of_isSymm hsymm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 6)))
  let k : Fin 6 := e ⟨4, by decide⟩
  obtain ⟨hu, hdot⟩ := eigenvectorBasis_rayleigh hL k
  have hu_eig : hL.eigenvalues k = Matrix.secondSmallestEigenvalue hL (by decide) := by
    simp [k, e, Matrix.secondSmallestEigenvalue_def, Matrix.IsHermitian.eigenvalues]
  have hpos : 0 < Matrix.secondSmallestEigenvalue hL (by decide) :=
    secondSmallestEigenvalue_pos_of_hasDirectedSpanningTree (by decide) hW hsymm htree
  have hsum0 : ∑ i : Fin 6, hL.eigenvectorBasis k i = 0 := by
    have h1L : (fun _ : Fin 6 ↦ (1 : ℝ)) ⬝ᵥ (W.outLaplacian *ᵥ ⇑(hL.eigenvectorBasis k)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, (Matrix.isSymm_outLaplacian_iff W).mpr hsymm,
        W.outLaplacian_mulVec_const 1, zero_dotProduct]
    have h1eig : (fun _ : Fin 6 ↦ (1 : ℝ)) ⬝ᵥ (W.outLaplacian *ᵥ ⇑(hL.eigenvectorBasis k)) =
        Matrix.secondSmallestEigenvalue hL (by decide) * ∑ i : Fin 6, hL.eigenvectorBasis k i := by
      rw [hL.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hu_eig]; simp [dotProduct]
    exact (mul_eq_zero.mp (h1eig.symm.trans h1L)).resolve_left hpos.ne'
  have hle := (example1Graph3_rayleigh_lower_bound hsum0).trans
    (dotProduct_outLaplacian_mulVec_mono isSymm_example1Graph3 hsymm hle3 ⇑(hL.eigenvectorBasis k))
  linarith

/-- Spectral bounds for `example1Graph3`: `3 / 10 ≤ λ₂(L)` and `λ_max(L) ≤ 6`. -/
theorem spectral_bounds_example1Graph3 (hsymm : example1Graph3.IsSymm) :
    (3 / 10 : ℝ) ≤
        Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) (by decide) ∧
      Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) ≤ 6 :=
  ⟨secondSmallestEigenvalue_outLaplacian_ge_three_tenths isSimpleWeightedGraph_example1Graph3 hsymm
      hasDirectedSpanningTree_example1Graph3 (fun _ _ ↦ le_rfl),
    largestEigenvalue_outLaplacian_le_six hsymm fun i j ↦
      (example1Graph3_le_example1Graph2 i j).trans
        ((example1Graph2_le_example1Graph1 i j).trans (example1Graph1_le_one i j))⟩

/-- Spectral bounds for `example1Graph2`: `3 / 10 ≤ λ₂(L)` and `λ_max(L) ≤ 6`. -/
theorem spectral_bounds_example1Graph2 (hsymm : example1Graph2.IsSymm) :
    (3 / 10 : ℝ) ≤
        Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) (by decide) ∧
      Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) ≤ 6 :=
  ⟨secondSmallestEigenvalue_outLaplacian_ge_three_tenths isSimpleWeightedGraph_example1Graph2 hsymm
      hasDirectedSpanningTree_example1Graph2 example1Graph3_le_example1Graph2,
    largestEigenvalue_outLaplacian_le_six hsymm fun i j ↦
      (example1Graph2_le_example1Graph1 i j).trans (example1Graph1_le_one i j)⟩

/-- Spectral bounds for `example1Graph1`: `3 / 10 ≤ λ₂(L)` and `λ_max(L) ≤ 6`. -/
theorem spectral_bounds_example1Graph1 (hsymm : example1Graph1.IsSymm) :
    (3 / 10 : ℝ) ≤
        Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) (by decide) ∧
      Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) ≤ 6 :=
  ⟨secondSmallestEigenvalue_outLaplacian_ge_three_tenths isSimpleWeightedGraph_example1Graph1 hsymm
      hasDirectedSpanningTree_example1Graph1 fun i j ↦
        (example1Graph3_le_example1Graph2 i j).trans (example1Graph2_le_example1Graph1 i j),
    largestEigenvalue_outLaplacian_le_six hsymm example1Graph1_le_one⟩

end Example1SpectralBounds

/-! ### 3. End-to-End Example 1 Consensus Theorem and Witness -/

section Example1Consensus

private theorem alternatingSamplingSequence_spec {a b hbar : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hah : a < hbar) (hbh : b < hbar) (hab : a ≠ b) :
    let t : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, if j % 2 = 0 then a else b
    IsSamplingSequence t hbar ∧ ¬ ∃ h₀ : ℝ, ∀ k : ℕ, samplingStep t k = h₀ := by
  intro t
  have hstep : ∀ k : ℕ, t (k + 1) - t k = if k % 2 = 0 then a else b := fun k ↦ by
    dsimp [t]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  refine ⟨⟨by simp [t], fun k ↦ ?_, ?_⟩, fun ⟨h₀, hh₀⟩ ↦ ?_⟩
  · rw [hstep k]; split_ifs <;> exact ⟨‹_›, ‹_›⟩
  · have hm : 0 < min a b := lt_min ha hb
    have hge : ∀ k : ℕ, (k : ℝ) * min a b ≤ t k := fun k ↦ by
      dsimp [t]
      calc (k : ℝ) * min a b = ∑ _j ∈ Finset.range k, min a b := by simp
        _ ≤ ∑ j ∈ Finset.range k, if j % 2 = 0 then a else b :=
            Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp
    exact tendsto_atTop_mono hge (tendsto_natCast_atTop_atTop.atTop_mul_const hm)
  · have h0 := hh₀ 0; have h1 := hh₀ 1
    rw [samplingStep_apply, hstep 0] at h0; rw [samplingStep_apply, hstep 1] at h1
    simp only [Nat.zero_mod, ↓reduceIte, Nat.one_mod, one_ne_zero] at h0 h1
    exact hab (h0.trans h1.symm)

/-- **End-to-end Example 1 consensus theorem** (`example.tex` lines 19–32): for any switching
sequence `W : ℕ → Matrix (Fin 6) (Fin 6) ℝ` taking values in
`{example1Graph1, example1Graph2, example1Graph3}` and any nonuniform sampling sequence `t` with
step bound `hbar = 3`, `designDoubleIntegratorController 3 (3 / 10) 6` solves consensus. -/
theorem example1_graphs_solvesAsymptoticConsensus
    {W : ℕ → Matrix (Fin 6) (Fin 6) ℝ}
    (hW_mem : ∀ k, W k = example1Graph1 ∨ W k = example1Graph2 ∨ W k = example1Graph3)
    {t : ℕ → ℝ} (ht : IsSamplingSequence t 3) :
    SolvesAsymptoticConsensus doubleIntegratorA doubleIntegratorB
      (designDoubleIntegratorController 3 (3 / 10) 6) W t := by
  have hW : ∀ k, IsSimpleWeightedGraph (W k) := fun k ↦
    (hW_mem k).elim (· ▸ isSimpleWeightedGraph_example1Graph1) fun h ↦
      h.elim (· ▸ isSimpleWeightedGraph_example1Graph2) (· ▸ isSimpleWeightedGraph_example1Graph3)
  have hsymm : ∀ k, (W k).IsSymm := fun k ↦
    (hW_mem k).elim (· ▸ isSymm_example1Graph1) fun h ↦
      h.elim (· ▸ isSymm_example1Graph2) (· ▸ isSymm_example1Graph3)
  have htree : ∀ k, HasDirectedSpanningTree (W k) := fun k ↦
    (hW_mem k).elim (· ▸ hasDirectedSpanningTree_example1Graph1) fun h ↦
      h.elim (· ▸ hasDirectedSpanningTree_example1Graph2)
        (· ▸ hasDirectedSpanningTree_example1Graph3)
  refine doubleIntegrator_algorithm1_solvesAsymptoticConsensus_of_hbar_le_five
    hW hsymm htree ht (by norm_num) (by norm_num) fun hcard k ↦ ?_
  have haux : ∀ M : Matrix (Fin 6) (Fin 6) ℝ, W k = M →
      (M = example1Graph1 ∨ M = example1Graph2 ∨ M = example1Graph3) → ∀ hM : M.IsSymm,
        (3 / 10 : ℝ) ≤
            Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm hM) hcard ∧
          Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm hM) ≤ 6 := by
    rintro M _ (rfl | rfl | rfl) hM
    exacts [spectral_bounds_example1Graph1 hM, spectral_bounds_example1Graph2 hM,
      spectral_bounds_example1Graph3 hM]
  exact haux (W k) rfl (hW_mem k) (hsymm k)

/-- **Concrete intended-domain end-to-end witness for Example 1 / Theorem 4** (`example.tex`
lines 19–32): periodic switching across `example1Graph1`, `example1Graph2`, `example1Graph3`,
nonuniform step sizes `h_k ∈ {1, 2}` (`IsSamplingSequence t 3`), and non-consensus initial state
`x₀ 0 ≠ x₀ 5` converging to asymptotic consensus via `switchingConsensusSolution`. -/
theorem example1_end_to_end_witness :
    ∃ (W : ℕ → Matrix (Fin 6) (Fin 6) ℝ) (t : ℕ → ℝ)
      (x₀ : Fin 6 → Fin 2 → ℝ) (x : ℝ → Fin 6 → Fin 2 → ℝ),
      (∀ k, W k = example1Graph1 ∨ W k = example1Graph2 ∨ W k = example1Graph3) ∧
      W 0 = example1Graph1 ∧ W 1 = example1Graph2 ∧ W 2 = example1Graph3 ∧
      IsSamplingSequence t 3 ∧
      (¬ ∃ h₀ : ℝ, ∀ k : ℕ, samplingStep t k = h₀) ∧
      IsSwitchingConsensusSolution doubleIntegratorA doubleIntegratorB
        (designDoubleIntegratorController 3 (3 / 10) 6) W t x ∧
      x 0 = x₀ ∧ x 0 0 ≠ x 0 5 ∧
      (∀ i j : Fin 6, Tendsto (fun s ↦ x s i - x s j) atTop (𝓝 0)) := by
  let W : ℕ → Matrix (Fin 6) (Fin 6) ℝ := fun k ↦
    match k % 3 with | 0 => example1Graph1 | 1 => example1Graph2 | _ => example1Graph3
  let t : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, if j % 2 = 0 then (1 : ℝ) else 2
  let x₀ : Fin 6 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  let K := designDoubleIntegratorController 3 (3 / 10) 6
  let x := switchingConsensusSolution doubleIntegratorA doubleIntegratorB K W t x₀
  have hW_mem : ∀ k, W k = example1Graph1 ∨ W k = example1Graph2 ∨ W k = example1Graph3 :=
    fun k ↦ by
    dsimp [W]; rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> simp [h]
  obtain ⟨ht, hnonunif⟩ := alternatingSamplingSequence_spec
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1 : ℝ) < 3) (by norm_num : (2 : ℝ) < 3) (by norm_num)
  have hx_sol := isSwitchingConsensusSolution_switchingConsensusSolution
    doubleIntegratorA doubleIntegratorB K W ht x₀
  have hx0 : x 0 = x₀ := by rw [← ht.1]; exact switchingConsensusSolution_at_zero _ _ _ W ht x₀
  have hx0_neq : x 0 0 ≠ x 0 5 := by
    rw [hx0]; intro h; have h00 := congrFun h 0; simp [x₀] at h00
  exact ⟨W, t, x₀, x, hW_mem, rfl, rfl, rfl, ht, hnonunif, hx_sol, hx0, hx0_neq,
    example1_graphs_solvesAsymptoticConsensus hW_mem ht x hx_sol⟩

end Example1Consensus

/-! ### 4. Double Integrator Witness for Theorem 3 on a Non-Symmetric Digraph -/

section GeneralDoubleIntegratorWitness

private theorem directedPath3_spectrum_and_nondiag :
    (∀ lam ∈ spectrum ℂ (directedPath3.outLaplacian.map Complex.ofReal), lam ≠ 0 → lam = 1) ∧
      ¬ ∃ (P : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℂ), IsUnit P.det ∧
        P⁻¹ * directedPath3.outLaplacian.map Complex.ofReal * P = Matrix.diagonal d := by
  let Lℂ : Matrix (Fin 3) (Fin 3) ℂ := directedPath3.outLaplacian.map Complex.ofReal
  have hL : directedPath3.outLaplacian =
      Matrix.of ![![(1 : ℝ), -1, 0], ![0, 1, -1], ![0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.outLaplacian_apply, Matrix.outWeight_def]
  have hLℂ : Lℂ = (Matrix.of ![![(1 : ℝ), -1, 0], ![0, 1, -1], ![0, 0, 0]]).map Complex.ofReal :=
    congrArg (Matrix.map · Complex.ofReal) hL
  have hdet : ∀ lam : ℂ, (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ).det = (lam - 1) ^ 2 * lam := by
    intro lam
    have htri : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ).IsUpperTriangular := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_three]
    have h0 : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ) 0 0 = lam - 1 := by simp [hLℂ]
    have h1 : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ) 1 1 = lam - 1 := by simp [hLℂ]
    have h2 : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ) 2 2 = lam := by simp [hLℂ]
    rw [h0, h1, h2]; ring
  refine ⟨fun lam hlam hne0 ↦ ?_, fun ⟨P, d, hP, hPD⟩ ↦ ?_⟩
  · have hnotUnit : ¬ IsUnit (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hlam
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hdet lam,
      mul_eq_zero, sq_eq_zero_iff] at hnotUnit
    rcases hnotUnit with hsub | rfl
    · exact sub_eq_zero.mp hsub
    · exact absurd rfl hne0
  · have hL_eq : Lℂ = P * Matrix.diagonal d * P⁻¹ := by
      rw [← hPD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
    have hdj : ∀ j : Fin 3, (d j - 1) * d j = 0 := fun j ↦ by
      have hconj : d j • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ =
          P * Matrix.diagonal (fun i ↦ d j - d i) * P⁻¹ := by
        rw [hL_eq, show d j • (1 : Matrix (Fin 3) (Fin 3) ℂ) = P * (d j • 1) * P⁻¹ by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv P hP],
          ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
      have hdet0 : (d j • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ).det = 0 := by
        rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
          Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (d j)), mul_zero, zero_mul]
      have h2 := (hdet (d j)).symm.trans hdet0
      rw [mul_eq_zero, sq_eq_zero_iff] at h2
      rcases h2 with hsub | hzero
      · simp [hsub]
      · simp [hzero]
    have hD_sq : (Matrix.diagonal d - 1) * Matrix.diagonal d = 0 := by
      ext a b; by_cases hab : a = b <;> simp [hab, hdj]
    have hL_sq : (Lℂ - 1) * Lℂ = 0 := by
      rw [hL_eq, show P * Matrix.diagonal d * P⁻¹ - 1 = P * (Matrix.diagonal d - 1) * P⁻¹ by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv P hP]]
      calc (P * (Matrix.diagonal d - 1) * P⁻¹) * (P * Matrix.diagonal d * P⁻¹)
          = P * (Matrix.diagonal d - 1) * (P⁻¹ * P) * Matrix.diagonal d * P⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = P * ((Matrix.diagonal d - 1) * Matrix.diagonal d) * P⁻¹ := by
              rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hD_sq, Matrix.mul_zero, Matrix.zero_mul]
    have h01 : ((Lℂ - 1) * Lℂ) 0 1 = 0 := congrFun₂ hL_sq 0 1
    rw [hLℂ] at h01; simp [Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- **Concrete intended-domain double-integrator witness for Theorem 3** (`problem.tex`
lines 112–122): instantiates `solvesAsymptoticConsensus_of_spanningTree_fixed` on the
non-symmetric, non-strongly-connected, non-diagonalizable digraph `directedPath3` (`2 → 1 → 0`)
with double integrator dynamics (`doubleIntegratorB.rank = 1`, `(A, B)` continuously stabilizable),
`designDoubleIntegratorController 1 1 1`, nonuniform steps `h_k ∈ {1 / 3, 2 / 3}`, and
non-consensus initial state `x₀ 0 ≠ x₀ 2`. -/
theorem thm_main_general_doubleIntegrator_witness :
    ∃ (t : ℕ → ℝ) (x₀ : Fin 3 → Fin 2 → ℝ) (x : ℝ → Fin 3 → Fin 2 → ℝ),
      doubleIntegratorB.rank = 1 ∧
      Matrix.IsContinuousStabilizable doubleIntegratorA doubleIntegratorB ∧
      IsSimpleWeightedGraph directedPath3 ∧ HasDirectedSpanningTree directedPath3 ∧
      ¬ directedPath3.IsSymm ∧ ¬ directedPath3.IsStronglyConnected ∧
      (¬ ∃ (P : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℂ), IsUnit P.det ∧
        P⁻¹ * directedPath3.outLaplacian.map Complex.ofReal * P = Matrix.diagonal d) ∧
      IsSamplingSequence t 1 ∧ (¬ ∃ h₀ : ℝ, ∀ k : ℕ, samplingStep t k = h₀) ∧
      SolvesAsymptoticConsensus doubleIntegratorA doubleIntegratorB
        (designDoubleIntegratorController 1 1 1) (fun _ ↦ directedPath3) t ∧
      IsSwitchingConsensusSolution doubleIntegratorA doubleIntegratorB
        (designDoubleIntegratorController 1 1 1) (fun _ ↦ directedPath3) t x ∧
      x 0 = x₀ ∧ x 0 0 ≠ x 0 2 ∧
      (∀ i j : Fin 3, Tendsto (fun s ↦ x s i - x s j) atTop (𝓝 0)) := by
  let t : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, if j % 2 = 0 then (1 / 3 : ℝ) else 2 / 3
  let K := designDoubleIntegratorController 1 1 1
  let p := designDoubleIntegratorParams 1 1 1
  let T := doubleIntegratorTransform p.1 p.2.1
  let x₀ : Fin 3 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  let x := switchingConsensusSolution doubleIntegratorA doubleIntegratorB K
    (fun _ ↦ directedPath3) t x₀
  obtain ⟨hW, htree, hnsymm, hnconn, -⟩ := directedPath3_witness
  obtain ⟨hspec_eq_one, hnondiag⟩ := directedPath3_spectrum_and_nondiag
  obtain ⟨ht, hnonunif⟩ := alternatingSamplingSequence_spec
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (2 / 3 : ℝ) < 1) (by norm_num)
  obtain ⟨hp1, hp12, hbounds⟩ :=
    designDoubleIntegratorParams_satisfies_bounds_of_hbar_le_five
      (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 1)
  have hT : IsUnit T.det := isUnit_det_doubleIntegratorTransform hp12
  obtain ⟨c, hc, hbound⟩ :=
    doubleIntegratorSHat_l2_opNorm_le_one_sub_mul (by norm_num) (by norm_num) hp1 hp12 hbounds
  have hstab :
      ∃ c > 0, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        ∀ lam ∈ spectrum ℂ (directedPath3.outLaplacian.map Complex.ofReal), lam ≠ 0 →
          ‖T⁻¹.map Complex.ofReal *
              ((discretizedStateMatrix doubleIntegratorA h).map Complex.ofReal -
                lam • (discretizedInputMatrix doubleIntegratorA doubleIntegratorB h * K).map
                  Complex.ofReal) *
              T.map Complex.ofReal‖ ≤ 1 - c * h := by
    refine ⟨c, hc, fun h hh lam hlam hne0 ↦ ?_⟩
    rw [hspec_eq_one lam hlam hne0, one_smul]
    have hSeq : discretizedStateMatrix doubleIntegratorA h -
        discretizedInputMatrix doubleIntegratorA doubleIntegratorB h * K =
        doubleIntegratorS h 1 K := by
      rw [doubleIntegratorS_def, one_smul, discretizedStateMatrix_def,
        exp_smul_doubleIntegratorA, discretizedInputMatrix_def,
        integral_exp_smul_doubleIntegratorA_mul_B]
    have hmat :
        T⁻¹.map Complex.ofReal *
            ((discretizedStateMatrix doubleIntegratorA h).map Complex.ofReal -
              (discretizedInputMatrix doubleIntegratorA doubleIntegratorB h * K).map
                Complex.ofReal) *
            T.map Complex.ofReal =
          (T⁻¹ * doubleIntegratorS h 1 K * T).map Complex.ofReal := by
      rw [← hSeq]; ext i j; simp [Matrix.mul_apply, Complex.ofReal_mul, Complex.ofReal_sub]
    rw [hmat]; exact (l2_opNorm_map_ofReal_le _).trans (hbound h hh 1 ⟨le_rfl, le_rfl⟩)
  have hcons := solvesAsymptoticConsensus_of_spanningTree_fixed hW htree ht hT hstab
  have hx_sol := isSwitchingConsensusSolution_switchingConsensusSolution
    doubleIntegratorA doubleIntegratorB K (fun _ ↦ directedPath3) ht x₀
  have hx0 : x 0 = x₀ := by rw [← ht.1]; exact switchingConsensusSolution_at_zero _ _ _ _ ht x₀
  have hx0_neq : x 0 0 ≠ x 0 2 := by
    rw [hx0]; intro h; have h00 := congrFun h 0; simp [x₀] at h00
  exact ⟨t, x₀, x, doubleIntegratorB_rank, isContinuousStabilizable_doubleIntegrator,
    hW, htree, hnsymm, hnconn, hnondiag, ht, hnonunif, hcons, hx_sol, hx0,
    hx0_neq, hcons x hx_sol⟩

end GeneralDoubleIntegratorWitness

end Papers.arxiv_2212_02922
end
