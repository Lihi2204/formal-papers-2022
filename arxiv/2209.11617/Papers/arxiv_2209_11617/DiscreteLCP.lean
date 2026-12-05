module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Jokić, Piet Van Mieghem, "Linear
   Clustering Process on Networks", arXiv:2209.11617 (v1), https://arxiv.org/abs/2209.11617.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2209_11617.Defs

/-!
# Discrete-Time Linear Clustering Process: Matrix Form and Parameter Bounds

Formalizes Theorem 1 (with its Appendix A derivation), repaired Property 1, and repaired
Property 3 of Jokić and Van Mieghem (`arXiv:2209.11617v1`) under standard Lean axioms.

## Main declarations

* Appendix A identities: `invDegreeVec`, `invDegreeVec_eq_inv_degMatrix_mulVec`,
  `card_diffNeighbors_eq_vecMulVec_sub`, `card_diffNeighbors_symm_eq_vecMulVec_sub`,
  `sub_eq_vecMulVec_sub`, `lcpWeightMatrix_eq_hadamard_outer`, `lcpStep_sub_self_eq_hadamard`.
* Theorem 1: `lcpStep_eq_lcpOperator_mulVec`,
  `lcpTrajectory_eq_pow_mulVec`, `lcpTrajectory_initPos`.
* Repaired Property 1: `lcpOperator_nonneg_iff`,
  `lcpOperator_mem_rowStochastic_iff`, `lcpWeightMatrix_nonneg_of_triangle`,
  `sum_lcpWeightMatrix_le_one_of_triangle`, `lcpOperator_nonneg_of_triangle`,
  `lcpOperator_mem_rowStochastic_of_triangle`.
* Repaired Property 3: `prop_alpha_delta_denom_pos`,
  `prop_alpha_bounds`, `prop_delta_bounds`, `prop_alpha_vertex_le_one`,
  `prop_alpha_delta_of_triangle`.

## Source correspondence

Formalizes Section 3.2, Section 3.3, Section 3.4, Appendix A, and Appendix C of
`arXiv:2209.11617v1`.

## Formalization Notes

Equations involving `\Delta^{-1}` carry the standing non-isolation assumption
`∀ i, 0 < G.degree i` so that `(G.degMatrix ℝ)⁻¹` is nonzero. Property 1 fails for unconstrained
`α, δ ≥ 0`, and Property 3 fails both as a consequence of nonnegativity (`α` can reach `1` along
`δ = 0`, exceeding the vertex bound when `d_min < d_max`) and as a sufficient condition. Both
properties are proved under the repaired linear feasibility triangle `δ * (d_max - 1) ≤ α` and
`α + (δ / 2) * (1 - d_min / d_max) ≤ 1` with `0 < d_min` (and `1 < d_max` in Property 3).
-/

public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2209_11617

section AppendixA

/-- The inverse nodal degree vector `\tilde{d}` with components `1 / d_i`. -/
noncomputable def invDegreeVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : V → ℝ :=
  fun i ↦ (G.degree i : ℝ)⁻¹

/-- Definitional expansion of `invDegreeVec`. -/
theorem invDegreeVec_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    invDegreeVec G = fun i ↦ (G.degree i : ℝ)⁻¹ := by
  rfl

@[simp]
theorem invDegreeVec_apply {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) : invDegreeVec G i = (G.degree i : ℝ)⁻¹ := by
  rfl

/-- Equation `\eqref{position_diff_matrix_notation}`:
`x_j - x_i = (u x^T - x u^T)_{ij}`. -/
theorem sub_eq_vecMulVec_sub {V : Type*} (x : V → ℝ) (i j : V) :
    x j - x i = (Matrix.vecMulVec (1 : V → ℝ) x - Matrix.vecMulVec x (1 : V → ℝ)) i j := by
  simp

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Equation `\eqref{Eq_deg_inverse_vector}`: `\Delta^{-1} u = \tilde{d}` when `G` has no
isolated vertices. -/
theorem invDegreeVec_eq_inv_degMatrix_mulVec (hdeg : ∀ i : V, 0 < G.degree i) :
    (G.degMatrix ℝ)⁻¹ *ᵥ 1 = invDegreeVec G := by
  rw [inv_degMatrix_eq_diagonal G hdeg]
  ext i
  simp [Matrix.mulVec_diagonal]

/-- Equation `\eqref{diff_neig_set_not_i}`:
`|\mathcal{N}_i \setminus \mathcal{N}_j| = (d u^T - A^2)_{ij}`. -/
theorem card_diffNeighbors_eq_vecMulVec_sub (i j : V) :
    ((diffNeighbors G i j).card : ℝ) =
      (Matrix.vecMulVec (fun k ↦ (G.degree k : ℝ)) (1 : V → ℝ) - G.adjMatrix ℝ ^ 2) i j := by
  rw [card_diffNeighbors_eq_adjMatrix_sq_sub, adjMatrix_sq_diag_eq_degree]
  simp

/-- Equation `\eqref{diff_neig_set_not_j}`:
`|\mathcal{N}_j \setminus \mathcal{N}_i| = (u d^T - A^2)_{ij}`. -/
theorem card_diffNeighbors_symm_eq_vecMulVec_sub (i j : V) :
    ((diffNeighbors G j i).card : ℝ) =
      (Matrix.vecMulVec (1 : V → ℝ) (fun k ↦ (G.degree k : ℝ)) - G.adjMatrix ℝ ^ 2) i j := by
  have hsym : (G.adjMatrix ℝ ^ 2) j i = (G.adjMatrix ℝ ^ 2) i j := by
    rw [← card_commonNeighborFinset_eq_adjMatrix_sq G j i,
      ← card_commonNeighborFinset_eq_adjMatrix_sq G i j, commonNeighborFinset_comm]
  rw [card_diffNeighbors_eq_adjMatrix_sq_sub, adjMatrix_sq_diag_eq_degree, hsym]
  simp

/-- Equations `\eqref{eq_matrix_W_def}` and `\eqref{eq_matrix_W_s1}`: Hadamard outer-product form
of the LCP weight matrix `W` when `G` has no isolated vertices. -/
theorem lcpWeightMatrix_eq_hadamard_outer (hdeg : ∀ i : V, 0 < G.degree i) (α δ : ℝ) :
    lcpWeightMatrix G α δ =
      G.adjMatrix ℝ ⊙ Matrix.vecMulVec 1 (invDegreeVec G) ⊙
        Matrix.vecMulVec (invDegreeVec G) 1 ⊙
        ((α + δ) • (G.adjMatrix ℝ ^ 2 + G.adjMatrix ℝ) -
          (δ / 2) • (Matrix.vecMulVec 1 (fun k ↦ (G.degree k : ℝ)) +
            Matrix.vecMulVec (fun k ↦ (G.degree k : ℝ)) 1)) := by
  ext i j
  by_cases hij : G.Adj i j
  · have hdi : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg i).ne'
    have hdj : (G.degree j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg j).ne'
    have hsq : (G.adjMatrix ℝ ^ 2) i j = ((commonNeighborFinset G j i).card : ℝ) := by
      rw [← card_commonNeighborFinset_eq_adjMatrix_sq G i j, commonNeighborFinset_comm]
    have hdiff := card_symmDiff_neighbors_eq G j i
    rw [adjMatrix_sq_diag_eq_degree, adjMatrix_sq_diag_eq_degree] at hdiff
    have hsq_sym : (G.adjMatrix ℝ ^ 2) j i = (G.adjMatrix ℝ ^ 2) i j := by
      rw [← card_commonNeighborFinset_eq_adjMatrix_sq G j i,
        ← card_commonNeighborFinset_eq_adjMatrix_sq G i j, commonNeighborFinset_comm]
    rw [hsq_sym, hsq] at hdiff
    have hdiff' : ((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card =
        (G.degree j : ℝ) + (G.degree i : ℝ) -
          2 * ((commonNeighborFinset G j i).card : ℝ) := by
      linarith
    rw [lcpWeightMatrix_apply_of_adj G hdeg α δ hij, hdiff']
    simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.vecMulVec_apply, Pi.one_apply, invDegreeVec_apply,
      SimpleGraph.adjMatrix_apply, hij, ↓reduceIte, mul_one, one_mul]
    rw [hsq]
    field_simp [hdi, hdj]
    ring
  · rw [lcpWeightMatrix_apply_of_not_adj G α δ hij]
    simp [Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply, hij]

/-- Equation `\eqref{gov_eq_matrix_not_4}`: the discrete position increment `x[k+1] - x[k]`
equals `((u x^T - x u^T) ⊙ W) *ᵥ u` when `G` has no isolated vertices. -/
theorem lcpStep_sub_self_eq_hadamard (hdeg : ∀ i : V, 0 < G.degree i) (α δ : ℝ) (x : V → ℝ) :
    (fun i ↦ lcpStep G α δ x i - x i) =
      ((Matrix.vecMulVec 1 x - Matrix.vecMulVec x 1) ⊙ lcpWeightMatrix G α δ) *ᵥ 1 := by
  ext i
  simp only [lcpStep_def, add_sub_cancel_left, Matrix.mulVec, dotProduct, Matrix.hadamard_apply,
    Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one, one_mul]
  have hsum :
      ∑ j : V, (x j - x i) * lcpWeightMatrix G α δ i j =
        ∑ j ∈ G.neighborFinset i, (x j - x i) * lcpWeightMatrix G α δ i j := by
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
    intro j _ hj
    rw [mem_neighborFinset] at hj
    rw [lcpWeightMatrix_apply_of_not_adj G α δ hj, mul_zero]
  rw [hsum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_neighborFinset] at hj
  rw [lcpWeightMatrix_apply_of_adj G hdeg α δ hj]
  ring

end AppendixA

section Theorem1

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem 1** (`\label{clustering_law_additive_matrix_form}`,
`\eqref{clustering_law_matrix_equation}`): when `G` has no isolated vertices, one discrete-time
additive LCP step satisfies `x[k+1] = (I + W - diag(W *ᵥ u)) *ᵥ x[k]`. -/
theorem lcpStep_eq_lcpOperator_mulVec (hdeg : ∀ i : V, 0 < G.degree i) (α δ : ℝ) (x : V → ℝ) :
    lcpStep G α δ x = lcpOperator G α δ *ᵥ x := by
  have hinc := congrFun (lcpStep_sub_self_eq_hadamard G hdeg α δ x)
  ext i
  have hi := hinc i
  have hrhs :
      (((Matrix.vecMulVec 1 x - Matrix.vecMulVec x 1) ⊙ lcpWeightMatrix G α δ) *ᵥ 1) i =
        (lcpWeightMatrix G α δ *ᵥ x) i -
          (Matrix.diagonal (lcpWeightMatrix G α δ *ᵥ 1) *ᵥ x) i := by
    rw [Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Pi.one_apply, one_mul, mul_one, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrhs] at hi
  have hop :
      (lcpOperator G α δ *ᵥ x) i =
        x i + ((lcpWeightMatrix G α δ *ᵥ x) i -
          (Matrix.diagonal (lcpWeightMatrix G α δ *ᵥ 1) *ᵥ x) i) := by
    simp only [lcpOperator_def, lcpGenerator_def, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply]
  linarith

/-- **Theorem 1** (`\label{clustering_law_additive_matrix_form}`,
`\eqref{solution_positionvector}`): when `G` has no isolated vertices, the discrete-time
trajectory satisfies `x[k] = (I + W - diag(W *ᵥ u))^k *ᵥ x[0]`. -/
theorem lcpTrajectory_eq_pow_mulVec (hdeg : ∀ i : V, 0 < G.degree i) (α δ : ℝ) (x₀ : V → ℝ)
    (k : ℕ) : lcpTrajectory G α δ x₀ k = (lcpOperator G α δ ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp [lcpTrajectory_zero]
  | succ k ih =>
    rw [lcpTrajectory_succ, lcpStep_eq_lcpOperator_mulVec G hdeg, ih, Matrix.mulVec_mulVec,
      ← pow_succ']

end

/-- Specialization of `lcpTrajectory_eq_pow_mulVec` to the 1-based equidistant initial position
vector `lcpInitPos N = [1, 2, ..., N]^T`. -/
theorem lcpTrajectory_initPos {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin N, 0 < G.degree i) (α δ : ℝ) (k : ℕ) :
    lcpTrajectory G α δ (lcpInitPos N) k = (lcpOperator G α δ ^ k) *ᵥ lcpInitPos N :=
  lcpTrajectory_eq_pow_mulVec G hdeg α δ (lcpInitPos N) k

end Theorem1

section Property1

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Necessary and sufficient entrywise characterization of nonnegativity of the LCP operator
`I + W - diag(W *ᵥ u)`. -/
theorem lcpOperator_nonneg_iff (α δ : ℝ) :
    (∀ i j, 0 ≤ lcpOperator G α δ i j) ↔
      (∀ i j, G.Adj i j → 0 ≤ lcpWeightMatrix G α δ i j) ∧
        (∀ i, ∑ j, lcpWeightMatrix G α δ i j ≤ 1) := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun ⟨hadj, hsum⟩ i j ↦ ?_⟩
  · rw [← lcpOperator_apply_of_ne G α δ (G.ne_of_adj hij)]
    exact h i j
  · have hdiag := h i i
    rw [lcpOperator_apply_self] at hdiag
    exact sub_nonneg.mp hdiag
  · by_cases hij : i = j
    · subst hij
      rw [lcpOperator_apply_self]
      exact sub_nonneg.mpr (hsum i)
    · rw [lcpOperator_apply_of_ne G α δ hij]
      by_cases had : G.Adj i j
      · exact hadj i j had
      · rw [lcpWeightMatrix_apply_of_not_adj G α δ had]

/-- Row-stochastic characterization of the LCP operator `I + W - diag(W *ᵥ u)`. -/
theorem lcpOperator_mem_rowStochastic_iff (α δ : ℝ) :
    lcpOperator G α δ ∈ Matrix.rowStochastic ℝ V ↔
      (∀ i j, G.Adj i j → 0 ≤ lcpWeightMatrix G α δ i j) ∧
        (∀ i, ∑ j, lcpWeightMatrix G α δ i j ≤ 1) := by
  rw [Matrix.mem_rowStochastic, and_iff_left (lcpOperator_mulVec_one G α δ),
    lcpOperator_nonneg_iff]

/-- **Repaired Property 1** (`\label{prop_M_non_negative}`, `\eqref{condition_1}`): under
`0 < G.minDegree` and `0 ≤ δ * (d_max - 1) ≤ α`, every entry of `W` is nonnegative. -/
theorem lcpWeightMatrix_nonneg_of_triangle (hmin : 0 < G.minDegree) {α δ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (htri₁ : δ * ((G.maxDegree : ℝ) - 1) ≤ α) (i j : V) :
    0 ≤ lcpWeightMatrix G α δ i j := by
  by_cases hij : G.Adj i j
  · have hdeg : ∀ k : V, 0 < G.degree k := fun k ↦ lt_of_lt_of_le hmin (G.minDegree_le_degree k)
    rw [lcpWeightMatrix_apply_of_adj G hdeg α δ hij]
    have hdenom : 0 < (G.degree i : ℝ) * (G.degree j : ℝ) := by
      have hi : (0 : ℝ) < G.degree i := Nat.cast_pos.mpr (hdeg i)
      have hj : (0 : ℝ) < G.degree j := Nat.cast_pos.mpr (hdeg j)
      positivity
    refine div_nonneg ?_ hdenom.le
    have hj_eq := congrArg (Nat.cast : ℕ → ℝ) (degree_eq_card_diff_add_card_common G j i)
    have hi_eq := congrArg (Nat.cast : ℕ → ℝ) (degree_eq_card_diff_add_card_common G i j)
    push_cast at hj_eq hi_eq
    rw [commonNeighborFinset_comm G i j] at hi_eq
    have hdi_le : (G.degree i : ℝ) ≤ (G.maxDegree : ℝ) :=
      Nat.cast_le.mpr (G.degree_le_maxDegree i)
    have hdj_le : (G.degree j : ℝ) ≤ (G.maxDegree : ℝ) :=
      Nat.cast_le.mpr (G.degree_le_maxDegree j)
    have hc_nn : (0 : ℝ) ≤ ((commonNeighborFinset G j i).card : ℝ) := Nat.cast_nonneg _
    have hdiff_le :
        (((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card) / 2 - 1 ≤
          (G.maxDegree : ℝ) - 1 := by
      linarith
    have hrep :
        δ * ((((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card) / 2 - 1) ≤
          δ * ((G.maxDegree : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hdiff_le hδ
    have hatt : α ≤ α * (((commonNeighborFinset G j i).card : ℝ) + 1) := by
      nlinarith
    linarith
  · rw [lcpWeightMatrix_apply_of_not_adj G α δ hij]

/-- **Repaired Property 1** (`\label{prop_M_non_negative}`, `\eqref{condition_2}`): under
`0 < G.minDegree` and `α + (δ / 2) * (1 - d_min / d_max) ≤ 1`, every row sum of `W` is at most
`1`. -/
theorem sum_lcpWeightMatrix_le_one_of_triangle (hmin : 0 < G.minDegree) {α δ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (htri₂ : α + (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ)) ≤ 1) (i : V) :
    ∑ j, lcpWeightMatrix G α δ i j ≤ 1 := by
  have hdeg : ∀ k : V, 0 < G.degree k := fun k ↦ lt_of_lt_of_le hmin (G.minDegree_le_degree k)
  have hdi_pos : (0 : ℝ) < (G.degree i : ℝ) := Nat.cast_pos.mpr (hdeg i)
  have hdi_ne : (G.degree i : ℝ) ≠ 0 := hdi_pos.ne'
  have hmax_pos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hmin G.minDegree_le_maxDegree)
  have hsum_eq :
      ∑ j : V, lcpWeightMatrix G α δ i j =
        ∑ j ∈ G.neighborFinset i, lcpWeightMatrix G α δ i j := by
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
    intro j _ hj
    rw [mem_neighborFinset] at hj
    exact lcpWeightMatrix_apply_of_not_adj G α δ hj
  have hterm :
      ∑ j ∈ G.neighborFinset i, lcpWeightMatrix G α δ i j =
        ((α + δ) / (G.degree i : ℝ)) *
            (∑ j ∈ G.neighborFinset i,
              (((commonNeighborFinset G j i).card : ℝ) + 1) / (G.degree j : ℝ)) -
          (δ / 2) * (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)⁻¹) - δ / 2 := by
    have hcongr :
        ∑ j ∈ G.neighborFinset i, lcpWeightMatrix G α δ i j =
          ∑ j ∈ G.neighborFinset i,
            (((α + δ) / (G.degree i : ℝ)) *
                ((((commonNeighborFinset G j i).card : ℝ) + 1) / (G.degree j : ℝ)) -
              (δ / 2) * (G.degree j : ℝ)⁻¹ - (δ / 2) * (G.degree i : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mem_neighborFinset] at hj
      have hdj_ne : (G.degree j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg j)).ne'
      have hj_eq := congrArg (Nat.cast : ℕ → ℝ) (degree_eq_card_diff_add_card_common G j i)
      have hi_eq := congrArg (Nat.cast : ℕ → ℝ) (degree_eq_card_diff_add_card_common G i j)
      push_cast at hj_eq hi_eq
      rw [commonNeighborFinset_comm G i j] at hi_eq
      have hdiff_sum :
          ((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card =
            (G.degree j : ℝ) + (G.degree i : ℝ) -
              2 * ((commonNeighborFinset G j i).card : ℝ) := by
        linarith
      rw [lcpWeightMatrix_apply_of_adj G hdeg α δ hj, hdiff_sum]
      field_simp [hdi_ne, hdj_ne]
      ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hconst : (G.degree i : ℝ) * ((δ / 2) * (G.degree i : ℝ)⁻¹) = δ / 2 := by
      field_simp [hdi_ne]
    rw [hconst]
  have hbound₁ :
      ∑ j ∈ G.neighborFinset i,
          (((commonNeighborFinset G j i).card : ℝ) + 1) / (G.degree j : ℝ) ≤
        (G.degree i : ℝ) := by
    calc
      ∑ j ∈ G.neighborFinset i,
          (((commonNeighborFinset G j i).card : ℝ) + 1) / (G.degree j : ℝ)
          ≤ ∑ _j ∈ G.neighborFinset i, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [mem_neighborFinset] at hj
        have hdj_pos : (0 : ℝ) < (G.degree j : ℝ) := Nat.cast_pos.mpr (hdeg j)
        have hle := card_commonNeighborFinset_add_one_le_degree G hj
        rw [commonNeighborFinset_comm] at hle
        exact (div_le_one hdj_pos).mpr (by exact_mod_cast hle)
      _ = (G.degree i : ℝ) := by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  have hmul₁ :
      ((α + δ) / (G.degree i : ℝ)) *
          (∑ j ∈ G.neighborFinset i,
            (((commonNeighborFinset G j i).card : ℝ) + 1) / (G.degree j : ℝ)) ≤
        α + δ := by
    have hcoeff : 0 ≤ (α + δ) / (G.degree i : ℝ) := div_nonneg (add_nonneg hα hδ) hdi_pos.le
    calc
      ((α + δ) / (G.degree i : ℝ)) *
          (∑ j ∈ G.neighborFinset i,
            (((commonNeighborFinset G j i).card : ℝ) + 1) / (G.degree j : ℝ))
          ≤ ((α + δ) / (G.degree i : ℝ)) * (G.degree i : ℝ) :=
        mul_le_mul_of_nonneg_left hbound₁ hcoeff
      _ = α + δ := by field_simp [hdi_ne]
  have hbound₂ :
      (G.minDegree : ℝ) / (G.maxDegree : ℝ) ≤
        ∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)⁻¹ := by
    have hsum_inv :
        (G.degree i : ℝ) * (G.maxDegree : ℝ)⁻¹ ≤
          ∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)⁻¹ := by
      calc
        (G.degree i : ℝ) * (G.maxDegree : ℝ)⁻¹ =
            ∑ _j ∈ G.neighborFinset i, (G.maxDegree : ℝ)⁻¹ := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
        _ ≤ ∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hdj_pos : (0 : ℝ) < (G.degree j : ℝ) := Nat.cast_pos.mpr (hdeg j)
          exact (inv_le_inv₀ hmax_pos hdj_pos).mpr (Nat.cast_le.mpr (G.degree_le_maxDegree j))
    have hmin_le :
        (G.minDegree : ℝ) / (G.maxDegree : ℝ) ≤ (G.degree i : ℝ) * (G.maxDegree : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.minDegree_le_degree i))
        (inv_nonneg.mpr hmax_pos.le)
    linarith
  have hmul₂ :
      (δ / 2) * ((G.minDegree : ℝ) / (G.maxDegree : ℝ)) ≤
        (δ / 2) * (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)⁻¹) :=
    mul_le_mul_of_nonneg_left hbound₂ (by linarith)
  rw [hsum_eq, hterm]
  linarith

/-- **Repaired Property 1**: under the linear feasibility triangle
with `0 < G.minDegree`, every entry of `lcpOperator G α δ` is nonnegative. -/
theorem lcpOperator_nonneg_of_triangle (hmin : 0 < G.minDegree) {α δ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (htri₁ : δ * ((G.maxDegree : ℝ) - 1) ≤ α)
    (htri₂ : α + (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ)) ≤ 1) (i j : V) :
    0 ≤ lcpOperator G α δ i j :=
  (lcpOperator_nonneg_iff G α δ).mpr
    ⟨fun a b _ ↦ lcpWeightMatrix_nonneg_of_triangle G hmin hα hδ htri₁ a b,
      sum_lcpWeightMatrix_le_one_of_triangle G hmin hα hδ htri₂⟩ i j

/-- **Repaired Property 1**: under the linear feasibility triangle
with `0 < G.minDegree`, `lcpOperator G α δ` belongs to `Matrix.rowStochastic ℝ V`. -/
theorem lcpOperator_mem_rowStochastic_of_triangle (hmin : 0 < G.minDegree) {α δ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (htri₁ : δ * ((G.maxDegree : ℝ) - 1) ≤ α)
    (htri₂ : α + (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ)) ≤ 1) :
    lcpOperator G α δ ∈ Matrix.rowStochastic ℝ V :=
  (lcpOperator_mem_rowStochastic_iff G α δ).mpr
    ⟨fun a b _ ↦ lcpWeightMatrix_nonneg_of_triangle G hmin hα hδ htri₁ a b,
      sum_lcpWeightMatrix_le_one_of_triangle G hmin hα hδ htri₂⟩

end Property1

section Property3

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Positivity of the Property 3 denominator `d_max - (1 + d_min / d_max) / 2` when
`1 < G.maxDegree`. -/
theorem prop_alpha_delta_denom_pos (hmax : 1 < G.maxDegree) :
    0 < (G.maxDegree : ℝ) - (1 + (G.minDegree : ℝ) / (G.maxDegree : ℝ)) / 2 := by
  have hmax_gt : (1 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hmax
  have hmax_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by linarith
  have hratio : (G.minDegree : ℝ) / (G.maxDegree : ℝ) ≤ 1 :=
    (div_le_one hmax_pos).mpr (Nat.cast_le.mpr G.minDegree_le_maxDegree)
  linarith

/-- **Repaired Property 3** (`\label{prop_alpha_delta}`, `\eqref{bounds_alpha}`): over the linear
feasibility triangle, `0 ≤ α ≤ 1`. -/
theorem prop_alpha_bounds (hmax : 1 < G.maxDegree) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (htri₂ : α + (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ)) ≤ 1) :
    0 ≤ α ∧ α ≤ 1 := by
  have hmax_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by
    have : (1 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hmax
    linarith
  have hratio : (G.minDegree : ℝ) / (G.maxDegree : ℝ) ≤ 1 :=
    (div_le_one hmax_pos).mpr (Nat.cast_le.mpr G.minDegree_le_maxDegree)
  have hnonneg : 0 ≤ (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ)) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hratio)
  exact ⟨hα, by linarith⟩

/-- **Repaired Property 3** (`\label{prop_alpha_delta}`, `\eqref{bounds_delta}`): over the linear
feasibility triangle, `0 ≤ δ ≤ (d_max - (1 + d_min / d_max) / 2)⁻¹`. -/
theorem prop_delta_bounds (hmax : 1 < G.maxDegree) {α δ : ℝ} (hδ : 0 ≤ δ)
    (htri₁ : δ * ((G.maxDegree : ℝ) - 1) ≤ α)
    (htri₂ : α + (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ)) ≤ 1) :
    0 ≤ δ ∧
      δ ≤ ((G.maxDegree : ℝ) - (1 + (G.minDegree : ℝ) / (G.maxDegree : ℝ)) / 2)⁻¹ := by
  have hdenom : 0 < (G.maxDegree : ℝ) - (1 + (G.minDegree : ℝ) / (G.maxDegree : ℝ)) / 2 :=
    prop_alpha_delta_denom_pos G hmax
  have hprod :
      δ * ((G.maxDegree : ℝ) - (1 + (G.minDegree : ℝ) / (G.maxDegree : ℝ)) / 2) ≤ 1 := by
    linarith
  refine ⟨hδ, ?_⟩
  rw [inv_eq_one_div, le_div_iff₀ hdenom]
  exact hprod

/-- Upper bound `≤ 1` on the vertex coordinate
`(d_max - 1) / (d_max - (1 + d_min / d_max) / 2)` from `\eqref{bounds_alpha}`. -/
theorem prop_alpha_vertex_le_one (hmax : 1 < G.maxDegree) :
    ((G.maxDegree : ℝ) - 1) /
      ((G.maxDegree : ℝ) - (1 + (G.minDegree : ℝ) / (G.maxDegree : ℝ)) / 2) ≤ 1 := by
  have hdenom : 0 < (G.maxDegree : ℝ) - (1 + (G.minDegree : ℝ) / (G.maxDegree : ℝ)) / 2 :=
    prop_alpha_delta_denom_pos G hmax
  have hmax_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by
    have : (1 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hmax
    linarith
  have hratio : (G.minDegree : ℝ) / (G.maxDegree : ℝ) ≤ 1 :=
    (div_le_one hmax_pos).mpr (Nat.cast_le.mpr G.minDegree_le_maxDegree)
  rw [div_le_one hdenom]
  linarith

/-- Combined Property 1 and Property 3 consequence on the linear feasibility triangle when
`1 ≤ G.minDegree` and `1 < G.maxDegree`. -/
theorem prop_alpha_delta_of_triangle [DecidableEq V] (hmin : 1 ≤ G.minDegree)
    (hmax : 1 < G.maxDegree) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (htri₁ : δ * ((G.maxDegree : ℝ) - 1) ≤ α)
    (htri₂ : α + (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ)) ≤ 1) :
    lcpOperator G α δ ∈ Matrix.rowStochastic ℝ V ∧
      (0 ≤ α ∧ α ≤ 1) ∧
      (0 ≤ δ ∧
        δ ≤ ((G.maxDegree : ℝ) - (1 + (G.minDegree : ℝ) / (G.maxDegree : ℝ)) / 2)⁻¹) :=
  ⟨lcpOperator_mem_rowStochastic_of_triangle G hmin hα hδ htri₁ htri₂,
    prop_alpha_bounds G hmax hα hδ htri₂, prop_delta_bounds G hmax hδ htri₁ htri₂⟩

end Property3

end Papers.arxiv_2209_11617
