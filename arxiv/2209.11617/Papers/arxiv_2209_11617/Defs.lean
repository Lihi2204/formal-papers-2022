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

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Core Definitions and Neighbor Identities for the Linear Clustering Process

This module defines the fundamental graph-theoretic and matrix objects for the Linear Clustering
Process (LCP) of Jokić and Van Mieghem (`arXiv:2209.11617v1`) on a finite simple graph
`G : SimpleGraph V`, together with foundational neighborhood cardinality identities, symmetry,
row-sum properties, and bridges to `Matrix.outLaplacian`.

## Main declarations

* Neighborhood set identities (Section `\ref{Sec:Network_Clustering}`):
  `diffNeighbors`, `commonNeighborFinset`, `degree_eq_card_diff_add_card_common`,
  `card_commonNeighborFinset_eq_adjMatrix_sq_nat`, `card_commonNeighborFinset_eq_adjMatrix_sq`,
  `adjMatrix_sq_diag_eq_degree`, `card_diffNeighbors_eq_adjMatrix_sq_sub`,
  `card_symmDiff_neighbors_eq`, `card_commonNeighborFinset_add_one_le_degree`.
* LCP operators and trajectories (Section `\ref{Sec_dynamic_clustering}`):
  `lcpWeightMatrix`, `lcpGenerator`, `lcpOperator`, `lcpStep`, `lcpTrajectory`, `lcpInitPos`,
  `lcpMultStep`, `inv_degMatrix_eq_diagonal`, `lcpWeightMatrix_apply`,
  `lcpWeightMatrix_apply_of_adj`, `lcpWeightMatrix_diag`, `isSymm_lcpWeightMatrix`,
  `isSymm_lcpOperator`, `lcpGenerator_eq_neg_outLaplacian`, `lcpGenerator_mulVec_one`,
  `lcpOperator_mulVec_one`.

## Source correspondence

Formalizes Section 2 (`\label{Sec:Network_Clustering}`, equations
`\eqref{eq_degree_in_set_notation}`–`\eqref{common_neig_set_not}`) and definitions from
Section 3 (`\label{Sec_dynamic_clustering}`, equations
`\eqref{clustering_law_discrete_time}`–`\eqref{def_matrix_W_element}`) of `arXiv:2209.11617v1`.

## Formalization Notes

None in this definitions module. Equations involving `\Delta^{-1}` carry the standing
non-isolation assumption `∀ i, 0 < G.degree i` so that `(G.degMatrix ℝ)⁻¹` is nonzero.
-/

public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2209_11617

section NeighborhoodIdentities

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The finset of neighbors of `i` in `G` that are not neighbors of `j`, denoted
`\mathcal{N}_i \setminus \mathcal{N}_j`. -/
def diffNeighbors (i j : V) : Finset V :=
  G.neighborFinset i \ G.neighborFinset j

/-- Definitional expansion of `diffNeighbors`. -/
theorem diffNeighbors_def (i j : V) :
    diffNeighbors G i j = G.neighborFinset i \ G.neighborFinset j := by
  rfl

@[simp]
theorem mem_diffNeighbors {i j k : V} :
    k ∈ diffNeighbors G i j ↔ G.Adj i k ∧ ¬G.Adj j k := by
  simp [diffNeighbors_def, mem_neighborFinset]

/-- The finset of common neighbors of `i` and `j` in `G`, denoted
`\mathcal{N}_i \cap \mathcal{N}_j`. -/
def commonNeighborFinset (i j : V) : Finset V :=
  G.neighborFinset i ∩ G.neighborFinset j

/-- Definitional expansion of `commonNeighborFinset`. -/
theorem commonNeighborFinset_def (i j : V) :
    commonNeighborFinset G i j = G.neighborFinset i ∩ G.neighborFinset j := by
  rfl

@[simp]
theorem mem_commonNeighborFinset {i j k : V} :
    k ∈ commonNeighborFinset G i j ↔ G.Adj i k ∧ G.Adj j k := by
  simp [commonNeighborFinset_def, mem_neighborFinset]

theorem commonNeighborFinset_comm (i j : V) :
    commonNeighborFinset G i j = commonNeighborFinset G j i :=
  Finset.inter_comm _ _

/-- Identity `\eqref{eq_degree_in_set_notation}`: the degree of node `i` splits into neighbors
exclusive to `i` and neighbors shared with `j`. -/
theorem degree_eq_card_diff_add_card_common (i j : V) :
    G.degree i = (diffNeighbors G i j).card + (commonNeighborFinset G i j).card := by
  rw [← G.card_neighborFinset_eq_degree, diffNeighbors_def, commonNeighborFinset_def,
    Finset.card_sdiff_add_card_inter]

/-- Walk-counting bridge for `\eqref{common_neig_set_not}` over `ℕ`: the cardinality of
common neighbors of `i` and `j` equals `(A ^ 2) i j`. -/
theorem card_commonNeighborFinset_eq_adjMatrix_sq_nat (i j : V) :
    (commonNeighborFinset G i j).card = (G.adjMatrix ℕ ^ 2) i j := by
  rw [G.adjMatrix_pow_apply_eq_card_walk 2 i j]
  have e₁ : {p : G.Walk i j | p.length = 2} ≃ G.commonNeighbors i j :=
    G.walkLengthTwoEquivCommonNeighbors i j
  have hmem : ∀ k : V, k ∈ G.commonNeighbors i j ↔ k ∈ commonNeighborFinset G i j := by
    intro k
    simp [SimpleGraph.commonNeighbors_eq, mem_commonNeighborFinset]
  have e₂ : G.commonNeighbors i j ≃ {k : V // k ∈ commonNeighborFinset G i j} :=
    Equiv.subtypeEquivRight hmem
  exact (Fintype.card_congr (e₁.trans e₂)).trans (Fintype.card_coe _) |>.symm

/-- Identity `\eqref{common_neig_set_not}` over `ℝ`:
`|\mathcal{N}_i \cap \mathcal{N}_j| = (A^2)_{ij}`. -/
theorem card_commonNeighborFinset_eq_adjMatrix_sq (i j : V) :
    ((commonNeighborFinset G i j).card : ℝ) = (G.adjMatrix ℝ ^ 2) i j := by
  have hA : (G.adjMatrix ℕ).map (Nat.castRingHom ℝ) = G.adjMatrix ℝ := by
    ext a b
    simp [SimpleGraph.adjMatrix_apply]
  have hmap : (G.adjMatrix ℕ ^ 2).map (Nat.castRingHom ℝ) = G.adjMatrix ℝ ^ 2 := by
    rw [Matrix.map_pow, hA]
  rw [← hmap, Matrix.map_apply]
  simp [card_commonNeighborFinset_eq_adjMatrix_sq_nat]

/-- Diagonal of `A^2` equals the degree vector `d = A *ᵥ 1`. -/
theorem adjMatrix_sq_diag_eq_degree (i : V) :
    (G.adjMatrix ℝ ^ 2) i i = (G.degree i : ℝ) := by
  rw [pow_two, G.adjMatrix_mul_self_apply_self]

/-- Identity `|\mathcal{N}_i \setminus \mathcal{N}_j| = (A^2)_{ii} - (A^2)_{ij}`. -/
theorem card_diffNeighbors_eq_adjMatrix_sq_sub (i j : V) :
    ((diffNeighbors G i j).card : ℝ) =
      (G.adjMatrix ℝ ^ 2) i i - (G.adjMatrix ℝ ^ 2) i j := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (degree_eq_card_diff_add_card_common G i j)
  push_cast at h
  rw [← adjMatrix_sq_diag_eq_degree G i, card_commonNeighborFinset_eq_adjMatrix_sq G i j] at h
  linarith

/-- Symmetric difference neighbor identity:
`|\mathcal{N}_i \setminus \mathcal{N}_j| + |\mathcal{N}_j \setminus \mathcal{N}_i| =
(A^2)_{ii} + (A^2)_{jj} - 2(A^2)_{ij}`. -/
theorem card_symmDiff_neighbors_eq (i j : V) :
    ((diffNeighbors G i j).card : ℝ) + (diffNeighbors G j i).card =
      (G.adjMatrix ℝ ^ 2) i i + (G.adjMatrix ℝ ^ 2) j j - 2 * (G.adjMatrix ℝ ^ 2) i j := by
  rw [card_diffNeighbors_eq_adjMatrix_sq_sub G i j,
    card_diffNeighbors_eq_adjMatrix_sq_sub G j i]
  have hsym : (G.adjMatrix ℝ ^ 2) j i = (G.adjMatrix ℝ ^ 2) i j := by
    rw [← card_commonNeighborFinset_eq_adjMatrix_sq G j i,
      ← card_commonNeighborFinset_eq_adjMatrix_sq G i j, commonNeighborFinset_comm]
  linarith

/-- For adjacent vertices `i` and `j`, `i ∈ \mathcal{N}_j \setminus \mathcal{N}_i`
so `|\mathcal{N}_j \cap \mathcal{N}_i| + 1 ≤ d_j` and
`|\mathcal{N}_j \setminus \mathcal{N}_i| ≥ 1`. -/
theorem card_commonNeighborFinset_add_one_le_degree {i j : V} (hij : G.Adj i j) :
    (commonNeighborFinset G i j).card + 1 ≤ G.degree j := by
  have hi_diff : i ∈ diffNeighbors G j i := by
    simp [mem_diffNeighbors, hij.symm]
  have hpos : 1 ≤ (diffNeighbors G j i).card := Finset.card_pos.mpr ⟨i, hi_diff⟩
  have hdeg := degree_eq_card_diff_add_card_common G j i
  rw [commonNeighborFinset_comm] at hdeg
  omega

/-- For adjacent vertices `i` and `j`, `|\mathcal{N}_i \setminus \mathcal{N}_j| ≥ 1` and
`|\mathcal{N}_j \setminus \mathcal{N}_i| + |\mathcal{N}_i \setminus \mathcal{N}_j| ≥ 2`. -/
theorem two_le_card_diffNeighbors_add_of_adj {i j : V} (hij : G.Adj i j) :
    2 ≤ (diffNeighbors G j i).card + (diffNeighbors G i j).card := by
  have hi_diff : i ∈ diffNeighbors G j i := by
    simp [mem_diffNeighbors, hij.symm]
  have hj_diff : j ∈ diffNeighbors G i j := by
    simp [mem_diffNeighbors, hij]
  have h1 : 1 ≤ (diffNeighbors G j i).card := Finset.card_pos.mpr ⟨i, hi_diff⟩
  have h2 : 1 ≤ (diffNeighbors G i j).card := Finset.card_pos.mpr ⟨j, hj_diff⟩
  omega

end NeighborhoodIdentities

section LCPDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `N × N` topology-based LCP weight matrix `W` defined in `\eqref{def_martrix_W}`:
`W = (α + δ) Δ⁻¹ (A ⊙ A^2 + A) Δ⁻¹ - (δ / 2) (Δ⁻¹ A + A Δ⁻¹)`. -/
noncomputable def lcpWeightMatrix (α δ : ℝ) : Matrix V V ℝ :=
  (α + δ) • ((G.degMatrix ℝ)⁻¹ *
      (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) + G.adjMatrix ℝ) * (G.degMatrix ℝ)⁻¹) -
    (δ / 2) • ((G.degMatrix ℝ)⁻¹ * G.adjMatrix ℝ + G.adjMatrix ℝ * (G.degMatrix ℝ)⁻¹)

/-- Definitional expansion of `lcpWeightMatrix`. -/
theorem lcpWeightMatrix_def (α δ : ℝ) :
    lcpWeightMatrix G α δ =
      (α + δ) • ((G.degMatrix ℝ)⁻¹ *
          (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) + G.adjMatrix ℝ) * (G.degMatrix ℝ)⁻¹) -
        (δ / 2) • ((G.degMatrix ℝ)⁻¹ * G.adjMatrix ℝ + G.adjMatrix ℝ * (G.degMatrix ℝ)⁻¹) := by
  rfl

/-- The `N × N` LCP generator matrix `W - diag(W *ᵥ 1)`. -/
noncomputable def lcpGenerator (α δ : ℝ) : Matrix V V ℝ :=
  lcpWeightMatrix G α δ - Matrix.diagonal (lcpWeightMatrix G α δ *ᵥ 1)

/-- Definitional expansion of `lcpGenerator`. -/
theorem lcpGenerator_def (α δ : ℝ) :
    lcpGenerator G α δ =
      lcpWeightMatrix G α δ - Matrix.diagonal (lcpWeightMatrix G α δ *ᵥ 1) := by
  rfl

/-- The `N × N` discrete-time LCP operator `I + W - diag(W *ᵥ 1)`. -/
noncomputable def lcpOperator (α δ : ℝ) : Matrix V V ℝ :=
  1 + lcpGenerator G α δ

/-- Definitional expansion of `lcpOperator`. -/
theorem lcpOperator_def (α δ : ℝ) :
    lcpOperator G α δ = 1 + lcpGenerator G α δ := by
  rfl

/-- One discrete-time additive LCP step `\eqref{clustering_law_discrete_time}` updating position
vector `x : V → ℝ` at vertex `i`. -/
noncomputable def lcpStep (α δ : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i + ∑ j ∈ G.neighborFinset i,
    ((α * (((commonNeighborFinset G j i).card : ℝ) + 1) -
      (δ / 2) * (((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card - 2)) /
      ((G.degree j : ℝ) * (G.degree i : ℝ))) * (x j - x i)

/-- Definitional expansion of `lcpStep`. -/
theorem lcpStep_def (α δ : ℝ) (x : V → ℝ) (i : V) :
    lcpStep G α δ x i =
      x i + ∑ j ∈ G.neighborFinset i,
        ((α * (((commonNeighborFinset G j i).card : ℝ) + 1) -
          (δ / 2) * (((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card - 2)) /
          ((G.degree j : ℝ) * (G.degree i : ℝ))) * (x j - x i) := by
  rfl

/-- The discrete-time LCP trajectory `x[k]` starting from initial position vector `x₀`. -/
noncomputable def lcpTrajectory (α δ : ℝ) (x₀ : V → ℝ) : ℕ → (V → ℝ)
  | 0 => x₀
  | k + 1 => lcpStep G α δ (lcpTrajectory α δ x₀ k)

@[simp]
theorem lcpTrajectory_zero (α δ : ℝ) (x₀ : V → ℝ) :
    lcpTrajectory G α δ x₀ 0 = x₀ := by
  rfl

@[simp]
theorem lcpTrajectory_succ (α δ : ℝ) (x₀ : V → ℝ) (k : ℕ) :
    lcpTrajectory G α δ x₀ (k + 1) = lcpStep G α δ (lcpTrajectory G α δ x₀ k) := by
  rfl

/-- Standard 1-based equidistant initial position vector `x[0] = [1, 2, ..., N]^T` on `Fin N`. -/
def lcpInitPos (N : ℕ) (i : Fin N) : ℝ :=
  (i : ℝ) + 1

@[simp]
theorem lcpInitPos_apply (N : ℕ) (i : Fin N) :
    lcpInitPos N i = (i : ℝ) + 1 := by
  rfl

/-- One discrete-time multiplicative LCP step `\eqref{clustering_law_multiplicative}`. -/
noncomputable def lcpMultStep (α δ : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i * (1 + ∑ j ∈ G.neighborFinset i,
    ((α * (((commonNeighborFinset G j i).card : ℝ) + 1) -
      (δ / 2) * (((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card - 2)) /
      ((G.degree i : ℝ) * (G.degree j : ℝ))) * (x j - x i))

/-- Definitional expansion of `lcpMultStep`. -/
theorem lcpMultStep_def (α δ : ℝ) (x : V → ℝ) (i : V) :
    lcpMultStep G α δ x i =
      x i * (1 + ∑ j ∈ G.neighborFinset i,
        ((α * (((commonNeighborFinset G j i).card : ℝ) + 1) -
          (δ / 2) * (((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card - 2)) /
          ((G.degree i : ℝ) * (G.degree j : ℝ))) * (x j - x i)) := by
  rfl

/-- When `G` has no isolated vertices, `(G.degMatrix ℝ)⁻¹` equals the diagonal matrix of
inverse degrees `i ↦ (G.degree i : ℝ)⁻¹`. -/
theorem inv_degMatrix_eq_diagonal (hdeg : ∀ i : V, 0 < G.degree i) :
    (G.degMatrix ℝ)⁻¹ = Matrix.diagonal (fun i : V ↦ (G.degree i : ℝ)⁻¹) := by
  have hdeg_mat : G.degMatrix ℝ = Matrix.diagonal (fun i : V ↦ (G.degree i : ℝ)) := rfl
  have hunit : IsUnit (fun i : V ↦ (G.degree i : ℝ)) := by
    rw [Pi.isUnit_iff]
    intro i
    exact Ne.isUnit (Nat.cast_ne_zero.mpr (hdeg i).ne')
  rw [hdeg_mat, Matrix.inv_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Ring.inverse, hunit]
  · simp [hij]

/-- Entrywise expansion of `lcpWeightMatrix` matching `\eqref{def_matrix_W_element}` when `G`
has no isolated vertices. -/
theorem lcpWeightMatrix_apply (hdeg : ∀ i : V, 0 < G.degree i) (α δ : ℝ) (i j : V) :
    lcpWeightMatrix G α δ i j =
      if G.Adj i j then
        (α * (((commonNeighborFinset G j i).card : ℝ) + 1) -
          δ * ((((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card) / 2 - 1)) /
          ((G.degree i : ℝ) * (G.degree j : ℝ))
      else 0 := by
  rw [lcpWeightMatrix_def, inv_degMatrix_eq_diagonal G hdeg, Matrix.mul_assoc]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply]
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
    simp only [hij, ↓reduceIte, mul_one, one_mul]
    rw [hsq]
    have hdiff' : ((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card =
        (G.degree j : ℝ) + (G.degree i : ℝ) -
          2 * ((commonNeighborFinset G j i).card : ℝ) := by
      linarith
    rw [hdiff']
    field_simp [hdi, hdj]
    ring
  · simp [hij]

@[simp]
theorem lcpWeightMatrix_apply_of_not_adj (α δ : ℝ) {i j : V} (hij : ¬G.Adj i j) :
    lcpWeightMatrix G α δ i j = 0 := by
  have hdeg_mat : G.degMatrix ℝ = Matrix.diagonal (fun v : V ↦ (G.degree v : ℝ)) := rfl
  rw [lcpWeightMatrix_def, hdeg_mat, Matrix.inv_diagonal, Matrix.mul_assoc]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.hadamard_apply]
  simp [SimpleGraph.adjMatrix_apply, hij]

/-- Diagonal entries of `lcpWeightMatrix G α δ` vanish. -/
theorem lcpWeightMatrix_diag (α δ : ℝ) (i : V) :
    lcpWeightMatrix G α δ i i = 0 :=
  lcpWeightMatrix_apply_of_not_adj G α δ (G.loopless.irrefl i)

theorem lcpWeightMatrix_apply_of_adj (hdeg : ∀ i : V, 0 < G.degree i) (α δ : ℝ)
    {i j : V} (hij : G.Adj i j) :
    lcpWeightMatrix G α δ i j =
      (α * (((commonNeighborFinset G j i).card : ℝ) + 1) -
        δ * ((((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card) / 2 - 1)) /
        ((G.degree i : ℝ) * (G.degree j : ℝ)) := by
  rw [lcpWeightMatrix_apply G hdeg, ite_eq_left_iff.mpr (fun h ↦ (h hij).elim)]

/-- Symmetry of the LCP weight matrix `W`. -/
theorem isSymm_lcpWeightMatrix (α δ : ℝ) :
    (lcpWeightMatrix G α δ).IsSymm := by
  rw [lcpWeightMatrix_def]
  have hD : ((G.degMatrix ℝ)⁻¹).IsSymm := by
    have hdeg : G.degMatrix ℝ = Matrix.diagonal (fun i : V ↦ (G.degree i : ℝ)) := rfl
    rw [hdeg, Matrix.inv_diagonal]
    exact Matrix.isSymm_diagonal _
  have hA : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix
  have hA2 : (G.adjMatrix ℝ ^ 2).IsSymm := by
    rw [Matrix.IsSymm, pow_two, Matrix.transpose_mul, hA.eq]
  have hhad : (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) + G.adjMatrix ℝ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_hadamard, hA.eq, hA2.eq]
  have hterm1 : ((G.degMatrix ℝ)⁻¹ *
      (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) + G.adjMatrix ℝ) * (G.degMatrix ℝ)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hD.eq, hhad.eq, Matrix.mul_assoc]
  have hterm2 : ((G.degMatrix ℝ)⁻¹ * G.adjMatrix ℝ + G.adjMatrix ℝ * (G.degMatrix ℝ)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hD.eq, hA.eq, add_comm]
  exact (hterm1.smul _).sub (hterm2.smul _)

theorem isHermitian_lcpWeightMatrix (α δ : ℝ) :
    (lcpWeightMatrix G α δ).IsHermitian :=
  isSymm_lcpWeightMatrix G α δ

/-- `lcpGenerator G α δ` equals `-(lcpWeightMatrix G α δ).outLaplacian`. -/
theorem lcpGenerator_eq_neg_outLaplacian (α δ : ℝ) :
    lcpGenerator G α δ = -(lcpWeightMatrix G α δ).outLaplacian := by
  rw [lcpGenerator_def, Matrix.outLaplacian_def]
  have hout : (lcpWeightMatrix G α δ).outWeight = lcpWeightMatrix G α δ *ᵥ 1 := by
    ext i
    simp [Matrix.outWeight_def, Matrix.mulVec, dotProduct]
  rw [hout, neg_sub]

/-- Symmetry of `lcpGenerator G α δ`. -/
theorem isSymm_lcpGenerator (α δ : ℝ) :
    (lcpGenerator G α δ).IsSymm := by
  rw [lcpGenerator_def]
  exact (isSymm_lcpWeightMatrix G α δ).sub (Matrix.isSymm_diagonal _)

theorem isHermitian_lcpGenerator (α δ : ℝ) :
    (lcpGenerator G α δ).IsHermitian :=
  isSymm_lcpGenerator G α δ

/-- Symmetry of `lcpOperator G α δ`. -/
theorem isSymm_lcpOperator (α δ : ℝ) :
    (lcpOperator G α δ).IsSymm := by
  rw [lcpOperator_def]
  exact Matrix.isSymm_one.add (isSymm_lcpGenerator G α δ)

theorem isHermitian_lcpOperator (α δ : ℝ) :
    (lcpOperator G α δ).IsHermitian :=
  isSymm_lcpOperator G α δ

@[simp]
theorem lcpOperator_apply_of_ne (α δ : ℝ) {i j : V} (hij : i ≠ j) :
    lcpOperator G α δ i j = lcpWeightMatrix G α δ i j := by
  simp [lcpOperator_def, lcpGenerator_def, Matrix.one_apply_ne hij, hij]

@[simp]
theorem lcpOperator_apply_self (α δ : ℝ) (i : V) :
    lcpOperator G α δ i i = 1 - ∑ k : V, lcpWeightMatrix G α δ i k := by
  simp only [lcpOperator_def, lcpGenerator_def, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.sub_apply, Matrix.diagonal_apply_eq, lcpWeightMatrix_diag, zero_sub,
    Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  ring

/-- The all-ones vector lies in the kernel of `W - diag(W *ᵥ 1)`. -/
@[simp]
theorem lcpGenerator_mulVec_one (α δ : ℝ) :
    lcpGenerator G α δ *ᵥ 1 = 0 := by
  ext i
  simp [lcpGenerator_def, Matrix.sub_mulVec, Matrix.mulVec_diagonal]

/-- The all-ones vector is an eigenvector of `I + W - diag(W *ᵥ 1)` with eigenvalue `1`. -/
@[simp]
theorem lcpOperator_mulVec_one (α δ : ℝ) :
    lcpOperator G α δ *ᵥ 1 = 1 := by
  simp [lcpOperator_def, Matrix.add_mulVec, lcpGenerator_mulVec_one]

/-- Every row of `lcpOperator G α δ` sums to `1`. -/
@[simp]
theorem sum_row_lcpOperator (α δ : ℝ) (i : V) :
    ∑ j : V, lcpOperator G α δ i j = 1 := by
  have h := congrFun (lcpOperator_mulVec_one G α δ) i
  simpa [Matrix.mulVec, dotProduct] using h

end LCPDefinitions

end Papers.arxiv_2209_11617
