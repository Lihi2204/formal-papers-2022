module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Gong, Desmond J. Higham, Konstantinos
   Zygalakis, "Generative Hypergraph Models and Spectral Embedding", arXiv:2207.13895 (v1),
   https://arxiv.org/abs/2207.13895. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.Hypergraph.AdjacencyMatrix
public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2207_13895.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Order Adjacency, Hypergraph Laplacians, and Spectral Connectedness

Matrix, Laplacian, and spectral-connectedness definitions and properties from Sections 2–3 of
Gong, Higham, and Zygalakis (`arXiv:2207.13895v1`) on canonical Mathlib `Hypergraph V` carriers:
`t`-th order adjacency matrices `W^{[t]}`, degree matrices `D^{[t]}`, order Laplacians `L^{[t]}`,
the weighted hypergraph Laplacian `L = ∑_{t=2}^T c_t L^{[t]}`, the binarized connectivity graph,
and Assumption 3.1 (`SpectralConnectedAssump`).

## Source correspondence

-  (`main.tex`, lines 176–194):
  `orderAdjMatrix`, `orderDegMatrix`, `orderLaplacian`,
  `orderLaplacian_simpleGraph_toHypergraph`.
-  (lines 245–246):
  `hypergraphLaplacian`, `hypergraphLaplacian_two_const_one`, `posSemidef_orderLaplacian`,
  `eigenvaluesInc_orderLaplacian_zero`, `posSemidef_hypergraphLaplacian`.
-  (lines 248–260):
  `binarizedGraph`, `binarizedGraph_le_primalGraph`, `binarizedGraph_eq_primalGraph`,
  `vertexSet_eq_univ_of_connected`, `SpectralConnectedAssump`, `binarizedGraph_smul_weights`,
  `binarizedGraph_connected_iff_isConnected`.
- Canonical weighted-graph bridge: `hypergraphWeightedGraph`, `hypergraphWeightedGraph_graph`,
  `hypergraphWeightedGraph_laplacian`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_13895

open scoped BigOperators Matrix

/-! ### 1. Order Adjacency Matrices -/

section OrderAdjacency
variable {V : Type*}

/-- The `t`-th order adjacency matrix `W^{[t]}` of `G`. -/
noncomputable def orderAdjMatrix [Fintype V] [DecidableEq V] (G : Hypergraph V) (t : ℕ) :
    Matrix V V ℝ := (G.spanningSub {e : Set V | e.ncard = t}).unnormalizedAdjMatrix ℝ

/-- Unfolding lemma for `orderAdjMatrix`. -/
lemma orderAdjMatrix_def [Fintype V] [DecidableEq V] (G : Hypergraph V) (t : ℕ) :
    orderAdjMatrix G t = (G.spanningSub {e : Set V | e.ncard = t}).unnormalizedAdjMatrix ℝ := by
  unfold orderAdjMatrix; rfl

/-- Diagonal entries of `orderAdjMatrix G t` vanish. -/
@[simp]
lemma orderAdjMatrix_self [Fintype V] [DecidableEq V] (G : Hypergraph V) (t : ℕ) (i : V) :
    orderAdjMatrix G t i i = 0 := by rw [orderAdjMatrix_def, Hypergraph.unnormalizedAdjMatrix_self]

/-- Off-diagonal entries of `orderAdjMatrix G t` count `t`-edges containing `i` and `j`. -/
lemma orderAdjMatrix_of_ne [Fintype V] [DecidableEq V] (G : Hypergraph V) (t : ℕ)
    {i j : V} (hij : i ≠ j) :
    orderAdjMatrix G t i j =
      ((G.edgeFinset.filter fun R ↦ R.card = t ∧ i ∈ R ∧ j ∈ R).card : ℝ) := by
  rw [orderAdjMatrix_def, Hypergraph.unnormalizedAdjMatrix_apply,
    ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  congr 2; ext R
  simp only [Finset.mem_filter, Hypergraph.mem_edgeFinset, Hypergraph.mem_spanningSub_edgeSet_iff,
    Set.mem_ofPred_eq, Set.ncard_coe_finset]; tauto

/-- Off-diagonal entries of `orderAdjMatrix G t` as a sum over `candidateEdges V T`. -/
lemma orderAdjMatrix_of_ne_eq_sum [Fintype V] [DecidableEq V] (G : Hypergraph V) {T t : ℕ}
    (ht2 : 2 ≤ t) (htT : t ≤ T) {i j : V} (hij : i ≠ j) :
    orderAdjMatrix G t i j =
      ∑ R ∈ candidateEdges V T with R.card = t,
        edgeIndicator G R * (if i ∈ R then 1 else 0) * (if j ∈ R then 1 else 0) := by
  rw [orderAdjMatrix_of_ne G t hij]
  have hfilter :
      (G.edgeFinset.filter fun R ↦ R.card = t ∧ i ∈ R ∧ j ∈ R) =
        (candidateEdges V T).filter fun R ↦
          R.card = t ∧ R ∈ G.edgeFinset ∧ i ∈ R ∧ j ∈ R := by
    ext R; simp only [Finset.mem_filter, mem_candidateEdges]
    refine ⟨fun ⟨hR, hcard, hi, hj⟩ ↦ ?_, fun ⟨_, hcard, hR, hi, hj⟩ ↦ ⟨hR, hcard, hi, hj⟩⟩
    exact ⟨⟨hcard ▸ ht2, hcard ▸ htT⟩, hcard, hR, hi, hj⟩
  rw [hfilter, Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  by_cases hRG : R ∈ G.edgeFinset <;> by_cases hi : i ∈ R <;> by_cases hj : j ∈ R <;>
    simp [edgeIndicator_of_mem_edgeFinset, edgeIndicator_of_notMem_edgeFinset, hRG, hi, hj]

/-- `orderAdjMatrix G t` is symmetric. -/
lemma orderAdjMatrix_symm [Fintype V] [DecidableEq V] (G : Hypergraph V) (t : ℕ) (i j : V) :
    orderAdjMatrix G t i j = orderAdjMatrix G t j i := by
  rw [orderAdjMatrix_def]
  exact Matrix.IsSymm.apply
    ((G.spanningSub {e : Set V | e.ncard = t}).isSymm_unnormalizedAdjMatrix ℝ) j i

/-- `orderAdjMatrix G t` is Hermitian. -/
theorem isHermitian_orderAdjMatrix [Fintype V] [DecidableEq V] (G : Hypergraph V) (t : ℕ) :
    (orderAdjMatrix G t).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, orderAdjMatrix_symm G t j i]

/-- Every entry of `orderAdjMatrix G t` is non-negative. -/
lemma orderAdjMatrix_nonneg [Fintype V] [DecidableEq V] (G : Hypergraph V) (t : ℕ) (i j : V) :
    0 ≤ orderAdjMatrix G t i j := by
  by_cases hij : i = j
  · simp [hij]
  · rw [orderAdjMatrix_of_ne G t hij]; exact Nat.cast_nonneg _

/-- For a `t`-uniform hypergraph `G`, `orderAdjMatrix G t` equals `G.unnormalizedAdjMatrix ℝ`. -/
theorem orderAdjMatrix_eq_unnormalizedAdjMatrix [Fintype V] [DecidableEq V] {G : Hypergraph V}
    {t : ℕ} (hU : G.IsUniform t) : orderAdjMatrix G t = G.unnormalizedAdjMatrix ℝ := by
  have hsub : G.spanningSub {e : Set V | e.ncard = t} = G :=
    Hypergraph.ext (G.spanningSub_vertexSet _)
      (by rw [G.spanningSub_edgeSet, Set.inter_eq_right]; exact fun _ he ↦ hU.ncard_eq he)
  rw [orderAdjMatrix_def, hsub]

end OrderAdjacency

/-! ### 2. Hypergraph Laplacians and Assumption 3.1 -/

section Laplacians

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `t`-th order diagonal degree matrix `D^{[t]}_{ii} = ∑_{j ∈ V} W^{[t]}_{ij}`. -/
noncomputable def orderDegMatrix (G : Hypergraph V) (t : ℕ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : V, orderAdjMatrix G t i j

/-- Unfolding lemma for `orderDegMatrix`. -/
lemma orderDegMatrix_def (G : Hypergraph V) (t : ℕ) :
    orderDegMatrix G t = Matrix.diagonal fun i ↦ ∑ j : V, orderAdjMatrix G t i j := by
  unfold orderDegMatrix; rfl

/-- Diagonal entries of `orderDegMatrix G t`. -/
@[simp]
lemma orderDegMatrix_apply_self (G : Hypergraph V) (t : ℕ) (i : V) :
    orderDegMatrix G t i i = ∑ j : V, orderAdjMatrix G t i j := by simp [orderDegMatrix_def]

/-- Off-diagonal entries of `orderDegMatrix G t` vanish. -/
lemma orderDegMatrix_apply_of_ne (G : Hypergraph V) (t : ℕ) {i j : V} (hij : i ≠ j) :
    orderDegMatrix G t i j = 0 := by simp [orderDegMatrix_def, hij]

/-- The `t`-th order Laplacian matrix `L^{[t]} = D^{[t]} - W^{[t]}`. -/
noncomputable def orderLaplacian (G : Hypergraph V) (t : ℕ) : Matrix V V ℝ :=
  orderDegMatrix G t - orderAdjMatrix G t

/-- Unfolding lemma for `orderLaplacian`. -/
lemma orderLaplacian_def (G : Hypergraph V) (t : ℕ) :
    orderLaplacian G t = orderDegMatrix G t - orderAdjMatrix G t := by unfold orderLaplacian; rfl

/-- Diagonal entries of `orderLaplacian G t`. -/
@[simp]
lemma orderLaplacian_apply_self (G : Hypergraph V) (t : ℕ) (i : V) :
    orderLaplacian G t i i = ∑ j : V, orderAdjMatrix G t i j := by simp [orderLaplacian_def]

/-- Off-diagonal entries of `orderLaplacian G t`. -/
lemma orderLaplacian_apply_of_ne (G : Hypergraph V) (t : ℕ) {i j : V} (hij : i ≠ j) :
    orderLaplacian G t i j = -orderAdjMatrix G t i j := by
  simp [orderLaplacian_def, orderDegMatrix_apply_of_ne G t hij]

/-- `orderLaplacian G t` is symmetric. -/
lemma orderLaplacian_symm (G : Hypergraph V) (t : ℕ) (i j : V) :
    orderLaplacian G t i j = orderLaplacian G t j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [orderLaplacian_apply_of_ne G t hij, orderLaplacian_apply_of_ne G t (Ne.symm hij),
      orderAdjMatrix_symm G t i j]

/-- `orderLaplacian G t` is Hermitian. -/
theorem isHermitian_orderLaplacian (G : Hypergraph V) (t : ℕ) :
    (orderLaplacian G t).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, orderLaplacian_symm G t j i]

/-- The all-ones vector `1` lies in the kernel of `orderLaplacian G t`. -/
theorem orderLaplacian_mulVec_one (G : Hypergraph V) (t : ℕ) :
    orderLaplacian G t *ᵥ (1 : V → ℝ) = 0 := by
  ext i; simp [Matrix.mulVec, dotProduct, orderLaplacian_def, orderDegMatrix_def,
    Matrix.diagonal_apply]

/-- Quadratic-form identity for `orderLaplacian G t`. -/
theorem orderLaplacian_quadForm (G : Hypergraph V) (t : ℕ) (x : V → ℝ) :
    x ⬝ᵥ (orderLaplacian G t *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x i - x j) ^ 2 := by
  have h1 : x ⬝ᵥ (orderLaplacian G t *ᵥ x) =
      ∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x i * x i - x i * x j) := by
    rw [orderLaplacian_def, Matrix.sub_mulVec, dotProduct_sub]
    have hD : x ⬝ᵥ (orderDegMatrix G t *ᵥ x) =
        ∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x i * x i) := by
      simp only [dotProduct, Matrix.mulVec, orderDegMatrix_def, Matrix.diagonal_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hij ↦ by simp [hij.symm]) (by simp)]
      simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hW : x ⬝ᵥ (orderAdjMatrix G t *ᵥ x) =
        ∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x i * x j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hD, hW, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x j * x j - x j * x i) =
      ∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x i * x i - x i * x j) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [orderAdjMatrix_symm G t j i]
  have hsum : ∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x i - x j) ^ 2 =
      (∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x i * x i - x i * x j)) +
        (∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x j * x j - x j * x i)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Each `t`-th order Laplacian `L^{[t]}` is positive semi-definite. -/
theorem posSemidef_orderLaplacian (G : Hypergraph V) (t : ℕ) : (orderLaplacian G t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_orderLaplacian G t) fun x ↦ ?_
  rw [star_trivial, orderLaplacian_quadForm]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (orderAdjMatrix_nonneg G t i j) (sq_nonneg _))

/-- The smallest ascending eigenvalue of `orderLaplacian G t` is `0` when `1 ≤ Fintype.card V`. -/
theorem eigenvaluesInc_orderLaplacian_zero (G : Hypergraph V) (t : ℕ)
    (hcard : 1 ≤ Fintype.card V) :
    (isHermitian_orderLaplacian G t).eigenvaluesInc ⟨0, hcard⟩ = 0 := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · exfalso; simp [Fintype.card_eq_zero] at hcard
  · obtain ⟨i⟩ := hne
    have h1ne : (1 : V → ℝ) ≠ 0 := fun h ↦ by simpa using congr_fun h i
    have hle := @Matrix.IsHermitian.eigenvaluesInc_zero_le_rayleighQuotient
      _ _ _ (⟨i⟩ : Nonempty V) _ (isHermitian_orderLaplacian G t) (1 : V → ℝ) h1ne
    rw [Matrix.rayleighQuotient_def, orderLaplacian_mulVec_one, dotProduct_zero, zero_div] at hle
    exact le_antisymm hle ((posSemidef_orderLaplacian G t).eigenvaluesInc_nonneg ⟨0, hcard⟩)

/-- The weighted hypergraph Laplacian matrix `L = ∑_{t=2}^T c_t L^{[t]}`. -/
noncomputable def hypergraphLaplacian (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) : Matrix V V ℝ :=
  ∑ t ∈ Finset.Icc 2 T, c t • orderLaplacian G t

/-- Unfolding lemma for `hypergraphLaplacian`. -/
lemma hypergraphLaplacian_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) :
    hypergraphLaplacian G T c = ∑ t ∈ Finset.Icc 2 T, c t • orderLaplacian G t := by
  unfold hypergraphLaplacian; rfl

/-- Off-diagonal entries of `hypergraphLaplacian G T c`. -/
lemma hypergraphLaplacian_apply_of_ne (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    {i j : V} (hij : i ≠ j) :
    hypergraphLaplacian G T c i j = -∑ t ∈ Finset.Icc 2 T, c t * orderAdjMatrix G t i j := by
  simp [hypergraphLaplacian_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    orderLaplacian_apply_of_ne G _ hij, Finset.sum_neg_distrib]

/-- `hypergraphLaplacian G T c` is Hermitian. -/
theorem isHermitian_hypergraphLaplacian (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) :
    (hypergraphLaplacian G T c).IsHermitian := by
  ext i j; simp only [hypergraphLaplacian_def, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, star_trivial]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [orderLaplacian_symm G t j i]

/-- The all-ones vector `1` lies in the kernel of `hypergraphLaplacian G T c`. -/
theorem hypergraphLaplacian_mulVec_one (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) :
    hypergraphLaplacian G T c *ᵥ (1 : V → ℝ) = 0 := by
  ext i; simp [hypergraphLaplacian_def, Matrix.sum_mulVec, Matrix.smul_mulVec,
    orderLaplacian_mulVec_one G _]

/-- `hypergraphLaplacian G T c` is positive semi-definite whenever `c_t ≥ 0` for `2 ≤ t ≤ T`. -/
theorem posSemidef_hypergraphLaplacian (G : Hypergraph V) (T : ℕ) {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) : (hypergraphLaplacian G T c).PosSemidef := by
  rw [hypergraphLaplacian_def]
  exact Matrix.posSemidef_sum (Finset.Icc 2 T) fun t ht ↦
    (posSemidef_orderLaplacian G t).smul (hc t ht)

/-- For `T = 2` and unit weights `c ≡ 1`, `hypergraphLaplacian` equals `orderLaplacian G 2`. -/
theorem hypergraphLaplacian_two_const_one (G : Hypergraph V) :
    hypergraphLaplacian G 2 (fun _ ↦ 1) = orderLaplacian G 2 := by
  rw [hypergraphLaplacian_def, Finset.Icc_self, Finset.sum_singleton, one_smul]

/-- Viewing a simple graph `G` as a `2`-uniform hypergraph, `orderLaplacian G.toHypergraph 2`
coincides with `G.lapMatrix ℝ`. -/
theorem orderLaplacian_simpleGraph_toHypergraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    orderLaplacian G.toHypergraph 2 = G.lapMatrix ℝ := by
  have hadj : orderAdjMatrix G.toHypergraph 2 = G.adjMatrix ℝ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [orderAdjMatrix_eq_unnormalizedAdjMatrix G.toHypergraph_isUniform,
        Hypergraph.unnormalizedAdjMatrix_of_isUniform_two ℝ G.toHypergraph_isUniform hij,
        SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
      by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  have hdeg : orderDegMatrix G.toHypergraph 2 = G.degMatrix ℝ := by
    rw [orderDegMatrix_def, hadj, SimpleGraph.degMatrix]
    congr 1; ext i
    rw [SimpleGraph.degree_eq_sum_if_adj]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  rw [orderLaplacian_def, hdeg, hadj, SimpleGraph.lapMatrix]

/-- The binarized graph of `L`, with distinct vertices `i ≠ j` adjacent iff `L_{ij} ≠ 0`. -/
noncomputable def binarizedGraph (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ hypergraphLaplacian G T c i j ≠ 0
  symm := ⟨fun i j h ↦ by
    refine ⟨h.1.symm, ?_⟩
    have hsym : hypergraphLaplacian G T c j i = hypergraphLaplacian G T c i j := by
      have hh := congr_fun (congr_fun (isHermitian_hypergraphLaplacian G T c) i) j
      simpa [Matrix.conjTranspose_apply] using hh
    rw [hsym]; exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding lemma for `binarizedGraph`. -/
lemma binarizedGraph_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) :
    (binarizedGraph G T c).Adj = fun i j ↦ i ≠ j ∧ hypergraphLaplacian G T c i j ≠ 0 := by
  unfold binarizedGraph; rfl

/-- Adjacency characterization for `binarizedGraph G T c`. -/
@[simp]
lemma binarizedGraph_adj (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (i j : V) :
    (binarizedGraph G T c).Adj i j ↔ i ≠ j ∧ hypergraphLaplacian G T c i j ≠ 0 := by
  rw [binarizedGraph_def]

/-- `binarizedGraph G T c` is always a subgraph of `G.primalGraph`. -/
theorem binarizedGraph_le_primalGraph (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) :
    binarizedGraph G T c ≤ G.primalGraph := by
  intro i j hadj; rw [binarizedGraph_adj] at hadj; rw [Hypergraph.primalGraph_adj]
  refine ⟨hadj.1, ?_⟩; rw [hypergraphLaplacian_apply_of_ne G T c hadj.1, neg_ne_zero] at hadj
  obtain ⟨t, _, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hadj.2
  have hadj_ne : orderAdjMatrix G t i j ≠ 0 := right_ne_zero_of_mul htne
  rw [orderAdjMatrix_of_ne G t hadj.1, Nat.cast_ne_zero, Finset.card_ne_zero] at hadj_ne
  obtain ⟨R, hR⟩ := hadj_ne
  simp only [Finset.mem_filter, Hypergraph.mem_edgeFinset] at hR
  exact ⟨(R : Set V), hR.1, Finset.mem_coe.mpr hR.2.2.1, Finset.mem_coe.mpr hR.2.2.2⟩

/-- When `HasEdgeCardRange G T` and `0 < c t` for `2 ≤ t ≤ T`, `binarizedGraph` equals
`G.primalGraph`. -/
theorem binarizedGraph_eq_primalGraph {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) {c : ℕ → ℝ} (hc : ∀ t ∈ Finset.Icc 2 T, 0 < c t) :
    binarizedGraph G T c = G.primalGraph := by
  refine le_antisymm (binarizedGraph_le_primalGraph G T c) fun i j hadj ↦ ?_
  rw [Hypergraph.primalGraph_adj] at hadj
  rw [binarizedGraph_adj, hypergraphLaplacian_apply_of_ne G T c hadj.1, neg_ne_zero]
  refine ⟨hadj.1, ?_⟩
  suffices 0 < ∑ t ∈ Finset.Icc 2 T, c t * orderAdjMatrix G t i j from this.ne'
  obtain ⟨e, heG, hi, hj⟩ := hadj.2
  have hfin : e.Finite := e.toFinite; let R : Finset V := hfin.toFinset
  have hRcoe : (R : Set V) = e := hfin.coe_toFinset
  have hRG : R ∈ G.edgeFinset := G.mem_edgeFinset.mpr (hRcoe ▸ heG)
  obtain ⟨h2, hleT⟩ := (hasEdgeCardRange_def G T).mp hT e heG
  have hRcard : R.card ∈ Finset.Icc 2 T := by
    rw [Finset.mem_Icc, ← Set.ncard_coe_finset, hRcoe]; exact ⟨h2, hleT⟩
  have hpos_term : 0 < c R.card * orderAdjMatrix G R.card i j := by
    refine mul_pos (hc R.card hRcard) ?_
    rw [orderAdjMatrix_of_ne G R.card hadj.1, Nat.cast_pos, Finset.card_pos]
    exact ⟨R, Finset.mem_filter.mpr
      ⟨hRG, rfl, hfin.mem_toFinset.mpr hi, hfin.mem_toFinset.mpr hj⟩⟩
  exact Finset.sum_pos' (fun t ht ↦ mul_nonneg (hc t ht).le (orderAdjMatrix_nonneg G t i j))
    ⟨R.card, hRcard, hpos_term⟩

/-- If `binarizedGraph G T c` is connected and `2 ≤ Fintype.card V`, `G.vertexSet = Set.univ`. -/
theorem vertexSet_eq_univ_of_connected {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hconn : (binarizedGraph G T c).Connected) (hcard : 2 ≤ Fintype.card V) :
    G.vertexSet = Set.univ := by
  ext v; simp only [Set.mem_univ, iff_true]
  have hprimal : G.primalGraph.Connected := hconn.mono (binarizedGraph_le_primalGraph G T c)
  obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p⟩ := hprimal.preconnected v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ hadj _ =>
    obtain ⟨_, e, heG, hv, _⟩ := Hypergraph.primalGraph_adj.mp hadj
    exact G.subset_vertexSet_of_mem_edgeSet heG hv

/-- **Assumption 3.1**: connectivity of the binarized Laplacian
graph together with non-negative weights, `2 ≤ |V|`, and simplicity of `λ₂`. -/
structure SpectralConnectedAssump (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) : Prop where
  /-- The unweighted, undirected graph of nonzero off-diagonal entries of `L` is connected. -/
  connected : (binarizedGraph G T c).Connected
  /-- Hyperedge cardinality weights `c_t` for `2 ≤ t ≤ T` are non-negative. -/
  weights_nonneg : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t
  /-- At least two vertices are present so `λ₂` is defined. -/
  two_le_card : 2 ≤ Fintype.card V
  /-- `λ₂` is strictly smaller than `λ₃` whenever `3 ≤ |V|`. -/
  fiedler_simple : ∀ h3 : 3 ≤ Fintype.card V,
    (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc
        ⟨1, Nat.lt_of_lt_of_le (by decide) h3⟩ <
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨2, h3⟩

/-- Under `SpectralConnectedAssump G T c`, `G.vertexSet = Set.univ`. -/
theorem SpectralConnectedAssump.vertexSet_eq_univ {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hA : SpectralConnectedAssump G T c) : G.vertexSet = Set.univ :=
  vertexSet_eq_univ_of_connected hA.connected hA.two_le_card

/-- Scaling weights `c` by `α ≠ 0` leaves `binarizedGraph G T c` unchanged (`main.tex:683`). -/
theorem binarizedGraph_smul_weights (G : Hypergraph V) (T : ℕ) {α : ℝ} (hα : α ≠ 0)
    (c : ℕ → ℝ) :
    binarizedGraph G T (fun t ↦ α * c t) = binarizedGraph G T c := by
  ext i j
  simp only [binarizedGraph_adj, hypergraphLaplacian_def, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_ne_zero_iff]
  tauto

/-- Under `HasEdgeCardRange G T`, `0 < c t` for `2 ≤ t ≤ T`, `2 ≤ Fintype.card V`, and
`G.vertexSet = Set.univ`, `binarizedGraph G T c` is connected iff `G.IsConnected`. -/
theorem binarizedGraph_connected_iff_isConnected {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) {c : ℕ → ℝ} (hc : ∀ t ∈ Finset.Icc 2 T, 0 < c t)
    (hcard : 2 ≤ Fintype.card V) (hV : G.vertexSet = Set.univ) :
    (binarizedGraph G T c).Connected ↔ G.IsConnected := by
  rw [binarizedGraph_eq_primalGraph hT hc, SimpleGraph.connected_iff, Hypergraph.isConnected_def]
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro ⟨hpre, -⟩
    obtain ⟨v₀⟩ := hne
    refine ⟨⟨v₀, hV ▸ Set.mem_univ v₀⟩, fun u hu v hv ↦ ?_⟩
    rw [← @Hypergraph.primalGraph_induce_reachable_iff _ G ⟨u, hu⟩ ⟨v, hv⟩,
      SimpleGraph.reachable_iff_reflTransGen]
    have key : ∀ {x y : V} (hx : x ∈ G.vertexSet) (hy : y ∈ G.vertexSet),
        Relation.ReflTransGen G.primalGraph.Adj x y →
        Relation.ReflTransGen (G.primalGraph.induce G.vertexSet).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hx hy hrel
      induction hrel with
      | refl => exact .refl
      | @tail z _ _ hzw ih =>
        exact (ih (hV ▸ Set.mem_univ z)).tail (SimpleGraph.induce_adj.mpr hzw)
    exact key hu hv ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (hpre u v))
  · rintro ⟨-, hreach⟩
    refine ⟨fun u v ↦ ?_, hne⟩
    have hu : u ∈ G.vertexSet := hV ▸ Set.mem_univ u
    have hv : v ∈ G.vertexSet := hV ▸ Set.mem_univ v
    have hr := (@Hypergraph.primalGraph_induce_reachable_iff _ G ⟨u, hu⟩ ⟨v, hv⟩).mpr
      (hreach hu hv)
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have lift : ∀ {a b : G.vertexSet},
        Relation.ReflTransGen (G.primalGraph.induce G.vertexSet).Adj a b →
        Relation.ReflTransGen G.primalGraph.Adj a b := by
      intro a b hrel
      induction hrel with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail (SimpleGraph.induce_adj.mp hadj)
    exact (SimpleGraph.reachable_iff_reflTransGen _ _).mpr (lift hr)

/-- Canonical `SimpleGraph.WeightedGraph V` representation of `hypergraphLaplacian G T c` when
`0 ≤ c t` for `2 ≤ t ≤ T`, with underlying graph `binarizedGraph G T c` and off-diagonal edge
weights `-L_{ij} = ∑_{t=2}^T c_t W^{[t]}_{ij}`. -/
noncomputable def hypergraphWeightedGraph (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) : PaperLib.SimpleGraph.WeightedGraph V where
  graph := binarizedGraph G T c
  weight i j := if i = j then 0 else -hypergraphLaplacian G T c i j
  weight_symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      have hsym : hypergraphLaplacian G T c v u = hypergraphLaplacian G T c u v := by
        simpa [star_trivial] using (isHermitian_hypergraphLaplacian G T c).apply u v
      simp [huv, hvu, hsym]
  weight_pos_of_adj {u v} hadj := by
    rw [binarizedGraph_adj] at hadj
    rw [ite_eq_right_iff.mpr fun h ↦ (hadj.1 h).elim,
      hypergraphLaplacian_apply_of_ne G T c hadj.1, neg_neg]
    have hnonneg : 0 ≤ ∑ t ∈ Finset.Icc 2 T, c t * orderAdjMatrix G t u v :=
      Finset.sum_nonneg fun t ht ↦ mul_nonneg (hc t ht) (orderAdjMatrix_nonneg G t u v)
    have hne : ∑ t ∈ Finset.Icc 2 T, c t * orderAdjMatrix G t u v ≠ 0 := by
      have h := hadj.2
      rwa [hypergraphLaplacian_apply_of_ne G T c hadj.1, neg_ne_zero] at h
    exact lt_of_le_of_ne hnonneg hne.symm
  weight_eq_zero_of_not_adj {u v} hadj := by
    by_cases huv : u = v
    · simp [huv]
    · have hL : hypergraphLaplacian G T c u v = 0 := by
        by_contra hne
        exact hadj ((binarizedGraph_adj G T c u v).mpr ⟨huv, hne⟩)
      simp [huv, hL]

/-- Unfolding lemma for `hypergraphWeightedGraph`. -/
lemma hypergraphWeightedGraph_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) :
    (hypergraphWeightedGraph G T c hc).graph = binarizedGraph G T c ∧
      (hypergraphWeightedGraph G T c hc).weight =
        fun i j ↦ if i = j then 0 else -hypergraphLaplacian G T c i j := by
  unfold hypergraphWeightedGraph; exact ⟨rfl, rfl⟩

/-- The underlying simple graph of `hypergraphWeightedGraph G T c hc` is `binarizedGraph G T c`. -/
@[simp]
theorem hypergraphWeightedGraph_graph (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) :
    (hypergraphWeightedGraph G T c hc).graph = binarizedGraph G T c :=
  (hypergraphWeightedGraph_def G T c hc).1

/-- Edge weights of `hypergraphWeightedGraph G T c hc` are `-hypergraphLaplacian G T c i j`
off the diagonal and `0` on the diagonal. -/
@[simp]
theorem hypergraphWeightedGraph_weight_apply (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (i j : V) :
    (hypergraphWeightedGraph G T c hc).weight i j =
      if i = j then 0 else -hypergraphLaplacian G T c i j :=
  congr_fun (congr_fun (hypergraphWeightedGraph_def G T c hc).2 i) j

/-- The weighted graph Laplacian of `hypergraphWeightedGraph G T c hc` coincides with
`hypergraphLaplacian G T c`. -/
theorem hypergraphWeightedGraph_laplacian (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) :
    (hypergraphWeightedGraph G T c hc).laplacian = hypergraphLaplacian G T c := by
  ext i j
  let e : V → ℝ := Pi.single j (1 : ℝ)
  have hmul : ((hypergraphWeightedGraph G T c hc).laplacian *ᵥ e) i =
      (hypergraphWeightedGraph G T c hc).laplacian i j := by
    simp [e, Matrix.mulVec_single]
  rw [← hmul, PaperLib.SimpleGraph.WeightedGraph.laplacian_mulVec_apply_univ]
  by_cases hij : i = j
  · subst hij
    have hrow : ∑ k : V, hypergraphLaplacian G T c i k = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun (hypergraphLaplacian_mulVec_one G T c) i
    have hterm : ∀ k : V,
        (hypergraphWeightedGraph G T c hc).weight i k * (e i - e k) =
          -hypergraphLaplacian G T c i k +
            if k = i then hypergraphLaplacian G T c i k else 0 := fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [e]
      · simp [e, hki, Ne.symm hki]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      hrow]
    simp
  · rw [Finset.sum_eq_single j]
    · simp [e, hij]
    · intro k _ hkj
      simp [e, hij, hkj]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim

end Laplacians

end Papers.arxiv_2207_13895
