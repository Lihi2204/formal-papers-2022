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

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Hypergraph.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Real.Basic

/-!
# Notation, Candidate Hyperedges, and Incoherence Functionals

Lightweight base definitions and combinatorial properties from Sections 2–5 of Gong, Higham,
and Zygalakis (`arXiv:2207.13895v1`) on canonical Mathlib `Hypergraph V` carriers: hyperedge
cardinality range predicates, candidate edge families, hyperedge indicators, node-tuple and
total incoherence functionals, and permutation constraint sets. Matrix, Laplacian, and
spectral-connectedness definitions live in `Papers.arxiv_2207_13895.LaplacianDefs`.

## Source correspondence

-  (`main.tex`, lines 176–194):
  `HasEdgeCardRange`, `candidateEdges`, `edgeIndicator`, `permConstraintSet`, `permVectors`.
- , ,
   (lines 200–224, 296–300):
  `linearIncoherence`, `linearIncoherence_add_const`, `totalLinearIncoherence`,
  `higherDimLinearIncoherence`, `totalHigherDimLinearIncoherence`.
- , ,
  (lines 319–327, 417–421): `periodicIncoherence`, `periodicIncoherence_add_const`,
  `totalPeriodicIncoherence`, `totalIncoherence`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_13895

open scoped BigOperators

/-! ### 1. Hyperedge Cardinality Range and Candidate Edge Families -/

section HypergraphRange
variable {V : Type*}

/-- Predicate that every hyperedge `e ∈ G.edgeSet` satisfies `2 ≤ e.ncard ≤ T`. -/
def HasEdgeCardRange (G : Hypergraph V) (T : ℕ) : Prop :=
  ∀ e ∈ G.edgeSet, 2 ≤ e.ncard ∧ e.ncard ≤ T

/-- Unfolding lemma for `HasEdgeCardRange`. -/
lemma hasEdgeCardRange_def (G : Hypergraph V) (T : ℕ) :
    HasEdgeCardRange G T ↔ ∀ e ∈ G.edgeSet, 2 ≤ e.ncard ∧ e.ncard ≤ T := by
  unfold HasEdgeCardRange; rfl

/-- `HasEdgeCardRange G T` from finite edge set, minimum edge size `2`, and `G.maxRank ≤ T`. -/
theorem hasEdgeCardRange_of_maxRank {G : Hypergraph V} {T : ℕ}
    (hE : G.edgeSet.Finite) (h2 : ∀ e ∈ G.edgeSet, 2 ≤ e.ncard) (hT : G.maxRank ≤ T) :
    HasEdgeCardRange G T := by
  rw [hasEdgeCardRange_def]; exact fun e he ↦ ⟨h2 e he, (G.le_maxRank_of_mem hE he).trans hT⟩

/-- Every `TauCeti.UniformHypergraph r V` with `2 ≤ r ≤ T` satisfies `HasEdgeCardRange _ T`. -/
theorem hasEdgeCardRange_toHypergraph {r T : ℕ} (hr : 2 ≤ r) (hrT : r ≤ T)
    (H : TauCeti.UniformHypergraph r V) : HasEdgeCardRange H.toHypergraph T := by
  rw [hasEdgeCardRange_def]; intro e he; rw [H.toHypergraph_edgeSet] at he
  rcases he with ⟨f, hf, rfl⟩; rw [Set.ncard_coe_finset, H.edge_card f hf]; exact ⟨hr, hrT⟩

/-- Every `SimpleGraph V` viewed as a `2`-uniform hypergraph satisfies `HasEdgeCardRange _ T`. -/
theorem hasEdgeCardRange_simpleGraph_toHypergraph (G : SimpleGraph V) {T : ℕ} (hT : 2 ≤ T) :
    HasEdgeCardRange G.toHypergraph T := by
  rw [hasEdgeCardRange_def]; intro e he
  have hu : e.Finite ∧ e.ncard = 2 := G.toHypergraph_isUniform e he
  exact ⟨by omega, hu.2 ▸ hT⟩

/-- `HasEdgeCardRange G T` passes to any spanning subhypergraph `G.spanningSub S`. -/
theorem hasEdgeCardRange_spanningSub {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T)
    (S : Set (Set V)) : HasEdgeCardRange (G.spanningSub S) T := fun e he ↦
  hT e (G.mem_spanningSub_edgeSet_iff.mp he).2

/-- `HasEdgeCardRange G T` implies `G.IsBounded T`. -/
theorem HasEdgeCardRange.isBounded {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) :
    G.IsBounded T := fun _ he ↦
  ⟨Set.finite_of_ncard_pos (by have := (hT _ he).1; omega), (hT _ he).2⟩

end HypergraphRange

section CandidateEdges

/-- Collection `\mathcal{R}` of all candidate vertex subsets `R ⊆ V` with `2 ≤ |R| ≤ T`. -/
def candidateEdges (V : Type*) [Fintype V] (T : ℕ) : Finset (Finset V) :=
  Finset.univ.filter fun R ↦ 2 ≤ R.card ∧ R.card ≤ T

/-- Unfolding lemma for `candidateEdges`. -/
lemma candidateEdges_def (V : Type*) [Fintype V] (T : ℕ) :
    candidateEdges V T = Finset.univ.filter fun R ↦ 2 ≤ R.card ∧ R.card ≤ T := by
  unfold candidateEdges; rfl

variable {V : Type*} [Fintype V]

/-- Membership characterization for `candidateEdges V T`. -/
@[simp]
lemma mem_candidateEdges {T : ℕ} {R : Finset V} :
    R ∈ candidateEdges V T ↔ 2 ≤ R.card ∧ R.card ≤ T := by simp [candidateEdges_def]

/-- Every hyperedge in `G.edgeFinset` belongs to `candidateEdges V T` under `HasEdgeCardRange`. -/
lemma mem_candidateEdges_of_mem_edgeFinset {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) {R : Finset V} (hR : R ∈ G.edgeFinset) :
    R ∈ candidateEdges V T := by
  obtain ⟨h2, hleT⟩ := (hasEdgeCardRange_def G T).mp hT (R : Set V) (G.mem_edgeFinset.mp hR)
  rw [Set.ncard_coe_finset] at h2 hleT; exact mem_candidateEdges.mpr ⟨h2, hleT⟩

end CandidateEdges

section OrderAdjacency
variable {V : Type*}

/-- Hyperedge indicator `A_R ∈ {0, 1}` equal to `1` if `(R : Set V) ∈ G.edgeSet` else `0`. -/
noncomputable def edgeIndicator (G : Hypergraph V) (R : Finset V) : ℝ := by
  classical exact if (R : Set V) ∈ G.edgeSet then 1 else 0

/-- Unfolding lemma for `edgeIndicator`. -/
lemma edgeIndicator_def (G : Hypergraph V) (R : Finset V) :
    edgeIndicator G R = by classical exact if (R : Set V) ∈ G.edgeSet then 1 else 0 := by
  unfold edgeIndicator; rfl

/-- `edgeIndicator G R = 1` when `(R : Set V) ∈ G.edgeSet`. -/
@[simp]
lemma edgeIndicator_of_mem {G : Hypergraph V} {R : Finset V} (hR : (R : Set V) ∈ G.edgeSet) :
    edgeIndicator G R = 1 := by classical simp [edgeIndicator_def, hR]

/-- `edgeIndicator G R = 0` when `(R : Set V) ∉ G.edgeSet`. -/
@[simp]
lemma edgeIndicator_of_notMem {G : Hypergraph V} {R : Finset V} (hR : (R : Set V) ∉ G.edgeSet) :
    edgeIndicator G R = 0 := by classical simp [edgeIndicator_def, hR]

/-- `edgeIndicator G R = 1` when `R ∈ G.edgeFinset`. -/
lemma edgeIndicator_of_mem_edgeFinset [Fintype V] {G : Hypergraph V} {R : Finset V}
    (hR : R ∈ G.edgeFinset) : edgeIndicator G R = 1 := edgeIndicator_of_mem (G.mem_edgeFinset.mp hR)

/-- `edgeIndicator G R = 0` when `R ∉ G.edgeFinset`. -/
lemma edgeIndicator_of_notMem_edgeFinset [Fintype V] {G : Hypergraph V} {R : Finset V}
    (hR : R ∉ G.edgeFinset) : edgeIndicator G R = 0 :=
  edgeIndicator_of_notMem (mt G.mem_edgeFinset.mpr hR)

/-- `R ∈ G.edgeFinset` iff `edgeIndicator G R = 1`. -/
lemma mem_edgeFinset_iff_edgeIndicator_eq_one [Fintype V] {G : Hypergraph V} {R : Finset V} :
    R ∈ G.edgeFinset ↔ edgeIndicator G R = 1 := by
  by_cases hR : R ∈ G.edgeFinset
  · simp [hR, edgeIndicator_of_mem_edgeFinset hR]
  · simp [hR, edgeIndicator_of_notMem_edgeFinset hR]

/-- `edgeIndicator G R` is non-negative. -/
lemma edgeIndicator_nonneg (G : Hypergraph V) (R : Finset V) : 0 ≤ edgeIndicator G R := by
  classical by_cases hR : (R : Set V) ∈ G.edgeSet <;> simp [hR]

end OrderAdjacency

/-! ### 2. Node-Tuple, Total Incoherence, and Permutation Constraint Sets -/

section Incoherence

variable {V : Type*}

/-- Linear incoherence `I_lin(x, R) = ∑_{i,j ∈ R} (x_i - x_j)^2` on a vertex subset `R`. -/
def linearIncoherence (x : V → ℝ) (R : Finset V) : ℝ := ∑ i ∈ R, ∑ j ∈ R, (x i - x j) ^ 2

/-- Unfolding lemma for `linearIncoherence`. -/
lemma linearIncoherence_def (x : V → ℝ) (R : Finset V) :
    linearIncoherence x R = ∑ i ∈ R, ∑ j ∈ R, (x i - x j) ^ 2 := by unfold linearIncoherence; rfl

/-- `linearIncoherence x R` is non-negative. -/
lemma linearIncoherence_nonneg (x : V → ℝ) (R : Finset V) : 0 ≤ linearIncoherence x R :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `linearIncoherence` is invariant under negation `x ↦ -x`. -/
lemma linearIncoherence_neg (x : V → ℝ) (R : Finset V) :
    linearIncoherence (-x) R = linearIncoherence x R := by
  simp only [linearIncoherence_def, Pi.neg_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `linearIncoherence` is invariant under constant translations `x ↦ x + α`. -/
lemma linearIncoherence_add_const (x : V → ℝ) (α : ℝ) (R : Finset V) :
    linearIncoherence (fun i ↦ x i + α) R = linearIncoherence x R := by
  simp only [linearIncoherence_def, add_sub_add_right_eq_sub]

/-- `linearIncoherence` is equivariant under vertex permutations `σ : Equiv.Perm V`. -/
lemma linearIncoherence_comp_perm (ν : V → ℝ) (σ : Equiv.Perm V) (R : Finset V) :
    linearIncoherence (ν ∘ σ) R = linearIncoherence ν (R.map σ.toEmbedding) := by
  simp only [linearIncoherence_def, Finset.sum_map, Function.comp_apply, Equiv.coe_toEmbedding]
/-- Linear incoherence vanishes when all nodes in `R` overlap (`x_i = x_j`, line 478). -/
theorem linearIncoherence_eq_zero_of_const {x : V → ℝ} {R : Finset V}
    (hx : ∀ i ∈ R, ∀ j ∈ R, x i = x j) : linearIncoherence x R = 0 := by
  rw [linearIncoherence_def]; exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
    by rw [hx i hi j hj, sub_self, sq, zero_mul]

/-- Higher-dimensional linear incoherence `I_lin(X, R) = ∑_{i,j ∈ R} ‖X_i - X_j‖_2^2`. -/
noncomputable def higherDimLinearIncoherence {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (R : Finset V) : ℝ := ∑ i ∈ R, ∑ j ∈ R, ‖X i - X j‖ ^ 2

/-- Unfolding lemma for `higherDimLinearIncoherence`. -/
lemma higherDimLinearIncoherence_def {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (R : Finset V) :
    higherDimLinearIncoherence X R = ∑ i ∈ R, ∑ j ∈ R, ‖X i - X j‖ ^ 2 := by
  unfold higherDimLinearIncoherence; rfl

/-- `higherDimLinearIncoherence X R` is non-negative. -/
lemma higherDimLinearIncoherence_nonneg {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (R : Finset V) : 0 ≤ higherDimLinearIncoherence X R :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `higherDimLinearIncoherence` is equivariant under vertex permutations `σ : Equiv.Perm V`. -/
lemma higherDimLinearIncoherence_comp_perm {d : ℕ} (ν : V → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm V) (R : Finset V) :
    higherDimLinearIncoherence (ν ∘ σ) R = higherDimLinearIncoherence ν (R.map σ.toEmbedding) := by
  simp only [higherDimLinearIncoherence_def, Finset.sum_map, Function.comp_apply,
    Equiv.coe_toEmbedding]
/-- Higher-dimensional linear incoherence vanishes when all nodes in `R` overlap (line 478). -/
theorem higherDimLinearIncoherence_eq_zero_of_const {d : ℕ} {X : V → EuclideanSpace ℝ (Fin d)}
    {R : Finset V} (hX : ∀ i ∈ R, ∀ j ∈ R, X i = X j) : higherDimLinearIncoherence X R = 0 := by
  rw [higherDimLinearIncoherence_def]; exact Finset.sum_eq_zero fun i hi ↦
    Finset.sum_eq_zero fun j hj ↦ by rw [hX i hi j hj, sub_self, norm_zero, sq, zero_mul]

/-- Periodic incoherence `I_per(θ, R) = ∑_{i,j ∈ R} |e^{i θ_i} - e^{i θ_j}|^2`. -/
noncomputable def periodicIncoherence (θ : V → ℝ) (R : Finset V) : ℝ :=
  ∑ i ∈ R, ∑ j ∈ R, ‖Complex.exp (θ i * Complex.I) - Complex.exp (θ j * Complex.I)‖ ^ 2

/-- Unfolding lemma for `periodicIncoherence`. -/
lemma periodicIncoherence_def (θ : V → ℝ) (R : Finset V) :
    periodicIncoherence θ R =
      ∑ i ∈ R, ∑ j ∈ R, ‖Complex.exp (θ i * Complex.I) - Complex.exp (θ j * Complex.I)‖ ^ 2 := by
  unfold periodicIncoherence; rfl
/-- `periodicIncoherence θ R` is non-negative. -/
lemma periodicIncoherence_nonneg (θ : V → ℝ) (R : Finset V) : 0 ≤ periodicIncoherence θ R :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `periodicIncoherence` is invariant under constant phase shifts `θ ↦ θ + α`. -/
lemma periodicIncoherence_add_const (θ : V → ℝ) (α : ℝ) (R : Finset V) :
    periodicIncoherence (fun i ↦ θ i + α) R = periodicIncoherence θ R := by
  simp only [periodicIncoherence_def, Complex.ofReal_add, add_mul, Complex.exp_add, ← sub_mul,
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
/-- `periodicIncoherence` is equivariant under vertex permutations `σ : Equiv.Perm V`. -/
lemma periodicIncoherence_comp_perm (ν : V → ℝ) (σ : Equiv.Perm V) (R : Finset V) :
    periodicIncoherence (ν ∘ σ) R = periodicIncoherence ν (R.map σ.toEmbedding) := by
  simp only [periodicIncoherence_def, Finset.sum_map, Function.comp_apply, Equiv.coe_toEmbedding]
/-- Periodic incoherence vanishes when all nodes in `R` overlap (`θ_i = θ_j`, line 478). -/
theorem periodicIncoherence_eq_zero_of_const {θ : V → ℝ} {R : Finset V}
    (hθ : ∀ i ∈ R, ∀ j ∈ R, θ i = θ j) : periodicIncoherence θ R = 0 := by
  rw [periodicIncoherence_def]; exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
    by rw [hθ i hi j hj, sub_self, norm_zero, sq, zero_mul]

/-- Generic total hypergraph incoherence `η(G, x) = ∑_{R ∈ \mathcal{R}} c_{|R|} A_R I(x, R)`. -/
noncomputable def totalIncoherence {α : Type*} [Fintype V] (G : Hypergraph V) (T : ℕ)
    (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α) : ℝ :=
  ∑ R ∈ candidateEdges V T, c R.card * edgeIndicator G R * I x R
/-- Unfolding lemma for `totalIncoherence`. -/
lemma totalIncoherence_def {α : Type*} [Fintype V] (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    totalIncoherence G T c I x =
      ∑ R ∈ candidateEdges V T, c R.card * edgeIndicator G R * I x R := by
  unfold totalIncoherence; rfl

/-- Under `HasEdgeCardRange G T`, `totalIncoherence` reduces to the sum over `G.edgeFinset`. -/
theorem totalIncoherence_eq_sum_edges {α : Type*} [Fintype V] {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α) :
    totalIncoherence G T c I x = ∑ R ∈ G.edgeFinset, c R.card * I x R := by
  rw [totalIncoherence_def,
    ← Finset.sum_subset (fun R hR ↦ mem_candidateEdges_of_mem_edgeFinset hT hR)]
  · exact Finset.sum_congr rfl fun R hR ↦ by simp [edgeIndicator_of_mem_edgeFinset hR]
  · intro R _ hR; simp [edgeIndicator_of_notMem_edgeFinset hR]

/-- Total linear incoherence `η_lin(G, x)`. -/
noncomputable def totalLinearIncoherence [Fintype V] (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (x : V → ℝ) : ℝ := totalIncoherence G T c linearIncoherence x
/-- Unfolding lemma for `totalLinearIncoherence`. -/
lemma totalLinearIncoherence_def [Fintype V] (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (x : V → ℝ) :
    totalLinearIncoherence G T c x = totalIncoherence G T c linearIncoherence x := by
  unfold totalLinearIncoherence; rfl
/-- `totalLinearIncoherence` is invariant under negation `x ↦ -x`. -/
lemma totalLinearIncoherence_neg [Fintype V] (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (x : V → ℝ) :
    totalLinearIncoherence G T c (-x) = totalLinearIncoherence G T c x := by
  simp only [totalLinearIncoherence_def, totalIncoherence_def, linearIncoherence_neg]

/-- Total higher-dimensional linear incoherence `η_lin^{(d)}(G, X)`. -/
noncomputable def totalHigherDimLinearIncoherence {d : ℕ} [Fintype V] (G : Hypergraph V) (T : ℕ)
    (c : ℕ → ℝ) (X : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  totalIncoherence G T c higherDimLinearIncoherence X
/-- Unfolding lemma for `totalHigherDimLinearIncoherence`. -/
lemma totalHigherDimLinearIncoherence_def {d : ℕ} [Fintype V] (G : Hypergraph V) (T : ℕ)
    (c : ℕ → ℝ) (X : V → EuclideanSpace ℝ (Fin d)) :
    totalHigherDimLinearIncoherence G T c X =
      totalIncoherence G T c higherDimLinearIncoherence X := by
  unfold totalHigherDimLinearIncoherence; rfl

/-- Total periodic incoherence `η_per(G, θ)`. -/
noncomputable def totalPeriodicIncoherence [Fintype V] (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (θ : V → ℝ) : ℝ := totalIncoherence G T c periodicIncoherence θ
/-- Unfolding lemma for `totalPeriodicIncoherence`. -/
lemma totalPeriodicIncoherence_def [Fintype V] (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (θ : V → ℝ) :
    totalPeriodicIncoherence G T c θ = totalIncoherence G T c periodicIncoherence θ := by
  unfold totalPeriodicIncoherence; rfl

/-- Embeddings `x : V → α` obtained by permuting a fixed discrete alphabet `ν : V → α`. -/
def permConstraintSet {α : Type*} (ν : V → α) : Set (V → α) := {x | ∃ σ : Equiv.Perm V, x = ν ∘ σ}
/-- Unfolding lemma for `permConstraintSet`. -/
lemma permConstraintSet_def {α : Type*} (ν : V → α) :
    permConstraintSet ν = {x | ∃ σ : Equiv.Perm V, x = ν ∘ σ} := by unfold permConstraintSet; rfl
/-- Membership characterization for `permConstraintSet`. -/
@[simp]
lemma mem_permConstraintSet {α : Type*} {ν x : V → α} :
    x ∈ permConstraintSet ν ↔ ∃ σ : Equiv.Perm V, x = ν ∘ σ := by rw [permConstraintSet_def]; rfl
/-- Set `\mathcal{P}` of permutation vectors in `\mathbb{R}^n` containing `1, ..., n` (line 192). -/
def permVectors (n : ℕ) : Set (Fin n → ℝ) :=
  {p | ∃ σ : Equiv.Perm (Fin n), p = fun i ↦ ((σ i : ℕ) : ℝ) + 1}
/-- Unfolding lemma for `permVectors`. -/
lemma permVectors_def (n : ℕ) :
    permVectors n = {p | ∃ σ : Equiv.Perm (Fin n), p = fun i ↦ ((σ i : ℕ) : ℝ) + 1} := by
  unfold permVectors; rfl
/-- Membership characterization for `permVectors`. -/
@[simp]
lemma mem_permVectors {n : ℕ} {p : Fin n → ℝ} :
    p ∈ permVectors n ↔ ∃ σ : Equiv.Perm (Fin n), p = fun i ↦ ((σ i : ℕ) : ℝ) + 1 := by
  rw [permVectors_def]; rfl
/-- A vector `p : Fin n → ℝ` lies in `permVectors n` iff it contains each `1, ..., n` (line 192). -/
theorem mem_permVectors_iff_forall_mem_Icc {n : ℕ} {p : Fin n → ℝ} :
    p ∈ permVectors n ↔ ∀ k ∈ Finset.Icc 1 n, ∃ i : Fin n, p i = (k : ℝ) := by
  rw [mem_permVectors]; constructor
  · rintro ⟨σ, rfl⟩ k hk; obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    refine ⟨σ.symm ⟨k - 1, by omega⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]; exact_mod_cast (by omega : k - 1 + 1 = k)
  · intro hk; choose g hg using fun j : Fin n ↦ hk (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hinj : Function.Injective g := fun a b h ↦
      Fin.ext (Nat.succ.inj (Nat.cast_injective ((hg a).symm.trans (h ▸ hg b))))
    let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, rfl⟩)
    have hgi : ∀ i, g (e.symm i) = i := e.apply_symm_apply
    exact ⟨e.symm, funext fun i ↦ by simpa [hgi i] using hg (e.symm i)⟩
/-- Equivalence between `x ∈ permConstraintSet ν` and indexing `ν` by a permutation vector
`p ∈ permVectors n` (`x_i = ν_{p_i}`, line 425). -/
theorem mem_permConstraintSet_iff_exists_permVector {α : Type*} {n : ℕ} (ν x : Fin n → α) :
    x ∈ permConstraintSet ν ↔
      ∃ p ∈ permVectors n, ∀ i : Fin n, ∃ j : Fin n, p i = (j : ℝ) + 1 ∧ x i = ν j := by
  rw [mem_permConstraintSet]; constructor
  · rintro ⟨σ, rfl⟩; exact ⟨_, mem_permVectors.mpr ⟨σ, rfl⟩, fun i ↦ ⟨σ i, rfl, rfl⟩⟩
  · rintro ⟨p, hp, hpx⟩; obtain ⟨σ, rfl⟩ := mem_permVectors.mp hp
    refine ⟨σ, funext fun i ↦ ?_⟩; obtain ⟨j, hpj, hxj⟩ := hpx i
    have hij : σ i = j := Fin.ext (Nat.cast_injective (by linarith : ((σ i : ℕ) : ℝ) = (j : ℝ)))
    simp only [hxj, hij, Function.comp_apply]

/-- When `ν : V → α` is injective (distinct discrete values `{ν_1, …, ν_n}`, `main.tex:422-425`),
`x ∈ permConstraintSet ν` iff `x` is injective with `Set.range x = Set.range ν`. -/
theorem mem_permConstraintSet_iff_injective_range_eq {α : Type*}
    {ν : V → α} (hν : Function.Injective ν) (x : V → α) :
    x ∈ permConstraintSet ν ↔ Function.Injective x ∧ Set.range x = Set.range ν := by
  rw [mem_permConstraintSet]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨hν.comp σ.injective, by rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]⟩
  · rintro ⟨hx, hrange⟩
    have hex : ∀ i : V, ∃ j : V, ν j = x i :=
      fun i ↦ Set.mem_range.mp (hrange ▸ Set.mem_range_self i)
    choose σ hσ using hex
    have hσ_inj : Function.Injective σ := fun a b hab ↦
      hx ((hσ a).symm.trans (hab ▸ hσ b))
    have hσ_surj : Function.Surjective σ := fun j ↦ by
      obtain ⟨i, hi⟩ := Set.mem_range.mp (hrange.symm ▸ Set.mem_range_self j)
      exact ⟨i, hν ((hσ i).trans hi)⟩
    exact ⟨Equiv.ofBijective σ ⟨hσ_inj, hσ_surj⟩, funext fun i ↦ (hσ i).symm⟩

end Incoherence

end Papers.arxiv_2207_13895
