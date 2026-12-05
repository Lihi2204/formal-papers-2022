module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyuan Wang, Lin Dai, Lu Yang, Bo Bai,
   "Clustered Cell-Free Networking: A Graph Partitioning Approach", arXiv:2207.11641 (v1),
   https://arxiv.org/abs/2207.11641. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MultiwayCut.Objectives
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Clustered Cell-Free Networking

This module defines the bipartite network model, block weighted adjacency matrix, bipartite cut
functions, beam-constrained $M$-partitions, SINR and per-user rate objectives ($\mathcal{P}1$),
cut-constrained reformulation ($\mathcal{P}2$), exact $M$-way mincut problem ($\mathcal{P}3$),
meganode contraction ($\mathcal{P}4$), and best-beam-aligned partitions from
`Clustered_cell_free_networking.tex` (`arXiv:2207.11641v1`).

## Main declarations

- `Papers.arxiv_2207_11641.totalBeams`: total number of beams $N = \sum_{l=1}^L N_l$ across APs.
- `Papers.arxiv_2207_11641.bipartiteAdjMatrix`: block weighted adjacency matrix
  $\mathbf{A} = \begin{bmatrix} 0 & \mathbf{W} \\ \mathbf{W}^T & 0 \end{bmatrix}$.
- `Papers.arxiv_2207_11641.bipartitePairWeight`,
  `Papers.arxiv_2207_11641.bipartiteCut`: symmetric pair edge weight on
  `completeBipartiteGraph U B` and its `SimpleGraph.cutBoundary`.
- `Papers.arxiv_2207_11641.bipartiteCut_eq_matrix_sum`,
  `Papers.arxiv_2207_11641.bipartiteCut_eq_bipartite_sums`,
  `Papers.arxiv_2207_11641.sum_bipartiteCut_eq_two_mul_inter_sum`:
  exact bipartite cut and sumcut identities.
- `Papers.arxiv_2207_11641.IsBeamPartition`, `Papers.arxiv_2207_11641.beamPartitions`,
  `Papers.arxiv_2207_11641.IsIndexedPartition`: formalizations of $M$-partitions with at least
  one beam in every subnetwork ($C_m \cap B \ne \emptyset$).
- `Papers.arxiv_2207_11641.IsBestBeam`, `Papers.arxiv_2207_11641.normalizedWeight`,
  `Papers.arxiv_2207_11641.userSINR`, `Papers.arxiv_2207_11641.userRate`,
  `Papers.arxiv_2207_11641.perUserRate`, `Papers.arxiv_2207_11641.noiseTerm`,
  `Papers.arxiv_2207_11641.perUserRateLowerBound`: rate model and normalized weight matrix.
- `Papers.arxiv_2207_11641.IsP1Feasible`, `Papers.arxiv_2207_11641.IsP2Feasible`,
  `Papers.arxiv_2207_11641.optimalP3Cut`, `Papers.arxiv_2207_11641.maxSubnetworksP1`,
  `Papers.arxiv_2207_11641.maxSubnetworksP2`:
  optimization problems $\mathcal{P}1$--$\mathcal{P}3$.
- `Papers.arxiv_2207_11641.meganodeUsers`, `Papers.arxiv_2207_11641.reducedWeightMatrix`,
  `Papers.arxiv_2207_11641.reducedPairWeight`, `Papers.arxiv_2207_11641.reducedCut`,
  `Papers.arxiv_2207_11641.optimalP4Cut`, `Papers.arxiv_2207_11641.IsBestBeamAligned`,
  `Papers.arxiv_2207_11641.liftCutLabel`, `Papers.arxiv_2207_11641.optimalP3AlignedCut`:
  meganode reduced graph $\tilde{G}$ and best-beam-aligned partitions.

## Source correspondence

- `Clustered_cell_free_networking.tex` Section II.A, Eqs. (1)–(3)
- `Clustered_cell_free_networking.tex` Section II.B, Eqs. (5)–(12)
- `Clustered_cell_free_networking.tex` Section III.A, Eqs. (13)–(23)
- `Clustered_cell_free_networking.tex` Section III.B.1 & Appendix A, Eqs. (24)–(32)
-/

public section

namespace Papers.arxiv_2207_11641

open Finset Matrix SimpleGraph PaperLib

/-! ### 1. Bipartite Network Graph, Adjacency Matrix, and Cut Identities -/

section NetworkGraph

variable {U B R : Type*}

/-- Total number of beams $N = \sum_{l=1}^L N_l$ across $L$ access points. -/
def totalBeams {L : ℕ} (beamsPerAP : Fin L → ℕ) : ℕ :=
  ∑ l : Fin L, beamsPerAP l

lemma totalBeams_def {L : ℕ} (beamsPerAP : Fin L → ℕ) :
    totalBeams beamsPerAP = ∑ l : Fin L, beamsPerAP l := by
  unfold totalBeams; rfl

/-- When every access point has a single beam ($N_l = 1$), the total number of beams equals the
number of access points $L$. -/
@[simp]
lemma totalBeams_one (L : ℕ) : totalBeams (fun _ : Fin L ↦ 1) = L := by
  simp [totalBeams_def]

/-- Block weighted adjacency matrix
$\mathbf{A} = \begin{bmatrix} \mathbf{0} & \mathbf{W} \\ \mathbf{W}^T & \mathbf{0} \end{bmatrix}$
of the bipartite user--beam network. -/
def bipartiteAdjMatrix [Zero R] (W : Matrix U B R) : Matrix (U ⊕ B) (U ⊕ B) R :=
  Matrix.fromBlocks 0 W Wᵀ 0

lemma bipartiteAdjMatrix_def [Zero R] (W : Matrix U B R) :
    bipartiteAdjMatrix W = Matrix.fromBlocks 0 W Wᵀ 0 := by
  unfold bipartiteAdjMatrix; rfl

@[simp, grind =]
lemma bipartiteAdjMatrix_inl_inl [Zero R] (W : Matrix U B R) (u₁ u₂ : U) :
    bipartiteAdjMatrix W (.inl u₁) (.inl u₂) = 0 := by
  simp [bipartiteAdjMatrix_def]

@[simp, grind =]
lemma bipartiteAdjMatrix_inr_inr [Zero R] (W : Matrix U B R) (b₁ b₂ : B) :
    bipartiteAdjMatrix W (.inr b₁) (.inr b₂) = 0 := by
  simp [bipartiteAdjMatrix_def]

@[simp, grind =]
lemma bipartiteAdjMatrix_inl_inr [Zero R] (W : Matrix U B R) (u : U) (b : B) :
    bipartiteAdjMatrix W (.inl u) (.inr b) = W u b := by
  simp [bipartiteAdjMatrix_def]

@[simp, grind =]
lemma bipartiteAdjMatrix_inr_inl [Zero R] (W : Matrix U B R) (b : B) (u : U) :
    bipartiteAdjMatrix W (.inr b) (.inl u) = W u b := by
  simp [bipartiteAdjMatrix_def]

/-- The block adjacency matrix `bipartiteAdjMatrix W` is symmetric. -/
theorem isSymm_bipartiteAdjMatrix [Zero R] (W : Matrix U B R) :
    (bipartiteAdjMatrix W).IsSymm := by
  ext x y
  cases x <;> cases y <;> simp

/-- Symmetric unordered-pair weight induced by a user--beam weight matrix `W : Matrix U B R` on
`U ⊕ B`, giving `W u b` on user--beam pairs and `0` on same-side pairs. -/
def bipartitePairWeight [Zero R] (W : Matrix U B R) : Sym2 (U ⊕ B) → R :=
  Sym2.lift ⟨fun x y ↦ bipartiteAdjMatrix W x y, fun x y ↦ by
    cases x <;> cases y <;> simp⟩

lemma bipartitePairWeight_def [Zero R] (W : Matrix U B R) (e : Sym2 (U ⊕ B)) :
    bipartitePairWeight W e =
      Sym2.lift ⟨fun x y ↦ bipartiteAdjMatrix W x y, fun x y ↦ by
        cases x <;> cases y <;> simp⟩ e := by
  unfold bipartitePairWeight; rfl

@[simp, grind =]
lemma bipartitePairWeight_mk [Zero R] (W : Matrix U B R) (x y : U ⊕ B) :
    bipartitePairWeight W s(x, y) = bipartiteAdjMatrix W x y := by
  unfold bipartitePairWeight; rfl

lemma bipartitePairWeight_nonneg [Zero R] [Preorder R] {W : Matrix U B R}
    (hW : ∀ u b, 0 ≤ W u b) (x y : U ⊕ B) :
    0 ≤ bipartitePairWeight W s(x, y) := by
  cases x <;> cases y <;> simp [hW]

/-- Cut weight $\mathrm{cut}(S)$ of a vertex subset $S \subseteq U \sqcup B$ in the weighted
complete bipartite network graph `completeBipartiteGraph U B`. -/
noncomputable def bipartiteCut [Fintype U] [Fintype B] [AddCommMonoid R]
    (W : Matrix U B R) (S : Finset (U ⊕ B)) : R := by
  classical
  exact SimpleGraph.cutBoundary (completeBipartiteGraph U B) (bipartitePairWeight W) S

/-- `bipartiteCut W S` equals `SimpleGraph.cutBoundary` on `completeBipartiteGraph U B`. -/
lemma bipartiteCut_eq_cutBoundary [Fintype U] [Fintype B] [AddCommMonoid R]
    {hdec : DecidableRel (completeBipartiteGraph U B).Adj}
    (W : Matrix U B R) (S : Finset (U ⊕ B)) :
    bipartiteCut W S =
      @SimpleGraph.cutBoundary (U ⊕ B) R (completeBipartiteGraph U B) _ hdec
        (bipartitePairWeight W) _ S := by
  let _ := hdec
  unfold bipartiteCut
  congr!

/-- `bipartiteCut W S` equals the block adjacency matrix double sum
$\sum_{v_i \in S} \sum_{v_j \in \overline{S}} a_{i,j}$. -/
theorem bipartiteCut_eq_matrix_sum [Fintype U] [Fintype B] [DecidableEq U] [DecidableEq B]
    [AddCommMonoid R] (W : Matrix U B R) (S : Finset (U ⊕ B)) :
    bipartiteCut W S = ∑ v ∈ S, ∑ w ∈ Sᶜ, bipartiteAdjMatrix W v w := by
  classical
  rw [bipartiteCut_eq_cutBoundary (hdec := Classical.decRel _),
    SimpleGraph.cutBoundary_eq_sum_neighborFinset]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hsub :
      (∑ w ∈ (completeBipartiteGraph U B).neighborFinset v with w ∉ S,
          bipartitePairWeight W s(v, w)) =
        ∑ w ∈ Sᶜ, if (completeBipartiteGraph U B).Adj v w then
          bipartitePairWeight W s(v, w) else 0 := by
    have hL :
        (∑ w ∈ (completeBipartiteGraph U B).neighborFinset v with w ∉ S,
            bipartitePairWeight W s(v, w)) =
          ∑ w ∈ Finset.univ.filter (fun w ↦ (completeBipartiteGraph U B).Adj v w ∧ w ∉ S),
            bipartitePairWeight W s(v, w) :=
      Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl
    have hR :
        (∑ w ∈ Sᶜ, if (completeBipartiteGraph U B).Adj v w then
            bipartitePairWeight W s(v, w) else 0) =
          ∑ w ∈ Finset.univ.filter (fun w ↦ (completeBipartiteGraph U B).Adj v w ∧ w ∉ S),
            bipartitePairWeight W s(v, w) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext w; simp [and_comm]) fun _ _ ↦ rfl
    rw [hL, hR]
  rw [hsub]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases v <;> cases w <;> simp [completeBipartiteGraph]

/-- Bipartite expansion of the cut function:
$\mathrm{cut}(S) = \sum_{u \in S \cap U} \sum_{b \in B \setminus S} w_{u,b}
  + \sum_{b \in S \cap B} \sum_{u \in U \setminus S} w_{u,b}$. -/
theorem bipartiteCut_eq_bipartite_sums [Fintype U] [Fintype B] [DecidableEq U] [DecidableEq B]
    [AddCommMonoid R] (W : Matrix U B R) (S : Finset (U ⊕ B)) :
    bipartiteCut W S =
      (∑ u : U with Sum.inl u ∈ S, ∑ b : B with Sum.inr b ∉ S, W u b) +
        (∑ b : B with Sum.inr b ∈ S, ∑ u : U with Sum.inl u ∉ S, W u b) := by
  classical
  rw [bipartiteCut_eq_matrix_sum]
  have houter :
      (∑ v ∈ S, ∑ w ∈ Sᶜ, bipartiteAdjMatrix W v w) =
        (∑ u : U with Sum.inl u ∈ S, ∑ w ∈ Sᶜ, bipartiteAdjMatrix W (.inl u) w) +
          (∑ b : B with Sum.inr b ∈ S, ∑ w ∈ Sᶜ, bipartiteAdjMatrix W (.inr b) w) := by
    have hsplit :
        (∑ v ∈ S, ∑ w ∈ Sᶜ, bipartiteAdjMatrix W v w) =
          ∑ v : U ⊕ B, if v ∈ S then ∑ w ∈ Sᶜ, bipartiteAdjMatrix W v w else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [hsplit, Fintype.sum_sum_type, Finset.sum_filter, Finset.sum_filter]
  rw [houter]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcompl :
        (∑ w ∈ Sᶜ, bipartiteAdjMatrix W (.inl u) w) =
          ∑ w : U ⊕ B, if w ∉ S then bipartiteAdjMatrix W (.inl u) w else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl
    rw [hcompl, Fintype.sum_sum_type, Finset.sum_filter]
    simp
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcompl :
        (∑ w ∈ Sᶜ, bipartiteAdjMatrix W (.inr b) w) =
          ∑ w : U ⊕ B, if w ∉ S then bipartiteAdjMatrix W (.inr b) w else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl
    rw [hcompl, Fintype.sum_sum_type, Finset.sum_filter]
    simp

end NetworkGraph

/-! ### 2. Beam-Constrained $M$-Partitions and Sumcut Double Counting -/

section Partitions

variable {U B : Type*} {M : ℕ}

/-- A partition labeling `label : U ⊕ B → Fin M` satisfies the beam-presence constraint when every
subnetwork `m : Fin M` contains at least one beam ($C_m \cap B \neq \emptyset$). -/
def IsBeamPartition (label : U ⊕ B → Fin M) : Prop :=
  ∀ m : Fin M, ∃ b : B, label (.inr b) = m

lemma isBeamPartition_def (label : U ⊕ B → Fin M) :
    IsBeamPartition label = ∀ m : Fin M, ∃ b : B, label (.inr b) = m := by
  unfold IsBeamPartition; rfl

@[simp, grind =]
lemma isBeamPartition_iff (label : U ⊕ B → Fin M) :
    IsBeamPartition label ↔ ∀ m : Fin M, ∃ b : B, label (.inr b) = m := by
  unfold IsBeamPartition; exact Iff.rfl

/-- Every beam-constrained partition labeling is a proper vertex cut on `U ⊕ B`. -/
theorem isBeamPartition_imp_isProperCut [Fintype U] [Fintype B] {label : U ⊕ B → Fin M}
    (h : IsBeamPartition label) :
    SimpleGraph.IsProperCut label := by
  rw [SimpleGraph.isProperCut_iff]
  intro m
  obtain ⟨b, hb⟩ := h m
  exact ⟨.inr b, (SimpleGraph.mem_segment_iff label m (.inr b)).mpr hb⟩

/-- Permuting subnetwork labels preserves the beam-partition constraint. -/
lemma isBeamPartition_comp_perm_iff (σ : Equiv.Perm (Fin M)) (label : U ⊕ B → Fin M) :
    IsBeamPartition (σ ∘ label) ↔ IsBeamPartition label := by
  constructor
  · intro h m
    obtain ⟨b, hb⟩ := h (σ m)
    exact ⟨b, σ.injective hb⟩
  · intro h m
    obtain ⟨b, hb⟩ := h (σ.symm m)
    exact ⟨b, by simp [hb]⟩

/-- The finite set of all beam-constrained $M$-partitions on `U ⊕ B`. -/
noncomputable def beamPartitions (U B : Type*) [Fintype U] [Fintype B] (M : ℕ) :
    Finset (U ⊕ B → Fin M) := by
  classical exact Finset.univ.filter IsBeamPartition

@[simp, grind =]
lemma mem_beamPartitions_iff [Fintype U] [Fintype B] {label : U ⊕ B → Fin M} :
    label ∈ beamPartitions U B M ↔ IsBeamPartition label := by
  classical simp [beamPartitions]

/-- For `0 < M`, a beam-constrained $M$-partition exists if and only if `M ≤ Fintype.card B`. -/
theorem beamPartitions_nonempty_iff [Fintype U] [Fintype B] (hM : 0 < M) :
    (beamPartitions U B M).Nonempty ↔ M ≤ Fintype.card B := by
  classical
  constructor
  · rintro ⟨label, hmem⟩
    have hsurj : Function.Surjective (fun b : B ↦ label (.inr b)) :=
      mem_beamPartitions_iff.mp hmem
    simpa [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
  · intro hle
    have hcard : Fintype.card (Fin M) ≤ Fintype.card B := by simpa using hle
    obtain ⟨f⟩ := Function.Embedding.nonempty_iff_card_le.mpr hcard
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let g := Function.invFun f
    have hg : Function.Surjective g := Function.invFun_surjective f.injective
    let label : U ⊕ B → Fin M := Sum.elim (fun _ ↦ ⟨0, hM⟩) g
    refine ⟨label, mem_beamPartitions_iff.mpr fun m ↦ ?_⟩
    obtain ⟨b, hb⟩ := hg m
    exact ⟨b, hb⟩

/-- Explicit set-partition predicate for an indexed family $C_1, \dots, C_M \subseteq V$:
$\bigcup_{m=1}^M C_m = V$ and $C_m \cap C_{m'} = \emptyset$ for $m \ne m'$. -/
def IsIndexedPartition {V : Type*} [Fintype V] [DecidableEq V] (C : Fin M → Finset V) : Prop :=
  Finset.univ.biUnion C = Finset.univ ∧ ∀ m m', m ≠ m' → Disjoint (C m) (C m')

lemma isIndexedPartition_def {V : Type*} [Fintype V] [DecidableEq V] (C : Fin M → Finset V) :
    IsIndexedPartition C =
      (Finset.univ.biUnion C = Finset.univ ∧ ∀ m m', m ≠ m' → Disjoint (C m) (C m')) := by
  unfold IsIndexedPartition; rfl

lemma isIndexedPartition_segment {V : Type*} [Fintype V] [DecidableEq V]
    (label : V → Fin M) :
    IsIndexedPartition (SimpleGraph.segment label) :=
  ⟨SimpleGraph.biUnion_segment_eq_univ label,
    fun _ _ hne ↦ SimpleGraph.disjoint_segment_of_ne label hne⟩

/-- Every indexed partition `C : Fin M → Finset V` comes from a unique vertex labeling `V → Fin M`
whose segments agree with `C`. -/
theorem existsUnique_label_of_isIndexedPartition {V : Type*} [Fintype V] [DecidableEq V]
    {C : Fin M → Finset V} (hC : IsIndexedPartition C) :
    ∃! label : V → Fin M, ∀ m : Fin M, SimpleGraph.segment label m = C m := by
  have hex : ∀ v : V, ∃ m : Fin M, v ∈ C m := fun v ↦ by
    have hv : v ∈ Finset.univ.biUnion C := hC.1 ▸ Finset.mem_univ v
    simpa [Finset.mem_biUnion] using hv
  choose label hlabel using hex
  refine ⟨label, fun m ↦ ?_, fun label' hlabel' ↦ ?_⟩
  · ext v
    rw [SimpleGraph.mem_segment_iff]
    constructor
    · intro hm; exact hm ▸ hlabel v
    · intro hvC
      by_contra hne
      exact Finset.disjoint_left.mp (hC.2 m (label v) (Ne.symm hne)) hvC (hlabel v)
  · funext v
    have hv : v ∈ SimpleGraph.segment label' (label v) := by
      rw [hlabel' (label v)]
      exact hlabel v
    exact (SimpleGraph.mem_segment_iff label' (label v) v).mp hv

/-- Sumcut identity (double-counting cross edges via `SimpleGraph.cutValue`):
$\sum_{m=1}^M \mathrm{cut}(C_m) = 2 \cdot \mathrm{cutValue}(G, W, \mathrm{label})$. -/
theorem sum_bipartiteCut_eq_two_mul_cutValue [Fintype U] [Fintype B]
    {R : Type*} [Semiring R] {hdec : DecidableRel (completeBipartiteGraph U B).Adj}
    (W : Matrix U B R) (label : U ⊕ B → Fin M) :
    ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) =
      2 * @SimpleGraph.cutValue (U ⊕ B) R M (completeBipartiteGraph U B) _ hdec
        (bipartitePairWeight W) _ label := by
  let _ := hdec
  simp_rw [bipartiteCut_eq_cutBoundary (hdec := hdec)]
  exact (SimpleGraph.two_mul_cutValue_eq_sum_cutBoundary
    (completeBipartiteGraph U B) (bipartitePairWeight W) label).symm

/-- Total bipartite sumcut expressed directly as a double sum over user--beam pairs in distinct
subnetworks:
$\sum_{m=1}^M \mathrm{cut}(C_m) =
  2 \sum_{u \in U} \sum_{b \in B,\, \mathrm{label}(u) \ne \mathrm{label}(b)} w_{u,b}$. -/
theorem sum_bipartiteCut_eq_two_mul_sum [Fintype U] [Fintype B]
    {R : Type*} [CommRing R]
    (W : Matrix U B R) (label : U ⊕ B → Fin M) :
    ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) =
      2 * ∑ u : U, ∑ b : B with label (.inl u) ≠ label (.inr b), W u b := by
  classical
  have h1 :
      ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) =
        (∑ m : Fin M, ∑ u : U with Sum.inl u ∈ SimpleGraph.segment label m,
            ∑ b : B with Sum.inr b ∉ SimpleGraph.segment label m, W u b) +
          (∑ m : Fin M, ∑ b : B with Sum.inr b ∈ SimpleGraph.segment label m,
            ∑ u : U with Sum.inl u ∉ SimpleGraph.segment label m, W u b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact bipartiteCut_eq_bipartite_sums W (SimpleGraph.segment label m)
  have hL :
      (∑ m : Fin M, ∑ u : U with Sum.inl u ∈ SimpleGraph.segment label m,
          ∑ b : B with Sum.inr b ∉ SimpleGraph.segment label m, W u b) =
        ∑ u : U, ∑ b : B with label (.inl u) ≠ label (.inr b), W u b := by
    simp_rw [Finset.sum_filter, SimpleGraph.mem_segment_iff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp [eq_comm]
  have hR :
      (∑ m : Fin M, ∑ b : B with Sum.inr b ∈ SimpleGraph.segment label m,
          ∑ u : U with Sum.inl u ∉ SimpleGraph.segment label m, W u b) =
        ∑ u : U, ∑ b : B with label (.inl u) ≠ label (.inr b), W u b := by
    simp_rw [Finset.sum_filter, SimpleGraph.mem_segment_iff]
    rw [Finset.sum_comm]
    calc (∑ b : B, ∑ m : Fin M, if label (.inr b) = m then
            (∑ u : U, if ¬label (.inl u) = m then W u b else 0) else 0)
        = ∑ b : B, ∑ u : U, if label (.inl u) ≠ label (.inr b) then W u b else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_ite_eq]
          simp
      _ = ∑ u : U, ∑ b : B, if label (.inl u) ≠ label (.inr b) then W u b else 0 :=
          Finset.sum_comm
  rw [h1, hL, hR, two_mul]

/-- Explicit user--beam cross-sum formula for the total bipartite sumcut:
$\sum_{m=1}^M \mathrm{cut}(C_m) =
  2 \sum_{m=1}^M \sum_{u \in C_m \cap U} \sum_{b \in B \setminus C_m} w_{u,b}$. -/
theorem sum_bipartiteCut_eq_two_mul_inter_sum [Fintype U] [Fintype B]
    [DecidableEq U] [DecidableEq B] {R : Type*} [CommRing R]
    (W : Matrix U B R) (label : U ⊕ B → Fin M) :
    ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) =
      2 * ∑ m : Fin M, ∑ u : U with Sum.inl u ∈ SimpleGraph.segment label m,
        ∑ b : B with Sum.inr b ∉ SimpleGraph.segment label m, W u b := by
  classical
  rw [sum_bipartiteCut_eq_two_mul_sum]
  congr 1
  symm
  simp_rw [Finset.sum_filter, SimpleGraph.mem_segment_iff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp [eq_comm]

end Partitions

/-! ### 3. Channel Gains, Normalized Weights, SINR, and Optimization Problems -/

section ChannelAndRates

variable {U B : Type*} {M : ℕ}

/-- `bestBeam : U → B` assigns to each user a beam maximizing the squared beamspace channel
gain $|g_{u,b}|^2$. -/
def IsBestBeam (g : U → B → ℂ) (bestBeam : U → B) : Prop :=
  ∀ u : U, ∀ b : B, ‖g u b‖ ^ 2 ≤ ‖g u (bestBeam u)‖ ^ 2

lemma isBestBeam_def (g : U → B → ℂ) (bestBeam : U → B) :
    IsBestBeam g bestBeam = ∀ u : U, ∀ b : B, ‖g u b‖ ^ 2 ≤ ‖g u (bestBeam u)‖ ^ 2 := by
  unfold IsBestBeam; rfl

@[simp, grind =]
lemma isBestBeam_iff (g : U → B → ℂ) (bestBeam : U → B) :
    IsBestBeam g bestBeam ↔ ∀ u : U, ∀ b : B, ‖g u b‖ ^ 2 ≤ ‖g u (bestBeam u)‖ ^ 2 := by
  unfold IsBestBeam; exact Iff.rfl

/-- For any finite nonempty beam set `B`, a best beam assignment maximizing $|g_{u,b}|^2$
exists. -/
theorem exists_isBestBeam [Finite B] [Nonempty B] (g : U → B → ℂ) :
    ∃ bestBeam : U → B, IsBestBeam g bestBeam := by
  let _ := Fintype.ofFinite B
  have hu : ∀ u : U, ∃ b₀ : B, ∀ b : B, ‖g u b‖ ^ 2 ≤ ‖g u b₀‖ ^ 2 := fun u ↦ by
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_max_image Finset.univ (fun b ↦ ‖g u b‖ ^ 2)
      Finset.univ_nonempty
    exact ⟨b₀, fun b ↦ hb₀ b (Finset.mem_univ b)⟩
  choose bestBeam hbest using hu
  exact ⟨bestBeam, hbest⟩

/-- Normalized edge weight matrix $w_{u,b} = |g_{u,b}|^2 / |g_{u, n_u^*}|^2$. -/
noncomputable def normalizedWeight (g : U → B → ℂ) (bestBeam : U → B) : Matrix U B ℝ :=
  Matrix.of fun u b ↦ ‖g u b‖ ^ 2 / ‖g u (bestBeam u)‖ ^ 2

lemma normalizedWeight_def (g : U → B → ℂ) (bestBeam : U → B) :
    normalizedWeight g bestBeam =
      Matrix.of fun u b ↦ ‖g u b‖ ^ 2 / ‖g u (bestBeam u)‖ ^ 2 := by
  unfold normalizedWeight; rfl

@[simp, grind =]
lemma normalizedWeight_apply (g : U → B → ℂ) (bestBeam : U → B) (u : U) (b : B) :
    normalizedWeight g bestBeam u b = ‖g u b‖ ^ 2 / ‖g u (bestBeam u)‖ ^ 2 := by
  unfold normalizedWeight; rfl

lemma normalizedWeight_nonneg (g : U → B → ℂ) (bestBeam : U → B) (u : U) (b : B) :
    0 ≤ normalizedWeight g bestBeam u b := by
  simp only [normalizedWeight_apply]
  positivity

lemma normalizedWeight_le_one {g : U → B → ℂ} {bestBeam : U → B}
    (hbest : IsBestBeam g bestBeam) (u : U) (b : B) :
    normalizedWeight g bestBeam u b ≤ 1 := by
  simp only [normalizedWeight_apply]
  by_cases h0 : ‖g u (bestBeam u)‖ ^ 2 = 0
  · simp [h0]
  · have hpos : 0 < ‖g u (bestBeam u)‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
    exact (div_le_one hpos).mpr (hbest u b)

lemma normalizedWeight_bestBeam_eq_one {g : U → B → ℂ} {bestBeam : U → B}
    {u : U} (hpos : ‖g u (bestBeam u)‖ ≠ 0) :
    normalizedWeight g bestBeam u (bestBeam u) = 1 := by
  simp only [normalizedWeight_apply]
  exact div_self (pow_ne_zero 2 hpos)

/-- Inter-subnetwork interference power $\sum_{b \notin C_m} P_t |g_{u,b}|^2$ received by user `u`
under partition labeling `label`. -/
noncomputable def userInterference [Fintype B] (P_t : ℝ) (g : U → B → ℂ)
    (label : U ⊕ B → Fin M) (u : U) : ℝ :=
  ∑ b : B with label (.inr b) ≠ label (.inl u), P_t * ‖g u b‖ ^ 2

lemma userInterference_def [Fintype B] (P_t : ℝ) (g : U → B → ℂ)
    (label : U ⊕ B → Fin M) (u : U) :
    userInterference P_t g label u =
      ∑ b : B with label (.inr b) ≠ label (.inl u), P_t * ‖g u b‖ ^ 2 := by
  unfold userInterference; rfl

lemma userInterference_nonneg [Fintype B] {P_t : ℝ} (hP : 0 ≤ P_t)
    (g : U → B → ℂ) (label : U ⊕ B → Fin M) (u : U) :
    0 ≤ userInterference P_t g label u := by
  rw [userInterference_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg hP (sq_nonneg _)

/-- Received SINR approximation
$\mu_u = \frac{P_t |g_{u, n_u^*}|^2}{\sum_{b \notin C_m} P_t |g_{u,b}|^2 + \sigma^2}$
for user `u` under partition labeling `label`. -/
noncomputable def userSINR [Fintype B] (P_t σSq : ℝ) (g : U → B → ℂ) (bestBeam : U → B)
    (label : U ⊕ B → Fin M) (u : U) : ℝ :=
  (P_t * ‖g u (bestBeam u)‖ ^ 2) / (userInterference P_t g label u + σSq)

lemma userSINR_def [Fintype B] (P_t σSq : ℝ) (g : U → B → ℂ) (bestBeam : U → B)
    (label : U ⊕ B → Fin M) (u : U) :
    userSINR P_t σSq g bestBeam label u =
      (P_t * ‖g u (bestBeam u)‖ ^ 2) / (userInterference P_t g label u + σSq) := by
  unfold userSINR; rfl

/-- Achievable spectral efficiency rate $R_u = \log_2(1 + \mu_u)$ of user `u`. -/
noncomputable def userRate [Fintype B] (P_t σSq : ℝ) (g : U → B → ℂ) (bestBeam : U → B)
    (label : U ⊕ B → Fin M) (u : U) : ℝ :=
  Real.logb 2 (1 + userSINR P_t σSq g bestBeam label u)

lemma userRate_def [Fintype B] (P_t σSq : ℝ) (g : U → B → ℂ) (bestBeam : U → B)
    (label : U ⊕ B → Fin M) (u : U) :
    userRate P_t σSq g bestBeam label u =
      Real.logb 2 (1 + userSINR P_t σSq g bestBeam label u) := by
  unfold userRate; rfl

/-- Average per-user rate $R(\mathcal{M}) = \frac{1}{|U|} \sum_{m=1}^M \sum_{u \in C_m} R_u$
achieved under partition `label`. -/
noncomputable def perUserRate [Fintype U] [Fintype B] (P_t σSq : ℝ) (g : U → B → ℂ)
    (bestBeam : U → B) (label : U ⊕ B → Fin M) : ℝ := by
  classical
  exact (1 / (Fintype.card U : ℝ)) *
    ∑ m : Fin M, ∑ u : U with Sum.inl u ∈ SimpleGraph.segment label m,
      userRate P_t σSq g bestBeam label u

lemma perUserRate_def [Fintype U] [Fintype B] [DecidableEq U] [DecidableEq B]
    (P_t σSq : ℝ) (g : U → B → ℂ) (bestBeam : U → B) (label : U ⊕ B → Fin M) :
    perUserRate P_t σSq g bestBeam label =
      (1 / (Fintype.card U : ℝ)) *
        ∑ m : Fin M, ∑ u : U with Sum.inl u ∈ SimpleGraph.segment label m,
          userRate P_t σSq g bestBeam label u := by
  unfold perUserRate
  congr!

/-- The cluster-grouped sum in `perUserRate` collapses to the flat average over all users. -/
theorem perUserRate_eq_avg [Fintype U] [Fintype B] (P_t σSq : ℝ) (g : U → B → ℂ)
    (bestBeam : U → B) (label : U ⊕ B → Fin M) :
    perUserRate P_t σSq g bestBeam label =
      (1 / (Fintype.card U : ℝ)) * ∑ u : U, userRate P_t σSq g bestBeam label u := by
  classical
  rw [perUserRate_def]
  congr 1
  simp_rw [Finset.sum_filter, SimpleGraph.mem_segment_iff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp

/-- Noise-to-best-signal sum $\beta = \sum_{u \in U} \frac{\sigma^2}{P_t |g_{u, n_u^*}|^2}$. -/
noncomputable def noiseTerm [Fintype U] (P_t σSq : ℝ) (g : U → B → ℂ)
    (bestBeam : U → B) : ℝ :=
  ∑ u : U, σSq / (P_t * ‖g u (bestBeam u)‖ ^ 2)

lemma noiseTerm_def [Fintype U] (P_t σSq : ℝ) (g : U → B → ℂ) (bestBeam : U → B) :
    noiseTerm P_t σSq g bestBeam =
      ∑ u : U, σSq / (P_t * ‖g u (bestBeam u)‖ ^ 2) := by
  unfold noiseTerm; rfl

lemma noiseTerm_pos [Fintype U] [Nonempty U] {P_t σSq : ℝ} (hP : 0 < P_t) (hσ : 0 < σSq)
    {g : U → B → ℂ} {bestBeam : U → B} (hg : ∀ u : U, g u (bestBeam u) ≠ 0) :
    0 < noiseTerm P_t σSq g bestBeam := by
  rw [noiseTerm_def]
  refine Finset.sum_pos (fun u _ ↦ ?_) Finset.univ_nonempty
  have hgn : 0 < ‖g u (bestBeam u)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hg u))
  exact div_pos hσ (mul_pos hP hgn)

/-- Jensen per-user rate lower bound
$R^{lb}(\mathcal{M}) = \log_2\bigl(1 + \frac{K}{\beta +
  \sum_{m=1}^M \sum_{u \in C_m} \sum_{b \notin C_m} w_{u,b}}\bigr)$. -/
noncomputable def perUserRateLowerBound [Fintype U] [Fintype B] (P_t σSq : ℝ)
    (g : U → B → ℂ) (bestBeam : U → B) (label : U ⊕ B → Fin M) : ℝ := by
  classical
  exact Real.logb 2 (1 + (Fintype.card U : ℝ) /
    (noiseTerm P_t σSq g bestBeam +
      ∑ m : Fin M, ∑ u : U with Sum.inl u ∈ SimpleGraph.segment label m,
        ∑ b : B with Sum.inr b ∉ SimpleGraph.segment label m,
          normalizedWeight g bestBeam u b))

lemma perUserRateLowerBound_def [Fintype U] [Fintype B] [DecidableEq U] [DecidableEq B]
    (P_t σSq : ℝ) (g : U → B → ℂ) (bestBeam : U → B) (label : U ⊕ B → Fin M) :
    perUserRateLowerBound P_t σSq g bestBeam label =
      Real.logb 2 (1 + (Fintype.card U : ℝ) /
        (noiseTerm P_t σSq g bestBeam +
          ∑ m : Fin M, ∑ u : U with Sum.inl u ∈ SimpleGraph.segment label m,
            ∑ b : B with Sum.inr b ∉ SimpleGraph.segment label m,
              normalizedWeight g bestBeam u b)) := by
  unfold perUserRateLowerBound
  congr!

/-- Right-hand side sumcut threshold $\frac{2K}{2^{R_{th}} - 1} - 2\beta$ of problem
$\mathcal{P}2$ and $\mathcal{P}5$. -/
noncomputable def sumcutThreshold (K : ℕ) (β R_th : ℝ) : ℝ :=
  (2 * (K : ℝ)) / ((2 : ℝ) ^ R_th - 1) - 2 * β

lemma sumcutThreshold_def (K : ℕ) (β R_th : ℝ) :
    sumcutThreshold K β R_th = (2 * (K : ℝ)) / ((2 : ℝ) ^ R_th - 1) - 2 * β := by
  unfold sumcutThreshold; rfl

/-- Feasibility predicate for problem $\mathcal{P}1$ at partition `label`. -/
def IsP1Feasible [Fintype U] [Fintype B] (P_t σSq : ℝ) (g : U → B → ℂ)
    (bestBeam : U → B) (R_th : ℝ) (label : U ⊕ B → Fin M) : Prop :=
  IsBeamPartition label ∧ R_th ≤ perUserRate P_t σSq g bestBeam label

lemma isP1Feasible_def [Fintype U] [Fintype B] (P_t σSq : ℝ) (g : U → B → ℂ)
    (bestBeam : U → B) (R_th : ℝ) (label : U ⊕ B → Fin M) :
    IsP1Feasible P_t σSq g bestBeam R_th label =
      (IsBeamPartition label ∧ R_th ≤ perUserRate P_t σSq g bestBeam label) := by
  unfold IsP1Feasible; rfl

@[simp, grind =]
lemma isP1Feasible_iff [Fintype U] [Fintype B] (P_t σSq : ℝ) (g : U → B → ℂ)
    (bestBeam : U → B) (R_th : ℝ) (label : U ⊕ B → Fin M) :
    IsP1Feasible P_t σSq g bestBeam R_th label ↔
      IsBeamPartition label ∧ R_th ≤ perUserRate P_t σSq g bestBeam label := by
  unfold IsP1Feasible; exact Iff.rfl

/-- Feasibility predicate for problem $\mathcal{P}2$ at partition `label`. -/
noncomputable def IsP2Feasible [Fintype U] [Fintype B] (W : Matrix U B ℝ)
    (β R_th : ℝ) (label : U ⊕ B → Fin M) : Prop :=
  IsBeamPartition label ∧
    ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) ≤
      sumcutThreshold (Fintype.card U) β R_th

lemma isP2Feasible_iff [Fintype U] [Fintype B] (W : Matrix U B ℝ)
    (β R_th : ℝ) (label : U ⊕ B → Fin M) :
    IsP2Feasible W β R_th label ↔
      IsBeamPartition label ∧
        ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) ≤
          sumcutThreshold (Fintype.card U) β R_th := by
  unfold IsP2Feasible; exact Iff.rfl

/-- Optimal objective value of the inner-loop $M$-way mincut problem $\mathcal{P}3$ on the
bipartite graph $G$. -/
noncomputable def optimalP3Cut [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (hM : 0 < M) (hMB : M ≤ Fintype.card B) : ℝ :=
  (beamPartitions U B M).inf' ((beamPartitions_nonempty_iff hM).mpr hMB) fun label ↦
    ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m)

lemma optimalP3Cut_def [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    optimalP3Cut W hM hMB =
      (beamPartitions U B M).inf' ((beamPartitions_nonempty_iff hM).mpr hMB) fun label ↦
        ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) := by
  unfold optimalP3Cut; rfl

lemma optimalP3Cut_le_of_isBeamPartition [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (hM : 0 < M) (hMB : M ≤ Fintype.card B)
    {label : U ⊕ B → Fin M} (hpart : IsBeamPartition label) :
    optimalP3Cut W hM hMB ≤
      ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) := by
  rw [optimalP3Cut_def]
  exact Finset.inf'_le _ (mem_beamPartitions_iff.mpr hpart)

theorem exists_isBeamPartition_eq_optimalP3Cut [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    ∃ label : U ⊕ B → Fin M, IsBeamPartition label ∧
      optimalP3Cut W hM hMB =
        ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) := by
  rw [optimalP3Cut_def]
  obtain ⟨label, hmem, heq⟩ := Finset.exists_mem_eq_inf' ((beamPartitions_nonempty_iff hM).mpr hMB)
    fun label ↦ ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m)
  exact ⟨label, mem_beamPartitions_iff.mp hmem, heq⟩

lemma optimalP3Cut_nonneg [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    0 ≤ optimalP3Cut W hM hMB := by
  classical
  obtain ⟨label, _, heq⟩ := exists_isBeamPartition_eq_optimalP3Cut W hM hMB
  rw [heq]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  rw [bipartiteCut_eq_bipartite_sums]
  exact add_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun b _ ↦ hW u b)
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun u _ ↦ hW u b)

/-- Optimal number of subnetworks in problem $\mathcal{P}1$ (within $\{1, \dots, |B|\}$). -/
noncomputable def maxSubnetworksP1 [Fintype U] [Fintype B]
    (P_t σSq : ℝ) (g : U → B → ℂ) (bestBeam : U → B) (R_th : ℝ) : ℕ :=
  let _ := Classical.decPred (fun M : ℕ ↦ ∃ label : U ⊕ B → Fin M,
    IsP1Feasible P_t σSq g bestBeam R_th label)
  ((Finset.range (Fintype.card B + 1)).filter fun M : ℕ ↦
    ∃ label : U ⊕ B → Fin M, IsP1Feasible P_t σSq g bestBeam R_th label).sup id

/-- Optimal number of subnetworks in problem $\mathcal{P}2$ (within $\{1, \dots, |B|\}$). -/
noncomputable def maxSubnetworksP2 [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (β R_th : ℝ) : ℕ :=
  let _ := Classical.decPred (fun M : ℕ ↦ ∃ label : U ⊕ B → Fin M,
    IsP2Feasible W β R_th label)
  ((Finset.range (Fintype.card B + 1)).filter fun M : ℕ ↦
    ∃ label : U ⊕ B → Fin M, IsP2Feasible W β R_th label).sup id

lemma le_maxSubnetworksP1_of_feasible [Fintype U] [Fintype B]
    {P_t σSq : ℝ} {g : U → B → ℂ} {bestBeam : U → B} {R_th : ℝ}
    {M : ℕ} {label : U ⊕ B → Fin M} (hM : M ≤ Fintype.card B)
    (hfeas : IsP1Feasible P_t σSq g bestBeam R_th label) :
    M ≤ maxSubnetworksP1 P_t σSq g bestBeam R_th := by
  classical
  unfold maxSubnetworksP1
  refine Finset.le_sup (f := id) ?_
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨hM, label, hfeas⟩

lemma le_maxSubnetworksP2_of_feasible [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} {β R_th : ℝ}
    {M : ℕ} {label : U ⊕ B → Fin M} (hM : M ≤ Fintype.card B)
    (hfeas : IsP2Feasible W β R_th label) :
    M ≤ maxSubnetworksP2 W β R_th := by
  classical
  unfold maxSubnetworksP2
  refine Finset.le_sup (f := id) ?_
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨hM, label, hfeas⟩

lemma maxSubnetworksP1_le_card [Fintype U] [Fintype B]
    (P_t σSq : ℝ) (g : U → B → ℂ) (bestBeam : U → B) (R_th : ℝ) :
    maxSubnetworksP1 P_t σSq g bestBeam R_th ≤ Fintype.card B := by
  classical
  unfold maxSubnetworksP1
  refine Finset.sup_le fun M hM ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hM
  exact hM.1

lemma maxSubnetworksP2_le_card [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (β R_th : ℝ) :
    maxSubnetworksP2 W β R_th ≤ Fintype.card B := by
  classical
  unfold maxSubnetworksP2
  refine Finset.sup_le fun M hM ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hM
  exact hM.1

private lemma exists_mem_of_sup_filter_pos {n : ℕ} (p : ℕ → Prop)
    (d : DecidablePred p)
    (hpos : 0 < (@Finset.filter ℕ p d (Finset.range n)).sup id) :
    ∃ M < n, p M ∧ (@Finset.filter ℕ p d (Finset.range n)).sup id = M := by
  have hne : (@Finset.filter ℕ p d (Finset.range n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨M, hM, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  simp only [Finset.mem_filter, Finset.mem_range] at hM
  exact ⟨M, hM.1, hM.2, hsup⟩

theorem exists_isP1Feasible_of_maxSubnetworksP1_pos [Fintype U] [Fintype B]
    {P_t σSq : ℝ} {g : U → B → ℂ} {bestBeam : U → B} {R_th : ℝ}
    (hpos : 0 < maxSubnetworksP1 P_t σSq g bestBeam R_th) :
    ∃ label : U ⊕ B → Fin (maxSubnetworksP1 P_t σSq g bestBeam R_th),
      IsP1Feasible P_t σSq g bestBeam R_th label := by
  unfold maxSubnetworksP1 at hpos ⊢
  dsimp only at hpos ⊢
  obtain ⟨M, _, ⟨label, hfeas⟩, hsup⟩ := exists_mem_of_sup_filter_pos _ _ hpos
  rw [hsup]
  exact ⟨label, hfeas⟩

theorem exists_isP2Feasible_of_maxSubnetworksP2_pos [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} {β R_th : ℝ}
    (hpos : 0 < maxSubnetworksP2 W β R_th) :
    ∃ label : U ⊕ B → Fin (maxSubnetworksP2 W β R_th),
      IsP2Feasible W β R_th label := by
  unfold maxSubnetworksP2 at hpos ⊢
  dsimp only at hpos ⊢
  obtain ⟨M, _, ⟨label, hfeas⟩, hsup⟩ := exists_mem_of_sup_filter_pos _ _ hpos
  rw [hsup]
  exact ⟨label, hfeas⟩

end ChannelAndRates

/-! ### 4. Meganode Contraction, Reduced Graph $\tilde{G}$, and Best-Beam Alignment -/

section ReducedGraphDefs

variable {U B : Type*} {M : ℕ}

/-- Users assigned to beam `i` in meganode $\tilde{v}_i = \{b_i\} \cup \{u : n_u^* = i\}$. -/
noncomputable def meganodeUsers [Fintype U] (bestBeam : U → B) (i : B) : Finset U := by
  classical exact Finset.univ.filter fun u ↦ bestBeam u = i

@[simp, grind =]
lemma mem_meganodeUsers_iff [Fintype U] (bestBeam : U → B) (i : B) (u : U) :
    u ∈ meganodeUsers bestBeam i ↔ bestBeam u = i := by
  classical simp [meganodeUsers]

/-- Reduced edge-weight matrix $\tilde{\mathbf{W}} \in \mathbb{R}^{B \times B}$ on the meganode
graph $\tilde{G}$, with $\tilde{w}_{i,j} = \sum_{u \in \tilde{v}_i} w_{u,j} +
\sum_{u \in \tilde{v}_j} w_{u,i}$ for $i \ne j$ and $0$ on the diagonal. -/
noncomputable def reducedWeightMatrix [Fintype U] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) : Matrix B B R := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then 0 else
      (∑ u ∈ meganodeUsers bestBeam i, W u j) + ∑ u ∈ meganodeUsers bestBeam j, W u i

lemma reducedWeightMatrix_def [Fintype U] [DecidableEq B] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) :
    reducedWeightMatrix W bestBeam = Matrix.of fun i j ↦
      if i = j then 0 else
        (∑ u ∈ meganodeUsers bestBeam i, W u j) + ∑ u ∈ meganodeUsers bestBeam j, W u i := by
  unfold reducedWeightMatrix; congr!

@[simp, grind =]
lemma reducedWeightMatrix_diag [Fintype U] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) (i : B) :
    reducedWeightMatrix W bestBeam i i = 0 := by
  classical simp [reducedWeightMatrix]

lemma reducedWeightMatrix_of_ne [Fintype U] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) {i j : B} (hij : i ≠ j) :
    reducedWeightMatrix W bestBeam i j =
      (∑ u ∈ meganodeUsers bestBeam i, W u j) + ∑ u ∈ meganodeUsers bestBeam j, W u i := by
  classical simp [reducedWeightMatrix, hij]

/-- The reduced meganode weight matrix $\tilde{\mathbf{W}}$ is symmetric. -/
theorem isSymm_reducedWeightMatrix [Fintype U] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) :
    (reducedWeightMatrix W bestBeam).IsSymm := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [reducedWeightMatrix, hij, Ne.symm hij, add_comm]

lemma reducedWeightMatrix_nonneg [Fintype U] {R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] {W : Matrix U B R} (hW : ∀ u b, 0 ≤ W u b)
    (bestBeam : U → B) (i j : B) :
    0 ≤ reducedWeightMatrix W bestBeam i j := by
  classical
  by_cases hij : i = j
  · subst hij; simp
  · rw [reducedWeightMatrix_of_ne W bestBeam hij]
    exact add_nonneg (Finset.sum_nonneg fun u _ ↦ hW u j) (Finset.sum_nonneg fun u _ ↦ hW u i)

/-- Symmetric pair edge weight on the meganode complete graph `⊤ : SimpleGraph B`. -/
noncomputable def reducedPairWeight [Fintype U] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) : Sym2 B → R :=
  Sym2.lift ⟨fun i j ↦ reducedWeightMatrix W bestBeam i j, fun i j ↦ by
    have hs := isSymm_reducedWeightMatrix W bestBeam
    simpa [Matrix.IsSymm] using congrFun (congrFun hs j) i⟩

@[simp, grind =]
lemma reducedPairWeight_mk [Fintype U] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) (i j : B) :
    reducedPairWeight W bestBeam s(i, j) = reducedWeightMatrix W bestBeam i j := by
  unfold reducedPairWeight; rfl

lemma reducedPairWeight_nonneg [Fintype U] {R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] {W : Matrix U B R} (hW : ∀ u b, 0 ≤ W u b)
    (bestBeam : U → B) (i j : B) :
    0 ≤ reducedPairWeight W bestBeam s(i, j) := by
  rw [reducedPairWeight_mk]
  exact reducedWeightMatrix_nonneg hW bestBeam i j

/-- Cut weight $\mathrm{cut}(\tilde{\mathcal{C}})$ on the reduced meganode graph $\tilde{G}$. -/
noncomputable def reducedCut [Fintype U] [Fintype B] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) (S : Finset B) : R := by
  classical
  exact SimpleGraph.cutBoundary (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) S

lemma reducedCut_eq_cutBoundary [Fintype U] [Fintype B] {R : Type*} [AddCommMonoid R]
    [DecidableRel (⊤ : SimpleGraph B).Adj] (W : Matrix U B R) (bestBeam : U → B)
    (S : Finset B) :
    reducedCut W bestBeam S =
      SimpleGraph.cutBoundary (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) S := by
  unfold reducedCut; congr!

/-- Optimal objective value of problem $\mathcal{P}4$ over proper $M$-partitions of $\tilde{G}$,
expressed directly via `SimpleGraph.optimalMinCut` as $2 \cdot \mathrm{optimalMinCut}$. -/
noncomputable def optimalP4Cut [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (hM : 0 < M) (hMB : M ≤ Fintype.card B) : ℝ := by
  classical
  exact 2 * SimpleGraph.optimalMinCut (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) hM hMB

lemma optimalP4Cut_eq_optimalMinCut [Fintype U] [Fintype B]
    [DecidableRel (⊤ : SimpleGraph B).Adj]
    (W : Matrix U B ℝ) (bestBeam : U → B) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    optimalP4Cut W bestBeam hM hMB =
      2 * SimpleGraph.optimalMinCut (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) hM hMB := by
  unfold optimalP4Cut; congr!

/-- Lift of a meganode cluster assignment `c : B → Fin M` to the bipartite vertex set
$U \sqcup B$ by placing each user $u$ with its best beam $n_u^*$. -/
def liftCutLabel (bestBeam : U → B) (c : B → Fin M) : U ⊕ B → Fin M :=
  Sum.elim (fun u ↦ c (bestBeam u)) c

@[simp, grind =]
lemma liftCutLabel_inl (bestBeam : U → B) (c : B → Fin M) (u : U) :
    liftCutLabel bestBeam c (.inl u) = c (bestBeam u) := by
  unfold liftCutLabel; rfl

@[simp, grind =]
lemma liftCutLabel_inr (bestBeam : U → B) (c : B → Fin M) (b : B) :
    liftCutLabel bestBeam c (.inr b) = c b := by
  unfold liftCutLabel; rfl

/-- A bipartite partition `label : U ⊕ B → Fin M` is best-beam-aligned when every user belongs
to the same subnetwork as its best beam $b_{n_u^*}$. -/
def IsBestBeamAligned (bestBeam : U → B) (label : U ⊕ B → Fin M) : Prop :=
  ∀ u : U, label (.inl u) = label (.inr (bestBeam u))

lemma isBestBeamAligned_def (bestBeam : U → B) (label : U ⊕ B → Fin M) :
    IsBestBeamAligned bestBeam label =
      ∀ u : U, label (.inl u) = label (.inr (bestBeam u)) := by
  unfold IsBestBeamAligned; rfl

@[simp, grind =]
lemma isBestBeamAligned_iff (bestBeam : U → B) (label : U ⊕ B → Fin M) :
    IsBestBeamAligned bestBeam label ↔
      ∀ u : U, label (.inl u) = label (.inr (bestBeam u)) := by
  unfold IsBestBeamAligned; exact Iff.rfl

/-- Finite set of best-beam-aligned beam partitions of $U \sqcup B$ into $M$ subnetworks. -/
noncomputable def alignedBeamPartitions (U B : Type*) [Fintype U] [Fintype B]
    (bestBeam : U → B) (M : ℕ) : Finset (U ⊕ B → Fin M) := by
  classical exact (beamPartitions U B M).filter (IsBestBeamAligned bestBeam)

@[simp, grind =]
lemma mem_alignedBeamPartitions_iff [Fintype U] [Fintype B]
    {bestBeam : U → B} {label : U ⊕ B → Fin M} :
    label ∈ alignedBeamPartitions U B bestBeam M ↔
      IsBeamPartition label ∧ IsBestBeamAligned bestBeam label := by
  classical simp [alignedBeamPartitions]

theorem alignedBeamPartitions_nonempty_iff [Fintype U] [Fintype B]
    (bestBeam : U → B) (hM : 0 < M) :
    (alignedBeamPartitions U B bestBeam M).Nonempty ↔ M ≤ Fintype.card B := by
  classical
  constructor
  · rintro ⟨label, hmem⟩
    exact (beamPartitions_nonempty_iff (U := U) (B := B) hM).mp
      ⟨label, (Finset.mem_filter.mp hmem).1⟩
  · intro hMB
    obtain ⟨c, hc⟩ := (SimpleGraph.properCuts_nonempty_iff (V := B) hM).mpr hMB
    refine ⟨liftCutLabel bestBeam c, mem_alignedBeamPartitions_iff.mpr ⟨?_, ?_⟩⟩
    · intro m
      obtain ⟨b, hb⟩ := (SimpleGraph.isProperCut_iff_surjective c).mp
        (SimpleGraph.mem_properCuts_iff.mp hc) m
      exact ⟨b, by simp [hb]⟩
    · intro u; simp

/-- Optimal $M$-way mincut value of $\mathcal{P}3$ restricted to best-beam-aligned partitions. -/
noncomputable def optimalP3AlignedCut [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (hM : 0 < M) (hMB : M ≤ Fintype.card B) : ℝ :=
  (alignedBeamPartitions U B bestBeam M).inf'
    ((alignedBeamPartitions_nonempty_iff bestBeam hM).mpr hMB)
    fun label ↦ ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m)

lemma optimalP3AlignedCut_def [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    optimalP3AlignedCut W bestBeam hM hMB =
      (alignedBeamPartitions U B bestBeam M).inf'
        ((alignedBeamPartitions_nonempty_iff bestBeam hM).mpr hMB)
        fun label ↦ ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) := by
  unfold optimalP3AlignedCut; rfl

lemma optimalP3AlignedCut_le_of_aligned [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (hM : 0 < M) (hMB : M ≤ Fintype.card B)
    {label : U ⊕ B → Fin M} (hpart : IsBeamPartition label)
    (halign : IsBestBeamAligned bestBeam label) :
    optimalP3AlignedCut W bestBeam hM hMB ≤
      ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) := by
  rw [optimalP3AlignedCut_def]
  exact Finset.inf'_le _ (mem_alignedBeamPartitions_iff.mpr ⟨hpart, halign⟩)

theorem exists_alignedBeamPartition_eq_optimalP3AlignedCut [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    ∃ label : U ⊕ B → Fin M, IsBeamPartition label ∧ IsBestBeamAligned bestBeam label ∧
      optimalP3AlignedCut W bestBeam hM hMB =
        ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m) := by
  rw [optimalP3AlignedCut_def]
  obtain ⟨label, hmem, heq⟩ := Finset.exists_mem_eq_inf'
    ((alignedBeamPartitions_nonempty_iff bestBeam hM).mpr hMB)
    fun label ↦ ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment label m)
  obtain ⟨hpart, halign⟩ := mem_alignedBeamPartitions_iff.mp hmem
  exact ⟨label, hpart, halign, heq⟩

end ReducedGraphDefs

end Papers.arxiv_2207_11641
