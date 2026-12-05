module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2201_02481.NeighborlyGraphs
public import Papers.arxiv_2201_02481.SubgraphSeries

import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Concrete Neighborly Partition Examples and Weighted Subgraph Generating Series

This module formalizes the small-`n` partition examples and finite graph diagrams ($n = 4$ and
$n = 6$), together with the weight substitution $x_j, y_j \mapsto q^j$ and the generating-series
identity equating $\sum_{\lambda \in \mathcal{N}_i} \delta(\lambda) q^{|\lambda|}$ with
$S_i^w(q, -1)$, from Section 1 and Section 2.1 of Zahraa Mohsen and Hussein Mourtada, *Neighborly
partitions and the numerators of Rogers-Ramanujan identities* (`arXiv:2201.02481v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02481.card_partitions_four`,
  `Papers.arxiv_2201_02481.neighborlyPartitions_one_four`,
  `Papers.arxiv_2201_02481.neighborlyPartitions_two_four`,
  `Papers.arxiv_2201_02481.partitionVertexFinset_two_one_one`,
  `Papers.arxiv_2201_02481.edgeFinset_partitionGraph_two_one_one_map`: $n = 4$ examples and
  $G_{2+1+1}$.
* `Papers.arxiv_2201_02481.neighborlyPartitions_one_six`,
  `Papers.arxiv_2201_02481.rogersRamanujanR_one_six`,
  `Papers.arxiv_2201_02481.spanningEdgeSubsets_three_three`,
  `Papers.arxiv_2201_02481.sum_neighborlySignature_one_six`,
  `Papers.arxiv_2201_02481.neighborlyPartitions_two_six`,
  `Papers.arxiv_2201_02481.spanningEdgeSubsets_two_two_one_one`,
  `Papers.arxiv_2201_02481.sum_neighborlySignature_two_six`: $n = 6$ examples, $G_{3+3}$, and
  $G_{2+2+1+1}$.
* `Papers.arxiv_2201_02481.weightSubstMap`, `Papers.arxiv_2201_02481.weightedSubgraphSeries`,
  `Papers.arxiv_2201_02481.weightedSubgraphEvalNegOne`,
  `Papers.arxiv_2201_02481.coeff_weightedSubgraphEvalNegOne`,
  `Papers.arxiv_2201_02481.neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne`: weight
  substitution $x_j, y_j \mapsto q^j$ and the generating-series identity for $S_i^w(q, -1)$.

## Source correspondence

* Section 1, inline $n = 4$ example and figure of $G_{2+1+1}$ (`arXiv:2201.02481v1`, `main.tex`
  lines 88–110): `Papers.arxiv_2201_02481.card_partitions_four`,
  `Papers.arxiv_2201_02481.neighborlyPartitions_one_four`,
  `Papers.arxiv_2201_02481.neighborlyPartitions_two_four`,
  `Papers.arxiv_2201_02481.partitionVertexFinset_two_one_one`,
  `Papers.arxiv_2201_02481.edgeFinset_partitionGraph_two_one_one_map`.
* Section 1, Example 5 and figures of $G_{3+3}$ and $G_{2+2+1+1}$ (`arXiv:2201.02481v1`, `main.tex`
  lines 140–196): `Papers.arxiv_2201_02481.neighborlyPartitions_one_six`,
  `Papers.arxiv_2201_02481.rogersRamanujanR_one_six`,
  `Papers.arxiv_2201_02481.partitionVertexFinset_three_three`,
  `Papers.arxiv_2201_02481.spanningEdgeSubsets_three_three`,
  `Papers.arxiv_2201_02481.sum_neighborlySignature_one_six`,
  `Papers.arxiv_2201_02481.neighborlyPartitions_two_six`,
  `Papers.arxiv_2201_02481.rogersRamanujanR_two_six`,
  `Papers.arxiv_2201_02481.neighborlySignature_three_two_one`,
  `Papers.arxiv_2201_02481.partitionVertexFinset_two_two_one_one`,
  `Papers.arxiv_2201_02481.edgeSet_image_two_two_one_one`,
  `Papers.arxiv_2201_02481.spanningEdgeSubsets_two_two_one_one`,
  `Papers.arxiv_2201_02481.neighborlySignature_two_two_one_one`,
  `Papers.arxiv_2201_02481.sum_neighborlySignature_two_six`.
* Section 2.1, Lemma 8 (, `arXiv:2201.02481v1`, `main.tex` lines 271–285):
  `Papers.arxiv_2201_02481.weightSubstMap`, `Papers.arxiv_2201_02481.weightedSubgraphSeries`,
  `Papers.arxiv_2201_02481.weightedSubgraphEvalNegOne`,
  `Papers.arxiv_2201_02481.coeff_weightedSubgraphEvalNegOne`,
  `Papers.arxiv_2201_02481.neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne`,
  `Papers.arxiv_2201_02481.hasSum_neighborlySignature_eq_weightedSubgraphEvalNegOne`,
  `Papers.arxiv_2201_02481.one_add_tsum_pos_neighborlySignature_eq_weightedSubgraphEvalNegOne`.

## Formalization Notes

* In Section 1 (`main.tex` line 200, before Corollary 6 ) and Section 2.1 (Lemma 8
  , `main.tex` line 274), $\mathcal{N}_i$ is written as
  $\bigcup_{n \in \mathbf{N}_{>0}} \mathcal{N}_i(n)$, whereas $S_i^w(q, -1)$ has constant term $1$
  (`Papers.arxiv_2201_02481.constantCoeff_weightedSubgraphEvalNegOne`). Including $n = 0$ gives
  equality (`Papers.arxiv_2201_02481.neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne`),
  while omitting $n = 0$ gives constant term $0 \ne 1$ in $\mathbb{Z}\llbracket X \rrbracket$
  (`Papers.arxiv_2201_02481.posNeighborlySeries_ne_weightedSubgraphEvalNegOne`).
-/

public section

namespace Papers.arxiv_2201_02481

open Nat.Partition SimpleGraph
open scoped PowerSeries MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

/-! ### Concrete examples for $n = 4$ and $n = 6$ -/

private lemma eq_ofSums_of_sort_parts_eq (n : ℕ) {p : n.Partition} (l : List ℕ)
    (hl : (l : Multiset ℕ).sum = n) (hsort : p.parts.sort (· ≥ ·) = l) :
    p = ofSums n (l : Multiset ℕ) hl := by
  ext1; have hp : p.parts = (l : Multiset ℕ) := by rw [← hsort, Multiset.sort_eq]
  rw [hp, ofSums_parts, eq_comm, Multiset.filter_eq_self]
  exact fun _ ha ↦ (p.parts_pos (hp ▸ ha)).ne'

private lemma sort_parts_six (μ : Nat.Partition 6) :
    μ.parts.sort (· ≥ ·) = [6] ∨ μ.parts.sort (· ≥ ·) = [5, 1] ∨
      μ.parts.sort (· ≥ ·) = [4, 2] ∨ μ.parts.sort (· ≥ ·) = [4, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 3] ∨ μ.parts.sort (· ≥ ·) = [3, 2, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 1, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 2, 2] ∨
      μ.parts.sort (· ≥ ·) = [2, 2, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 1, 1, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1, 1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 6 := sum_sort_parts μ
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩⟩ <;> simp_all <;>
    omega

private lemma forall_partition_four (p : Nat.Partition 4) {P : Nat.Partition 4 → Prop}
    (h1 : P (ofSums 4 ([4] : List ℕ) (by decide))) (h2 : P (ofSums 4 ([3, 1] : List ℕ) (by decide)))
    (h3 : P (ofSums 4 ([2, 2] : List ℕ) (by decide)))
    (h4 : P (ofSums 4 ([2, 1, 1] : List ℕ) (by decide)))
    (h5 : P (ofSums 4 ([1, 1, 1, 1] : List ℕ) (by decide))) : P p := by
  rcases sort_parts_four p with h | h | h | h | h <;>
    exact eq_ofSums_of_sort_parts_eq 4 _ (by decide) h ▸ by assumption

private lemma forall_partition_six (p : Nat.Partition 6) {P : Nat.Partition 6 → Prop}
    (h1 : P (ofSums 6 ([6] : List ℕ) (by decide))) (h2 : P (ofSums 6 ([5, 1] : List ℕ) (by decide)))
    (h3 : P (ofSums 6 ([4, 2] : List ℕ) (by decide)))
    (h4 : P (ofSums 6 ([4, 1, 1] : List ℕ) (by decide)))
    (h5 : P (ofSums 6 ([3, 3] : List ℕ) (by decide)))
    (h6 : P (ofSums 6 ([3, 2, 1] : List ℕ) (by decide)))
    (h7 : P (ofSums 6 ([3, 1, 1, 1] : List ℕ) (by decide)))
    (h8 : P (ofSums 6 ([2, 2, 2] : List ℕ) (by decide)))
    (h9 : P (ofSums 6 ([2, 2, 1, 1] : List ℕ) (by decide)))
    (h10 : P (ofSums 6 ([2, 1, 1, 1, 1] : List ℕ) (by decide)))
    (h11 : P (ofSums 6 ([1, 1, 1, 1, 1, 1] : List ℕ) (by decide))) : P p := by
  rcases sort_parts_six p with h | h | h | h | h | h | h | h | h | h | h <;>
    exact eq_ofSums_of_sort_parts_eq 6 _ (by decide) h ▸ by assumption

private lemma isNeighborly_ofSums_list_iff {i n : ℕ} {l : List ℕ}
    {hl : (l : Multiset ℕ).sum = n} (hpos : ∀ x ∈ l, x ≠ 0) :
    IsNeighborly i (ofSums n (l : Multiset ℕ) hl) ↔
      (∀ a ∈ l, 2 ≤ l.count a ∨ ∃ b ∈ l, b ≠ a ∧ Int.natAbs ((b : ℤ) - a) ≤ 1) ∧
        (∀ a ∈ l, l.count a ≤ 2) ∧ (∀ a ∈ l, 3 - i ≤ a) := by
  have hp : (ofSums n (l : Multiset ℕ) hl).parts = (l : Multiset ℕ) := by
    rw [ofSums_parts, Multiset.filter_eq_self.mpr (by simpa using hpos)]
  rw [isNeighborly_iff, hp]; simp only [Multiset.mem_coe, Multiset.coe_count]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h a _ ↦ h a, fun h a ↦ ?_⟩
  by_cases ha : a ∈ l; · exact h a ha
  · simp [List.count_eq_zero.mpr ha]

private lemma y_mem_of_parts_eq_list {n : ℕ} {p : n.Partition} {l : List ℕ}
    (hp : p.parts = (l : Multiset ℕ)) {h : ℕ} :
    PartVertex.y h ∈ partitionVertexFinset p ↔
      h ∈ l.filter (fun x ↦ decide (2 ≤ l.count x)) := by
  rw [y_mem_partitionVertexFinset, hp, Multiset.coe_count, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h2 ↦ ⟨List.count_pos_iff.mp (by omega), h2⟩, fun ⟨_, h2⟩ ↦ h2⟩

private lemma mem_edgeSet_image_partitionGraph {n : ℕ} {p : n.Partition} {u v : PartVertex} :
    s(u, v) ∈ (partitionGraph p).edgeFinset.image (Sym2.map Subtype.val) ↔
      u ∈ partitionVertexFinset p ∧ v ∈ partitionVertexFinset p ∧
        ambientNeighborlyGraph.Adj u v := by
  simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
  refine ⟨?_, fun ⟨hu, hv, hadj⟩ ↦
    ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (SimpleGraph.mem_edgeSet (partitionGraph p)).mpr hadj, rfl⟩⟩
  rintro ⟨e, he, heq⟩; induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeSet, partitionGraph_adj_iff] at he
  simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a.2, b.2, he⟩
  · exact ⟨b.2, a.2, ambientNeighborlyGraph.adj_symm he⟩

private lemma image_sym2_val_injective {α : Type*} [DecidableEq α] {s : Set α} :
    Function.Injective (Finset.image (Sym2.map (Subtype.val : s → α))) := fun E₁ E₂ h ↦ by
  have hinj := Sym2.map.injective (@Subtype.val_injective α (· ∈ s))
  ext e; simpa only [Finset.mem_image, hinj.eq_iff, exists_eq_right, eq_iff_iff] using
    congrArg (Sym2.map Subtype.val e ∈ ·) h

private lemma image_spanningEdgeSubsets_partitionGraph {n : ℕ} (p : n.Partition) :
    (((partitionGraph p).edgeFinset.powerset.filter fun E ↦ ∀ v, ∃ e ∈ E, v ∈ e).image
        (Finset.image (Sym2.map Subtype.val))) =
      (((partitionGraph p).edgeFinset.image (Sym2.map Subtype.val)).powerset.filter
        fun F ↦ ∀ v ∈ partitionVertexFinset p, ∃ e ∈ F, v ∈ e) := by
  ext F; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, fun ⟨hsub, hcov⟩ ↦ ?_⟩
  · rintro ⟨E, ⟨hEsub, hEcov⟩, rfl⟩; refine ⟨Finset.image_subset_image hEsub, fun v hv ↦ ?_⟩
    obtain ⟨e, heE, hve⟩ := hEcov ⟨v, hv⟩
    refine ⟨Sym2.map Subtype.val e, Finset.mem_image_of_mem _ heE, ?_⟩
    induction e using Sym2.ind with | _ a b => simpa [Sym2.mem_iff, Subtype.ext_iff] using hve
  · refine ⟨(partitionGraph p).edgeFinset.filter (fun e ↦ Sym2.map Subtype.val e ∈ F),
      ⟨Finset.filter_subset _ _, fun ⟨v, hv⟩ ↦ ?_⟩, ?_⟩
    · obtain ⟨e₀, he₀F, hve₀⟩ := hcov v hv
      obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp (hsub he₀F)
      refine ⟨e, Finset.mem_filter.mpr ⟨heG, he₀F⟩, ?_⟩
      induction e using Sym2.ind with | _ a b => simpa [Sym2.mem_iff, Subtype.ext_iff] using hve₀
    · ext e₀; simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨by rintro ⟨e, ⟨_, heF⟩, rfl⟩; exact heF, fun he₀F ↦ ?_⟩
      obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp (hsub he₀F); exact ⟨e, ⟨heG, he₀F⟩, rfl⟩

private lemma neighborlySignature_eq_sum_ambient {n : ℕ} (p : n.Partition) :
    neighborlySignature p = ∑ F ∈ (((partitionGraph p).edgeFinset.powerset.filter
        fun E ↦ ∀ v, ∃ e ∈ E, v ∈ e).image (Finset.image (Sym2.map Subtype.val))),
      (-1 : ℤ) ^ F.card := by
  have hinj := Sym2.map.injective (@Subtype.val_injective PartVertex (· ∈ partitionVertexFinset p))
  rw [neighborlySignature_eq_sum_edgePowerset]
  refine Finset.sum_bij (fun E _ ↦ E.image (Sym2.map Subtype.val))
    (fun _ hE ↦ Finset.mem_image_of_mem _ hE) (fun _ _ _ _ h ↦ image_sym2_val_injective h)
    (fun F hF ↦ by obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hF; exact ⟨E, hE, rfl⟩)
    (fun E _ ↦ by rw [Finset.card_image_of_injective _ hinj])

/-- The integer `4` has `5` partitions: `4`, `3 + 1`, `2 + 2`, `2 + 1 + 1`, and `1 + 1 + 1 + 1`. -/
theorem card_partitions_four : Fintype.card (Nat.Partition 4) = 5 := by
  have huniv : (Finset.univ : Finset (Nat.Partition 4)) =
      {ofSums 4 {4} rfl, ofSums 4 {3, 1} rfl, ofSums 4 {2, 2} rfl,
       ofSums 4 {2, 1, 1} rfl, ofSums 4 {1, 1, 1, 1} rfl} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    apply forall_partition_four p <;> decide
  rw [← Finset.card_univ, huniv]; decide

/-- For `n = 4` and `i = 1`, the unique neighborly partition is `2 + 2`. -/
theorem neighborlyPartitions_one_four : neighborlyPartitions 1 4 = {ofSums 4 {2, 2} rfl} := by
  ext p; rw [mem_neighborlyPartitions, Finset.mem_singleton]
  apply forall_partition_four p <;> (rw [isNeighborly_ofSums_list_iff (by decide)]; decide)

/-- For `n = 4` and `i = 2`, the neighborly partitions are `2 + 2` and `2 + 1 + 1`. -/
theorem neighborlyPartitions_two_four :
    neighborlyPartitions 2 4 = {ofSums 4 {2, 2} rfl, ofSums 4 {2, 1, 1} rfl} := by
  ext p; rw [mem_neighborlyPartitions, Finset.mem_insert, Finset.mem_singleton]
  apply forall_partition_four p <;> (rw [isNeighborly_ofSums_list_iff (by decide)]; decide)

/-- The vertex set $V(G_{2+1+1})$ equals $\{x_2, x_1, y_1\}$. -/
theorem partitionVertexFinset_two_one_one :
    partitionVertexFinset (ofSums 4 {2, 1, 1} rfl) = {.x 2, .x 1, .y 1} := by
  have hp : (ofSums 4 {2, 1, 1} rfl).parts = ([2, 1, 1] : List ℕ) := by decide
  ext v; cases v with | x h => simp; omega | y h => rw [y_mem_of_parts_eq_list hp]; simp

/-- The associated graph of `2 + 1 + 1` has `3` vertices: `x_2`, `x_1`, and `y_1`. -/
theorem card_partitionVertexFinset_two_one_one :
    (partitionVertexFinset (ofSums 4 {2, 1, 1} rfl)).card = 3 := by
  rw [partitionVertexFinset_two_one_one, Finset.card_insert_of_notMem (by simp),
    Finset.card_pair (by simp)]

/-- The ambient edge set $E(G_{2+1+1})$ equals $\{\{x_2, x_1\}, \{x_1, y_1\}\}$. -/
theorem edgeSet_image_two_one_one :
    (partitionGraph (ofSums 4 {2, 1, 1} rfl)).edgeFinset.image (Sym2.map Subtype.val) =
      {s(.x 2, .x 1), s(.x 1, .y 1)} := by
  ext e; induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet_image_partitionGraph, partitionVertexFinset_two_one_one]
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Prod.swap_prod_mk]
  (rcases u with h | h <;> rcases v with k | k <;> simp) <;> omega

/-- Embedding map form of $E(G_{2+1+1}) = \{\{x_2, x_1\}, \{x_1, y_1\}\}$. -/
theorem edgeFinset_partitionGraph_two_one_one_map :
    (partitionGraph (ofSums 4 {2, 1, 1} rfl)).edgeFinset.map
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ =
      {s(.x 2, .x 1), s(.x 1, .y 1)} := by
  rw [Finset.map_eq_image]; exact edgeSet_image_two_one_one

/-- The associated graph of `2 + 1 + 1` has `2` edges: `{x_2, x_1}` and `{x_1, y_1}`. -/
theorem card_edgeFinset_partitionGraph_two_one_one :
    (partitionGraph (ofSums 4 {2, 1, 1} rfl)).edgeFinset.card = 2 := by
  have h := congrArg Finset.card edgeFinset_partitionGraph_two_one_one_map
  rw [Finset.card_map] at h; exact h.trans (Finset.card_pair (by simp))

/-- For `n = 6` and `i = 1`, the unique neighborly partition is `3 + 3`. -/
theorem neighborlyPartitions_one_six : neighborlyPartitions 1 6 = {ofSums 6 {3, 3} rfl} := by
  ext p; rw [mem_neighborlyPartitions, Finset.mem_singleton]
  apply forall_partition_six p <;> (rw [isNeighborly_ofSums_list_iff (by decide)]; decide)

/-- For `n = 6` and `i = 1`, the unique partition in $\mathcal{R}_1(6)$ is `6`. -/
theorem rogersRamanujanR_one_six : rogersRamanujanR 1 6 = {ofSums 6 {6} rfl} := by
  ext p; rw [mem_rogersRamanujanR, isRogersRamanujanR_one_iff, Finset.mem_singleton]
  apply forall_partition_six p <;> decide

/-- The vertex set $V(G_{3+3})$ equals $\{x_3, y_3\}$. -/
theorem partitionVertexFinset_three_three :
    partitionVertexFinset (ofSums 6 {3, 3} rfl) = {.x 3, .y 3} := by
  have hp : (ofSums 6 {3, 3} rfl).parts = ([3, 3] : List ℕ) := by decide
  ext v; cases v with | x h => simp; omega | y h => rw [y_mem_of_parts_eq_list hp]; simp

/-- The ambient edge set $E(G_{3+3})$ consists of the single edge $\{x_3, y_3\}$. -/
theorem edgeSet_image_three_three :
    (partitionGraph (ofSums 6 {3, 3} rfl)).edgeFinset.image (Sym2.map Subtype.val) =
      {s(.x 3, .y 3)} := by
  ext e; induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet_image_partitionGraph, partitionVertexFinset_three_three]
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Prod.swap_prod_mk]
  (rcases u with h | h <;> rcases v with k | k <;> simp) <;> omega

/-- Unique vertex-covering edge subset of $G_{3+3}$ without isolated vertices. -/
theorem spanningEdgeSubsets_three_three :
    (((partitionGraph (ofSums 6 {3, 3} rfl)).edgeFinset.powerset.filter
        fun E ↦ ∀ v, ∃ e ∈ E, v ∈ e).image (Finset.image (Sym2.map Subtype.val))) =
      {{s(.x 3, .y 3)}} := by
  rw [image_spanningEdgeSubsets_partitionGraph, edgeSet_image_three_three,
    partitionVertexFinset_three_three]
  ext F; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
    Finset.mem_singleton]
  refine ⟨fun ⟨hsub, hcov⟩ ↦ hsub.resolve_left fun h0 ↦ ?_, ?_⟩
  · subst h0; obtain ⟨_, he, _⟩ := hcov (.x 3) (by simp); simp at he
  · rintro rfl; refine ⟨.inr rfl, fun v hv ↦ ⟨s(.x 3, .y 3), by simp, ?_⟩⟩
    rcases Finset.mem_insert.mp hv with rfl | hv' <;> simp_all

/-- The neighborly signature of `3 + 3` is `-1`. -/
theorem neighborlySignature_three_three : neighborlySignature (ofSums 6 {3, 3} rfl) = -1 := by
  rw [neighborlySignature_eq_sum_ambient, spanningEdgeSubsets_three_three, Finset.sum_singleton,
    Finset.card_singleton]; norm_num

/-- Verification of the dual Rogers-Ramanujan identity at `n = 6, i = 1`: both sides equal `-1`. -/
theorem sum_neighborlySignature_one_six :
    ∑ p ∈ neighborlyPartitions 1 6, neighborlySignature p =
      ∑ p ∈ rogersRamanujanR 1 6, (-1 : ℤ) ^ partSize p ∧
    ∑ p ∈ neighborlyPartitions 1 6, neighborlySignature p = -1 := by
  rw [neighborlyPartitions_one_six, rogersRamanujanR_one_six, Finset.sum_singleton,
    Finset.sum_singleton, neighborlySignature_three_three]
  have h6 : partSize (ofSums 6 {6} rfl) = 1 := by decide
  rw [h6]; exact ⟨by norm_num, rfl⟩

/-- For `n = 6` and `i = 2`, the neighborly partitions are `3 + 3`, `3 + 2 + 1`, and
`2 + 2 + 1 + 1`. -/
theorem neighborlyPartitions_two_six :
    neighborlyPartitions 2 6 =
      {ofSums 6 {3, 3} rfl, ofSums 6 {3, 2, 1} rfl, ofSums 6 {2, 2, 1, 1} rfl} := by
  ext p; rw [mem_neighborlyPartitions, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  apply forall_partition_six p <;> (rw [isNeighborly_ofSums_list_iff (by decide)]; decide)

/-- There are `3` neighborly partitions of `6` for `i = 2`. -/
theorem card_neighborlyPartitions_two_six : (neighborlyPartitions 2 6).card = 3 := by
  rw [neighborlyPartitions_two_six]; decide

/-- For `n = 6` and `i = 2`, the set $\mathcal{R}_2(6)$ is empty. -/
theorem rogersRamanujanR_two_six : rogersRamanujanR 2 6 = ∅ := by
  ext p; rw [mem_rogersRamanujanR, isRogersRamanujanR_two_iff]
  simp only [Finset.notMem_empty, iff_false]; apply forall_partition_six p <;> decide

/-- The neighborly signature of `3 + 2 + 1` is `1`. -/
theorem neighborlySignature_three_two_one : neighborlySignature (ofSums 6 {3, 2, 1} rfl) = 1 := by
  have hp : (ofSums 6 {3, 2, 1} rfl).parts = ([3, 2, 1] : List ℕ) := by decide
  have hv₀ : partitionVertexFinset (ofSums 6 {3, 2, 1} rfl) = {.x 3, .x 2, .x 1} := by
    ext v; cases v with | x h => simp; omega | y h => rw [y_mem_of_parts_eq_list hp]; simp
  have he₀ : (partitionGraph (ofSums 6 {3, 2, 1} rfl)).edgeFinset.image (Sym2.map Subtype.val) =
      {s(.x 3, .x 2), s(.x 2, .x 1)} := by
    ext e; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet_image_partitionGraph, hv₀]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    (rcases u with h | h <;> rcases v with k | k <;> simp); omega
  have hsp : (((partitionGraph (ofSums 6 {3, 2, 1} rfl)).edgeFinset.powerset.filter
      fun E ↦ ∀ v, ∃ e ∈ E, v ∈ e).image (Finset.image (Sym2.map Subtype.val))) =
      {{s(.x 3, .x 2), s(.x 2, .x 1)}} := by
    rw [image_spanningEdgeSubsets_partitionGraph, he₀, hv₀]
    ext F; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hsub, hcov⟩ ↦ Finset.Subset.antisymm hsub fun e he ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | he'
      · obtain ⟨e₃, he₃F, hv₃⟩ := hcov (.x 3) (.inl rfl)
        rcases Finset.mem_insert.mp (hsub he₃F) with rfl | h'; · exact he₃F
        · rw [Finset.mem_singleton.mp h'] at hv₃; simp at hv₃
      · rw [Finset.mem_singleton.mp he']; obtain ⟨e₁, he₁F, hv₁⟩ := hcov (.x 1) (.inr (.inr rfl))
        rcases Finset.mem_insert.mp (hsub he₁F) with rfl | h'; · simp at hv₁
        · rwa [Finset.mem_singleton.mp h'] at he₁F
    · rintro rfl; refine ⟨Finset.Subset.refl _, fun v hv ↦ ?_⟩
      rcases hv with rfl | rfl | rfl
      exacts [⟨s(.x 3, .x 2), by simp, by simp⟩, ⟨s(.x 3, .x 2), by simp, by simp⟩,
        ⟨s(.x 2, .x 1), by simp, by simp⟩]
  rw [neighborlySignature_eq_sum_ambient, hsp, Finset.sum_singleton,
    Finset.card_pair (by simp)]; norm_num

/-- The vertex set $V(G_{2+2+1+1})$ equals $\{x_1, y_1, x_2, y_2\}$. -/
theorem partitionVertexFinset_two_two_one_one :
    partitionVertexFinset (ofSums 6 {2, 2, 1, 1} rfl) = {.x 1, .y 1, .x 2, .y 2} := by
  have hp : (ofSums 6 {2, 2, 1, 1} rfl).parts = ([2, 2, 1, 1] : List ℕ) := by decide
  ext v; cases v with | x h => simp; omega | y h => rw [y_mem_of_parts_eq_list hp]; simp; omega

/-- The ambient edge set $E(G_{2+2+1+1})$ equals $\{\{x_1, y_1\}, \{x_1, x_2\}, \{x_2, y_2\}\}$. -/
theorem edgeSet_image_two_two_one_one :
    (partitionGraph (ofSums 6 {2, 2, 1, 1} rfl)).edgeFinset.image (Sym2.map Subtype.val) =
      {s(.x 1, .y 1), s(.x 1, .x 2), s(.x 2, .y 2)} := by
  ext e; induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet_image_partitionGraph, partitionVertexFinset_two_two_one_one]
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Prod.swap_prod_mk]
  (rcases u with h | h <;> rcases v with k | k <;> simp) <;> omega

/-- Exact characterization of the vertex-covering edge subsets of $G_{2+2+1+1}$: there are `2` such
subsets, with ambient edge-set images $E(G_{2+2+1+1})$ and $\{\{x_1, y_1\}, \{x_2, y_2\}\}$. -/
theorem spanningEdgeSubsets_two_two_one_one :
    ((partitionGraph (ofSums 6 {2, 2, 1, 1} rfl)).edgeFinset.powerset.filter
        fun E ↦ ∀ v, ∃ e ∈ E, v ∈ e).card = 2 ∧
      (((partitionGraph (ofSums 6 {2, 2, 1, 1} rfl)).edgeFinset.powerset.filter
          fun E ↦ ∀ v, ∃ e ∈ E, v ∈ e).image (Finset.image (Sym2.map Subtype.val))) =
        {{s(.x 1, .y 1), s(.x 1, .x 2), s(.x 2, .y 2)}, {s(.x 1, .y 1), s(.x 2, .y 2)}} := by
  have himg : (((partitionGraph (ofSums 6 {2, 2, 1, 1} rfl)).edgeFinset.powerset.filter
        fun E ↦ ∀ v, ∃ e ∈ E, v ∈ e).image (Finset.image (Sym2.map Subtype.val))) =
      {{s(.x 1, .y 1), s(.x 1, .x 2), s(.x 2, .y 2)}, {s(.x 1, .y 1), s(.x 2, .y 2)}} := by
    rw [image_spanningEdgeSubsets_partitionGraph, edgeSet_image_two_two_one_one,
      partitionVertexFinset_two_two_one_one]
    ext F; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hsub, hcov⟩ ↦ ?_, ?_⟩
    · have ha : s(PartVertex.x 1, .y 1) ∈ F := by
        obtain ⟨e, heF, hv⟩ := hcov (.y 1) (.inr (.inl rfl))
        have he := hsub heF; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl; · exact heF
        all_goals simp at hv
      have hc : s(PartVertex.x 2, .y 2) ∈ F := by
        obtain ⟨e, heF, hv⟩ := hcov (.y 2) (.inr (.inr (.inr rfl)))
        have he := hsub heF; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl; · simp at hv
        · simp at hv
        · exact heF
      by_cases hb : s(PartVertex.x 1, .x 2) ∈ F
      · refine .inl (Finset.Subset.antisymm hsub fun e he ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      · refine .inr (Finset.Subset.antisymm (fun e heF ↦ ?_) fun e he ↦ ?_)
        · have he := hsub heF; simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
          rcases he with rfl | rfl | rfl; · exact .inl rfl
          · exact False.elim (hb heF)
          · exact .inr rfl
        · rcases Finset.mem_insert.mp he with rfl | he'; · exact ha
          · rwa [Finset.mem_singleton.mp he']
    · rintro (rfl | rfl)
      · refine ⟨Finset.Subset.refl _, fun v hv ↦ ?_⟩; rcases hv with rfl | rfl | rfl | rfl
        exacts [⟨s(.x 1, .y 1), by simp, by simp⟩, ⟨s(.x 1, .y 1), by simp, by simp⟩,
          ⟨s(.x 2, .y 2), by simp, by simp⟩, ⟨s(.x 2, .y 2), by simp, by simp⟩]
      · refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
          rcases he with rfl | rfl <;> simp
        · rcases hv with rfl | rfl | rfl | rfl
          exacts [⟨s(.x 1, .y 1), by simp, by simp⟩, ⟨s(.x 1, .y 1), by simp, by simp⟩,
            ⟨s(.x 2, .y 2), by simp, by simp⟩, ⟨s(.x 2, .y 2), by simp, by simp⟩]
  refine ⟨?_, himg⟩
  have hc := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ image_sym2_val_injective] at hc
  refine hc.trans (Finset.card_pair fun h ↦ ?_)
  have hm : s(PartVertex.x 1, .x 2) ∈ ({s(PartVertex.x 1, .y 1), s(.x 2, .y 2)} : Finset _) :=
    h ▸ (by simp)
  simp at hm

/-- The neighborly signature of `2 + 2 + 1 + 1` is `0`. -/
theorem neighborlySignature_two_two_one_one :
    neighborlySignature (ofSums 6 {2, 2, 1, 1} rfl) = 0 := by
  have hneq : ({s(PartVertex.x 1, .y 1), s(.x 1, .x 2), s(.x 2, .y 2)} :
      Finset (Sym2 PartVertex)) ≠ {s(.x 1, .y 1), s(.x 2, .y 2)} := fun h ↦ by
    have hm : s(PartVertex.x 1, .x 2) ∈ ({s(PartVertex.x 1, .y 1), s(.x 2, .y 2)} : Finset _) :=
      h ▸ (by simp)
    simp at hm
  rw [neighborlySignature_eq_sum_ambient, spanningEdgeSubsets_two_two_one_one.2,
    Finset.sum_pair hneq, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp),
    Finset.card_pair (by simp)]; norm_num

/-- Verification of the dual Rogers-Ramanujan identity at `n = 6, i = 2`: both sides equal `0`. -/
theorem sum_neighborlySignature_two_six :
    ∑ p ∈ neighborlyPartitions 2 6, neighborlySignature p =
      ∑ p ∈ rogersRamanujanR 2 6, (-1 : ℤ) ^ partSize p ∧
    ∑ p ∈ neighborlyPartitions 2 6, neighborlySignature p = 0 := by
  rw [neighborlyPartitions_two_six, rogersRamanujanR_two_six, Finset.sum_empty,
    Finset.sum_insert (mt Finset.mem_insert.mp
      (not_or.mpr ⟨by decide, mt Finset.mem_singleton.mp (by decide)⟩)),
    Finset.sum_insert (mt Finset.mem_singleton.mp (by decide)), Finset.sum_singleton,
    neighborlySignature_three_three, neighborlySignature_three_two_one,
    neighborlySignature_two_two_one_one]; omega

/-! ### Weight substitution and generating-series identity -/

/-- Weight substitution sending each vertex $x_j$ or $y_j$ in $V(G_i^\infty)$ to
$X^j \in R\llbracket X \rrbracket$. -/
noncomputable def weightSubstMap (R : Type*) [CommRing R] (i : ℕ) :
    InfiniteGraphVertex i → R⟦X⟧ := fun v ↦ (PowerSeries.X : R⟦X⟧) ^ v.1.part

theorem weightSubstMap_def (R : Type*) [CommRing R] (i : ℕ) :
    weightSubstMap R i = fun v ↦ (PowerSeries.X : R⟦X⟧) ^ v.1.part := by rfl

@[simp, grind =]
theorem weightSubstMap_apply (R : Type*) [CommRing R] (i : ℕ) (v : InfiniteGraphVertex i) :
    weightSubstMap R i v = (PowerSeries.X : R⟦X⟧) ^ v.1.part := by rfl

/-- For `i ≤ 2`, `weightSubstMap R i` satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_weightSubstMap (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    MvPowerSeries.HasSubst (weightSubstMap R i) where
  const_coeff v := by
    have hc : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ v.1.part) = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by have := v.2; omega)]
    exact (show MvPowerSeries.constantCoeff (weightSubstMap R i v) = 0 from hc) ▸ IsNilpotent.zero
  coeff_zero d := by
    let m := d (); have hd : d = Finsupp.single () m := by ext; simp [m]
    let S : Set PartVertex := ({PartVertex.x m, PartVertex.y m} : Finset PartVertex)
    refine (S.toFinite.preimage Subtype.val_injective.injOn).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, weightSubstMap_apply] at hv
    rw [hd, PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_X_pow] at hv
    have hm : m = v.1.part := by by_contra hne; exact hv (ite_eq_right hne)
    rcases v with ⟨v, _⟩; cases v <;> (dsimp at hm; subst hm; simp [S])

/-- Specialization of `hasSubst_weightSubstMap` to $i \in \{1, 2\}$. -/
theorem hasSubst_weightSubstMap_of_eq_one_or_two (R : Type*) [CommRing R] {i : ℕ}
    (hi : i = 1 ∨ i = 2) : MvPowerSeries.HasSubst (weightSubstMap R i) :=
  hasSubst_weightSubstMap R (by omega)

/-- The weighted subgraph enumerating series $S_i^w(q, z) \in R[z]\llbracket q \rrbracket$ obtained
by substituting $x_j, y_j \mapsto q^j$ into $S_{G_i^\infty}(\mathbf{v}, z)$. -/
noncomputable def weightedSubgraphSeries (R : Type*) [CommRing R] (i : ℕ) : (Polynomial R)⟦X⟧ :=
  MvPowerSeries.subst (weightSubstMap (Polynomial R) i)
    (subgraphSeries R (infiniteNeighborlyGraph i))

theorem weightedSubgraphSeries_def (R : Type*) [CommRing R] (i : ℕ) :
    weightedSubgraphSeries R i = MvPowerSeries.subst (weightSubstMap (Polynomial R) i)
      (subgraphSeries R (infiniteNeighborlyGraph i)) := by rfl

/-- The evaluated weighted subgraph enumerating series $S_i^w(q, -1) \in R\llbracket q \rrbracket$
obtained by substituting $x_j, y_j \mapsto q^j$ into $S_{G_i^\infty}(\mathbf{v}, -1)$. -/
noncomputable def weightedSubgraphEvalNegOne (R : Type*) [CommRing R] (i : ℕ) : R⟦X⟧ :=
  MvPowerSeries.subst (weightSubstMap R i) (subgraphEvalSeries R (infiniteNeighborlyGraph i) (-1))

theorem weightedSubgraphEvalNegOne_def (R : Type*) [CommRing R] (i : ℕ) :
    weightedSubgraphEvalNegOne R i = MvPowerSeries.subst (weightSubstMap R i)
      (subgraphEvalSeries R (infiniteNeighborlyGraph i) (-1)) := by rfl

/-- Evaluating $z = -1$ commutes with the weight substitution $x_j, y_j \mapsto q^j$ for `i ≤ 2`. -/
theorem map_eval_neg_one_weightedSubgraphSeries (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    PowerSeries.map (Polynomial.evalRingHom (-1 : R)) (weightedSubgraphSeries R i) =
      weightedSubgraphEvalNegOne R i := by
  change MvPowerSeries.map (Polynomial.evalRingHom (-1 : R)) (weightedSubgraphSeries R i) = _
  rw [weightedSubgraphSeries_def, weightedSubgraphEvalNegOne_def, subgraphEvalSeries_def,
    MvPowerSeries.map_subst (hasSubst_weightSubstMap (Polynomial R) hi)]
  congr 1; ext v : 1; rw [weightSubstMap_apply, weightSubstMap_apply]
  exact (map_pow (PowerSeries.map (Polynomial.evalRingHom (-1 : R))) _ _).trans (by simp)

private def spanningIsoEquiv {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ : G₁ ≃g G₂) :
    {H₁ : SimpleGraph W₁ // H₁ ≤ G₁ ∧ ∀ v, ∃ w, H₁.Adj v w} ≃
      {H₂ : SimpleGraph W₂ // H₂ ≤ G₂ ∧ ∀ v, ∃ w, H₂.Adj v w} where
  toFun H₁ := ⟨{ Adj := fun u v ↦ H₁.1.Adj (φ.symm u) (φ.symm v)
                 symm.symm := fun _ _ h ↦ H₁.1.adj_symm h
                 loopless.irrefl := fun u h ↦ H₁.1.loopless.irrefl (φ.symm u) h },
    fun _ _ h ↦ (φ.symm.map_rel_iff).mp (H₁.2.1 h),
    fun v ↦ by obtain ⟨w, hw⟩ := H₁.2.2 (φ.symm v); exact ⟨φ w, by simpa using hw⟩⟩
  invFun H₂ := ⟨{ Adj := fun u v ↦ H₂.1.Adj (φ u) (φ v), symm.symm := fun _ _ h ↦ H₂.1.adj_symm h
                  loopless.irrefl := fun u h ↦ H₂.1.loopless.irrefl (φ u) h },
    fun _ _ h ↦ (φ.map_rel_iff).mp (H₂.2.1 h),
    fun v ↦ by obtain ⟨w, hw⟩ := H₂.2.2 (φ v); exact ⟨φ.symm w, by simpa using hw⟩⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

private lemma spanningIsoEquiv_edgeSet_ncard {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂)
    (H₁ : {H₁ : SimpleGraph W₁ // H₁ ≤ G₁ ∧ ∀ v, ∃ w, H₁.Adj v w}) :
    (spanningIsoEquiv φ H₁).1.edgeSet.ncard = H₁.1.edgeSet.ncard := by
  have himg : (spanningIsoEquiv φ H₁).1.edgeSet = Sym2.map φ.toEquiv '' H₁.1.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, spanningIsoEquiv, Set.mem_image]
    refine ⟨fun h ↦ ⟨s(φ.symm u, φ.symm v), h, by simp⟩, fun ⟨e', he', heq⟩ ↦ ?_⟩
    induction e' using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · simpa using he'
    · simpa using H₁.1.adj_symm he'
  rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.toEquiv.injective)]

private lemma cast_neighborlySignature_eq_finsum_induced (R : Type*) [CommRing R] {i n : ℕ}
    (p : n.Partition) (hp : IsNeighborly i p) :
    (neighborlySignature p : R) =
      ∑ᶠ H : {H : SimpleGraph (neighborlyVertexFinset i p hp : Set (InfiniteGraphVertex i)) //
          H ≤ (infiniteNeighborlyGraph i).induce
            (neighborlyVertexFinset i p hp : Set (InfiniteGraphVertex i)) ∧
            ∀ v, ∃ w, H.Adj v w}, (-1 : R) ^ H.1.edgeSet.ncard := by
  classical
  rw [neighborlySignature_eq_finsum_spanning,
    ← finsum_comp_equiv (spanningIsoEquiv (partitionGraphIsoInduced i p hp)),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [spanningIsoEquiv_edgeSet_ncard]

private lemma finsuppProd_weightSubstMap (R : Type*) [CommRing R] {i : ℕ}
    {d : InfiniteGraphVertex i →₀ ℕ} (hd : ∀ v, d v ≤ 1) :
    (d.prod fun v e ↦ weightSubstMap R i v ^ e) =
      (PowerSeries.X : R⟦X⟧) ^ (∑ v ∈ d.support, v.1.part) := by
  rw [Finsupp.prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); have hle := hd v
  rw [show d v = 1 by omega, pow_one, weightSubstMap_apply]

/-- Coefficient extraction for $S_i^w(q, -1)$: for `i ≤ 2`, the `n`-th coefficient equals the sum
of $\delta(\lambda)$ over $\lambda \in \mathcal{N}_i(n)$. -/
theorem coeff_weightedSubgraphEvalNegOne (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) (n : ℕ) :
    PowerSeries.coeff n (weightedSubgraphEvalNegOne R i) =
      ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R) := by
  classical
  rw [← PowerSeries.coeff_coeToMvPowerSeries, weightedSubgraphEvalNegOne_def,
    MvPowerSeries.coeff_subst (hasSubst_weightSubstMap R hi)]
  let emb : {p : n.Partition // p ∈ neighborlyPartitions i n} → (InfiniteGraphVertex i →₀ ℕ) :=
    fun p ↦ ∑ v ∈ neighborlyVertexFinset i p.1 (mem_neighborlyPartitions.mp p.2),
      Finsupp.single v 1
  have hemb_supp : ∀ p, (emb p).support =
      neighborlyVertexFinset i p.1 (mem_neighborlyPartitions.mp p.2) := fun p ↦ by
    ext v; rw [Finsupp.mem_support_iff, finsetSum_single_one_apply]; split_ifs with hv <;> simp [hv]
  have hemb_le_one : ∀ p v, emb p v ≤ 1 := fun p v ↦ by
    rw [finsetSum_single_one_apply]; split_ifs <;> omega
  have hemb_inj : Function.Injective emb := fun p₁ p₂ h ↦ by
    have hsupp : neighborlyVertexFinset i p₁.1 (mem_neighborlyPartitions.mp p₁.2) =
        neighborlyVertexFinset i p₂.1 (mem_neighborlyPartitions.mp p₂.2) := by
      rw [← hemb_supp p₁, ← hemb_supp p₂, h]
    have heq := (neighborlyInducedSubgraphEquiv hi).injective
      (a₁ := ⟨n, ⟨p₁.1, mem_neighborlyPartitions.mp p₁.2⟩⟩)
      (a₂ := ⟨n, ⟨p₂.1, mem_neighborlyPartitions.mp p₂.2⟩⟩)
      (Subtype.ext (by simpa only [neighborlyInducedSubgraphEquiv_apply_val] using hsupp))
    exact Subtype.ext (congrArg (fun x : {p : n.Partition // IsNeighborly i p} ↦ x.1)
      (eq_of_heq (Sigma.mk.inj_iff.mp heq).2))
  let term : (InfiniteGraphVertex i →₀ ℕ) → R := fun d ↦
    MvPowerSeries.coeff d (subgraphEvalSeries R (infiniteNeighborlyGraph i) (-1)) •
      MvPowerSeries.coeff (Finsupp.single () n) (d.prod fun v e ↦ weightSubstMap R i v ^ e)
  have hsupp_sub : Function.support term ⊆
      ((neighborlyPartitions i n).attach.image emb : Finset (InfiniteGraphVertex i →₀ ℕ)) := by
    intro d hd_mem; rw [Finset.coe_image, Finset.coe_attach, Set.image_univ]
    rw [Function.mem_support] at hd_mem; by_contra hd_not; refine hd_mem ?_
    simp only [term, PowerSeries.coeff_coeToMvPowerSeries, smul_eq_mul]
    by_cases hd1 : ∀ v, d v ≤ 1
    · rw [finsuppProd_weightSubstMap R hd1, PowerSeries.coeff_X_pow]
      by_cases hsum : n = ∑ v ∈ d.support, v.1.part
      · rw [coeff_subgraphEvalSeries_neg_one_of_le_one _ _ hd1]
        have hiso : ¬ ∀ v ∈ d.support, ∃ w ∈ d.support, (infiniteNeighborlyGraph i).Adj v w := by
          intro hnoiso
          obtain ⟨m, ⟨p, hp⟩, hq_eq⟩ : ∃ m p,
              (neighborlyInducedSubgraphEquiv hi).symm ⟨d.support, hnoiso⟩ = ⟨m, p⟩ := ⟨_, _, rfl⟩
          have hmn : m = n := by
            have := congrArg Sigma.fst hq_eq
            rw [neighborlyInducedSubgraphEquiv_symm_fst, ← hsum] at this; exact this.symm
          subst hmn
          have hV : neighborlyVertexFinset i p hp = d.support := by
            have := congrArg Subtype.val
              ((neighborlyInducedSubgraphEquiv hi).apply_symm_apply ⟨d.support, hnoiso⟩)
            rwa [hq_eq, neighborlyInducedSubgraphEquiv_apply_val] at this
          refine hd_not ⟨⟨p, mem_neighborlyPartitions.mpr hp⟩, ?_⟩; ext v
          rw [finsetSum_single_one_apply, hV]
          by_cases hv : v ∈ d.support
          · have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hle := hd1 v; rw [ite_eq_left hv]; omega
          · rw [ite_eq_right hv, Finsupp.notMem_support_iff.mp hv]
        push Not at hiso; obtain ⟨v₀, hv₀, hnw⟩ := hiso
        rw [finsum_eq_zero_of_forall_eq_zero fun H ↦ False.elim <| by
          obtain ⟨w, hvw⟩ := H.2.2 ⟨v₀, hv₀⟩; exact hnw w.1 w.2 (H.2.1 hvw), zero_mul]
      · rw [ite_eq_right hsum, mul_zero]
    · rw [coeff_subgraphEvalSeries_neg_one_of_not_le_one _ _ hd1, zero_mul]
  change ∑ᶠ d, term d = _
  rw [finsum_eq_sum_of_support_subset term hsupp_sub,
    Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
  have hterm_emb : ∀ p : {p : n.Partition // p ∈ neighborlyPartitions i n},
      term (emb p) = (neighborlySignature p.1 : R) := fun p ↦ by
    have hp := mem_neighborlyPartitions.mp p.2; have hd1 := hemb_le_one p
    have hsum_n : ∑ v ∈ (emb p).support, v.1.part = n := by
      rw [hemb_supp p, sum_part_neighborlyVertexFinset]
    simp only [term, PowerSeries.coeff_coeToMvPowerSeries, smul_eq_mul,
      coeff_subgraphEvalSeries_neg_one_of_le_one _ _ hd1,
      finsuppProd_weightSubstMap R hd1, hsum_n, PowerSeries.coeff_X_pow, ↓reduceIte, mul_one]
    let isoSupp : (infiniteNeighborlyGraph i).induce
        (neighborlyVertexFinset i p.1 hp : Set (InfiniteGraphVertex i)) ≃g
      (infiniteNeighborlyGraph i).induce ((emb p).support : Set (InfiniteGraphVertex i)) :=
      { toFun := fun v ↦ ⟨v.1, by rw [hemb_supp p]; exact v.2⟩
        invFun := fun v ↦ ⟨v.1, by rw [← hemb_supp p]; exact v.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    rw [cast_neighborlySignature_eq_finsum_induced R p.1 hp,
      ← finsum_comp_equiv (spanningIsoEquiv isoSupp)]
    exact finsum_congr fun _ ↦ by rw [spanningIsoEquiv_edgeSet_ncard]
  simp only [hterm_emb]; rw [← Finset.sum_coe_sort (neighborlyPartitions i n)]; rfl

/-- Generating-series identity (including `n = 0`): for `i ∈ {1, 2}`, the power series with `n`-th
coefficient $\sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda)$ equals $S_i^w(q, -1)$. -/
theorem neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne (R : Type*) [CommRing R] {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    PowerSeries.mk (fun n ↦ ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R)) =
      weightedSubgraphEvalNegOne R i := by
  ext n; rw [PowerSeries.coeff_mk, coeff_weightedSubgraphEvalNegOne R (by omega) n]

private lemma hasSum_sigma_coeff {R : Type*} [CommRing R] [TopologicalSpace R] {ι : Type*}
    (deg : ι → ℕ) (hdeg : Function.Injective deg)
    (S : ∀ a : ι, Finset (deg a).Partition) (w : ∀ {n : ℕ}, n.Partition → R) (a : ι) :
    HasSum (fun q : (b : ι) × {p : (deg b).Partition // p ∈ S b} ↦
      PowerSeries.coeff (deg a) (PowerSeries.C (w q.2.1) * (PowerSeries.X : R⟦X⟧) ^ deg q.1))
      (∑ p ∈ S a, w p) := by
  let emb : {p : (deg a).Partition // p ∈ S a} → (b : ι) × {p : (deg b).Partition // p ∈ S b} :=
    fun p ↦ ⟨a, p⟩
  have hinj : Function.Injective emb := fun _ _ h ↦
    @sigma_mk_injective ι (fun b ↦ {p : (deg b).Partition // p ∈ S b}) a _ _ h
  have hout : ∀ q, q ∉ Set.range emb →
      PowerSeries.coeff (deg a) (PowerSeries.C (w q.2.1) * (PowerSeries.X : R⟦X⟧) ^ deg q.1) =
        0 := by
    rintro ⟨b, p⟩ hnot; have hab : deg a ≠ deg b := fun heq ↦ by cases hdeg heq; exact hnot ⟨p, rfl⟩
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hab, mul_zero]
  rw [← hinj.hasSum_iff hout]
  have hcomp : ((fun q : (b : ι) × {p : (deg b).Partition // p ∈ S b} ↦
      PowerSeries.coeff (deg a) (PowerSeries.C (w q.2.1) * (PowerSeries.X : R⟦X⟧) ^ deg q.1)) ∘
    emb) = fun p ↦ w p.1 := by ext p; simp [emb]
  rw [hcomp, ← Finset.sum_coe_sort (S a)]; exact hasSum_fintype _

/-- Unconditional `HasSum` form of the neighborly generating-series identity in
`PowerSeries.WithPiTopology` over all `(n, p)` with `n : ℕ` and `p ∈ neighborlyPartitions i n`. -/
theorem hasSum_neighborlySignature_eq_weightedSubgraphEvalNegOne (R : Type*) [CommRing R]
    [TopologicalSpace R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    HasSum (fun q : (n : ℕ) × {p : n.Partition // p ∈ neighborlyPartitions i n} ↦
      PowerSeries.C (neighborlySignature q.2.1 : R) * (PowerSeries.X : R⟦X⟧) ^ q.1)
      (weightedSubgraphEvalNegOne R i) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro m
  rw [coeff_weightedSubgraphEvalNegOne R (by omega) m]
  exact hasSum_sigma_coeff id Function.injective_id
    (neighborlyPartitions i) (fun p ↦ (neighborlySignature p : R)) m

/-- Positive-`n` `HasSum` expansion: the sum over `(n : ℕ+) × {p // p ∈ neighborlyPartitions i n}`
converges in `PowerSeries.WithPiTopology` to the positive-degree part of
`weightedSubgraphEvalNegOne R i`. -/
theorem hasSum_pos_neighborlySignature (R : Type*) [CommRing R] [TopologicalSpace R] (i : ℕ) :
    HasSum (fun q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n} ↦
      PowerSeries.C (neighborlySignature q.2.1 : R) * (PowerSeries.X : R⟦X⟧) ^ (q.1 : ℕ))
      (PowerSeries.mk fun n ↦
        if n = 0 then 0 else ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro m; rw [PowerSeries.coeff_mk]
  by_cases hm : m = 0
  · subst hm; rw [ite_eq_left rfl]
    have hzero : (fun q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n} ↦
        PowerSeries.coeff 0 (PowerSeries.C (neighborlySignature q.2.1 : R) *
          (PowerSeries.X : R⟦X⟧) ^ (q.1 : ℕ))) = 0 := by
      ext q; rw [Pi.zero_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right q.1.ne_zero.symm, mul_zero]
    rw [hzero]; exact hasSum_zero
  · rw [ite_eq_right hm]
    exact hasSum_sigma_coeff PNat.val PNat.coe_injective (fun n : ℕ+ ↦ neighborlyPartitions i n)
      (fun p ↦ (neighborlySignature p : R)) ⟨m, Nat.pos_of_ne_zero hm⟩

/-- Positive-`n` `tsum` version of the neighborly generating-series identity: adding `1` (the empty
subgraph / empty partition contribution) to the sum over `n : ℕ+` yields $S_i^w(q, -1)$. -/
theorem one_add_tsum_pos_neighborlySignature_eq_weightedSubgraphEvalNegOne (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    1 + (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
        PowerSeries.C (neighborlySignature q.2.1 : R) * (PowerSeries.X : R⟦X⟧) ^ (q.1 : ℕ)) =
      weightedSubgraphEvalNegOne R i := by
  rw [(hasSum_pos_neighborlySignature R i).tsum_eq,
    ← neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne R hi]
  ext n; rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hn : n = 0; · subst hn; simp
  · simp [hn]

/-- Constant coefficient of the literal `n > 0` neighborly series is `0`. -/
theorem constantCoeff_posNeighborlySeries (R : Type*) [CommRing R] (i : ℕ) :
    PowerSeries.constantCoeff (PowerSeries.mk fun n ↦
      if n = 0 then (0 : R) else ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R)) =
      0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, ite_eq_left rfl]

/-- Constant coefficient of $S_i^w(q, -1)$ is `1` for `i ≤ 2`. -/
@[simp, grind =]
theorem constantCoeff_weightedSubgraphEvalNegOne (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    PowerSeries.constantCoeff (weightedSubgraphEvalNegOne R i) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_weightedSubgraphEvalNegOne R hi 0,
    neighborlyPartitions_zero, Finset.sum_singleton, neighborlySignature_default_zero, Int.cast_one]

/-- Counterexample on the literal positive-integer union $\bigcup_{n > 0} \mathcal{N}_i(n)$: for
$i \in \{1, 2\}$, omitting $n = 0$ yields constant coefficient `0`, whereas $S_i^w(q, -1)$ has
constant coefficient `1`, so the two power series in $\mathbb{Z}\llbracket X \rrbracket$ are
unequal. -/
theorem posNeighborlySeries_ne_weightedSubgraphEvalNegOne {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (PowerSeries.mk fun n ↦
        if n = 0 then (0 : ℤ) else ∑ p ∈ neighborlyPartitions i n, neighborlySignature p) ≠
      weightedSubgraphEvalNegOne ℤ i := by
  intro heq; have hc := congrArg PowerSeries.constantCoeff heq
  have hc0 : PowerSeries.constantCoeff (PowerSeries.mk fun n ↦
      if n = 0 then (0 : ℤ) else ∑ p ∈ neighborlyPartitions i n, neighborlySignature p) = 0 := by
    simpa only [Int.cast_id] using constantCoeff_posNeighborlySeries ℤ i
  rw [hc0, constantCoeff_weightedSubgraphEvalNegOne ℤ (by omega)] at hc; exact zero_ne_one hc

end Papers.arxiv_2201_02481

end
