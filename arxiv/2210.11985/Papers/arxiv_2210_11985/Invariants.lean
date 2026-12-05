module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "On sub-graphs of the
   Johnson J(n,k) graph induced by particle systems on simple graphs", arXiv:2210.11985 (v2),
   https://arxiv.org/abs/2210.11985. Original paper copyright (c) 2022 Jens Walter Fischer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2210_11985.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Token-Relay Walks, Cut-Bipartite Subgraphs, and Extremal Invariants of Token Graphs

This module provides, in Lean with standard Lean axioms, the token-relay walk construction,
degree identities and cut-bipartite subgraphs $L_{\mathfrak{v}, \mathfrak{v}^c}$, and the
extremal and degree-distribution invariants for `tokenGraph L k`:

1. **Token-relay walk lemma**: relaying one particle along a walk `p : L.Walk v w` from `v ∈ s.1`
   to `w ∉ s.1` produces a walk in `tokenGraph L k` from `s` to `insert w (s.1.erase v)` of length
   at most `p.length`.
2. **Degrees and cut-bipartite subgraphs**: `degree_tokenGraph_eq_card_interedges`,
   `degree_tokenGraph_eq_sum`, `degree_tokenGraph_add_two_mul_card_induce_edges`, and
   `cutBipartiteGraph` with its edge-partition identities.
3. **Outer-boundary and diameter invariant**: `tokenOuterBoundary`, `minTokenOuterBoundary`, and
   `tokenDeltaTwo`.
4. **Rational average degree**: `graphAvgDegree` and its handshaking/regularity identities.
5. **Degree sets and induced-edge level sets**: `tokenDegreeSet`, `tokenDegreeLevel`,
   `inducedSubgraphsWithEdges`, `maxInducedEdges`, and `minInducedEdges`.

## Main declarations

- **Token-relay walk lemma**: `exists_walk_tokenGraph_erase_insert_le`.
- **Degrees and cut-bipartite subgraphs**:
  `degree_tokenGraph_eq_card_interedges`, `degree_tokenGraph_eq_sum`,
  `degree_tokenGraph_add_two_mul_card_induce_edges`, `cutBipartiteGraph`, `cutBipartiteGraph_def`,
  `cutBipartiteGraph_adj`, `instDecidableRelCutBipartiteGraphAdj`, `cutBipartiteGraph_le`,
  `cutBipartiteGraph_compl`, `card_edgeFinset_cutBipartiteGraph_eq_card_interedges`,
  `card_edgeFinset_cutBipartiteGraph`, `card_edgeFinset_eq_induce_add_compl_add_cut`.
- **Outer-boundary invariants**:
  `tokenOuterBoundary`, `tokenOuterBoundary_def`, `mem_tokenOuterBoundary`,
  `disjoint_tokenOuterBoundary`, `card_add_card_tokenOuterBoundary_le`,
  `tokenOuterBoundary_empty`, `tokenOuterBoundary_univ`, `minTokenOuterBoundary`,
  `minTokenOuterBoundary_def`, `minTokenOuterBoundary_le`,
  `exists_card_tokenOuterBoundary_eq_minTokenOuterBoundary`, `le_minTokenOuterBoundary_iff`,
  `minTokenOuterBoundary_add_le`, `tokenDeltaTwo`, `tokenDeltaTwo_def`, `tokenDeltaTwo_le`,
  `tokenDeltaTwo_le_sub`.
- **Average degree**:
  `graphAvgDegree`, `graphAvgDegree_def`, `graphAvgDegree_eq_two_mul_card_edgeFinset_div`,
  `mul_graphAvgDegree`, `graphAvgDegree_eq_of_isRegularOfDegree`.
- **Degree sets, levels, and induced-edge extrema**:
  `tokenDegreeSet`, `tokenDegreeSet_def`, `mem_tokenDegreeSet`, `degree_mem_tokenDegreeSet`,
  `tokenDegreeSet_symm`, `tokenDegreeLevel`, `tokenDegreeLevel_def`, `mem_tokenDegreeLevel`,
  `nonempty_tokenDegreeLevel_iff`, `sum_card_tokenDegreeLevel_eq`, `inducedSubgraphsWithEdges`,
  `inducedSubgraphsWithEdges_def`, `mem_inducedSubgraphsWithEdges`, `maxInducedEdges`,
  `maxInducedEdges_def`, `le_maxInducedEdges`, `maxInducedEdges_le_iff`,
  `exists_card_edgeFinset_induce_eq_maxInducedEdges`, `minInducedEdges`, `minInducedEdges_def`,
  `minInducedEdges_le`, `exists_card_edgeFinset_induce_eq_minInducedEdges`,
  `le_minInducedEdges_iff`.

## Source correspondence

Corresponds to `arXiv:2210.11985v2`:
- Section 3.1, Theorem 3.1:
  `exists_walk_tokenGraph_erase_insert_le`.
- Section 3.2, Theorem 3.7:
  `tokenOuterBoundary`, `minTokenOuterBoundary`, `tokenDeltaTwo`.
- Section 5:
  `degree_tokenGraph_eq_card_interedges`, `degree_tokenGraph_eq_sum`,
  `degree_tokenGraph_add_two_mul_card_induce_edges`, `cutBipartiteGraph`,
  `card_edgeFinset_cutBipartiteGraph`, `card_edgeFinset_eq_induce_add_compl_add_cut`,
  `graphAvgDegree`, `tokenDegreeSet`, `tokenDegreeLevel`, `sum_card_tokenDegreeLevel_eq`,
  `inducedSubgraphsWithEdges`, `maxInducedEdges`, `minInducedEdges`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_11985

open Finset Function SimpleGraph

/-! ### 1. Token-Relay Walk Lemma -/

section TokenRelayWalk

/-- Relaying a token along any walk `p : L.Walk v w` from `v ∈ s.1` to `w ∉ s.1` produces a walk
in `tokenGraph L k` from `s` to `insert w (s.1.erase v)` of length at most `p.length`. -/
theorem exists_walk_tokenGraph_erase_insert_le {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    {k : ℕ} (s : {s : Finset V // s.card = k}) {v w : V} (hv : v ∈ s.1) (hw : w ∉ s.1)
    (p : L.Walk v w) :
    ∃ q : (tokenGraph L k).Walk s
      ⟨insert w (s.1.erase v), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hw (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hv, s.2]⟩,
      q.length ≤ p.length := by
  induction p generalizing s with
  | nil => exact (hw hv).elim
  | @cons u₀ u₁ w hadj p' ih =>
    by_cases hu₁w : u₁ = w
    · subst hu₁w
      exact ⟨Walk.cons (tokenGraph_adj_erase_insert s hv hw hadj) Walk.nil, by simp⟩
    · by_cases hu₁ : u₁ ∈ s.1
      · let s' : {t : Finset V // t.card = k} :=
          ⟨insert w (s.1.erase u₁), by
            rw [Finset.card_insert_of_notMem (fun h ↦ hw (Finset.mem_of_mem_erase h)),
              Finset.card_erase_add_one hu₁, s.2]⟩
        obtain ⟨q', hq'⟩ := ih s hu₁ hw
        have hu₀u₁ : u₀ ≠ u₁ := L.ne_of_adj hadj
        have hu₀_s' : u₀ ∈ s'.1 :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu₀u₁, hv⟩)
        have hu₁_s' : u₁ ∉ s'.1 := by
          simp only [s', Finset.mem_insert, Finset.mem_erase]
          grind
        have hstep := tokenGraph_adj_erase_insert s' hu₀_s' hu₁_s' hadj
        have htarget :
            (⟨insert u₁ (s'.1.erase u₀), by
              rw [Finset.card_insert_of_notMem (fun h ↦ hu₁_s' (Finset.mem_of_mem_erase h)),
                Finset.card_erase_add_one hu₀_s', s'.2]⟩ : {t : Finset V // t.card = k}) =
            ⟨insert w (s.1.erase u₀), by
              rw [Finset.card_insert_of_notMem (fun h ↦ hw (Finset.mem_of_mem_erase h)),
                Finset.card_erase_add_one hv, s.2]⟩ := by
          ext x
          simp only [s', Finset.mem_insert, Finset.mem_erase]
          grind
        refine ⟨(q'.concat hstep).copy rfl htarget, ?_⟩
        simp only [Walk.length_copy, Walk.length_concat, Walk.length_cons]
        omega
      · set s₁ : {t : Finset V // t.card = k} :=
          ⟨insert u₁ (s.1.erase u₀), by
            rw [Finset.card_insert_of_notMem (fun h ↦ hu₁ (Finset.mem_of_mem_erase h)),
              Finset.card_erase_add_one hv, s.2]⟩
        have hstep : (tokenGraph L k).Adj s s₁ := tokenGraph_adj_erase_insert s hv hu₁ hadj
        have hu₁_s₁ : u₁ ∈ s₁.1 := Finset.mem_insert_self u₁ _
        have hw_s₁ : w ∉ s₁.1 := by
          simp only [s₁, Finset.mem_insert, Finset.mem_erase]
          grind
        obtain ⟨q', hq'⟩ := ih s₁ hu₁_s₁ hw_s₁
        have htarget :
            (⟨insert w (s₁.1.erase u₁), by
              rw [Finset.card_insert_of_notMem (fun h ↦ hw_s₁ (Finset.mem_of_mem_erase h)),
                Finset.card_erase_add_one hu₁_s₁, s₁.2]⟩ : {t : Finset V // t.card = k}) =
            ⟨insert w (s.1.erase u₀), by
              rw [Finset.card_insert_of_notMem (fun h ↦ hw (Finset.mem_of_mem_erase h)),
                Finset.card_erase_add_one hv, s.2]⟩ := by
          ext x
          simp only [s₁, Finset.mem_insert, Finset.mem_erase]
          grind
        refine ⟨Walk.cons hstep (q'.copy rfl htarget), ?_⟩
        simp only [Walk.length_cons, Walk.length_copy]
        omega

end TokenRelayWalk

/-! ### 2. Degrees and Cut-Bipartite Subgraphs -/

section DegreeAndCutBipartite

variable {V : Type*}

private lemma sdiff_insert_erase_eq [DecidableEq V] {s : Finset V} {v w : V}
    (hv : v ∈ s) (hw : w ∉ s) : s \ insert w (s.erase v) = {v} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  grind

private lemma insert_erase_sdiff_eq [DecidableEq V] {s : Finset V} {v w : V}
    (hw : w ∉ s) : insert w (s.erase v) \ s = {w} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  grind

/-- The degree of a $k$-configuration `s` in `tokenGraph L k` equals the number of edges of `L`
crossing between `s.1` and `s.1ᶜ`. -/
theorem degree_tokenGraph_eq_card_interedges [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] {k : ℕ} (s : {s : Finset V // s.card = k}) :
    (tokenGraph L k).degree s = (L.interedges s.1 s.1ᶜ).card := by
  rw [← card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij
    (fun p hp ↦ ⟨insert p.2 (s.1.erase p.1), by
      obtain ⟨hp1, hp2, _⟩ := (L.mem_interedges_iff).mp hp
      rw [Finset.mem_compl] at hp2
      rw [Finset.card_insert_of_notMem (fun h ↦ hp2 (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one hp1, s.2]⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨hp1, hp2, hadj⟩ := (L.mem_interedges_iff).mp hp
    rw [Finset.mem_compl] at hp2
    exact (mem_neighborFinset _ _ _).mpr (tokenGraph_adj_erase_insert s hp1 hp2 hadj)
  · obtain ⟨hp1_in, hp1_out, _⟩ := (L.mem_interedges_iff).mp hp₁
    obtain ⟨hp2_in, hp2_out, _⟩ := (L.mem_interedges_iff).mp hp₂
    rw [Finset.mem_compl] at hp1_out hp2_out
    have hval : insert p₁.2 (s.1.erase p₁.1) = insert p₂.2 (s.1.erase p₂.1) :=
      congrArg Subtype.val heq
    have heq1 : p₁.1 = p₂.1 := Finset.singleton_inj.mp (by
      rw [← sdiff_insert_erase_eq hp1_in hp1_out, hval,
        sdiff_insert_erase_eq hp2_in hp2_out])
    have heq2 : p₁.2 = p₂.2 := Finset.singleton_inj.mp (by
      rw [← insert_erase_sdiff_eq hp1_out, hval,
        insert_erase_sdiff_eq hp2_out])
    exact Prod.ext heq1 heq2
  · rw [mem_neighborFinset, tokenGraph_adj_iff_exists_mem] at ht
    obtain ⟨v, hvs, w, hws, hadj, ht_eq⟩ := ht
    exact ⟨(v, w), (L.mk_mem_interedges_iff).mpr ⟨hvs, Finset.mem_compl.mpr hws, hadj⟩,
      Subtype.ext ht_eq.symm⟩

/-- The degree of `s` in `tokenGraph L k` equals the sum over `v ∈ s.1` of the number of neighbors
of `v` outside `s.1`. -/
theorem degree_tokenGraph_eq_sum [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] {k : ℕ} (s : {s : Finset V // s.card = k}) :
    (tokenGraph L k).degree s = ∑ v ∈ s.1, (L.neighborFinset v \ s.1).card := by
  rw [degree_tokenGraph_eq_card_interedges, interedges_def, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.card_filter]
  congr 1
  ext w
  simp [Finset.mem_sdiff, mem_neighborFinset, and_comm]

private lemma degree_induce_eq_card_inter [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (s : Finset V) (u : ↥(s : Set V)) :
    (L.induce (s : Set V)).degree u = (L.neighborFinset u.1 ∩ s).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
  · rw [mem_neighborFinset] at hw
    exact Finset.mem_inter.mpr ⟨(L.mem_neighborFinset _ _).mpr hw, w.2⟩
  · obtain ⟨hxn, hxs⟩ := Finset.mem_inter.mp hx
    exact ⟨⟨x, hxs⟩, (mem_neighborFinset _ _ _).mpr ((L.mem_neighborFinset _ _).mp hxn), rfl⟩

/-- Decomposition of the degree sum over `s.1`: the degree of `s` in `tokenGraph L k` plus twice
the number of edges in the subgraph induced by `s.1` equals `∑ v ∈ s.1, L.degree v`. -/
theorem degree_tokenGraph_add_two_mul_card_induce_edges [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (s : {s : Finset V // s.card = k}) :
    (tokenGraph L k).degree s + 2 * (L.induce (s.1 : Set V)).edgeFinset.card =
      ∑ v ∈ s.1, L.degree v := by
  have hind : 2 * (L.induce (s.1 : Set V)).edgeFinset.card =
      ∑ v ∈ s.1, (L.neighborFinset v ∩ s.1).card := by
    rw [← sum_degrees_eq_twice_card_edges]
    simp_rw [degree_induce_eq_card_inter]
    exact Finset.sum_coe_sort s.1 (fun v ↦ (L.neighborFinset v ∩ s.1).card)
  rw [degree_tokenGraph_eq_sum, hind, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.card_sdiff_add_card_inter, card_neighborFinset_eq_degree]

/-- The cut-bipartite subgraph `cutBipartiteGraph L s` ($L_{\mathfrak{v}, \mathfrak{v}^c}$) of
`L` determined by a subset `s : Finset V`, retaining only edges of `L` with one endpoint in `s` and
the other outside `s`. -/
@[expose] def cutBipartiteGraph (L : SimpleGraph V) (s : Finset V) : SimpleGraph V where
  Adj u v := L.Adj u v ∧ (u ∈ s ↔ v ∉ s)
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless := ⟨fun u h ↦ L.loopless.irrefl u h.1⟩

/-- Definitional unfolding of adjacency in `cutBipartiteGraph`. -/
theorem cutBipartiteGraph_def (L : SimpleGraph V) (s : Finset V) :
    (cutBipartiteGraph L s).Adj = fun u v ↦ L.Adj u v ∧ (u ∈ s ↔ v ∉ s) := rfl

@[simp, grind =]
theorem cutBipartiteGraph_adj (L : SimpleGraph V) (s : Finset V) (u v : V) :
    (cutBipartiteGraph L s).Adj u v ↔ L.Adj u v ∧ (u ∈ s ↔ v ∉ s) := Iff.rfl

/-- Decidable adjacency for `cutBipartiteGraph` when `V` has decidable equality and `L.Adj` is
decidable. -/
scoped instance instDecidableRelCutBipartiteGraphAdj (L : SimpleGraph V) [DecidableEq V]
    [DecidableRel L.Adj] (s : Finset V) : DecidableRel (cutBipartiteGraph L s).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (L.Adj u v ∧ (u ∈ s ↔ v ∉ s)))

/-- `cutBipartiteGraph L s` is a spanning subgraph of `L`. -/
theorem cutBipartiteGraph_le (L : SimpleGraph V) (s : Finset V) :
    cutBipartiteGraph L s ≤ L :=
  fun _ _ h ↦ h.1

/-- Complement symmetry of the cut-bipartite subgraph:
`cutBipartiteGraph L sᶜ = cutBipartiteGraph L s`. -/
@[simp, grind =]
theorem cutBipartiteGraph_compl [Fintype V] [DecidableEq V] (L : SimpleGraph V) (s : Finset V) :
    cutBipartiteGraph L sᶜ = cutBipartiteGraph L s := by
  ext u v
  simp only [cutBipartiteGraph_adj, Finset.mem_compl]
  tauto

/-- The number of edges of `cutBipartiteGraph L s` equals `(L.interedges s sᶜ).card`. -/
theorem card_edgeFinset_cutBipartiteGraph_eq_card_interedges [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    (cutBipartiteGraph L s).edgeFinset.card = (L.interedges s sᶜ).card := by
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
  · obtain ⟨hp1, hp2, hadj⟩ := (L.mem_interedges_iff).mp hp
    rw [Finset.mem_compl] at hp2
    rw [mem_edgeFinset, mem_edgeSet, cutBipartiteGraph_adj]
    exact ⟨hadj, ⟨fun _ ↦ hp2, fun _ ↦ hp1⟩⟩
  · obtain ⟨hp1_in, hp1_out, _⟩ := (L.mem_interedges_iff).mp hp₁
    obtain ⟨hp2_in, hp2_out, _⟩ := (L.mem_interedges_iff).mp hp₂
    rw [Finset.mem_compl] at hp1_out hp2_out
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp1_in) hp2_out
  · induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, cutBipartiteGraph_adj] at he
      obtain ⟨hadj, hiff⟩ := he
      by_cases hx : x ∈ s
      · exact ⟨(x, y), (L.mk_mem_interedges_iff).mpr
          ⟨hx, Finset.mem_compl.mpr (hiff.mp hx), hadj⟩, rfl⟩
      · have hy : y ∈ s := by by_contra hny; exact hx (hiff.mpr hny)
        exact ⟨(y, x), (L.mk_mem_interedges_iff).mpr
          ⟨hy, Finset.mem_compl.mpr hx, hadj.symm⟩, Sym2.eq_swap⟩

/-- The edge count of `cutBipartiteGraph L s.1` equals the degree of `s` in `tokenGraph L k`. -/
theorem card_edgeFinset_cutBipartiteGraph [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] {k : ℕ} (s : {s : Finset V // s.card = k}) :
    (cutBipartiteGraph L s.1).edgeFinset.card = (tokenGraph L k).degree s := by
  rw [card_edgeFinset_cutBipartiteGraph_eq_card_interedges, degree_tokenGraph_eq_card_interedges]

/-- Partition of `L.edgeFinset.card` into edges induced on `s`, edges induced on `sᶜ`, and edges of
`cutBipartiteGraph L s`. -/
theorem card_edgeFinset_eq_induce_add_compl_add_cut [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    L.edgeFinset.card =
      (L.induce (s : Set V)).edgeFinset.card +
        (L.induce ((sᶜ : Finset V) : Set V)).edgeFinset.card +
        (cutBipartiteGraph L s).edgeFinset.card := by
  have h1 := degree_tokenGraph_add_two_mul_card_induce_edges L ⟨s, rfl⟩
  have h2 := degree_tokenGraph_add_two_mul_card_induce_edges L ⟨sᶜ, rfl⟩
  rw [degree_tokenGraph_eq_card_interedges] at h1 h2
  dsimp only at h1 h2
  rw [compl_compl] at h2
  have hswap : (L.interedges sᶜ s).card = (L.interedges s sᶜ).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        obtain ⟨h1, h2, hadj⟩ := (L.mem_interedges_iff).mp hp
        exact (L.mk_mem_interedges_iff).mpr ⟨h2, h1, hadj.symm⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun p hp ↦ by
        obtain ⟨h1, h2, hadj⟩ := (L.mem_interedges_iff).mp hp
        exact ⟨(p.2, p.1), (L.mk_mem_interedges_iff).mpr ⟨h2, h1, hadj.symm⟩, rfl⟩)
  rw [hswap, ← card_edgeFinset_cutBipartiteGraph_eq_card_interedges] at h2
  rw [← card_edgeFinset_cutBipartiteGraph_eq_card_interedges] at h1
  have htot : 2 * L.edgeFinset.card = (∑ v ∈ s, L.degree v) + ∑ v ∈ sᶜ, L.degree v := by
    rw [Finset.sum_add_sum_compl, sum_degrees_eq_twice_card_edges]
  omega

end DegreeAndCutBipartite

/-! ### 3. Outer-Boundary and Diameter Invariants -/

section OuterBoundary

variable {V : Type*}

/-- The vertex outer boundary $\mathcal{O}_b(L_{\mathfrak{v}})$ of a configuration `s : Finset V`
in `L`: all vertices outside `s` adjacent in `L` to at least one vertex of `s`. -/
@[expose] def tokenOuterBoundary (L : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel L.Adj] (s : Finset V) : Finset V :=
  (s.biUnion fun v ↦ L.neighborFinset v) \ s

/-- Definitional unfolding of `tokenOuterBoundary`. -/
theorem tokenOuterBoundary_def (L : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel L.Adj]
    (s : Finset V) :
    tokenOuterBoundary L s = (s.biUnion fun v ↦ L.neighborFinset v) \ s := rfl

@[simp, grind =]
theorem mem_tokenOuterBoundary (L : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel L.Adj]
    (s : Finset V) (w : V) :
    w ∈ tokenOuterBoundary L s ↔ w ∉ s ∧ ∃ v ∈ s, L.Adj v w := by
  simp [tokenOuterBoundary_def, and_comm]

/-- A subset `s` is disjoint from its outer boundary `tokenOuterBoundary L s`. -/
theorem disjoint_tokenOuterBoundary (L : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel L.Adj] (s : Finset V) : Disjoint s (tokenOuterBoundary L s) :=
  Finset.disjoint_sdiff

/-- The sizes of `s` and `tokenOuterBoundary L s` sum to at most `Fintype.card V`. -/
theorem card_add_card_tokenOuterBoundary_le (L : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel L.Adj] (s : Finset V) :
    s.card + (tokenOuterBoundary L s).card ≤ Fintype.card V := by
  rw [← Finset.card_union_of_disjoint (disjoint_tokenOuterBoundary L s)]
  exact Finset.card_le_univ _

@[simp, grind =]
theorem tokenOuterBoundary_empty (L : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel L.Adj] : tokenOuterBoundary L ∅ = ∅ := by
  simp [tokenOuterBoundary_def]

@[simp, grind =]
theorem tokenOuterBoundary_univ (L : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel L.Adj] : tokenOuterBoundary L Finset.univ = ∅ := by
  simp [tokenOuterBoundary_def]

/-- Minimum outer-boundary cardinality $\min_{\mathfrak{w} \in \mathfrak{V}_k}
|\mathcal{O}_b(L_{\mathfrak{w}})|$ over all $k$-element subsets of `V` (with totalized value `0`
when no $k$-element subset exists). -/
@[expose] def minTokenOuterBoundary (L : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel L.Adj] (k : ℕ) : ℕ :=
  (((Finset.univ : Finset {s : Finset V // s.card = k}).image fun s ↦
    (tokenOuterBoundary L s.1).card).min).untopD 0

/-- Definitional unfolding of `minTokenOuterBoundary`. -/
theorem minTokenOuterBoundary_def (L : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel L.Adj] (k : ℕ) :
    minTokenOuterBoundary L k =
      (((Finset.univ : Finset {s : Finset V // s.card = k}).image fun s ↦
        (tokenOuterBoundary L s.1).card).min).untopD 0 := rfl

private lemma untopD_min_image_univ_le {α : Type*} [Fintype α] (f : α → ℕ) (x : α) :
    (((Finset.univ : Finset α).image f).min).untopD 0 ≤ f x := by
  have hmem : f x ∈ (Finset.univ : Finset α).image f :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨m, hm⟩ := Finset.min_of_mem hmem
  rw [hm, WithTop.untopD_coe]
  exact Finset.min_le_of_eq hmem hm

private lemma exists_eq_untopD_min_image_univ {α : Type*} [Fintype α] [Nonempty α] (f : α → ℕ) :
    ∃ x : α, f x = (((Finset.univ : Finset α).image f).min).untopD 0 := by
  have hne : ((Finset.univ : Finset α).image f).Nonempty := Finset.univ_nonempty.image f
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  rw [hm, WithTop.untopD_coe]
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (Finset.mem_of_min hm)
  exact ⟨x, hx⟩

/-- Every $k$-configuration `s` has outer boundary of size at least `minTokenOuterBoundary L k`. -/
theorem minTokenOuterBoundary_le (L : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel L.Adj] {k : ℕ} (s : {s : Finset V // s.card = k}) :
    minTokenOuterBoundary L k ≤ (tokenOuterBoundary L s.1).card :=
  untopD_min_image_univ_le _ s

/-- When `k ≤ Fintype.card V`, there exists a $k$-configuration attaining
`minTokenOuterBoundary L k`. -/
theorem exists_card_tokenOuterBoundary_eq_minTokenOuterBoundary (L : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel L.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ s : {s : Finset V // s.card = k},
      (tokenOuterBoundary L s.1).card = minTokenOuterBoundary L k := by
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hk)
  have : Nonempty {s : Finset V // s.card = k} := ⟨⟨s₀, hs₀⟩⟩
  exact exists_eq_untopD_min_image_univ _

/-- Greatest-lower-bound characterization of `minTokenOuterBoundary L k` when
`k ≤ Fintype.card V`. -/
theorem le_minTokenOuterBoundary_iff (L : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel L.Adj] {k m : ℕ} (hk : k ≤ Fintype.card V) :
    m ≤ minTokenOuterBoundary L k ↔
      ∀ s : {s : Finset V // s.card = k}, m ≤ (tokenOuterBoundary L s.1).card := by
  refine ⟨fun hm s ↦ hm.trans (minTokenOuterBoundary_le L s), fun hall ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_card_tokenOuterBoundary_eq_minTokenOuterBoundary L hk
  exact hs ▸ hall s

/-- When `k ≤ Fintype.card V`, `k + minTokenOuterBoundary L k ≤ Fintype.card V`. -/
theorem minTokenOuterBoundary_add_le (L : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel L.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    k + minTokenOuterBoundary L k ≤ Fintype.card V := by
  obtain ⟨s, hs⟩ := exists_card_tokenOuterBoundary_eq_minTokenOuterBoundary L hk
  calc k + minTokenOuterBoundary L k
      = s.1.card + (tokenOuterBoundary L s.1).card := by rw [s.2, hs]
    _ ≤ Fintype.card V := card_add_card_tokenOuterBoundary_le L s.1

/-- The invariant $\Delta_2^{(k)}(L) := \min(|V| - \mathcal{O}_b(L_{\mathfrak{v}_*}) - k,\, k)$
governing the diameter lower bound of `tokenGraph L k` on diameter-$2$ graphs. -/
@[expose] def tokenDeltaTwo (L : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel L.Adj]
    (k : ℕ) : ℕ :=
  min (Fintype.card V - minTokenOuterBoundary L k - k) k

/-- Definitional unfolding of `tokenDeltaTwo`. -/
theorem tokenDeltaTwo_def (L : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel L.Adj]
    (k : ℕ) :
    tokenDeltaTwo L k = min (Fintype.card V - minTokenOuterBoundary L k - k) k := rfl

/-- `tokenDeltaTwo L k` never exceeds `k`. -/
theorem tokenDeltaTwo_le (L : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel L.Adj]
    (k : ℕ) : tokenDeltaTwo L k ≤ k :=
  min_le_right _ _

/-- `tokenDeltaTwo L k` never exceeds `Fintype.card V - minTokenOuterBoundary L k - k`. -/
theorem tokenDeltaTwo_le_sub (L : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel L.Adj]
    (k : ℕ) : tokenDeltaTwo L k ≤ Fintype.card V - minTokenOuterBoundary L k - k :=
  min_le_left _ _

end OuterBoundary

/-! ### 3. Average Degree, Degree Sets, and Induced-Edge Extrema -/

section GraphAvgDegree

variable {W : Type*} [Fintype W]

/-- Rational average degree `(∑ v, G.degree v) / Fintype.card W` of a finite simple graph `G`. -/
@[expose] def graphAvgDegree (G : SimpleGraph W) [DecidableRel G.Adj] : ℚ :=
  (∑ v : W, (G.degree v : ℚ)) / (Fintype.card W : ℚ)

/-- Definitional unfolding of `graphAvgDegree`. -/
theorem graphAvgDegree_def (G : SimpleGraph W) [DecidableRel G.Adj] :
    graphAvgDegree G = (∑ v : W, (G.degree v : ℚ)) / (Fintype.card W : ℚ) := rfl

/-- Handshaking formula for the rational average degree:
`graphAvgDegree G = (2 * G.edgeFinset.card) / Fintype.card W`. -/
theorem graphAvgDegree_eq_two_mul_card_edgeFinset_div (G : SimpleGraph W) [DecidableRel G.Adj] :
    graphAvgDegree G = (2 * (G.edgeFinset.card : ℚ)) / (Fintype.card W : ℚ) := by
  rw [graphAvgDegree_def]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- On a nonempty finite vertex type `W`, multiplying `graphAvgDegree G` by `Fintype.card W` gives
`2 * G.edgeFinset.card`. -/
theorem mul_graphAvgDegree [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    (Fintype.card W : ℚ) * graphAvgDegree G = 2 * (G.edgeFinset.card : ℚ) := by
  have hne : (Fintype.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [graphAvgDegree_eq_two_mul_card_edgeFinset_div, mul_div_cancel₀ _ hne]

/-- Every `d`-regular graph on a nonempty finite vertex type has rational average degree `d`. -/
theorem graphAvgDegree_eq_of_isRegularOfDegree [Nonempty W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) : graphAvgDegree G = d := by
  have hne : (Fintype.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [graphAvgDegree_def]
  simp [hreg.degree_eq, hne]

end GraphAvgDegree

section DegreeLevelsAndInducedEdges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set $D_k$ of vertex degrees attained in `tokenGraph L k`. -/
@[expose] def tokenDegreeSet (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) : Finset ℕ :=
  (Finset.univ : Finset {s : Finset V // s.card = k}).image fun s ↦ (tokenGraph L k).degree s

/-- Definitional unfolding of `tokenDegreeSet`. -/
theorem tokenDegreeSet_def (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    tokenDegreeSet L k =
      (Finset.univ : Finset {s : Finset V // s.card = k}).image fun s ↦
        (tokenGraph L k).degree s := rfl

@[simp, grind =]
theorem mem_tokenDegreeSet (L : SimpleGraph V) [DecidableRel L.Adj] (k l : ℕ) :
    l ∈ tokenDegreeSet L k ↔
      ∃ s : {s : Finset V // s.card = k}, (tokenGraph L k).degree s = l := by
  simp [tokenDegreeSet_def]

/-- The degree of every $k$-configuration `s` belongs to `tokenDegreeSet L k`. -/
theorem degree_mem_tokenDegreeSet (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (s : {s : Finset V // s.card = k}) : (tokenGraph L k).degree s ∈ tokenDegreeSet L k :=
  (mem_tokenDegreeSet L k _).mpr ⟨s, rfl⟩

/-- Particle-hole symmetry preserves the degree set: `tokenDegreeSet L (Fintype.card V - k) =
tokenDegreeSet L k`. -/
theorem tokenDegreeSet_symm (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    tokenDegreeSet L (Fintype.card V - k) = tokenDegreeSet L k := by
  ext l
  rw [mem_tokenDegreeSet, mem_tokenDegreeSet]
  let e := tokenGraphSymmIso L hk
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨e.symm t, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨e s, ?_⟩⟩
  · simpa [e, e.symm.degree_eq t] using ht
  · simpa [e, e.degree_eq s] using hs

/-- The degree level set $\mathfrak{V}_{D_k; l}$ of all $k$-configurations having degree `l` in
`tokenGraph L k`. -/
@[expose] def tokenDegreeLevel (L : SimpleGraph V) [DecidableRel L.Adj] (k l : ℕ) :
    Finset {s : Finset V // s.card = k} :=
  (Finset.univ : Finset {s : Finset V // s.card = k}).filter fun s ↦
    (tokenGraph L k).degree s = l

/-- Definitional unfolding of `tokenDegreeLevel`. -/
theorem tokenDegreeLevel_def (L : SimpleGraph V) [DecidableRel L.Adj] (k l : ℕ) :
    tokenDegreeLevel L k l =
      (Finset.univ : Finset {s : Finset V // s.card = k}).filter fun s ↦
        (tokenGraph L k).degree s = l := rfl

@[simp, grind =]
theorem mem_tokenDegreeLevel (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (l : ℕ)
    (s : {s : Finset V // s.card = k}) :
    s ∈ tokenDegreeLevel L k l ↔ (tokenGraph L k).degree s = l := by
  simp [tokenDegreeLevel_def]

@[simp]
theorem nonempty_tokenDegreeLevel_iff (L : SimpleGraph V) [DecidableRel L.Adj] (k l : ℕ) :
    (tokenDegreeLevel L k l).Nonempty ↔ l ∈ tokenDegreeSet L k := by
  simp [Finset.Nonempty]

/-- Partition identity across degree level sets: summing `(tokenDegreeLevel L k l).card` over
`l ∈ tokenDegreeSet L k` recovers `(Fintype.card V).choose k`. -/
theorem sum_card_tokenDegreeLevel_eq (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    ∑ l ∈ tokenDegreeSet L k, (tokenDegreeLevel L k l).card = (Fintype.card V).choose k := by
  rw [tokenDegreeSet_def]
  simp_rw [tokenDegreeLevel_def]
  rw [← Finset.card_eq_sum_card_image, Finset.card_univ, card_finset_card_eq]

end DegreeLevelsAndInducedEdges

section InducedEdgeExtrema

variable {V : Type*} [Fintype V]

/-- The finset $\mathfrak{L}_{k; m}$ of $k$-element subsets `s` whose induced subgraph
`L.induce (s.1 : Set V)` has exactly `m` edges. -/
@[expose] def inducedSubgraphsWithEdges (L : SimpleGraph V) [DecidableRel L.Adj] (k m : ℕ) :
    Finset {s : Finset V // s.card = k} :=
  (Finset.univ : Finset {s : Finset V // s.card = k}).filter fun s ↦
    (L.induce (s.1 : Set V)).edgeFinset.card = m

/-- Definitional unfolding of `inducedSubgraphsWithEdges`. -/
theorem inducedSubgraphsWithEdges_def (L : SimpleGraph V) [DecidableRel L.Adj] (k m : ℕ) :
    inducedSubgraphsWithEdges L k m =
      (Finset.univ : Finset {s : Finset V // s.card = k}).filter fun s ↦
        (L.induce (s.1 : Set V)).edgeFinset.card = m := rfl

@[simp, grind =]
theorem mem_inducedSubgraphsWithEdges (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (m : ℕ)
    (s : {s : Finset V // s.card = k}) :
    s ∈ inducedSubgraphsWithEdges L k m ↔ (L.induce (s.1 : Set V)).edgeFinset.card = m := by
  simp [inducedSubgraphsWithEdges_def]

/-- Maximum number of edges $|E_{\mathrm{max}; k}|$ in an induced subgraph of `L` on `k` vertices
(with totalized value `0` when no $k$-element subset exists). -/
@[expose] def maxInducedEdges (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) : ℕ :=
  (((Finset.univ : Finset {s : Finset V // s.card = k}).image fun s ↦
    (L.induce (s.1 : Set V)).edgeFinset.card).max).unbotD 0

/-- Definitional unfolding of `maxInducedEdges`. -/
theorem maxInducedEdges_def (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    maxInducedEdges L k =
      (((Finset.univ : Finset {s : Finset V // s.card = k}).image fun s ↦
        (L.induce (s.1 : Set V)).edgeFinset.card).max).unbotD 0 := rfl

/-- Every $k$-element induced subgraph of `L` has at most `maxInducedEdges L k` edges. -/
theorem le_maxInducedEdges (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (s : {s : Finset V // s.card = k}) :
    (L.induce (s.1 : Set V)).edgeFinset.card ≤ maxInducedEdges L k := by
  classical
  rw [maxInducedEdges_def]
  set img := (Finset.univ : Finset {s : Finset V // s.card = k}).image fun t ↦
    (L.induce (t.1 : Set V)).edgeFinset.card
  have hmem : (L.induce (s.1 : Set V)).edgeFinset.card ∈ img :=
    Finset.mem_image_of_mem _ (Finset.mem_univ s)
  obtain ⟨m, hm⟩ := Finset.max_of_mem hmem
  rw [hm, WithBot.unbotD_coe]
  exact Finset.le_max_of_eq hmem hm

/-- Least-upper-bound characterization of `maxInducedEdges L k`. -/
theorem maxInducedEdges_le_iff (L : SimpleGraph V) [DecidableRel L.Adj] (k m : ℕ) :
    maxInducedEdges L k ≤ m ↔
      ∀ s : {s : Finset V // s.card = k}, (L.induce (s.1 : Set V)).edgeFinset.card ≤ m := by
  classical
  rw [maxInducedEdges_def, WithBot.unbotD_le_iff (fun _ ↦ Nat.zero_le m), Finset.max_le_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, WithBot.coe_le_coe, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- When `k ≤ Fintype.card V`, there exists a $k$-element subset attaining `maxInducedEdges L k`. -/
theorem exists_card_edgeFinset_induce_eq_maxInducedEdges (L : SimpleGraph V) [DecidableRel L.Adj]
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ s : {s : Finset V // s.card = k},
      (L.induce (s.1 : Set V)).edgeFinset.card = maxInducedEdges L k := by
  classical
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hk)
  rw [maxInducedEdges_def]
  set img := (Finset.univ : Finset {s : Finset V // s.card = k}).image fun t ↦
    (L.induce (t.1 : Set V)).edgeFinset.card
  have hne : img.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨s₀, hs₀⟩)⟩
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  rw [hm, WithBot.unbotD_coe]
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
  exact ⟨s, hs⟩

/-- Minimum number of edges $|E_{\mathrm{min}; k}|$ in an induced subgraph of `L` on `k` vertices
(with totalized value `0` when no $k$-element subset exists). -/
@[expose] def minInducedEdges (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) : ℕ :=
  (((Finset.univ : Finset {s : Finset V // s.card = k}).image fun s ↦
    (L.induce (s.1 : Set V)).edgeFinset.card).min).untopD 0

/-- Definitional unfolding of `minInducedEdges`. -/
theorem minInducedEdges_def (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    minInducedEdges L k =
      (((Finset.univ : Finset {s : Finset V // s.card = k}).image fun s ↦
        (L.induce (s.1 : Set V)).edgeFinset.card).min).untopD 0 := rfl

/-- Every $k$-element induced subgraph of `L` has at least `minInducedEdges L k` edges. -/
theorem minInducedEdges_le (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (s : {s : Finset V // s.card = k}) :
    minInducedEdges L k ≤ (L.induce (s.1 : Set V)).edgeFinset.card :=
  untopD_min_image_univ_le _ s

/-- When `k ≤ Fintype.card V`, there exists a $k$-element subset attaining `minInducedEdges L k`. -/
theorem exists_card_edgeFinset_induce_eq_minInducedEdges (L : SimpleGraph V) [DecidableRel L.Adj]
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ s : {s : Finset V // s.card = k},
      (L.induce (s.1 : Set V)).edgeFinset.card = minInducedEdges L k := by
  classical
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hk)
  have : Nonempty {s : Finset V // s.card = k} := ⟨⟨s₀, hs₀⟩⟩
  exact exists_eq_untopD_min_image_univ _

/-- Greatest-lower-bound characterization of `minInducedEdges L k` when `k ≤ Fintype.card V`. -/
theorem le_minInducedEdges_iff (L : SimpleGraph V) [DecidableRel L.Adj] {k m : ℕ}
    (hk : k ≤ Fintype.card V) :
    m ≤ minInducedEdges L k ↔
      ∀ s : {s : Finset V // s.card = k}, m ≤ (L.induce (s.1 : Set V)).edgeFinset.card := by
  refine ⟨fun hm s ↦ hm.trans (minInducedEdges_le L s), fun hall ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_card_edgeFinset_induce_eq_minInducedEdges L hk
  exact hs ▸ hall s

end InducedEdgeExtrema

end Papers.arxiv_2210_11985
