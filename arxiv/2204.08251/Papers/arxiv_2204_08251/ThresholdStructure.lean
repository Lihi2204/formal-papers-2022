module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro, "Extremal
   entropy for graphs with given size", arXiv:2204.08251, https://arxiv.org/abs/2204.08251.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08251.LargeCliqueComparison
public import Papers.arxiv_2204_08251.ThresholdReduction

import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Structural Decomposition and Apex Gluing for Threshold Graphs

This module establishes structural properties of non-isolated induced subgraphs, simplicial
degree-`(k - 1)` vertices in finite threshold graphs, base-case threshold graph classifications,
and apex-vertex gluing onto adapted colex graphs `adaptedColexGraph`.

## Main declarations

* `Papers.arxiv_2204_08251.nonIsolatedSubgraph`: induced subgraph on positive-degree vertices,
  preserving vertex degrees, edge count, `degreeEntropySum`, and clique number (`≥ 2`).
* `Papers.arxiv_2204_08251.exists_simplicial_degree_sub_one_of_isThresholdGraph`: existence of a
  simplicial vertex of degree `ω(G) - 1` whose neighborhood covers all edges of `G`.
* `Papers.arxiv_2204_08251.iso_adaptedColex_of_cliqueNum_two`,
  `Papers.arxiv_2204_08251.iso_adaptedColex_of_eq_choose_two`: base-case isomorphisms with
  `adaptedColex m k` when `k = 2` (star graph) or `m = \binom{k}{2}` (complete graph `K_k`).
* `Papers.arxiv_2204_08251.apexGraph`, `Papers.arxiv_2204_08251.iso_apexGraph`,
  `Papers.arxiv_2204_08251.swapAdaptedColexA2`: apex-gluing construction and adapted-colex gluing
  isomorphisms.

## Source correspondence

* Section 3 (, `arXiv:2204.08251`): structural decomposition and base/inductive
  steps in the proof of Theorem 12.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2204_08251

section NonIsolatedAndStructure

/-- Isomorphic finite graphs have equal numbers of edges. -/
lemma card_edgeFinset_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : #G.edgeFinset = #H.edgeFinset := by
  have h2G := G.sum_degrees_eq_twice_card_edges
  have h2H := H.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = ∑ w : W, H.degree w :=
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦ (e.degree_eq v).symm
  omega

/-- Isomorphic finite graphs have equal clique numbers. -/
lemma cliqueNum_congr_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype W
  apply le_antisymm
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    let T : Finset W := S.map e.toEquiv.toEmbedding
    have hT : H.IsNClique G.cliqueNum T := by
      refine ⟨fun x hx y hy hne ↦ ?_, by rw [Finset.card_map, hS.card_eq]⟩
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact e.map_adj_iff.mpr (hS.isClique ha hb fun heq ↦ hne (congrArg e heq))
    exact hT.card_eq ▸ hT.isClique.card_le_cliqueNum
  · obtain ⟨T, hT⟩ := H.exists_isNClique_cliqueNum
    let S : Finset V := T.map e.symm.toEquiv.toEmbedding
    have hS : G.IsNClique H.cliqueNum S := by
      refine ⟨fun x hx y hy hne ↦ ?_, by rw [Finset.card_map, hT.card_eq]⟩
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact e.symm.map_adj_iff.mpr (hT.isClique ha hb fun heq ↦ hne (congrArg e.symm heq))
    exact hS.card_eq ▸ hS.isClique.card_le_cliqueNum

/-- Induced subgraph of `G` on its non-isolated vertices `{v : V | 0 < G.degree v}`. -/
def nonIsolatedSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph {v : V // 0 < G.degree v} :=
  G.induce {v : V | 0 < G.degree v}

/-- Unfolding identity for `nonIsolatedSubgraph`. -/
theorem nonIsolatedSubgraph_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    nonIsolatedSubgraph G = G.induce {v : V | 0 < G.degree v} :=
  rfl

/-- Adjacency characterization for `nonIsolatedSubgraph G`. -/
@[simp, grind =]
theorem nonIsolatedSubgraph_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : {v : V // 0 < G.degree v}) :
    (nonIsolatedSubgraph G).Adj u v ↔ G.Adj u.1 v.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `nonIsolatedSubgraph G`. -/
instance instDecidableRelNonIsolatedSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (nonIsolatedSubgraph G).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.1 v.1))

/-- Vertex degrees are preserved in `nonIsolatedSubgraph G`. -/
lemma degree_nonIsolatedSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : {v : V // 0 < G.degree v}) :
    (nonIsolatedSubgraph G).degree u = G.degree u.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ?_)
  · exact (G.mem_neighborFinset u.1 w.1).mpr
      (((nonIsolatedSubgraph G).mem_neighborFinset u w).mp hw)
  · have hadj : G.Adj u.1 w := (G.mem_neighborFinset u.1 w).mp hw
    have hw_pos : 0 < G.degree w := G.card_neighborFinset_eq_degree w ▸
      Finset.card_pos.mpr ⟨u.1, (G.mem_neighborFinset w u.1).mpr hadj.symm⟩
    exact ⟨⟨w, hw_pos⟩, ((nonIsolatedSubgraph G).mem_neighborFinset u ⟨w, hw_pos⟩).mpr hadj, rfl⟩

/-- Every vertex of `nonIsolatedSubgraph G` has positive degree. -/
lemma pos_degree_nonIsolatedSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : {v : V // 0 < G.degree v}) :
    0 < (nonIsolatedSubgraph G).degree u := by
  rw [degree_nonIsolatedSubgraph]; exact u.2

/-- Edge count is preserved in `nonIsolatedSubgraph G`. -/
lemma card_edgeFinset_nonIsolatedSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : #(nonIsolatedSubgraph G).edgeFinset = #G.edgeFinset := by
  have h2G := G.sum_degrees_eq_twice_card_edges
  have h2H := (nonIsolatedSubgraph G).sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : {v : V // 0 < G.degree v}, (nonIsolatedSubgraph G).degree u =
      ∑ v : V, G.degree v := by
    have h1 : ∑ u : {v : V // 0 < G.degree v}, (nonIsolatedSubgraph G).degree u =
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ 0 < G.degree v), G.degree v := by
      simp_rw [degree_nonIsolatedSubgraph]
      exact (Finset.sum_subtype (Finset.univ.filter fun v : V ↦ 0 < G.degree v)
        (fun v ↦ by simp) (fun v ↦ G.degree v)).symm
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : V ↦ 0 < G.degree v) (fun v ↦ G.degree v)).symm
    have h0 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬ 0 < G.degree v), G.degree v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hv).2
    omega
  omega

/-- Degree-entropy sum `degreeEntropySum` is preserved in `nonIsolatedSubgraph G`. -/
lemma degreeEntropySum_nonIsolatedSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degreeEntropySum (nonIsolatedSubgraph G) = degreeEntropySum G := by
  rw [degreeEntropySum_eq_sum, degreeEntropySum_eq_sum]
  have h1 : ∑ u : {v : V // 0 < G.degree v}, entropyTerm ((nonIsolatedSubgraph G).degree u) =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ 0 < G.degree v), entropyTerm (G.degree v) := by
    simp_rw [degree_nonIsolatedSubgraph]
    exact (Finset.sum_subtype (Finset.univ.filter fun v : V ↦ 0 < G.degree v)
      (fun v ↦ by simp) (fun v ↦ entropyTerm (G.degree v))).symm
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : V ↦ 0 < G.degree v) (fun v ↦ entropyTerm (G.degree v))).symm
  have h0 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬ 0 < G.degree v), entropyTerm (G.degree v) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hv).2, Nat.cast_zero, entropyTerm_zero]
  linarith

/-- Clique number is preserved in `nonIsolatedSubgraph G` whenever `2 ≤ G.cliqueNum`. -/
lemma cliqueNum_nonIsolatedSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hk : 2 ≤ G.cliqueNum) :
    (nonIsolatedSubgraph G).cliqueNum = G.cliqueNum := by
  classical
  apply le_antisymm
  · exact G.cliqueNum_induce_le {v : V | 0 < G.degree v}
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    have hpos : ∀ v ∈ S, 0 < G.degree v := fun v hv ↦ by
      have hcard_pos : 0 < (S.erase v).card := by
        rw [Finset.card_erase_of_mem hv, hS.card_eq]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_pos
      have hadj : G.Adj v w := hS.isClique hv (Finset.mem_of_mem_erase hw)
        (Finset.ne_of_mem_erase hw).symm
      exact G.card_neighborFinset_eq_degree v ▸
        Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hadj⟩
    let S' : Finset {v : V // 0 < G.degree v} :=
      Finset.univ.filter fun u : {v : V // 0 < G.degree v} ↦ u.1 ∈ S
    have hS'card : S'.card = S.card := by
      refine Finset.card_bij (fun u _ ↦ u.1) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hpos v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    have hS'clique : (nonIsolatedSubgraph G).IsNClique G.cliqueNum S' := by
      refine ⟨fun u hu v hv hne ↦ ?_, hS'card.trans hS.card_eq⟩
      exact hS.isClique (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
        (Subtype.coe_ne_coe.mpr hne)
    exact hS'clique.card_eq ▸ hS'clique.isClique.card_le_cliqueNum

/-- A graph without isolated vertices is isomorphic to `nonIsolatedSubgraph G`. -/
lemma iso_nonIsolatedSubgraph_of_pos_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpos : ∀ v : V, 0 < G.degree v) :
    Nonempty (G ≃g nonIsolatedSubgraph G) :=
  ⟨{ toEquiv := (Equiv.subtypeUnivEquiv hpos).symm, map_rel_iff' := Iff.rfl }⟩

/-- Any `k`-clique in a finite simple graph `G` yields at least `\binom{k}{2}` edges. -/
lemma choose_two_le_card_edgeFinset_of_isNClique {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {k : ℕ}
    (hS : G.IsNClique k S) : k.choose 2 ≤ #G.edgeFinset := by
  classical
  let eqv : (S : Set V) ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hS.card_eq])
  have hS_top : (G.induce (S : Set V)) ≃g (⊤ : SimpleGraph (Fin k)) :=
    { toEquiv := eqv
      map_rel_iff' {u₁ u₂} := by
        rw [SimpleGraph.top_adj, eqv.injective.ne_iff]
        exact ⟨fun hne ↦ hS.isClique u₁.2 u₂.2 (Subtype.coe_ne_coe.mpr hne),
          fun hadj ↦ Subtype.coe_ne_coe.mp (G.ne_of_adj hadj)⟩ }
  have h1 : #(G.induce (S : Set V)).edgeFinset.attach = k.choose 2 := by
    rw [Finset.card_attach, card_edgeFinset_congr_iso hS_top,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rw [← h1]
  exact Finset.card_le_card_of_injOn
    (fun e ↦ ((SimpleGraph.Embedding.induce (S : Set V)).mapEdgeSet
      ⟨e.1, (G.induce (S : Set V)).mem_edgeFinset.mp e.2⟩ : Sym2 V))
    (fun e _ ↦ G.mem_edgeFinset.mpr (by
      rcases e with ⟨⟨x, y⟩, he⟩
      exact (G.induce (S : Set V)).mem_edgeFinset.mp he))
    (fun e₁ _ e₂ _ h ↦ Subtype.ext (Subtype.mk.inj
      ((SimpleGraph.Embedding.induce (S : Set V)).mapEdgeSet.injective (Subtype.ext h))))

/-- Every vertex of `adaptedColexGraph k a b` (`k ≥ 2`, `a > 0`, `b ≤ k - 2`) has positive degree.
-/
lemma adaptedColexGraph_pos_degree {k a b : ℕ} (hk : 2 ≤ k) (ha : 0 < a)
    (hb : b ≤ k - 2) (u : Fin (k - 1) ⊕ Fin a ⊕ Fin (if b = 0 then 0 else 1)) :
    0 < (adaptedColexGraph k a b).degree u := by
  rcases u with i | x | y
  · rw [degree_adaptedColexGraph_inl]; split_ifs <;> omega
  · rw [degree_adaptedColexGraph_inr_inl]; omega
  · have hb0 : b ≠ 0 := fun h0 ↦ Fin.elim0 (by simpa [h0] using y)
    rw [degree_adaptedColexGraph_inr_inr k a b hk hb]; omega

/-- Every vertex of `colexGraph m` (`m > 0`) has positive degree. -/
lemma colexGraph_pos_degree {m : ℕ} (hm : 0 < m)
    (u : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1)) :
    0 < (colexGraph m).degree u := by
  have hk1 : 1 ≤ colexCliqueOrder m := one_le_colexCliqueOrder m
  have hℓk : colexRem m < colexCliqueOrder m := colexRem_lt m
  rw [degree_colexGraph]
  by_cases h1 : u.val < colexRem m <;> by_cases h2 : u.val < colexCliqueOrder m
  · simp only [h1, ↓reduceIte]; exact hk1
  · omega
  · simp only [h1, ↓reduceIte, h2]
    rcases eq_or_lt_of_le hk1 with hk_eq1 | hk2
    · have hu0 : u.val = 0 := by omega
      have hℓ0 : colexRem m = 0 := by omega
      have hm_eq := choose_two_add_colexRem m
      rw [← hk_eq1, hℓ0] at hm_eq
      simp at hm_eq; omega
    · omega
  · simp only [h1, ↓reduceIte, h2]
    have hu_lt := u.isLt
    have hℓ0 : colexRem m ≠ 0 := fun h0 ↦ by simp [h0] at hu_lt; omega
    omega

private lemma thresholdBagGraph_iso_adaptedColex_of_cliqueNum_two {r : ℕ} (hr : 1 ≤ r)
    (a : Fin r → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hpos : ∀ u : Σ i : Fin r, Fin (a i), 0 < (SimpleGraph.thresholdBagGraph false a).degree u)
    (Kodd : Finset (Σ i : Fin r, Fin (a i)))
    (hKodd_def : Kodd = Finset.univ.filter fun u : Σ i : Fin r, Fin (a i) ↦ u.1.val % 2 = 1)
    (hKodd_card : Kodd.card = 1) :
    Nonempty (SimpleGraph.thresholdBagGraph false a ≃g adaptedColexGraph 2 (a ⟨0, hr⟩) 0) := by
  let B := SimpleGraph.thresholdBagGraph false a
  have hlast_odd : (r - 1) % 2 = 1 := by
    by_contra hlast_even
    let wlast : Σ i : Fin r, Fin (a i) := ⟨⟨r - 1, by omega⟩, ⟨0, ha ⟨r - 1, by omega⟩⟩⟩
    have hdeg0 : B.degree wlast = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.thresholdBagGraph_adj,
        SimpleGraph.thresholdBagType_false_eq_true_iff] at hu
      have hmax : max wlast.1 u.1 = wlast.1 :=
        max_eq_left (Fin.le_def.mpr (by have := u.1.isLt; dsimp [wlast]; omega))
      rw [hmax] at hu; exact hlast_even hu.2
    have hdeg_pos : 0 < B.degree wlast := hpos wlast
    omega
  have hr_eq2 : r = 2 := by
    by_contra hr_ne2
    have hr4 : 4 ≤ r := by omega
    let u₁ : Σ i : Fin r, Fin (a i) := ⟨⟨1, by omega⟩, ⟨0, ha ⟨1, by omega⟩⟩⟩
    let u₃ : Σ i : Fin r, Fin (a i) := ⟨⟨3, by omega⟩, ⟨0, ha ⟨3, by omega⟩⟩⟩
    have hu₁ : u₁ ∈ Kodd := by
      rw [hKodd_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [u₁]⟩
    have hu₃ : u₃ ∈ Kodd := by
      rw [hKodd_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [u₃]⟩
    have hne13 : u₁ ≠ u₃ := fun h ↦ by
      have := congrArg (fun x ↦ x.1.val) h; simp [u₁, u₃] at this
    have h1lt := Finset.one_lt_card.mpr ⟨u₁, hu₁, u₃, hu₃, hne13⟩
    omega
  subst hr_eq2
  have ha1 : a ⟨1, by omega⟩ = 1 := by
    by_contra ha1_ne
    have ha1_ge2 : 2 ≤ a ⟨1, by omega⟩ := by have := ha ⟨1, by omega⟩; omega
    let u₀ : Σ i : Fin 2, Fin (a i) := ⟨⟨1, by omega⟩, ⟨0, by omega⟩⟩
    let u₁ : Σ i : Fin 2, Fin (a i) := ⟨⟨1, by omega⟩, ⟨1, by omega⟩⟩
    have hu₀ : u₀ ∈ Kodd := by
      rw [hKodd_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [u₀]⟩
    have hu₁ : u₁ ∈ Kodd := by
      rw [hKodd_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [u₁]⟩
    have hne01 : u₀ ≠ u₁ := fun h ↦ by
      have := eq_of_heq (Sigma.ext_iff.mp h).2
      simp [Fin.ext_iff] at this
    have h1lt := Finset.one_lt_card.mpr ⟨u₀, hu₀, u₁, hu₁, hne01⟩
    omega
  let f : (Σ i : Fin 2, Fin (a i)) → (Fin 1 ⊕ Fin (a ⟨0, by omega⟩) ⊕ Fin 0) := fun u ↦
    match u with
    | ⟨⟨0, _⟩, x⟩ => .inr (.inl x)
    | ⟨⟨1, _⟩, _⟩ => .inl 0
  let g : (Fin 1 ⊕ Fin (a ⟨0, by omega⟩) ⊕ Fin 0) → (Σ i : Fin 2, Fin (a i)) := fun u ↦
    match u with
    | .inl _ => ⟨⟨1, by omega⟩, ⟨0, ha ⟨1, by omega⟩⟩⟩
    | .inr (.inl x) => ⟨⟨0, by omega⟩, x⟩
    | .inr (.inr y) => Fin.elim0 y
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun ⟨i, x⟩ ↦ by
      fin_cases i
      · rfl
      · have hsub : Subsingleton (Fin (a ((fun i : Fin 2 ↦ i) ⟨1, by omega⟩))) :=
          Fin.subsingleton_iff_le_one.mpr (by rw [show ((fun i : Fin 2 ↦ i) ⟨1, by omega⟩) =
            ⟨1, by omega⟩ from rfl, ha1])
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
    right_inv := fun u ↦ by
      rcases u with i | x | y
      · fin_cases i; rfl
      · rfl
      · exact Fin.elim0 y
    map_rel_iff' {u v} := by
      rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
      fin_cases i <;> fin_cases j
      · simp [f, adaptedColexGraph_adj]
      · simp [f, adaptedColexGraph_adj]
      · simp [f, adaptedColexGraph_adj]
      · have hsub : Subsingleton (Fin (a ((fun i : Fin 2 ↦ i) ⟨1, by omega⟩))) :=
          Fin.subsingleton_iff_le_one.mpr (by rw [show ((fun i : Fin 2 ↦ i) ⟨1, by omega⟩) =
            ⟨1, by omega⟩ from rfl, ha1])
        have hxy : x = y := Subsingleton.elim x y
        subst hxy; simp [f]
  }⟩

/-- Extremal simplicial vertex property for `SimpleGraph.thresholdBagGraph false a` with positive
bag sizes and no isolated vertices. -/
lemma thresholdBagGraph_extremal_vertex {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ)
    (ha : ∀ i, 1 ≤ a i)
    (hpos : ∀ u : Σ i : Fin r, Fin (a i), 0 < (SimpleGraph.thresholdBagGraph false a).degree u)
    (hk2 : 2 ≤ (SimpleGraph.thresholdBagGraph false a).cliqueNum) :
    2 ≤ r ∧
    let v₀ : Σ i : Fin r, Fin (a i) := ⟨⟨0, hr⟩, ⟨0, ha ⟨0, hr⟩⟩⟩
    let B := SimpleGraph.thresholdBagGraph false a
    B.degree v₀ = B.cliqueNum - 1 ∧
    B.IsClique (B.neighborFinset v₀ : Set (Σ i : Fin r, Fin (a i))) ∧
    (∀ x y : Σ i : Fin r, Fin (a i),
      B.Adj x y → x ∈ B.neighborFinset v₀ ∨ y ∈ B.neighborFinset v₀) ∧
    B.cliqueNum - 1 ≤ (B.induce {u : Σ i : Fin r, Fin (a i) | u ≠ v₀}).cliqueNum ∧
    (B.induce {u : Σ i : Fin r, Fin (a i) | u ≠ v₀}).cliqueNum ≤ B.cliqueNum ∧
    (B.cliqueNum = 2 → Nonempty (B ≃g adaptedColexGraph 2 (a ⟨0, hr⟩) 0)) := by
  classical
  let B := SimpleGraph.thresholdBagGraph false a
  let v₀ : Σ i : Fin r, Fin (a i) := ⟨⟨0, hr⟩, ⟨0, ha ⟨0, hr⟩⟩⟩
  let Kodd : Finset (Σ i : Fin r, Fin (a i)) :=
    Finset.univ.filter fun u : Σ i : Fin r, Fin (a i) ↦ u.1.val % 2 = 1
  have hNv₀ : B.neighborFinset v₀ = Kodd := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.thresholdBagGraph_adj, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hmax : max v₀.1 u.1 = u.1 := max_eq_right (Fin.le_def.mpr (Nat.zero_le _))
    rw [hmax, SimpleGraph.thresholdBagType_false_eq_true_iff]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
    rw [← heq] at h; simp [v₀] at h
  have hKodd_clique : B.IsClique (Kodd : Set (Σ i : Fin r, Fin (a i))) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [SimpleGraph.thresholdBagGraph_adj, SimpleGraph.thresholdBagType_false_eq_true_iff]
    refine ⟨hne, ?_⟩
    rcases le_total u₁.1 u₂.1 with hle | hle
    · rw [max_eq_right hle]; exact (Finset.mem_filter.mp hu₂).2
    · rw [max_eq_left hle]; exact (Finset.mem_filter.mp hu₁).2
  have hedge_cover : ∀ x y : Σ i : Fin r, Fin (a i),
      B.Adj x y → x ∈ B.neighborFinset v₀ ∨ y ∈ B.neighborFinset v₀ := by
    intro x y hxy
    rw [hNv₀, Finset.mem_filter, Finset.mem_filter]
    have hmax := SimpleGraph.thresholdBagType_false_eq_true_iff.mp hxy.2
    rcases le_total x.1 y.1 with hle | hle
    · rw [max_eq_right hle] at hmax; exact Or.inr ⟨Finset.mem_univ _, hmax⟩
    · rw [max_eq_left hle] at hmax; exact Or.inl ⟨Finset.mem_univ _, hmax⟩
  have hv₀_not_Kodd : v₀ ∉ Kodd := by simp [Kodd, v₀]
  let S : Finset (Σ i : Fin r, Fin (a i)) := insert v₀ Kodd
  have hS_clique : B.IsClique (S : Set (Σ i : Fin r, Fin (a i))) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hKodd_clique, fun u hu _ ↦ (B.mem_neighborFinset v₀ u).mp (hNv₀ ▸ hu)⟩
  have hS_indep : B.IsIndepSet (S : Set (Σ i : Fin r, Fin (a i)))ᶜ := by
    intro x hx y hy hne hxy
    rcases hedge_cover x y hxy with hxN | hyN
    · exact hx (Finset.mem_insert_of_mem (hNv₀ ▸ hxN))
    · exact hy (Finset.mem_insert_of_mem (hNv₀ ▸ hyN))
  have hS_max : ∀ u ∉ S, ∃ s ∈ S, ¬ B.Adj u s := fun u hu ↦
    ⟨v₀, Finset.mem_insert_self _ _, fun hadj ↦
      hu (Finset.mem_insert_of_mem (hNv₀ ▸ (B.mem_neighborFinset v₀ u).mpr hadj.symm))⟩
  have hclique_eq : B.cliqueNum = 1 + Kodd.card := by
    rw [SimpleGraph.cliqueNum_eq_card_of_isClique_of_isIndepSet_compl hS_clique hS_indep hS_max,
      Finset.card_insert_of_notMem hv₀_not_Kodd]
    omega
  have hdeg_v0 : B.degree v₀ = B.cliqueNum - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv₀, hclique_eq]; omega
  have hr2 : 2 ≤ r := by
    by_contra hrlt
    have hr1 : r = 1 := by omega
    have hk2' : 2 ≤ (SimpleGraph.thresholdBagGraph false a).cliqueNum := hk2
    subst hr1
    have hK0 : Kodd = ∅ := Finset.filter_eq_empty_iff.mpr fun u _ ↦ by
      have : u.1 = 0 := Subsingleton.elim u.1 0
      rw [this]; simp
    have hB1 : (SimpleGraph.thresholdBagGraph false a).cliqueNum = 1 := by
      simpa [B, hK0] using hclique_eq
    omega
  let U : Set (Σ i : Fin r, Fin (a i)) := {u | u ≠ v₀}
  have hind_le : (B.induce U).cliqueNum ≤ B.cliqueNum := B.cliqueNum_induce_le U
  have hind_ge : B.cliqueNum - 1 ≤ (B.induce U).cliqueNum := by
    let K' : Finset U := Finset.univ.filter fun u : U ↦ u.1 ∈ Kodd
    have hK'card : K'.card = Kodd.card := by
      refine Finset.card_bij (fun u _ ↦ u.1) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦ ?_
      have hne : u ≠ v₀ := fun heq ↦ hv₀_not_Kodd (heq ▸ hu)
      exact ⟨⟨u, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
    have hK'clique : (B.induce U).IsNClique (B.cliqueNum - 1) K' := by
      refine ⟨fun u₁ hu₁ u₂ hu₂ hne ↦ hKodd_clique (Finset.mem_filter.mp hu₁).2
        (Finset.mem_filter.mp hu₂).2 (Subtype.coe_ne_coe.mpr hne), ?_⟩
      rw [hK'card, hclique_eq]; omega
    exact hK'clique.card_eq ▸ hK'clique.isClique.card_le_cliqueNum
  refine ⟨hr2, hdeg_v0, hNv₀ ▸ hKodd_clique, hedge_cover, hind_ge, hind_le, fun hk_eq2 ↦ ?_⟩
  have hB2 : B.cliqueNum = 2 := hk_eq2
  exact thresholdBagGraph_iso_adaptedColex_of_cliqueNum_two hr a ha hpos Kodd rfl (by omega)

/-- Every isolated-free finite threshold graph `H` with `2 ≤ H.cliqueNum` possesses a simplicial
vertex `v` of degree `H.cliqueNum - 1` whose neighborhood covers all edges of `H`. -/
lemma exists_simplicial_degree_sub_one_of_isThresholdGraph
    {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH_thresh : H.IsThresholdGraph) (hH_pos : ∀ w : W, 0 < H.degree w)
    (hk2 : 2 ≤ H.cliqueNum) :
    ∃ v : W, H.degree v = H.cliqueNum - 1 ∧
      H.IsClique (H.neighborFinset v : Set W) ∧
      (∀ x y : W, H.Adj x y → x ∈ H.neighborFinset v ∨ y ∈ H.neighborFinset v) ∧
      H.cliqueNum - 1 ≤ (H.induce {w : W | w ≠ v}).cliqueNum ∧
      (H.induce {w : W | w ≠ v}).cliqueNum ≤ H.cliqueNum := by
  classical
  have hne : Nonempty W := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : H.cliqueNum = 0 := by simp
    omega
  obtain ⟨r, hr, a, ha, ⟨e⟩⟩ := hH_thresh.exists_pos_iso_thresholdBagGraph
  let B := SimpleGraph.thresholdBagGraph false a
  have hB_pos : ∀ u : Σ i : Fin r, Fin (a i), 0 < B.degree u := fun u ↦ by
    rw [← e.symm.degree_eq u]; exact hH_pos (e.symm u)
  have hB_clique : 2 ≤ B.cliqueNum := by rw [← cliqueNum_congr_iso e]; exact hk2
  obtain ⟨_, hdeg0, hclique0, hcover0, hind_ge0, hind_le0, _⟩ :=
    thresholdBagGraph_extremal_vertex hr a ha hB_pos hB_clique
  let v₀ : Σ i : Fin r, Fin (a i) := ⟨⟨0, hr⟩, ⟨0, ha ⟨0, hr⟩⟩⟩
  let v : W := e.symm v₀
  have hNv : ∀ w : W, w ∈ H.neighborFinset v ↔ e w ∈ B.neighborFinset v₀ := fun w ↦ by
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    change H.Adj (e.symm v₀) w ↔ B.Adj v₀ (e w)
    rw [← e.map_adj_iff, e.apply_symm_apply]
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e.degree_eq v]; change B.degree (e (e.symm v₀)) = H.cliqueNum - 1
    rw [e.apply_symm_apply, hdeg0, cliqueNum_congr_iso e]
  · intro x hx y hy hne_xy
    rw [← e.map_adj_iff]
    exact hclique0 ((hNv x).mp hx) ((hNv y).mp hy) (e.injective.ne hne_xy)
  · intro x y hxy
    rcases hcover0 (e x) (e y) (e.map_adj_iff.mpr hxy) with hxB | hyB
    · exact Or.inl ((hNv x).mpr hxB)
    · exact Or.inr ((hNv y).mpr hyB)
  · let isoInd : (H.induce {w : W | w ≠ v}) ≃g (B.induce {u : Σ i : Fin r, Fin (a i) | u ≠ v₀}) :=
      { toEquiv :=
          { toFun := fun ⟨w, hw⟩ ↦
              ⟨e w, fun heq ↦ hw (e.injective (heq.trans (e.apply_symm_apply v₀).symm))⟩
            invFun := fun ⟨u, hu⟩ ↦ ⟨e.symm u, fun heq ↦ hu (e.symm.injective heq)⟩
            left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.symm_apply_apply w)
            right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.apply_symm_apply u) }
        map_rel_iff' := e.map_adj_iff }
    rw [cliqueNum_congr_iso isoInd, cliqueNum_congr_iso e]; exact hind_ge0
  · exact H.cliqueNum_induce_le {w : W | w ≠ v}

/-- Every isolated-free finite threshold graph of clique number `2` and size `m` is isomorphic to
`adaptedColex m 2`. -/
lemma iso_adaptedColex_of_cliqueNum_two {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {m : ℕ} (hH_thresh : H.IsThresholdGraph)
    (hH_pos : ∀ w : W, 0 < H.degree w) (hH_clique : H.cliqueNum = 2)
    (hH_edges : #H.edgeFinset = m) :
    Nonempty (H ≃g adaptedColex m 2) := by
  classical
  have hne : Nonempty W := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : H.cliqueNum = 0 := by simp
    omega
  obtain ⟨r, hr, a, ha, ⟨e⟩⟩ := hH_thresh.exists_pos_iso_thresholdBagGraph
  let B := SimpleGraph.thresholdBagGraph false a
  have hB_pos : ∀ u : Σ i : Fin r, Fin (a i), 0 < B.degree u := fun u ↦ by
    rw [← e.symm.degree_eq u]; exact hH_pos (e.symm u)
  have hB_clique : B.cliqueNum = 2 := by rw [← cliqueNum_congr_iso e]; exact hH_clique
  obtain ⟨_, _, _, _, _, _, hiso2⟩ :=
    thresholdBagGraph_extremal_vertex hr a ha hB_pos (by rw [hB_clique])
  obtain ⟨eB⟩ := hiso2 hB_clique
  have hm_eq : m = a ⟨0, hr⟩ := by
    have h1 := card_edgeFinset_congr_iso (e.trans eB)
    have h2 := card_edgeFinset_adaptedColexGraph 2 (a ⟨0, hr⟩) 0 (by omega) (by omega)
    rw [← h1] at h2
    have h3 : #H.edgeFinset = a ⟨0, hr⟩ := by simpa [show 2 - 1 = 1 by rfl] using h2
    exact hH_edges.symm.trans h3
  have hq : adaptedColexQuot m 2 = a ⟨0, hr⟩ := by rw [adaptedColexQuot_def]; simp [hm_eq]
  have hr0 : adaptedColexRem m 2 = 0 := by rw [adaptedColexRem_def]; exact Nat.mod_one _
  rw [adaptedColex_def, hq, hr0]
  exact ⟨e.trans eB⟩

/-- Every isolated-free graph of clique number `k ≥ 2` and size `\binom{k}{2}` is isomorphic to
`adaptedColex (k.choose 2) k`. -/
lemma iso_adaptedColex_of_eq_choose_two {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hH_pos : ∀ w : W, 0 < H.degree w) {k : ℕ} (hk : 2 ≤ k)
    (hH_clique : H.cliqueNum = k) (hH_edges : #H.edgeFinset = k.choose 2) :
    Nonempty (H ≃g adaptedColex (k.choose 2) k) := by
  classical
  obtain ⟨S, hS⟩ := H.exists_isNClique_cliqueNum
  rw [hH_clique] at hS
  let isoSTop : (H.induce (S : Set W)) ≃g (⊤ : SimpleGraph (Fin k)) :=
    let eqv : (S : Set W) ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hS.card_eq])
    { toEquiv := eqv
      map_rel_iff' {u v} := by
        rw [SimpleGraph.top_adj, eqv.injective.ne_iff]
        exact ⟨fun hne ↦ hS.isClique u.2 v.2 (Subtype.coe_ne_coe.mpr hne),
          fun hadj ↦ Subtype.coe_ne_coe.mp (H.ne_of_adj hadj)⟩ }
  have hS_edges : #(H.induce (S : Set W)).edgeFinset = k.choose 2 := by
    rw [card_edgeFinset_congr_iso isoSTop, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  have hS_univ : S = Finset.univ := by
    by_contra hne_univ
    have hcompl : (Finset.univ \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
      hne_univ (Finset.eq_univ_iff_forall.mpr fun w ↦ by
        by_contra hw
        exact Finset.notMem_empty w (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩))
    obtain ⟨w, hw_sdiff⟩ := hcompl
    have hwS : w ∉ S := (Finset.mem_sdiff.mp hw_sdiff).2
    have hdeg_pos : 0 < H.degree w := hH_pos w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
    obtain ⟨u, hu⟩ := hdeg_pos
    have hadj : H.Adj w u := (H.mem_neighborFinset w u).mp hu
    let e₀ : Sym2 W := s(w, u)
    have he₀_mem : e₀ ∈ H.edgeFinset := H.mem_edgeFinset.mpr hadj
    have hcard_le : #(H.induce (S : Set W)).edgeFinset.attach ≤ #(H.edgeFinset.erase e₀) := by
      refine Finset.card_le_card_of_injOn
        (fun e ↦ ((SimpleGraph.Embedding.induce (S : Set W)).mapEdgeSet
          ⟨e.1, (H.induce (S : Set W)).mem_edgeFinset.mp e.2⟩ : Sym2 W))
        (fun e _ ↦ Finset.mem_erase.mpr ⟨fun heq ↦ ?_, H.mem_edgeFinset.mpr ?_⟩)
        (fun e₁ _ e₂ _ h ↦ Subtype.ext (Subtype.mk.inj
          ((SimpleGraph.Embedding.induce (S : Set W)).mapEdgeSet.injective (Subtype.ext h))))
      · rcases e with ⟨⟨a, b⟩, _⟩
        change s(a.1, b.1) = s(w, u) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hwS a.2
        · exact hwS b.2
      · rcases e with ⟨⟨a, b⟩, he⟩
        exact (H.induce (S : Set W)).mem_edgeFinset.mp he
    rw [Finset.card_attach, hS_edges, Finset.card_erase_of_mem he₀_mem, hH_edges] at hcard_le
    have hpos_ch : 0 < k.choose 2 := Nat.choose_pos (by omega)
    omega
  have hH_top : Nonempty (H ≃g (⊤ : SimpleGraph (Fin k))) := by
    let eqv : W ≃ Fin k := Fintype.equivFinOfCardEq (by
      rw [← Finset.card_univ, ← hS_univ, hS.card_eq])
    refine ⟨{
      toEquiv := eqv
      map_rel_iff' {u v} := by
        rw [SimpleGraph.top_adj, eqv.injective.ne_iff]
        exact ⟨fun hne ↦ hS.isClique (hS_univ ▸ Finset.mem_univ u)
          (hS_univ ▸ Finset.mem_univ v) hne, fun hadj ↦ H.ne_of_adj hadj⟩
    }⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hch : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  obtain ⟨hq, hr⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ n + 2)
    (by omega : 0 ≤ (n + 2) - 2)
    (show (n + 2).choose 2 = ((n + 2) - 1).choose 2 + 1 * ((n + 2) - 1) + 0 by
      simp only [show n + 2 - 1 = n + 1 by omega]; omega)
  let toF : Fin (n + 2) → Fin ((n + 2) - 1) ⊕ Fin 1 ⊕ Fin 0 := fun i ↦
    if hi : i.val < (n + 2) - 1 then .inl ⟨i.val, hi⟩ else .inr (.inl 0)
  let invF : (Fin ((n + 2) - 1) ⊕ Fin 1 ⊕ Fin 0) → Fin (n + 2)
    | .inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩
    | .inr (.inl _) => ⟨(n + 2) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩
    | .inr (.inr y) => Fin.elim0 y
  let topIso : (⊤ : SimpleGraph (Fin (n + 2))) ≃g adaptedColexGraph (n + 2) 1 0 :=
    { toEquiv :=
        { toFun := toF
          invFun := invF
          left_inv := fun i ↦ by
            by_cases hi : i.val < (n + 2) - 1
            · dsimp only [toF]; rw [dite_eq_left hi]
            · dsimp only [toF]; rw [dite_eq_right hi]; dsimp only [invF]
              exact Fin.ext
                (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi)).symm
          right_inv := fun u ↦ by
            rcases u with i | x | y
            · dsimp only [invF, toF]; rw [dite_eq_left i.isLt]
            · rcases x with ⟨x, hx⟩
              have hx0 : x = 0 := Nat.lt_one_iff.mp hx
              subst hx0
              dsimp only [invF, toF]; rw [dite_eq_right (Nat.lt_irrefl _)]; rfl
            · exact Fin.elim0 y }
      map_rel_iff' {u v} := by
        change (adaptedColexGraph (n + 2) 1 0).Adj (toF u) (toF v) ↔ u ≠ v
        dsimp only [toF]
        by_cases hu : u.val < (n + 2) - 1 <;> by_cases hv : v.val < (n + 2) - 1
        · rw [dite_eq_left hu, dite_eq_left hv, adaptedColexGraph_adj]
          exact ⟨fun h heq ↦ h (by subst heq; rfl), fun h heq ↦ h (Fin.ext (Fin.mk.inj heq))⟩
        · rw [dite_eq_left hu, dite_eq_right hv, adaptedColexGraph_adj]
          exact iff_of_true trivial (fun h ↦ hv (h ▸ hu))
        · rw [dite_eq_right hu, dite_eq_left hv, adaptedColexGraph_adj]
          exact iff_of_true trivial (fun h ↦ hu (h ▸ hv))
        · rw [dite_eq_right hu, dite_eq_right hv, adaptedColexGraph_adj]
          exact iff_of_false id (fun h ↦ h (Fin.ext
            ((Nat.le_antisymm (Nat.le_of_lt_succ u.isLt) (Nat.not_lt.mp hu)).trans
             (Nat.le_antisymm (Nat.le_of_lt_succ v.isLt) (Nat.not_lt.mp hv)).symm))) }
  rw [adaptedColex_def, hq, hr]
  exact ⟨hH_top.some.trans topIso⟩

end NonIsolatedAndStructure

section ApexGluing

/-- Graph obtained by adjoining a new apex vertex `none` joined to `T : Finset U` on `G'`. -/
def apexGraph {U : Type*} (G' : SimpleGraph U) (T : Finset U) :
    SimpleGraph (Option U) where
  Adj x y := match x, y with
    | none, none => False
    | none, some u => u ∈ T
    | some u, none => u ∈ T
    | some u₁, some u₂ => G'.Adj u₁ u₂
  symm := ⟨fun x y h ↦ by
    rcases x with _ | u₁ <;> rcases y with _ | u₂
    · exact h
    · exact h
    · exact h
    · exact (G'.adj_comm u₁ u₂).mp h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | u
    · exact h
    · exact G'.loopless.irrefl u h⟩

/-- Adjacency of `(none, none)` in `apexGraph`. -/
@[grind =]
lemma apexGraph_adj_none_none {U : Type*} (G' : SimpleGraph U) (T : Finset U) :
    (apexGraph G' T).Adj none none ↔ False :=
  Iff.rfl

/-- Adjacency of `(none, some u)` in `apexGraph`. -/
@[simp, grind =]
lemma apexGraph_adj_none_some {U : Type*} (G' : SimpleGraph U) (T : Finset U) (u : U) :
    (apexGraph G' T).Adj none (some u) ↔ u ∈ T :=
  Iff.rfl

/-- Adjacency of `(some u, none)` in `apexGraph`. -/
@[simp, grind =]
lemma apexGraph_adj_some_none {U : Type*} (G' : SimpleGraph U) (T : Finset U) (u : U) :
    (apexGraph G' T).Adj (some u) none ↔ u ∈ T :=
  Iff.rfl

/-- Adjacency of `(some u₁, some u₂)` in `apexGraph`. -/
@[simp, grind =]
lemma apexGraph_adj_some_some {U : Type*} (G' : SimpleGraph U) (T : Finset U) (u₁ u₂ : U) :
    (apexGraph G' T).Adj (some u₁) (some u₂) ↔ G'.Adj u₁ u₂ :=
  Iff.rfl

/-- Deleting vertex `v` from `H` decomposes `H` as `apexGraph` over `H \ {v}`. -/
lemma iso_apexGraph {W : Type*} (H : SimpleGraph W) (v : W)
    (T : Finset {w : W // w ≠ v})
    (hT : ∀ u : {w : W // w ≠ v}, H.Adj v u.1 ↔ u ∈ T) :
    Nonempty (H ≃g apexGraph (H.induce {w : W | w ≠ v}) T) := by
  classical
  let toF : W → Option {w : W // w ≠ v} := fun w ↦
    if hw : w = v then none else some ⟨w, hw⟩
  let invF : Option {w : W // w ≠ v} → W
    | none => v
    | some u => u.1
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun w ↦ by
      by_cases hw : w = v
      · simp [toF, invF, hw]
      · simp [toF, invF, hw]
    right_inv := fun x ↦ by
      rcases x with _ | u
      · simp [toF, invF]
      · simp [toF, invF, dite_eq_right (fun h ↦ False.elim (u.2 h))]
    map_rel_iff' {w₁ w₂} := by
      by_cases h1 : w₁ = v <;> by_cases h2 : w₂ = v
      · subst h1 h2; simp [toF]
      · subst h1; simp [toF, h2, ← hT ⟨w₂, h2⟩]
      · subst h2; simp [toF, h1, ← hT ⟨w₁, h1⟩, H.adj_comm]
      · simp [toF, h1, h2]
  }⟩

/-- Graph isomorphisms preserving apex attachment sets lift to isomorphisms of `apexGraph`. -/
lemma apexGraph_congr_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    {T₁ : Finset U₁} {T₂ : Finset U₂} (e : G₁ ≃g G₂) (hT : ∀ u : U₁, u ∈ T₁ ↔ e u ∈ T₂) :
    Nonempty (apexGraph G₁ T₁ ≃g apexGraph G₂ T₂) :=
  ⟨{
    toEquiv := Equiv.optionCongr e.toEquiv
    map_rel_iff' {x y} := by
      rcases x with _ | u₁ <;> rcases y with _ | u₂ <;>
        simp [← hT, e.map_adj_iff]
  }⟩

/-- Gluing an apex vertex onto `adaptedColexGraph (k - 1) 1 b` (`b < k - 2`) yields
`adaptedColexGraph k 1 b`. -/
lemma apexGraph_adaptedColex_case_a1_lt {k b : ℕ} (hk : 3 ≤ k) (hb : b < k - 2) :
    let T : Finset (Fin ((k - 1) - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)) :=
      insert (.inr (.inl 0)) (Finset.univ.image Sum.inl)
    Nonempty (apexGraph (adaptedColexGraph (k - 1) 1 b) T ≃g adaptedColexGraph k 1 b) := by
  intro T
  have hk2 : (k - 1) - 1 = k - 2 := by omega
  let toF : Option (Fin ((k - 1) - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)) →
      Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)
    | none => .inr (.inl 0)
    | some (.inl i) => .inl ⟨i.val, by omega⟩
    | some (.inr (.inl _)) => .inl ⟨k - 2, by omega⟩
    | some (.inr (.inr y)) => .inr (.inr y)
  let invF : (Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)) →
      Option (Fin ((k - 1) - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1))
    | .inl i =>
        if hi : i.val < k - 2 then some (.inl ⟨i.val, by omega⟩)
        else some (.inr (.inl 0))
    | .inr (.inl _) => none
    | .inr (.inr y) => some (.inr (.inr y))
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun x ↦ by
      rcases x with _ | (i | u | y)
      · rfl
      · have hi : i.val < k - 2 := by omega
        simp [toF, invF, hi]
      · fin_cases u; simp [toF, invF]
      · rfl
    right_inv := fun x ↦ by
      rcases x with i | u | y
      · by_cases hi : i.val < k - 2
        · simp [toF, invF, hi]
        · have hieq : i.val = k - 2 := by omega
          simp [toF, invF, Fin.ext_iff, hieq]
      · fin_cases u; rfl
      · rfl
    map_rel_iff' {x y} := by
      rcases x with _ | (i₁ | u₁ | y₁) <;> rcases y with _ | (i₂ | u₂ | y₂)
      · simp [apexGraph, toF, adaptedColexGraph_adj]
      · simp [apexGraph, toF, T, adaptedColexGraph_adj]
      · fin_cases u₂; simp [apexGraph, toF, T, adaptedColexGraph_adj]
      · simp [apexGraph, toF, T, adaptedColexGraph_adj]
      · simp [apexGraph, toF, T, adaptedColexGraph_adj]
      · simp [apexGraph, toF, adaptedColexGraph_adj, Fin.ext_iff]
      · fin_cases u₂
        have hne : (⟨i₁.val, by omega⟩ : Fin (k - 1)) ≠ ⟨k - 2, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        simp [apexGraph, toF, adaptedColexGraph_adj, hne]
      · have hlt : (i₁.val < b) ↔ ((⟨i₁.val, by omega⟩ : Fin (k - 1)).val < b) := Iff.rfl
        simp [apexGraph, toF, adaptedColexGraph_adj, hlt]
      · fin_cases u₁; simp [apexGraph, toF, T, adaptedColexGraph_adj]
      · fin_cases u₁
        have hne : (⟨k - 2, by omega⟩ : Fin (k - 1)) ≠ ⟨i₂.val, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        simp [apexGraph, toF, adaptedColexGraph_adj, hne]
      · fin_cases u₁; fin_cases u₂; simp [apexGraph, toF, adaptedColexGraph_adj]
      · fin_cases u₁
        have hnot : ¬ (⟨k - 2, by omega⟩ : Fin (k - 1)).val < b := by dsimp; omega
        simp [apexGraph, toF, adaptedColexGraph_adj, hnot]
      · simp [apexGraph, toF, T, adaptedColexGraph_adj]
      · have hlt : (i₂.val < b) ↔ ((⟨i₂.val, by omega⟩ : Fin (k - 1)).val < b) := Iff.rfl
        simp [apexGraph, toF, adaptedColexGraph_adj, hlt]
      · fin_cases u₂
        have hnot : ¬ (⟨k - 2, by omega⟩ : Fin (k - 1)).val < b := by dsimp; omega
        simp [apexGraph, toF, adaptedColexGraph_adj, hnot]
      · simp [apexGraph, toF, adaptedColexGraph_adj]
  }⟩

private lemma apexGraph_adaptedColex_case_a1_top_aux (k : ℕ) (hk : 3 ≤ k) (x₀ x₁ : Fin 2)
    (hx01 : x₁ ≠ x₀) (hx_cases : ∀ x : Fin 2, x = x₀ ∨ x = x₁) :
    let T : Finset (Fin ((k - 1) - 1) ⊕ Fin 2 ⊕ Fin (if (0 : ℕ) = 0 then 0 else 1)) :=
      insert (.inr (.inl x₀)) (Finset.univ.image Sum.inl)
    Nonempty (apexGraph (adaptedColexGraph (k - 1) 2 0) T ≃g
      adaptedColexGraph k 1 (k - 2)) := by
  intro T
  have hk2 : (k - 1) - 1 = k - 2 := by omega
  have hk2_ne : ¬ k - 2 = 0 := by omega
  let toF : Option (Fin ((k - 1) - 1) ⊕ Fin 2 ⊕ Fin (if (0 : ℕ) = 0 then 0 else 1)) →
      Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if k - 2 = 0 then 0 else 1)
    | none => .inr (.inl 0)
    | some (.inl i) => .inl ⟨i.val, by omega⟩
    | some (.inr (.inl x)) =>
        if x = x₀ then .inl ⟨k - 2, by omega⟩
        else .inr (.inr ⟨0, by simp [hk2_ne]⟩)
    | some (.inr (.inr y)) => Fin.elim0 y
  let invF : (Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if k - 2 = 0 then 0 else 1)) →
      Option (Fin ((k - 1) - 1) ⊕ Fin 2 ⊕ Fin (if (0 : ℕ) = 0 then 0 else 1))
    | .inl i =>
        if hi : i.val < k - 2 then some (.inl ⟨i.val, by omega⟩)
        else some (.inr (.inl x₀))
    | .inr (.inl _) => none
    | .inr (.inr _) => some (.inr (.inl x₁))
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun u ↦ by
      rcases u with _ | (i | x | y)
      · rfl
      · have hi : i.val < k - 2 := by omega
        simp [toF, invF, hi]
      · rcases hx_cases x with rfl | rfl
        · have h1 : toF (some (.inr (.inl x))) = .inl ⟨k - 2, by omega⟩ := ite_eq_left rfl
          change invF (toF (some (.inr (.inl x)))) = some (.inr (.inl x))
          rw [h1]
          dsimp only [invF]
          rw [dite_eq_right (by dsimp; omega :
            ¬ (⟨k - 2, by omega⟩ : Fin (k - 1)).val < k - 2)]
        · simp [toF, invF, hx01]
      · exact Fin.elim0 y
    right_inv := fun u ↦ by
      rcases u with i | x | y
      · by_cases hi : i.val < k - 2
        · simp [toF, invF, hi]
        · have hieq : i.val = k - 2 := by omega
          simp [toF, invF, Fin.ext_iff, hieq]
      · fin_cases x; rfl
      · have hb0 : (if k - 2 = 0 then 0 else 1) = 1 := ite_eq_right (by omega)
        rcases y with ⟨y, hy⟩
        rw [hb0] at hy
        have hy0 : y = 0 := by omega
        subst hy0
        dsimp [toF, invF]
        rw [ite_eq_right hx01]
    map_rel_iff' {u v} := by
      rcases u with _ | (i₁ | x | y₁) <;> rcases v with _ | (i₂ | x' | y₂)
      · simp [apexGraph, toF, adaptedColexGraph_adj]
      · simp [apexGraph, toF, T, adaptedColexGraph_adj]
      · rcases hx_cases x' with rfl | rfl
        · simp [apexGraph, toF, T, adaptedColexGraph_adj]
        · simp [apexGraph, toF, T, adaptedColexGraph_adj, hx01]
      · exact Fin.elim0 y₂
      · simp [apexGraph, toF, T, adaptedColexGraph_adj]
      · simp [apexGraph, toF, adaptedColexGraph_adj, Fin.ext_iff]
      · have hne : (⟨i₁.val, by omega⟩ : Fin (k - 1)) ≠ ⟨k - 2, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        rcases hx_cases x' with rfl | rfl
        · simp [apexGraph, toF, adaptedColexGraph_adj, hne]
        · have hi1 : (⟨i₁.val, by omega⟩ : Fin (k - 1)).val < k - 2 := by dsimp; omega
          simp [apexGraph, toF, adaptedColexGraph_adj, hx01, hi1]
      · exact Fin.elim0 y₂
      · rcases hx_cases x with rfl | rfl
        · simp [apexGraph, toF, T, adaptedColexGraph_adj]
        · simp [apexGraph, toF, T, adaptedColexGraph_adj, hx01]
      · have hne : (⟨k - 2, by omega⟩ : Fin (k - 1)) ≠ ⟨i₂.val, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        rcases hx_cases x with rfl | rfl
        · simp [apexGraph, toF, adaptedColexGraph_adj, hne]
        · have hi2 : (⟨i₂.val, by omega⟩ : Fin (k - 1)).val < k - 2 := by dsimp; omega
          simp [apexGraph, toF, adaptedColexGraph_adj, hx01, hi2]
      · rcases hx_cases x with rfl | rfl <;> rcases hx_cases x' with rfl | rfl
        · simp [apexGraph, toF, adaptedColexGraph_adj]
        · simp [apexGraph, toF, adaptedColexGraph_adj, hx01]
        · simp [apexGraph, toF, adaptedColexGraph_adj, hx01]
        · simp [apexGraph, toF, adaptedColexGraph_adj, hx01]
      · exact Fin.elim0 y₂
      · exact Fin.elim0 y₁
      · exact Fin.elim0 y₁
      · exact Fin.elim0 y₁
      · exact Fin.elim0 y₁
  }⟩

/-- Gluing an apex vertex onto `adaptedColexGraph (k - 1) 2 0` joined to the `(k - 2)`-clique
plus one independent-set vertex `x₀` yields `adaptedColexGraph k 1 (k - 2)`. -/
lemma apexGraph_adaptedColex_case_a1_top {k : ℕ} (hk : 3 ≤ k) (x₀ : Fin 2) :
    let T : Finset (Fin ((k - 1) - 1) ⊕ Fin 2 ⊕ Fin (if (0 : ℕ) = 0 then 0 else 1)) :=
      insert (.inr (.inl x₀)) (Finset.univ.image Sum.inl)
    Nonempty (apexGraph (adaptedColexGraph (k - 1) 2 0) T ≃g
      adaptedColexGraph k 1 (k - 2)) := by
  fin_cases x₀
  · exact apexGraph_adaptedColex_case_a1_top_aux k hk 0 1 (by decide)
      (fun x ↦ by fin_cases x <;> decide)
  · exact apexGraph_adaptedColex_case_a1_top_aux k hk 1 0 (by decide)
      (fun x ↦ by fin_cases x <;> decide)

/-- Gluing an apex vertex onto `adaptedColexGraph k a' b` joined to the `(k - 1)`-clique
`Sum.inl` yields `adaptedColexGraph k (a' + 1) b`. -/
lemma apexGraph_adaptedColex_case_a_ge2 (k a' b : ℕ) :
    let T : Finset (Fin (k - 1) ⊕ Fin a' ⊕ Fin (if b = 0 then 0 else 1)) :=
      Finset.univ.image Sum.inl
    Nonempty (apexGraph (adaptedColexGraph k a' b) T ≃g adaptedColexGraph k (a' + 1) b) := by
  intro T
  let toF : Option (Fin (k - 1) ⊕ Fin a' ⊕ Fin (if b = 0 then 0 else 1)) →
      Fin (k - 1) ⊕ Fin (a' + 1) ⊕ Fin (if b = 0 then 0 else 1)
    | none => .inr (.inl ⟨a', by omega⟩)
    | some (.inl i) => .inl i
    | some (.inr (.inl x)) => .inr (.inl ⟨x.val, by omega⟩)
    | some (.inr (.inr y)) => .inr (.inr y)
  let invF : (Fin (k - 1) ⊕ Fin (a' + 1) ⊕ Fin (if b = 0 then 0 else 1)) →
      Option (Fin (k - 1) ⊕ Fin a' ⊕ Fin (if b = 0 then 0 else 1))
    | .inl i => some (.inl i)
    | .inr (.inl x) => if hx : x.val < a' then some (.inr (.inl ⟨x.val, hx⟩)) else none
    | .inr (.inr y) => some (.inr (.inr y))
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun u ↦ by
      rcases u with _ | (i | x | y)
      · simp [toF, invF]
      · rfl
      · simp [toF, invF, x.isLt]
      · rfl
    right_inv := fun u ↦ by
      rcases u with i | x | y
      · rfl
      · by_cases hx : x.val < a'
        · simp [toF, invF, hx]
        · have hxeq : x.val = a' := by omega
          simp [toF, invF, Fin.ext_iff, hxeq]
      · rfl
    map_rel_iff' {u v} := by
      rcases u with _ | (i₁ | x₁ | y₁) <;> rcases v with _ | (i₂ | x₂ | y₂) <;>
        simp [toF, T, adaptedColexGraph_adj]
  }⟩

/-- Automorphism of `adaptedColexGraph k 1 b` swapping clique vertex `i₀` (`b ≤ i₀.val`) with
the independent-set vertex `.inr (.inl 0)`. -/
def swapAdaptedColexA2 {k b : ℕ} (i₀ : Fin (k - 1)) (hi₀ : b ≤ i₀.val) :
    adaptedColexGraph k 1 b ≃g adaptedColexGraph k 1 b where
  toFun
    | .inl i => if i = i₀ then .inr (.inl 0) else .inl i
    | .inr (.inl _) => .inl i₀
    | .inr (.inr y) => .inr (.inr y)
  invFun
    | .inl i => if i = i₀ then .inr (.inl 0) else .inl i
    | .inr (.inl _) => .inl i₀
    | .inr (.inr y) => .inr (.inr y)
  left_inv := fun u ↦ by
    rcases u with i | x | y
    · by_cases hi : i = i₀ <;> simp [hi]
    · fin_cases x; simp
    · rfl
  right_inv := fun u ↦ by
    rcases u with i | x | y
    · by_cases hi : i = i₀ <;> simp [hi]
    · fin_cases x; simp
    · rfl
  map_rel_iff' {u v} := by
    rcases u with i₁ | x₁ | y₁ <;> rcases v with i₂ | x₂ | y₂
    · by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
      · subst h1 h2; simp
      · subst h1; simp [h2, adaptedColexGraph_adj, ne_comm.mp h2]
      · subst h2; simp [adaptedColexGraph_adj, h1]
      · simp [adaptedColexGraph_adj, h1, h2]
    · fin_cases x₂
      by_cases h1 : i₁ = i₀
      · subst h1; simp [adaptedColexGraph_adj]
      · simp [adaptedColexGraph_adj, h1]
    · by_cases h1 : i₁ = i₀
      · subst h1
        have hnot : ¬ i₁.val < b := by omega
        simp [adaptedColexGraph_adj, hnot]
      · simp [adaptedColexGraph_adj, h1]
    · fin_cases x₁
      by_cases h2 : i₂ = i₀
      · subst h2; simp [adaptedColexGraph_adj]
      · simp [h2, adaptedColexGraph_adj, ne_comm.mp h2]
    · fin_cases x₁; fin_cases x₂; simp
    · fin_cases x₁
      have hnot : ¬ i₀.val < b := by omega
      simp [adaptedColexGraph_adj, hnot]
    · by_cases h2 : i₂ = i₀
      · subst h2
        have hnot : ¬ i₂.val < b := by omega
        simp [adaptedColexGraph_adj, hnot]
      · simp [adaptedColexGraph_adj, h2]
    · fin_cases x₂
      have hnot : ¬ i₀.val < b := by omega
      simp [adaptedColexGraph_adj, hnot]
    · simp [adaptedColexGraph_adj]

@[simp]
theorem swapAdaptedColexA2_inl {k b : ℕ} (i₀ : Fin (k - 1)) (hi₀ : b ≤ i₀.val)
    (i : Fin (k - 1)) :
    swapAdaptedColexA2 i₀ hi₀ (.inl i) = if i = i₀ then .inr (.inl 0) else .inl i :=
  rfl

@[simp]
theorem swapAdaptedColexA2_inr_inl {k b : ℕ} (i₀ : Fin (k - 1)) (hi₀ : b ≤ i₀.val)
    (x : Fin 1) :
    swapAdaptedColexA2 i₀ hi₀ (.inr (.inl x)) = .inl i₀ :=
  rfl

@[simp]
theorem swapAdaptedColexA2_inr_inr {k b : ℕ} (i₀ : Fin (k - 1)) (hi₀ : b ≤ i₀.val)
    (y : Fin (if b = 0 then 0 else 1)) :
    swapAdaptedColexA2 i₀ hi₀ (.inr (.inr y)) = .inr (.inr y) :=
  rfl

end ApexGluing

end Papers.arxiv_2204_08251
