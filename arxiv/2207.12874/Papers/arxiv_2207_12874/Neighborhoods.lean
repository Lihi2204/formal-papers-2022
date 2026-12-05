module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2207_12874.Defs

/-!
# Bipartite Edge Counts, Density, Neighborhoods, and Diversity

This module introduces bipartite edge counts (delegating to `SimpleGraph.interedges` from
`Mathlib.Combinatorics.SimpleGraph.Density`), edge density, restricted
neighborhoods, degrees, symmetric-difference and biased diversities, ordered pairs, and degree
differences from Section 1 of Eoin Long and Laurențiu Ploscaru
(`main.tex`, `arXiv:2207.12874v2`), together with induced-subgraph
and vertex-replacement identities.

## Main declarations

- **Edge counts and density**: `bipartiteEdgeCount`, `bipartiteEdgeCount_def`,
  `bipartiteEdgeCount_eq_card_edgeFinset_bipartiteInduce`,
  `bipartiteEdgeCount_mem_inducedEdgeSizes`, `bipartiteEdgeCount_union_left`,
  `bipartiteEdgeCount_union_right`, `bipartiteEdgeCount_bipartiteCompl`,
  `bipartiteEdgeCount_bipartiteSwap`, `bipartiteEdgeCount_bipartiteInduce_univ`,
  `bipartiteEdgeDensity`, `bipartiteEdgeDensity_def`,
  `bipartiteEdgeDensity_bipartiteCompl`, `bipartiteEdgeDensity_bipartiteSwap`,
  `bipartiteEdgeDensity_bipartiteInduce_univ`.
- **Neighborhoods, degrees, diversity, and degree differences**: `bipNbr`, `bipNbr_def`,
  `mem_bipNbr`, `bipDeg`, `bipDeg_def`, `bipDeg_eq_degree`,
  `bipartiteEdgeCount_eq_sum_bipDeg`, `bipartiteEdgeCount_eq_sum_bipDeg_right`,
  `bipDiv`, `bipDiv_def`, `mem_bipDiv`, `bipDivb`, `bipDivb_def`,
  `card_bipDiv_le_two_mul_card_bipDivb`, `IsOrderedPair`, `isOrderedPair_def`,
  `bipDivb_eq_sdiff_of_isOrderedPair`, `mem_bipDivb_of_isOrderedPair`,
  `bipDegDiff`, `bipDegDiff_def`, `bipartiteEdgeCount_replace`.

## Source correspondence

Corresponds to the Notation paragraph in Section 1 (lines 198–207) of
`main.tex` (`arXiv:2207.12874v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_12874

open Finset SimpleGraph

/-! ### 1. Bipartite Edge Counts and Edge Density -/

section EdgeCounts

/-- Number of edges of `G` between `U₁ : Finset V₁` and `U₂ : Finset V₂`, delegating to
`SimpleGraph.interedges` (`Mathlib.Combinatorics.SimpleGraph.Density`). -/
noncomputable abbrev bipartiteEdgeCount {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) : ℕ :=
  (@SimpleGraph.interedges (V₁ ⊕ V₂) G (Classical.decRel G.Adj)
    (U₁.map Function.Embedding.inl) (U₂.map Function.Embedding.inr)).card

/-- Definitional unfolding of `bipartiteEdgeCount`. -/
theorem bipartiteEdgeCount_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeCount G U₁ U₂ =
      let _ := Classical.decRel G.Adj
      ((U₁ ×ˢ U₂).filter fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  dsimp only [bipartiteEdgeCount]
  rw [SimpleGraph.interedges_def]
  refine (Finset.card_bij (fun p _ ↦ (Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hp ⊢
    exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
    exact Prod.ext h.1 h.2
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hq
    obtain ⟨⟨⟨l, hl, hql⟩, ⟨r, hr, hqr⟩⟩, hadj⟩ := hq
    refine ⟨(l, r), ?_, Prod.ext hql hqr⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hl, hr⟩, hql ▸ hqr ▸ hadj⟩

/-- The edge count between `U₁` and `U₂` is at most `|U₁| * |U₂|`. -/
theorem bipartiteEdgeCount_le_mul {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) : bipartiteEdgeCount G U₁ U₂ ≤ U₁.card * U₂.card := by
  classical
  rw [bipartiteEdgeCount_def, ← Finset.card_product]
  exact Finset.card_filter_le _ _

theorem bipartiteEdgeCount_empty_left {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₂ : Finset V₂) : bipartiteEdgeCount G ∅ U₂ = 0 := by
  classical
  simp [bipartiteEdgeCount_def]

theorem bipartiteEdgeCount_empty_right {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) : bipartiteEdgeCount G U₁ ∅ = 0 := by
  classical
  simp [bipartiteEdgeCount_def]

/-- `bipartiteEdgeCount` is monotone in both vertex subsets. -/
theorem bipartiteEdgeCount_mono {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    {U₁ U₁' : Finset V₁} {U₂ U₂' : Finset V₂} (h₁ : U₁ ⊆ U₁') (h₂ : U₂ ⊆ U₂') :
    bipartiteEdgeCount G U₁ U₂ ≤ bipartiteEdgeCount G U₁' U₂' := by
  classical
  simp only [bipartiteEdgeCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product h₁ h₂))

/-- When `G ≤ completeBipartiteGraph V₁ V₂`, `bipartiteEdgeCount G U₁ U₂` equals the number of
edges in the induced subgraph `bipartiteInduce G U₁ U₂`. -/
theorem bipartiteEdgeCount_eq_card_edgeFinset_bipartiteInduce {V₁ V₂ : Type*}
    {G : SimpleGraph (V₁ ⊕ V₂)} (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (U₁ : Finset V₁) (U₂ : Finset V₂) [Fintype (bipartiteInduce G U₁ U₂).edgeSet] :
    bipartiteEdgeCount G U₁ U₂ = #(bipartiteInduce G U₁ U₂).edgeFinset := by
  classical
  rw [bipartiteEdgeCount_def, SimpleGraph.edgeFinset_card]
  have h1 : ∀ x : (U₁ ×ˢ U₂).filter (fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)),
      s(Sum.inl ⟨x.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp x.2).1).1⟩,
        Sum.inr ⟨x.1.2, (Finset.mem_product.mp (Finset.mem_filter.mp x.2).1).2⟩) ∈
        (bipartiteInduce G U₁ U₂).edgeSet := fun ⟨⟨_, _⟩, huv⟩ ↦ by
    rw [mem_edgeSet, bipartiteInduce_adj]
    exact (Finset.mem_filter.mp huv).2
  let eqv : {x // x ∈ (U₁ ×ˢ U₂).filter (fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2))} ≃
      (bipartiteInduce G U₁ U₂).edgeSet :=
    Equiv.ofBijective (fun x ↦ ⟨_, h1 x⟩)
      ⟨by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ heq
          have hs := congrArg Subtype.val heq
          simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq,
            reduceCtorEq, and_false, or_false] at hs
          exact Subtype.ext (Prod.ext hs.1 hs.2),
       by rintro ⟨e, he⟩
          induction e using Sym2.inductionOn with
          | hf x y =>
            rw [mem_edgeSet, bipartiteInduce_adj] at he
            rcases x with u | v <;> rcases y with u' | v'
            · have := hG he; simp [completeBipartiteGraph_adj] at this
            · exact ⟨⟨(u.1, v'.1), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨u.2, v'.2⟩, he⟩⟩, rfl⟩
            · exact ⟨⟨(u'.1, v.1), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨u'.2, v.2⟩, he.symm⟩⟩, Subtype.ext Sym2.eq_swap⟩
            · have := hG he; simp [completeBipartiteGraph_adj] at this⟩
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr eqv)

/-- When `G ≤ completeBipartiteGraph V₁ V₂`, `bipartiteEdgeCount G U₁ U₂` equals the `ncard` of
the edge set of `bipartiteInduce G U₁ U₂`. -/
theorem bipartiteEdgeCount_eq_ncard_edgeSet_bipartiteInduce {V₁ V₂ : Type*}
    {G : SimpleGraph (V₁ ⊕ V₂)} (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeCount G U₁ U₂ = (bipartiteInduce G U₁ U₂).edgeSet.ncard := by
  classical
  rw [bipartiteEdgeCount_eq_card_edgeFinset_bipartiteInduce hG U₁ U₂, edgeFinset_card,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- When `G ≤ completeBipartiteGraph V₁ V₂`, every bipartite edge count `bipartiteEdgeCount G U₁ U₂`
belongs to `inducedEdgeSizes G`. -/
theorem bipartiteEdgeCount_mem_inducedEdgeSizes {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeCount G U₁ U₂ ∈ inducedEdgeSizes G := by
  classical
  let U : Finset (V₁ ⊕ V₂) := U₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    U₂.map ⟨Sum.inr, Sum.inr_injective⟩
  have hmem : ∀ x : V₁ ⊕ V₂, x ∈ U ↔ match x with | .inl u => u ∈ U₁ | .inr v => v ∈ U₂ :=
    fun x ↦ by cases x <;> simp [U]
  let e : (U₁ ⊕ U₂) ≃ (U : Set (V₁ ⊕ V₂)) :=
    { toFun := Sum.elim (fun u ↦ ⟨Sum.inl u.1, (hmem _).mpr u.2⟩)
        (fun v ↦ ⟨Sum.inr v.1, (hmem _).mpr v.2⟩)
      invFun := fun
        | ⟨.inl u, hu⟩ => Sum.inl ⟨u, (hmem (.inl u)).mp hu⟩
        | ⟨.inr v, hv⟩ => Sum.inr ⟨v, (hmem (.inr v)).mp hv⟩
      left_inv := by rintro (u | v) <;> rfl
      right_inv := by rintro ⟨u | v, hx⟩ <;> rfl }
  let iso : bipartiteInduce G U₁ U₂ ≃g G.induce (U : Set (V₁ ⊕ V₂)) :=
    { toEquiv := e
      map_rel_iff' := by
        rintro (u | v) (u' | v') <;> simp [e] }
  rw [inducedEdgeSizes_def]
  refine ⟨U, ?_⟩
  rw [bipartiteEdgeCount_eq_ncard_edgeSet_bipartiteInduce hG U₁ U₂,
    ← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
  exact Fintype.card_congr iso.symm.mapEdgeSet

/-- Disjoint union additivity of `bipartiteEdgeCount` on the left vertex part. -/
theorem bipartiteEdgeCount_union_left {V₁ V₂ : Type*} [DecidableEq V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) {A₁ B₁ : Finset V₁} (hdisj : Disjoint A₁ B₁) (U₂ : Finset V₂) :
    bipartiteEdgeCount G (A₁ ∪ B₁) U₂ =
      bipartiteEdgeCount G A₁ U₂ + bipartiteEdgeCount G B₁ U₂ := by
  classical
  simp only [bipartiteEdgeCount_def, Finset.union_product, Finset.filter_union]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨u, v⟩ hA hB ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_product] at hA hB
  exact Finset.disjoint_left.mp hdisj hA.1.1 hB.1.1

/-- Disjoint union additivity of `bipartiteEdgeCount` on the right vertex part. -/
theorem bipartiteEdgeCount_union_right {V₁ V₂ : Type*} [DecidableEq V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (U₁ : Finset V₁) {A₂ B₂ : Finset V₂} (hdisj : Disjoint A₂ B₂) :
    bipartiteEdgeCount G U₁ (A₂ ∪ B₂) =
      bipartiteEdgeCount G U₁ A₂ + bipartiteEdgeCount G U₁ B₂ := by
  classical
  simp only [bipartiteEdgeCount_def, Finset.product_union, Finset.filter_union]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨u, v⟩ hA hB ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_product] at hA hB
  exact Finset.disjoint_left.mp hdisj hA.1.2 hB.1.2

/-- The edge counts of `G` and `bipartiteCompl G` between `U₁` and `U₂` sum to `|U₁| * |U₂|`. -/
theorem bipartiteEdgeCount_add_bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeCount G U₁ U₂ + bipartiteEdgeCount (bipartiteCompl G) U₁ U₂ =
      U₁.card * U₂.card := by
  classical
  simp only [bipartiteEdgeCount_def, bipartiteCompl_adj_inl_inr]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_product]

/-- Edge count of `bipartiteCompl G` between `U₁` and `U₂`. -/
theorem bipartiteEdgeCount_bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeCount (bipartiteCompl G) U₁ U₂ =
      U₁.card * U₂.card - bipartiteEdgeCount G U₁ U₂ := by
  have h := bipartiteEdgeCount_add_bipartiteCompl G U₁ U₂; omega

/-- Swapping the two vertex parts preserves `bipartiteEdgeCount`. -/
theorem bipartiteEdgeCount_bipartiteSwap {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeCount (bipartiteSwap G) U₂ U₁ = bipartiteEdgeCount G U₁ U₂ := by
  classical
  simp only [bipartiteEdgeCount_def, bipartiteSwap_adj_inl_inr]
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · rintro ⟨v, u⟩ h
    rcases Finset.mem_filter.mp h with ⟨hp, hadj⟩
    rcases Finset.mem_product.mp hp with ⟨hv, hu⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hadj⟩
  · rintro ⟨u, v⟩ h
    rcases Finset.mem_filter.mp h with ⟨hp, hadj⟩
    rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
    exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hadj⟩, rfl⟩

/-- The total edge count of `bipartiteInduce G U₁ U₂` equals `bipartiteEdgeCount G U₁ U₂`. -/
theorem bipartiteEdgeCount_bipartiteInduce_univ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeCount (bipartiteInduce G U₁ U₂) Finset.univ Finset.univ =
      bipartiteEdgeCount G U₁ U₂ := by
  classical
  simp only [bipartiteEdgeCount_def, bipartiteInduce_adj, Sum.map_inl, Sum.map_inr]
  refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    rw [Finset.mem_filter] at h ⊢
    exact ⟨Finset.mem_product.mpr ⟨u.2, v.2⟩, h.2⟩
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    ext <;> [exact congrArg Prod.fst heq; exact congrArg Prod.snd heq]
  · rintro ⟨u, v⟩ h
    rw [Finset.mem_filter, Finset.mem_product] at h
    exact ⟨(⟨u, h.1.1⟩, ⟨v, h.1.2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩

/-- Edge density of `G` between `U₁ : Finset V₁` and `U₂ : Finset V₂`. -/
@[expose] noncomputable def bipartiteEdgeDensity {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) : ℝ :=
  (bipartiteEdgeCount G U₁ U₂ : ℝ) / ((U₁.card : ℝ) * (U₂.card : ℝ))

/-- Definitional unfolding of `bipartiteEdgeDensity`. -/
theorem bipartiteEdgeDensity_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeDensity G U₁ U₂ =
      (bipartiteEdgeCount G U₁ U₂ : ℝ) / ((U₁.card : ℝ) * (U₂.card : ℝ)) :=
  rfl

/-- Bipartite edge density is always nonnegative. -/
theorem bipartiteEdgeDensity_nonneg {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) : 0 ≤ bipartiteEdgeDensity G U₁ U₂ := by
  rw [bipartiteEdgeDensity_def]; positivity

/-- Bipartite edge density is at most `1`. -/
theorem bipartiteEdgeDensity_le_one {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) : bipartiteEdgeDensity G U₁ U₂ ≤ 1 := by
  rw [bipartiteEdgeDensity_def]
  exact div_le_one_of_le₀ (by exact_mod_cast bipartiteEdgeCount_le_mul G U₁ U₂) (by positivity)

@[simp]
theorem bipartiteEdgeDensity_empty_left {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₂ : Finset V₂) : bipartiteEdgeDensity G ∅ U₂ = 0 := by
  simp [bipartiteEdgeDensity_def]

@[simp]
theorem bipartiteEdgeDensity_empty_right {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) : bipartiteEdgeDensity G U₁ ∅ = 0 := by
  simp [bipartiteEdgeDensity_def]

/-- For nonempty `U₁` and `U₂`, the edge densities of `G` and `bipartiteCompl G` sum to `1`. -/
theorem bipartiteEdgeDensity_bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    {U₁ : Finset V₁} {U₂ : Finset V₂} (hU₁ : U₁.Nonempty) (hU₂ : U₂.Nonempty) :
    bipartiteEdgeDensity (bipartiteCompl G) U₁ U₂ = 1 - bipartiteEdgeDensity G U₁ U₂ := by
  have hpos : (0 : ℝ) < (U₁.card : ℝ) * (U₂.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hU₁.card_pos) (Nat.cast_pos.mpr hU₂.card_pos)
  rw [bipartiteEdgeDensity_def, bipartiteEdgeDensity_def, bipartiteEdgeCount_bipartiteCompl,
    Nat.cast_sub (bipartiteEdgeCount_le_mul G U₁ U₂), Nat.cast_mul, sub_div, div_self hpos.ne']

/-- Swapping the two vertex parts preserves `bipartiteEdgeDensity`. -/
theorem bipartiteEdgeDensity_bipartiteSwap {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeDensity (bipartiteSwap G) U₂ U₁ = bipartiteEdgeDensity G U₁ U₂ := by
  rw [bipartiteEdgeDensity_def, bipartiteEdgeDensity_def, bipartiteEdgeCount_bipartiteSwap,
    mul_comm (U₂.card : ℝ)]

/-- The global edge density of `bipartiteInduce G U₁ U₂` equals `bipartiteEdgeDensity G U₁ U₂`. -/
theorem bipartiteEdgeDensity_bipartiteInduce_univ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeDensity (bipartiteInduce G U₁ U₂) Finset.univ Finset.univ =
      bipartiteEdgeDensity G U₁ U₂ := by
  rw [bipartiteEdgeDensity_def, bipartiteEdgeDensity_def, bipartiteEdgeCount_bipartiteInduce_univ,
    Finset.card_univ, Finset.card_univ, Fintype.card_coe, Fintype.card_coe]

end EdgeCounts

/-! ### 2. Neighborhoods, Degrees, Diversity, and Degree Differences -/

section NeighborhoodsDiversity

/-- `bipNbr G S u` is the set `N_G^S(u)` of neighbors of `u : V₁` inside `S : Finset V₂`. -/
@[expose] noncomputable def bipNbr {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) : Finset V₂ := by
  classical exact S.filter fun v ↦ G.Adj (Sum.inl u) (Sum.inr v)

/-- Definitional unfolding of `bipNbr`. -/
theorem bipNbr_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (S : Finset V₂) (u : V₁) :
    bipNbr G S u =
      let _ := Classical.decRel G.Adj
      S.filter fun v ↦ G.Adj (Sum.inl u) (Sum.inr v) :=
  rfl

@[simp, grind =]
theorem mem_bipNbr {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) (v : V₂) :
    v ∈ bipNbr G S u ↔ v ∈ S ∧ G.Adj (Sum.inl u) (Sum.inr v) := by
  classical
  simp [bipNbr_def]

/-- `bipNbr G S u` is a subset of `S`. -/
theorem bipNbr_subset {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) : bipNbr G S u ⊆ S := fun _ hv ↦ (mem_bipNbr G S u _).mp hv |>.1

@[simp]
theorem bipNbr_empty {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (u : V₁) :
    bipNbr G ∅ u = ∅ := by
  ext v; simp

/-- Monotonicity of `bipNbr` in the target finset `S`. -/
theorem bipNbr_mono {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    {S T : Finset V₂} (hST : S ⊆ T) (u : V₁) : bipNbr G S u ⊆ bipNbr G T u := fun v hv ↦ by
  rw [mem_bipNbr] at hv ⊢; exact ⟨hST hv.1, hv.2⟩

/-- `bipNbr G (S ∩ T) u = bipNbr G S u ∩ T`. -/
theorem bipNbr_inter {V₁ V₂ : Type*} [DecidableEq V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (S T : Finset V₂) (u : V₁) : bipNbr G (S ∩ T) u = bipNbr G S u ∩ T := by
  ext v; simp [and_right_comm]

/-- Neighborhoods in `bipartiteCompl G` restricted to `S` are complements in `S`. -/
theorem bipNbr_bipartiteCompl {V₁ V₂ : Type*} [DecidableEq V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) : bipNbr (bipartiteCompl G) S u = S \ bipNbr G S u := by
  ext v; simp only [mem_bipNbr, bipartiteCompl_adj_inl_inr, Finset.mem_sdiff, not_and]; tauto

/-- `bipDeg G S u` is the degree `d_G^S(u) = |N_G^S(u)|` of `u : V₁` into `S : Finset V₂`. -/
@[expose] noncomputable def bipDeg {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) : ℕ := (bipNbr G S u).card

/-- Definitional unfolding of `bipDeg`. -/
theorem bipDeg_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) : bipDeg G S u = (bipNbr G S u).card :=
  rfl

/-- `bipDeg G S u` is at most `S.card`. -/
theorem bipDeg_le_card {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) : bipDeg G S u ≤ S.card :=
  Finset.card_le_card (bipNbr_subset G S u)

@[simp]
theorem bipDeg_empty {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (u : V₁) :
    bipDeg G ∅ u = 0 := by
  simp [bipDeg_def]

/-- Monotonicity of `bipDeg` in the target finset `S`. -/
theorem bipDeg_mono {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    {S T : Finset V₂} (hST : S ⊆ T) (u : V₁) : bipDeg G S u ≤ bipDeg G T u :=
  Finset.card_le_card (bipNbr_mono G hST u)

/-- Additivity of `bipDeg` over disjoint unions of target sets. -/
theorem bipDeg_union {V₁ V₂ : Type*} [DecidableEq V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    {S₁ S₂ : Finset V₂} (hdisj : Disjoint S₁ S₂) (u : V₁) :
    bipDeg G (S₁ ∪ S₂) u = bipDeg G S₁ u + bipDeg G S₂ u := by
  rw [bipDeg_def, bipDeg_def, bipDeg_def]
  have hunion : bipNbr G (S₁ ∪ S₂) u = bipNbr G S₁ u ∪ bipNbr G S₂ u := by
    ext v; simp only [mem_bipNbr, Finset.mem_union]; tauto
  rw [hunion]
  exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    Finset.disjoint_left.mp hdisj (bipNbr_subset G S₁ u hv₁) (bipNbr_subset G S₂ u hv₂))

/-- Degree in `bipartiteCompl G` into `S` equals `S.card - bipDeg G S u`. -/
theorem bipDeg_bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) : bipDeg (bipartiteCompl G) S u = S.card - bipDeg G S u := by
  classical
  rw [bipDeg_def, bipDeg_def, bipNbr_bipartiteCompl]
  exact Finset.card_sdiff_of_subset (bipNbr_subset G S u)

/-- The image of `bipNbr (bipartiteInduce G U₁ U₂) Finset.univ u` under `Subtype.val` is
`bipNbr G U₂ u.1`. -/
theorem bipNbr_bipartiteInduce_univ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) (u : U₁) :
    (bipNbr (bipartiteInduce G U₁ U₂) Finset.univ u).map ⟨Subtype.val, Subtype.val_injective⟩ =
      bipNbr G U₂ u.1 := by
  ext v
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_bipNbr, Finset.mem_univ, true_and,
    bipartiteInduce_adj, Sum.map_inl, Sum.map_inr]
  exact ⟨by rintro ⟨⟨v, hv⟩, hadj, rfl⟩; exact ⟨hv, hadj⟩,
    fun ⟨hv, hadj⟩ ↦ ⟨⟨v, hv⟩, hadj, rfl⟩⟩

/-- Degree in `bipartiteInduce G U₁ U₂` into `Finset.univ` equals `bipDeg G U₂ u.1`. -/
theorem bipDeg_bipartiteInduce_univ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) (u : U₁) :
    bipDeg (bipartiteInduce G U₁ U₂) Finset.univ u = bipDeg G U₂ u.1 := by
  rw [bipDeg_def, bipDeg_def, ← bipNbr_bipartiteInduce_univ G U₁ U₂ u, Finset.card_map]

/-- Degree in `bipartiteInduce G U₁ U₂` into `U₂.attach` equals `bipDeg G U₂ u.1`. -/
@[simp]
theorem bipDeg_bipartiteInduce_attach {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) (u : U₁) :
    bipDeg (bipartiteInduce G U₁ U₂) U₂.attach u = bipDeg G U₂ u.1 := by
  rw [← Finset.univ_eq_attach, bipDeg_bipartiteInduce_univ]

/-- When `G ≤ completeBipartiteGraph V₁ V₂` and `V₂` is finite, `bipDeg G Finset.univ u` agrees
with `G.degree (Sum.inl u)`. -/
theorem bipDeg_eq_degree {V₁ V₂ : Type*} [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} (hG : G ≤ completeBipartiteGraph V₁ V₂) (u : V₁)
    [Fintype (G.neighborSet (Sum.inl u))] : bipDeg G Finset.univ u = G.degree (Sum.inl u) := by
  classical
  rw [bipDeg_def, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ ↦ Sum.inr v)
    (fun v hv ↦ (mem_neighborFinset _ _ _).mpr ((mem_bipNbr G Finset.univ u v).mp hv).2)
    (fun _ _ _ _ h ↦ Sum.inr.inj h) ?_
  rintro (u' | v) h
  · have := hG ((mem_neighborFinset G (Sum.inl u) (Sum.inl u')).mp h)
    simp [completeBipartiteGraph_adj] at this
  · exact ⟨v, (mem_bipNbr G Finset.univ u v).mpr
      ⟨Finset.mem_univ v, (mem_neighborFinset G (Sum.inl u) (Sum.inr v)).mp h⟩, rfl⟩

/-- Bipartite handshaking on the left: `bipartiteEdgeCount G U₁ U₂ = ∑ u ∈ U₁, bipDeg G U₂ u`. -/
theorem bipartiteEdgeCount_eq_sum_bipDeg {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeCount G U₁ U₂ = ∑ u ∈ U₁, bipDeg G U₂ u := by
  classical
  rw [bipartiteEdgeCount_def]
  simp only [bipDeg_def, bipNbr_def, Finset.card_filter]
  rw [Finset.sum_product]

/-- Bipartite handshaking on the right:
`bipartiteEdgeCount G U₁ U₂ = ∑ v ∈ U₂, bipDeg (bipartiteSwap G) U₁ v`. -/
theorem bipartiteEdgeCount_eq_sum_bipDeg_right {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteEdgeCount G U₁ U₂ = ∑ v ∈ U₂, bipDeg (bipartiteSwap G) U₁ v := by
  rw [← bipartiteEdgeCount_bipartiteSwap, bipartiteEdgeCount_eq_sum_bipDeg]

/-- Inserting a fresh vertex `u ∉ U₁` adds `bipDeg G U₂ u` edges to `bipartiteEdgeCount`. -/
theorem bipartiteEdgeCount_insert_left {V₁ V₂ : Type*} [DecidableEq V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) {U₁ : Finset V₁} (U₂ : Finset V₂) {u : V₁} (hu : u ∉ U₁) :
    bipartiteEdgeCount G (insert u U₁) U₂ = bipDeg G U₂ u + bipartiteEdgeCount G U₁ U₂ := by
  simp only [bipartiteEdgeCount_eq_sum_bipDeg, Finset.sum_insert hu]

/-- Edge count to a singleton `{v}` on the right equals the degree of `v` into `U₁`. -/
theorem bipartiteEdgeCount_singleton_right {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (v : V₂) :
    bipartiteEdgeCount G U₁ {v} = bipDeg (bipartiteSwap G) U₁ v := by
  rw [bipartiteEdgeCount_eq_sum_bipDeg_right, Finset.sum_singleton]

/-- The diversity `div_G(u, w)` of `u, w : V₁`, defined as the symmetric difference
`N_G(u) ∆ N_G(w)` inside `V₂`. -/
@[expose] noncomputable def bipDiv {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u w : V₁) : Finset V₂ := by
  classical
  exact symmDiff (bipNbr G Finset.univ u) (bipNbr G Finset.univ w)

/-- Definitional unfolding of `bipDiv`. -/
theorem bipDiv_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂] (u w : V₁) :
    bipDiv G u w =
      let _ := Classical.decEq V₂
      symmDiff (bipNbr G Finset.univ u) (bipNbr G Finset.univ w) :=
  rfl

@[simp, grind =]
theorem mem_bipDiv {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u w : V₁) (v : V₂) :
    v ∈ bipDiv G u w ↔
      (G.Adj (Sum.inl u) (Sum.inr v) ∧ ¬ G.Adj (Sum.inl w) (Sum.inr v)) ∨
      (G.Adj (Sum.inl w) (Sum.inr v) ∧ ¬ G.Adj (Sum.inl u) (Sum.inr v)) := by
  classical
  simp [bipDiv_def, Finset.mem_symmDiff]

/-- Symmetry of `bipDiv`. -/
theorem bipDiv_comm {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u w : V₁) : bipDiv G u w = bipDiv G w u := by
  ext v; simp [or_comm]

@[simp]
theorem bipDiv_self {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂] (u : V₁) :
    bipDiv G u u = ∅ := by
  ext v; simp

/-- Taking the bipartite complement preserves `bipDiv`. -/
theorem bipDiv_bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u w : V₁) : bipDiv (bipartiteCompl G) u w = bipDiv G u w := by
  ext v; simp [and_comm, or_comm]

/-- The biased diversity `divb_G(u, w)` of `u, w : V₁`, picking whichever of
`N(u) \ N(w)` and `N(w) \ N(u)` is larger (and `N(u) \ N(w)` on a tie). -/
@[expose] noncomputable def bipDivb {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u w : V₁) : Finset V₂ := by
  classical
  exact if (bipNbr G Finset.univ w \ bipNbr G Finset.univ u).card ≤
      (bipNbr G Finset.univ u \ bipNbr G Finset.univ w).card
    then bipNbr G Finset.univ u \ bipNbr G Finset.univ w
    else bipNbr G Finset.univ w \ bipNbr G Finset.univ u

/-- Definitional unfolding of `bipDivb`. -/
theorem bipDivb_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂] (u w : V₁) :
    bipDivb G u w =
      let _ := Classical.decEq V₂
      if (bipNbr G Finset.univ w \ bipNbr G Finset.univ u).card ≤
          (bipNbr G Finset.univ u \ bipNbr G Finset.univ w).card
      then bipNbr G Finset.univ u \ bipNbr G Finset.univ w
      else bipNbr G Finset.univ w \ bipNbr G Finset.univ u :=
  rfl

private lemma bipDivb_eq_ite {V₁ V₂ : Type*} [DecidableEq V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    [Fintype V₂] (u w : V₁) :
    bipDivb G u w =
      if (bipNbr G Finset.univ w \ bipNbr G Finset.univ u).card ≤
          (bipNbr G Finset.univ u \ bipNbr G Finset.univ w).card
      then bipNbr G Finset.univ u \ bipNbr G Finset.univ w
      else bipNbr G Finset.univ w \ bipNbr G Finset.univ u := by
  rw [bipDivb_def]
  have h1 : ∀ a b : Finset V₂,
      @SDiff.sdiff (Finset V₂) (@Finset.instSDiff V₂ (Classical.decEq V₂)) a b = a \ b := by
    intro a b; ext x; simp
  simp_rw [h1]

/-- Biased diversity is always a subset of symmetric-difference diversity. -/
theorem bipDivb_subset_bipDiv {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u w : V₁) : bipDivb G u w ⊆ bipDiv G u w := by
  classical
  rw [bipDivb_eq_ite, bipDiv_def, Finset.symmDiff_def]
  split_ifs <;> [exact Finset.subset_union_left; exact Finset.subset_union_right]

/-- `|divb_G(u, w)| ≤ |div_G(u, w)|`. -/
theorem card_bipDivb_le_card_bipDiv {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u w : V₁) : (bipDivb G u w).card ≤ (bipDiv G u w).card :=
  Finset.card_le_card (bipDivb_subset_bipDiv G u w)

/-- `|div_G(u, w)| ≤ 2 * |divb_G(u, w)|`. -/
theorem card_bipDiv_le_two_mul_card_bipDivb {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    [Fintype V₂] (u w : V₁) : (bipDiv G u w).card ≤ 2 * (bipDivb G u w).card := by
  classical
  rw [bipDiv_def, bipDivb_eq_ite, Finset.symmDiff_def,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  split_ifs with h <;> omega

/-- An ordered pair `(u, v)` in `V₁` is ordered so that `d(v) ≤ d(u)` (equivalently
`divb_G(u, v) = N(u) \ N(v)`). -/
@[expose] def IsOrderedPair {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u v : V₁) : Prop :=
  bipDeg G Finset.univ v ≤ bipDeg G Finset.univ u

/-- Definitional unfolding of `IsOrderedPair`. -/
theorem isOrderedPair_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u v : V₁) : IsOrderedPair G u v = (bipDeg G Finset.univ v ≤ bipDeg G Finset.univ u) :=
  rfl

/-- Logical characterization of `IsOrderedPair`. -/
theorem isOrderedPair_iff {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u v : V₁) : IsOrderedPair G u v ↔ bipDeg G Finset.univ v ≤ bipDeg G Finset.univ u :=
  Iff.rfl

/-- Any two vertices in `V₁` can be ordered as an `IsOrderedPair`. -/
theorem isOrderedPair_or_symm {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [Fintype V₂]
    (u v : V₁) : IsOrderedPair G u v ∨ IsOrderedPair G v u :=
  le_total _ _

/-- An ordered pair `(u, v)` satisfies `d_G(v) ≤ d_G(u)`. -/
theorem bipDeg_le_of_isOrderedPair {V₁ V₂ : Type*} [Fintype V₂] {G : SimpleGraph (V₁ ⊕ V₂)}
    {u v : V₁} (h : IsOrderedPair G u v) : bipDeg G Finset.univ v ≤ bipDeg G Finset.univ u :=
  h

private lemma card_sdiff_le_card_sdiff_of_card_le {α : Type*} [DecidableEq α]
    {A B : Finset α} (h : B.card ≤ A.card) : (B \ A).card ≤ (A \ B).card := by
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at hB; omega

/-- For an ordered pair `(u, v)`, `bipDivb G u v = N(u) \ N(v)`. -/
theorem bipDivb_eq_sdiff_of_isOrderedPair {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {u v : V₁} (h : IsOrderedPair G u v) :
    bipDivb G u v = bipNbr G Finset.univ u \ bipNbr G Finset.univ v := by
  rw [bipDivb_eq_ite, ite_eq_left
    (card_sdiff_le_card_sdiff_of_card_le (bipDeg_le_of_isOrderedPair h))]

/-- Membership characterization of `bipDivb G u v` for an ordered pair `(u, v)` without requiring
`[DecidableEq V₂]`. -/
theorem mem_bipDivb_of_isOrderedPair {V₁ V₂ : Type*} [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {u v : V₁} (h : IsOrderedPair G u v) (w : V₂) :
    w ∈ bipDivb G u v ↔ G.Adj (Sum.inl u) (Sum.inr w) ∧ ¬ G.Adj (Sum.inl v) (Sum.inr w) := by
  classical
  rw [bipDivb_eq_sdiff_of_isOrderedPair h]
  simp

/-- Degree difference `deg-diff^S(u, v) := d_G^S(u) - d_G^S(v)` in `ℤ`. -/
@[expose] noncomputable def bipDegDiff {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u v : V₁) : ℤ :=
  (bipDeg G S u : ℤ) - (bipDeg G S v : ℤ)

/-- Definitional unfolding of `bipDegDiff`. -/
theorem bipDegDiff_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u v : V₁) :
    bipDegDiff G S u v = (bipDeg G S u : ℤ) - (bipDeg G S v : ℤ) :=
  rfl

@[simp]
theorem bipDegDiff_self {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) : bipDegDiff G S u u = 0 := by
  simp [bipDegDiff_def]

/-- Swapping `u` and `v` negates `bipDegDiff`. -/
theorem bipDegDiff_swap {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u v : V₁) : bipDegDiff G S u v = - bipDegDiff G S v u := by
  simp [bipDegDiff_def]

/-- For an ordered pair `(u, v)`, the full degree difference `bipDegDiff G Finset.univ u v` is
nonnegative. -/
theorem bipDegDiff_nonneg_of_isOrderedPair {V₁ V₂ : Type*} [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {u v : V₁} (h : IsOrderedPair G u v) :
    0 ≤ bipDegDiff G Finset.univ u v := by
  have := bipDeg_le_of_isOrderedPair h
  rw [bipDegDiff_def]
  omega

/-- Taking the bipartite complement negates `bipDegDiff`. -/
theorem bipDegDiff_bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u v : V₁) : bipDegDiff (bipartiteCompl G) S u v = - bipDegDiff G S u v := by
  rw [bipDegDiff_def, bipDegDiff_def, bipDeg_bipartiteCompl, bipDeg_bipartiteCompl]
  have := bipDeg_le_card G S u
  have := bipDeg_le_card G S v
  omega

/-- Additivity of `bipDegDiff` over disjoint unions of target sets. -/
theorem bipDegDiff_union {V₁ V₂ : Type*} [DecidableEq V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    {S₁ S₂ : Finset V₂} (hdisj : Disjoint S₁ S₂) (u v : V₁) :
    bipDegDiff G (S₁ ∪ S₂) u v = bipDegDiff G S₁ u v + bipDegDiff G S₂ u v := by
  simp only [bipDegDiff_def, bipDeg_union G hdisj]
  push_cast
  ring

/-- Replacing `x ∈ U₁` by `y ∉ U₁` changes `bipartiteEdgeCount G U₁ W` by
`bipDeg G W y - bipDeg G W x = bipDegDiff G W y x`. -/
theorem bipartiteEdgeCount_replace {V₁ V₂ : Type*} [DecidableEq V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) (U₁ : Finset V₁) (W : Finset V₂)
    {x y : V₁} (hx : x ∈ U₁) (hy : y ∉ U₁) :
    (bipartiteEdgeCount G (insert y (U₁.erase x)) W : ℤ) =
      (bipartiteEdgeCount G U₁ W : ℤ) + bipDegDiff G W y x := by
  have hy' : y ∉ U₁.erase x := fun h ↦ hy (Finset.erase_subset x U₁ h)
  have h₁ : bipartiteEdgeCount G U₁ W = bipDeg G W x + ∑ u ∈ U₁.erase x, bipDeg G W u := by
    rw [bipartiteEdgeCount_eq_sum_bipDeg, ← Finset.add_sum_erase U₁ _ hx]
  have h₂ : bipartiteEdgeCount G (insert y (U₁.erase x)) W =
      bipDeg G W y + ∑ u ∈ U₁.erase x, bipDeg G W u := by
    rw [bipartiteEdgeCount_eq_sum_bipDeg, Finset.sum_insert hy']
  rw [bipDegDiff_def]
  omega

end NeighborhoodsDiversity

end Papers.arxiv_2207_12874
