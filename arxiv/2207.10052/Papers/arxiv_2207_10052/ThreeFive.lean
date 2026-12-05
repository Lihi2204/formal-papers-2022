module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaella Mulas, Jiaxi Nie, "On Tur\'an
   numbers for disconnected hypergraphs", arXiv:2207.10052, https://arxiv.org/abs/2207.10052,
   DOI: https://doi.org/10.1007/s10474-023-01340-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10052.Defs

/-!
# Disconnected Complement Component Structure and Extremal Bounds for `r = 3`, `k = 5`

This module formalizes Section 3 (, *Solution for `r = 3`, `k = 5` and
`m ≥ 2`*) of Raffaella Mulas and Jiaxi Nie, *On Turán numbers for disconnected hypergraphs*
(`arXiv:2207.10052v2`, `Turan.tex`), inside
`namespace Papers.arxiv_2207_10052`.

For a `K_5^{(3)}`-free `3`-uniform hypergraph `H` on `n ≥ 6` vertices, we classify the connected
components of its complement `H.compl`, establish the converse
component-count and `5`-subset covering properties of disjoint unions of two complete `3`-graphs,
prove the sharp primal and dual edge bounds together with uniqueness of the extremal disjoint
two-clique configurations whenever `1 < componentCount H.compl`, and evaluate
`dualTuranComp 3 n 5 m` for `n ≥ 6` and `m ≥ 2`.

## Main declarations

- `Papers.arxiv_2207_10052.IsDisjointCompleteTwo.componentCount_eq_two`,
  `IsDisjointCompleteTwo.isSubsetEdgeCover_five`,
  `not_embeds_complete_five_of_compl_isDisjointCompleteTwo`,
  `one_lt_compl_componentCount_of_isDisjointCompleteTwo`: converse component-count and `K_5^{(3)}`
  freeness properties of disjoint two-clique hypergraphs.
- `Papers.arxiv_2207_10052.compl_componentCount_le_three`,
  `exists_two_isIsolated_compl_of_componentCount_eq_three`,
  `card_compl_edges_eq_choose_of_componentCount_eq_three`,
  `forall_mem_components_compl_complete_of_componentCount_eq_two`,
  `exists_isDisjointCompleteTwo_compl_of_componentCount_eq_two`,
  `not_embeds_complete_four_eraseVertex_of_componentCount_eq_two`: connected-component
  classification for `H.compl` when `H` is `K_5^{(3)}`-free on `n ≥ 6` vertices.
- `Papers.arxiv_2207_10052.two_mul_choose_le_card_compl_edges_of_even`, `card_edges_le_of_even`,
  `card_compl_edges_eq_two_mul_choose_iff_of_even`,
  `card_edges_eq_iff_isDisjointCompleteTwo_of_even`,
  `choose_add_choose_le_card_compl_edges_of_odd`, `card_edges_le_of_odd`,
  `card_edges_le_of_odd_real`, `card_compl_edges_eq_choose_add_choose_iff_of_odd`,
  `card_edges_eq_iff_isDisjointCompleteTwo_of_odd`,
  `card_edges_eq_iff_isDisjointCompleteTwo_of_odd_real`: sharp primal/dual bounds and extremal
  uniqueness when `1 < componentCount H.compl`.
- `Papers.arxiv_2207_10052.dualTuranComp_three_five_two_even`,
  `dualTuranComp_three_five_two_odd`, `dualTuranComp_three_five_three`,
  `not_exists_componentCount_and_isSubsetEdgeCover_five_of_four_le`: exact solution for
  `T(n, K_5^{(3)}; m)` with `n ≥ 6` and `m ≥ 2`.

## Source correspondence

All labels below refer to `Turan.tex` (`arXiv:2207.10052v2`):

-  (lines 260–340): `dualTuranComp_three_five_two_even`,
  `dualTuranComp_three_five_two_odd`, `dualTuranComp_three_five_three`,
  `not_exists_componentCount_and_isSubsetEdgeCover_five_of_four_le`.
-  (lines 265–282): `compl_componentCount_le_three`,
  `exists_two_isIsolated_compl_of_componentCount_eq_three`,
  `card_compl_edges_eq_choose_of_componentCount_eq_three`,
  `forall_mem_components_compl_complete_of_componentCount_eq_two`,
  `exists_isDisjointCompleteTwo_compl_of_componentCount_eq_two`,
  `not_embeds_complete_four_eraseVertex_of_componentCount_eq_two`.
-  (lines 285–336): `IsDisjointCompleteTwo.componentCount_eq_two`,
  `IsDisjointCompleteTwo.isSubsetEdgeCover_five`,
  `not_embeds_complete_five_of_compl_isDisjointCompleteTwo`,
  `one_lt_compl_componentCount_of_isDisjointCompleteTwo`,
  `two_mul_choose_le_card_compl_edges_of_even`, `card_edges_le_of_even`,
  `card_compl_edges_eq_two_mul_choose_iff_of_even`,
  `card_edges_eq_iff_isDisjointCompleteTwo_of_even`,
  `choose_add_choose_le_card_compl_edges_of_odd`, `card_edges_le_of_odd`,
  `card_edges_le_of_odd_real`, `card_compl_edges_eq_choose_add_choose_iff_of_odd`,
  `card_edges_eq_iff_isDisjointCompleteTwo_of_odd`,
  `card_edges_eq_iff_isDisjointCompleteTwo_of_odd_real`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2207_10052

/-! ### Auxiliary Component Lemmas for `3`-Uniform Hypergraphs -/

section ComponentHelpers

private lemma componentOf_eq_coe_of_powersetCard_three_subset {V : Type*}
    {G : UniformHypergraph 3 V} {S : Finset V} (hS : 3 ≤ #S) (hsub : S.powersetCard 3 ⊆ G.edges)
    (hclosed : ∀ e ∈ G.edges, ∀ x ∈ S, x ∈ e → e ⊆ S) {x : V} (hx : x ∈ S) :
    G.toHypergraph.componentOf x = (S : Set V) := by
  classical
  ext y; rw [Hypergraph.mem_componentOf_iff, Finset.mem_coe]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rw [Hypergraph.vertReachable_def]; rintro ⟨-, -, hrel⟩
    induction hrel with
    | refl => exact hx
    | @tail z w _ hadj ih =>
      rcases hadj with ⟨_, heS, hze, hwe⟩
      rcases toHypergraph_edgeSet G ▸ heS with ⟨e, heG, rfl⟩
      exact hclosed e heG z ih (Finset.mem_coe.mp hze) (Finset.mem_coe.mp hwe)
  · by_cases hxy : y = x
    · exact hxy ▸ Hypergraph.VertReachable.refl (by simp)
    · have hpair_sub : ({x, y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #(S \ {x, y}) by
        rw [card_sdiff_of_subset hpair_sub, card_pair (Ne.symm hxy)]; omega)
      rcases mem_sdiff.mp hz with ⟨hzS, hznot⟩
      have hzx : z ≠ x := fun hEq ↦ hznot (by simp [hEq])
      have hzy : z ≠ y := fun hEq ↦ hznot (by simp [hEq])
      have hxnot : x ∉ ({y, z} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hxy, hzx.symm⟩
      have heG : ({x, y, z} : Finset V) ∈ G.edges := hsub <| mem_powersetCard.mpr
        ⟨insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hzS)),
          by rw [card_insert_of_notMem hxnot, card_pair hzy.symm]⟩
      exact Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr heG)
        (Finset.mem_coe.mpr (by simp)) (Finset.mem_coe.mpr (by simp))

private lemma sum_ncard_eq_card_of_components {r : ℕ} {V : Type*} [Fintype V]
    (G : UniformHypergraph r V) (K : Finset (Set V))
    (hK : ∀ C, C ∈ K ↔ C ∈ G.toHypergraph.components) : ∑ C ∈ K, C.ncard = Fintype.card V := by
  classical
  let f : Set V → Finset V := fun C ↦ (Set.toFinite C).toFinset
  have huniv : K.biUnion f = Finset.univ := by
    ext v; simp only [mem_biUnion, mem_univ, iff_true]
    exact ⟨G.toHypergraph.componentOf v,
      (hK _).mpr (G.toHypergraph.componentOf_mem_components (by simp)),
      (Set.toFinite _).mem_toFinset.mpr (G.toHypergraph.mem_componentOf_self (by simp))⟩
  have hdisj : (K : Set (Set V)).PairwiseDisjoint f := fun C₁ hC₁ C₂ hC₂ hne ↦
    Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ Set.disjoint_left.mp
      (G.toHypergraph.pairwiseDisjoint_components ((hK _).mp hC₁) ((hK _).mp hC₂) hne)
      ((Set.toFinite C₁).mem_toFinset.mp hv₁) ((Set.toFinite C₂).mem_toFinset.mp hv₂)
  rw [sum_congr rfl fun C _ ↦ Set.ncard_eq_toFinset_card C (Set.toFinite C),
    ← card_biUnion hdisj, huniv, card_univ]

private lemma coe_subset_component_of_mem_edges {r : ℕ} {V : Type*} {G : UniformHypergraph r V}
    {e : Finset V} (he : e ∈ G.edges) {C : Set V} (hC : C ∈ G.toHypergraph.components)
    {w : V} (hwe : w ∈ e) (hwC : w ∈ C) : (e : Set V) ⊆ C :=
  G.toHypergraph.componentOf_eq_of_mem_components hC hwC ▸
    G.toHypergraph.subset_componentOf_of_mem_edgeSet
      (coe_mem_toHypergraph_edgeSet.mpr he) (Finset.mem_coe.mpr hwe)

private lemma one_le_induce_indepNum_of_mem_components {V : Type*} [Finite V]
    {G : UniformHypergraph 3 V} {C : Set V} (hC : C ∈ G.toHypergraph.components) :
    1 ≤ (G.toHypergraph.induce C).indepNum := by
  obtain ⟨w, hwC⟩ := G.toHypergraph.nonempty_of_mem_components hC
  have hwV : ({w} : Set V) ⊆ (G.toHypergraph.induce C).vertexSet := by
    simp [Hypergraph.induce_vertexSet, hwC]
  have hI : (G.toHypergraph.induce C).IsStrongIndep {w} := Hypergraph.isStrongIndep_iff.mpr
    fun e he hew ↦ by
      have hle := Set.ncard_le_ncard hew (Set.finite_singleton w)
      rw [G.isUniform_toHypergraph.ncard_eq (Hypergraph.mem_induce_edgeSet_iff.mp he).1,
        Set.ncard_singleton] at hle; omega
  simpa using (G.toHypergraph.induce C).ncard_le_indepNum_of_isStrongIndep (Set.toFinite _) hwV hI

private lemma componentOf_eq_singleton_of_isIsolated {V : Type*} {G : UniformHypergraph 3 V}
    {u : V} (hu : IsIsolated G u) : G.toHypergraph.componentOf u = {u} :=
  G.toHypergraph.componentOf_eq_of_mem_components
    ((isIsolated_iff_singleton_mem_components (H := G) (by decide)).mp hu) (Set.mem_singleton u)

private lemma componentOf_left_of_disjoint_union {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {A B : Finset V} (hdisj : Disjoint A B) (hA3 : 3 ≤ #A)
    (hedges : G.edges = A.powersetCard 3 ∪ B.powersetCard 3) {x : V} (hx : x ∈ A) :
    G.toHypergraph.componentOf x = (A : Set V) :=
  componentOf_eq_coe_of_powersetCard_three_subset hA3 (hedges ▸ subset_union_left)
    (fun _ he _ hzA hze ↦ (mem_union.mp (hedges ▸ he)).elim (fun h ↦ (mem_powersetCard.mp h).1)
      (fun h ↦ (disjoint_left.mp hdisj hzA ((mem_powersetCard.mp h).1 hze)).elim)) hx

private lemma exists_finset_components {r : ℕ} {V : Type*} [Finite V]
    (G : UniformHypergraph r V) :
    ∃ K : Finset (Set V), #K = componentCount G ∧ ∀ C, C ∈ K ↔ C ∈ G.toHypergraph.components := by
  let hfin := G.toHypergraph.finite_components (Set.toFinite _)
  exact ⟨hfin.toFinset, by rw [componentCount_def, Hypergraph.componentCount_def,
    Set.ncard_eq_toFinset_card _ hfin], fun _ ↦ hfin.mem_toFinset⟩

end ComponentHelpers

/-! ### Converse Properties of Disjoint Two-Clique `3`-Uniform Hypergraphs -/

section DisjointCompleteTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `3 ≤ a` and `3 ≤ b`, the disjoint union of `K_a^{(3)}` and `K_b^{(3)}` on `V` has `2`
connected components. -/
theorem IsDisjointCompleteTwo.componentCount_eq_two {G : UniformHypergraph 3 V} {a b : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (h : IsDisjointCompleteTwo G a b) :
    componentCount G = 2 := by
  rcases isDisjointCompleteTwo_iff.mp h with ⟨A, B, hdisj, hunion, hA, hB, hedges⟩
  have hcompA : ∀ x ∈ A, G.toHypergraph.componentOf x = (A : Set V) :=
    fun _ ↦ componentOf_left_of_disjoint_union hdisj (hA ▸ ha) hedges
  have hcompB : ∀ x ∈ B, G.toHypergraph.componentOf x = (B : Set V) :=
    fun _ ↦ componentOf_left_of_disjoint_union hdisj.symm (hB ▸ hb) (hedges.trans (union_comm _ _))
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (show 0 < #A by omega)
  obtain ⟨v₀, hv₀⟩ := card_pos.mp (show 0 < #B by omega)
  have hcomps : G.toHypergraph.components = {(A : Set V), (B : Set V)} := by
    ext C
    simp only [Hypergraph.mem_components_iff, toHypergraph_vertexSet, Set.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ (mem_union.mp (hunion ▸ mem_univ w)).imp
      (fun hwA ↦ hw.symm.trans (hcompA w hwA)) (fun hwB ↦ hw.symm.trans (hcompB w hwB)), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨u₀, hcompA u₀ hu₀⟩
    · exact ⟨v₀, hcompB v₀ hv₀⟩
  have hAB_ne : (A : Set V) ≠ (B : Set V) := fun hEq ↦
    disjoint_left.mp hdisj hu₀ (Finset.mem_coe.mp (hEq ▸ Finset.mem_coe.mpr hu₀))
  rw [componentCount_def, Hypergraph.componentCount_def, hcomps, Set.ncard_pair hAB_ne]

/-- Every `3`-uniform hypergraph on `V` that is the disjoint union of two complete `3`-graphs
satisfies `IsSubsetEdgeCover 5`. -/
theorem IsDisjointCompleteTwo.isSubsetEdgeCover_five {G : UniformHypergraph 3 V} {a b : ℕ}
    (h : IsDisjointCompleteTwo G a b) :
    IsSubsetEdgeCover 5 G := by
  rcases isDisjointCompleteTwo_iff.mp h with ⟨A, B, hdisj, hunion, -, -, hedges⟩
  rw [isSubsetEdgeCover_iff]
  intro s hs
  have hs_split : (s ∩ A) ∪ (s ∩ B) = s := by rw [← inter_union_distrib_left, hunion, inter_univ]
  have hcard_sum : #(s ∩ A) + #(s ∩ B) = 5 := by
    rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right), hs_split, hs]
  by_cases hA3 : 3 ≤ #(s ∩ A)
  · obtain ⟨f, hf_sub, hf_card⟩ := exists_subset_card_eq hA3
    exact ⟨f, hedges ▸ mem_union.mpr (Or.inl
      (mem_powersetCard.mpr ⟨hf_sub.trans inter_subset_right, hf_card⟩)),
      hf_sub.trans inter_subset_left⟩
  · obtain ⟨f, hf_sub, hf_card⟩ := exists_subset_card_eq (show 3 ≤ #(s ∩ B) by omega)
    exact ⟨f, hedges ▸ mem_union.mpr (Or.inr
      (mem_powersetCard.mpr ⟨hf_sub.trans inter_subset_right, hf_card⟩)),
      hf_sub.trans inter_subset_left⟩

/-- If `H.compl` is the disjoint union of `K_a^{(3)}` and `K_b^{(3)}`, then `complete 3 (Fin 5)`
does not embed into `H`. -/
theorem not_embeds_complete_five_of_compl_isDisjointCompleteTwo {H : UniformHypergraph 3 V}
    {a b : ℕ} (h : IsDisjointCompleteTwo H.compl a b) :
    ¬ (complete 3 (Fin 5)).Embeds H :=
  isSubsetEdgeCover_compl_iff_not_embeds_complete.mp h.isSubsetEdgeCover_five

/-- If `3 ≤ a`, `3 ≤ b`, and `H.compl` is the disjoint union of `K_a^{(3)}` and `K_b^{(3)}`, then
`1 < componentCount H.compl`. -/
theorem one_lt_compl_componentCount_of_isDisjointCompleteTwo {H : UniformHypergraph 3 V}
    {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (h : IsDisjointCompleteTwo H.compl a b) :
    1 < componentCount H.compl := by
  rw [h.componentCount_eq_two ha hb]; decide

end DisjointCompleteTwo

/-! ### Component Classification for Complements of `K_5^{(3)}`-Free `3`-Graphs -/

section ComponentsOfK5Free

variable {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}

/-- The complement `H.compl` of any `K_5^{(3)}`-free `3`-uniform hypergraph `H` on `n ≥ 6` vertices
has at most `3` connected components. -/
theorem compl_componentCount_le_three (hn : 6 ≤ Fintype.card V)
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) :
    componentCount H.compl ≤ 3 := by
  by_contra hgt
  obtain ⟨K, hKcard, hKmem⟩ := exists_finset_components H.compl
  obtain ⟨K₄, hK₄_sub, hK₄_card⟩ := exists_subset_card_eq (show 4 ≤ #K by omega)
  have hmem_comp : ∀ C : ↥K₄, C.1 ∈ H.compl.toHypergraph.components :=
    fun C ↦ (hKmem C.1).mp (hK₄_sub C.2)
  let rep : ↥K₄ → V :=
    fun C ↦ (H.compl.toHypergraph.nonempty_of_mem_components (hmem_comp C)).some
  have hrep_comp : ∀ C : ↥K₄, H.compl.toHypergraph.componentOf (rep C) = C.1 := fun C ↦
    H.compl.toHypergraph.componentOf_eq_of_mem_components (hmem_comp C)
      (H.compl.toHypergraph.nonempty_of_mem_components (hmem_comp C)).some_mem
  have hrep_inj : Function.Injective rep := fun C₁ C₂ hEq ↦
    Subtype.ext ((hrep_comp C₁).symm.trans (hEq ▸ hrep_comp C₂))
  let S₄ : Finset V := univ.image rep
  have hS₄_card : #S₄ = 4 := by
    rw [card_image_of_injective _ hrep_inj, card_univ, Fintype.card_coe, hK₄_card]
  have hdiff_pos : 0 < #(univ \ S₄) := by
    rw [card_sdiff_of_subset (subset_univ S₄), card_univ, hS₄_card]; omega
  obtain ⟨v₅, hv₅⟩ := card_pos.mp hdiff_pos
  have hv₅_not : v₅ ∉ S₄ := (mem_sdiff.mp hv₅).2
  have hcov : IsSubsetEdgeCover 5 H.compl :=
    isSubsetEdgeCover_compl_iff_not_embeds_complete.mpr hfree
  obtain ⟨f, hf_mem, hf_sub⟩ := isSubsetEdgeCover_iff.mp hcov (insert v₅ S₄)
    (by rw [card_insert_of_notMem hv₅_not, hS₄_card])
  have hf_card : #f = 3 := H.compl.edge_card f hf_mem
  have hferase_sub : f.erase v₅ ⊆ S₄ := fun x hx ↦
    (mem_insert.mp (hf_sub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  have hferase_gt : 1 < #(f.erase v₅) := by
    by_cases hv₅f : v₅ ∈ f
    · rw [card_erase_of_mem hv₅f, hf_card]; decide
    · rw [erase_eq_of_notMem hv₅f, hf_card]; decide
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hferase_gt
  rcases mem_image.mp (hferase_sub hx) with ⟨C₁, -, rfl⟩
  rcases mem_image.mp (hferase_sub hy) with ⟨C₂, -, rfl⟩
  have hreach : H.compl.toHypergraph.VertReachable (rep C₁) (rep C₂) :=
    Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr hf_mem)
      (Finset.mem_coe.mpr (mem_of_mem_erase hx)) (Finset.mem_coe.mpr (mem_of_mem_erase hy))
  have hCeq : C₁ = C₂ := Subtype.ext <| (hrep_comp C₁).symm.trans <|
    ((H.compl.toHypergraph.componentOf_eq_componentOf_iff (by simp)).mpr hreach).trans
      (hrep_comp C₂)
  exact hxy (congrArg rep hCeq)

/-- If `H` is a `K_5^{(3)}`-free `3`-uniform hypergraph on `n ≥ 6` vertices whose complement
`H.compl` has `3` connected components, then `H.compl` consists of two distinct isolated vertices
`u ≠ v` together with the complete `3`-uniform hypergraph on the remaining `n - 2` vertices
`Finset.univ \ {u, v}`. -/
theorem exists_two_isIsolated_compl_of_componentCount_eq_three (hn : 6 ≤ Fintype.card V)
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) (hc : componentCount H.compl = 3) :
    ∃ u v : V, u ≠ v ∧ IsIsolated H.compl u ∧ IsIsolated H.compl v ∧
      H.compl.edges = (Finset.univ \ {u, v}).powersetCard 3 ∧
      #(Finset.univ \ {u, v}) = Fintype.card V - 2 := by
  let G := H.compl
  have hcov : IsSubsetEdgeCover 5 G := isSubsetEdgeCover_compl_iff_not_embeds_complete.mpr hfree
  have hind_lt : G.toHypergraph.indepNum < 5 := by
    rw [G.toHypergraph_indepNum (by decide)]
    exact (H.not_embeds_complete_iff_compl_indepNum_lt (by decide)).mp hfree
  obtain ⟨K, hKcard, hKmem⟩ := exists_finset_components G
  have hK3 : #K = 3 := hKcard.trans hc
  have hind_sum : G.toHypergraph.indepNum = ∑ C ∈ K, (G.toHypergraph.induce C).indepNum := by
    rw [G.toHypergraph.indepNum_eq_sum_components_induce (Set.toFinite _)
      (G.isUniform_toHypergraph.hasNonemptyEdges (by decide))]
    exact sum_congr (by ext C; rw [hKmem]; simp) fun _ _ ↦ rfl
  have hex_big : ∃ C₁ ∈ K, 2 ≤ C₁.ncard := by
    by_contra hall; push Not at hall
    have hsum_ncard := sum_ncard_eq_card_of_components G K hKmem
    have hle3 : ∑ C ∈ K, C.ncard ≤ 3 :=
      (sum_le_sum fun C hC ↦ show C.ncard ≤ 1 by have := hall C hC; omega).trans
        (by rw [sum_const, smul_eq_mul, mul_one, hK3])
    omega
  obtain ⟨C₁, hC₁K, hC₁_big⟩ := hex_big
  have hC₁_ind : 2 ≤ (G.toHypergraph.induce C₁).indepNum :=
    G.toHypergraph.sub_one_le_induce_indepNum_of_mem_components (by decide)
      G.isUniform_toHypergraph (Set.toFinite _) ((hKmem C₁).mp hC₁K) hC₁_big
  obtain ⟨C₂, C₃, hC₂₃_ne, hKer⟩ :=
    card_eq_two.mp (show #(K.erase C₁) = 2 by rw [card_erase_of_mem hC₁K, hK3])
  have hC₂_comp : C₂ ∈ G.toHypergraph.components :=
    (hKmem C₂).mp (mem_erase.mp (hKer ▸ mem_insert_self C₂ {C₃})).2
  have hC₃_comp : C₃ ∈ G.toHypergraph.components :=
    (hKmem C₃).mp (mem_erase.mp (hKer ▸ mem_insert_of_mem (mem_singleton_self C₃))).2
  have hsum3 : G.toHypergraph.indepNum = (G.toHypergraph.induce C₁).indepNum +
      (G.toHypergraph.induce C₂).indepNum + (G.toHypergraph.induce C₃).indepNum := by
    rw [hind_sum, ← add_sum_erase _ _ hC₁K, hKer, sum_pair hC₂₃_ne, add_assoc]
  have hC₂_ind1 := one_le_induce_indepNum_of_mem_components hC₂_comp
  have hC₃_ind1 := one_le_induce_indepNum_of_mem_components hC₃_comp
  have hcard1_of_lt : ∀ D ∈ G.toHypergraph.components,
      (G.toHypergraph.induce D).indepNum < 2 → D.ncard = 1 := fun D hD hlt ↦ by
    have hpos : 1 ≤ D.ncard :=
      (Set.ncard_pos (Set.toFinite D)).mpr (G.toHypergraph.nonempty_of_mem_components hD)
    by_contra hne1
    have := G.toHypergraph.sub_one_le_induce_indepNum_of_mem_components (by decide)
      G.isUniform_toHypergraph (Set.toFinite _) hD (by omega)
    omega
  obtain ⟨u, rfl⟩ := Set.ncard_eq_one.mp (hcard1_of_lt C₂ hC₂_comp (by omega))
  obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp (hcard1_of_lt C₃ hC₃_comp (by omega))
  have huv : u ≠ v := fun hEq ↦ hC₂₃_ne (hEq ▸ rfl)
  have hu_iso : IsIsolated G u :=
    (isIsolated_iff_singleton_mem_components (H := G) (by decide)).mpr hC₂_comp
  have hv_iso : IsIsolated G v :=
    (isIsolated_iff_singleton_mem_components (H := G) (by decide)).mpr hC₃_comp
  refine ⟨u, v, huv, hu_iso, hv_iso, Subset.antisymm (fun e he ↦ ?_) (fun e he ↦ ?_),
    by rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair huv]⟩
  · refine mem_powersetCard.mpr ⟨fun x hxe ↦ mem_sdiff.mpr ⟨mem_univ x, ?_⟩, G.edge_card e he⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun hxu ↦ isIsolated_iff.mp hu_iso e he (hxu ▸ hxe),
      fun hxv ↦ isIsolated_iff.mp hv_iso e he (hxv ▸ hxe)⟩
  · rcases mem_powersetCard.mp he with ⟨he_sub, he_card⟩
    have hunot : u ∉ e := fun hu ↦ (mem_sdiff.mp (he_sub hu)).2 (by simp)
    have hvnot : v ∉ e := fun hv ↦ (mem_sdiff.mp (he_sub hv)).2 (by simp)
    have hunot_ins : u ∉ insert v e := by simp only [mem_insert, not_or]; exact ⟨huv, hunot⟩
    obtain ⟨f, hfG, hfs⟩ := isSubsetEdgeCover_iff.mp hcov (insert u (insert v e))
      (by rw [card_insert_of_notMem hunot_ins, card_insert_of_notMem hvnot, he_card])
    have hfe : f ⊆ e := fun x hxf ↦ by
      rcases mem_insert.mp (hfs hxf) with rfl | hxve
      · exact (isIsolated_iff.mp hu_iso f hfG hxf).elim
      · exact (mem_insert.mp hxve).resolve_left fun hxv ↦
          isIsolated_iff.mp hv_iso f hfG (hxv ▸ hxf)
    exact (eq_of_subset_of_card_le hfe (by rw [G.edge_card f hfG, he_card])) ▸ hfG

/-- When `6 ≤ Fintype.card V`, `H` is `K_5^{(3)}`-free, and `componentCount H.compl = 3`, the
complement `H.compl` has `(Fintype.card V - 2).choose 3` hyperedges. -/
theorem card_compl_edges_eq_choose_of_componentCount_eq_three (hn : 6 ≤ Fintype.card V)
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) (hc : componentCount H.compl = 3) :
    #H.compl.edges = (Fintype.card V - 2).choose 3 := by
  obtain ⟨_, _, -, -, -, hedges, hcard⟩ :=
    exists_two_isIsolated_compl_of_componentCount_eq_three hn hfree hc
  rw [hedges, card_powersetCard, hcard]

/-- If `H` is `K_5^{(3)}`-free, `H.compl` has `2` connected components, and `H.compl` has no
isolated vertices, then every connected component of `H.compl` has at least `3` vertices and induces
a complete `3`-uniform hypergraph in `H.compl`. -/
theorem forall_mem_components_compl_complete_of_componentCount_eq_two
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) (hc : componentCount H.compl = 2)
    (hiso : ∀ v : V, ¬ IsIsolated H.compl v) :
    ∀ C ∈ H.compl.toHypergraph.components,
      3 ≤ C.ncard ∧ ∀ e : Finset V, #e = 3 → (e : Set V) ⊆ C → e ∈ H.compl.edges := by
  let G := H.compl
  have hcov : IsSubsetEdgeCover 5 G := isSubsetEdgeCover_compl_iff_not_embeds_complete.mpr hfree
  have hncard3 : ∀ D ∈ G.toHypergraph.components, 3 ≤ D.ncard := fun D hD ↦ by
    have hpos : 1 ≤ D.ncard :=
      (Set.ncard_pos (Set.toFinite D)).mpr (G.toHypergraph.nonempty_of_mem_components hD)
    have hne1 : D.ncard ≠ 1 := fun h1 ↦ by
      obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
      exact hiso v ((isIsolated_iff_singleton_mem_components (H := G) (by decide)).mpr hD)
    exact G.toHypergraph.le_ncard_of_mem_components_of_two_le_ncard
      G.isUniform_toHypergraph (Set.toFinite _) hD (by omega)
  obtain ⟨K, hKcard, hKmem⟩ := exists_finset_components G
  intro C hC
  refine ⟨hncard3 C hC, fun e he3 heC ↦ ?_⟩
  have hCK : C ∈ K := (hKmem C).mpr hC
  obtain ⟨D, hD_mem⟩ :=
    card_eq_one.mp (show #(K.erase C) = 1 by rw [card_erase_of_mem hCK, hKcard, hc])
  have hD_er : D ∈ K.erase C := hD_mem ▸ mem_singleton_self D
  have hD : D ∈ G.toHypergraph.components := (hKmem D).mp (mem_erase.mp hD_er).2
  have hdisj : Disjoint C D :=
    G.toHypergraph.pairwiseDisjoint_components hC hD (mem_erase.mp hD_er).1.symm
  have hD3 : 3 ≤ D.ncard := hncard3 D hD
  let fD := (Set.toFinite D).toFinset
  obtain ⟨t, ht_sub, ht_card⟩ := exists_subset_card_eq
    (show 2 ≤ #fD by rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite D)]; omega)
  have htD : (t : Set V) ⊆ D := fun x hx ↦ (Set.toFinite D).mem_toFinset.mp (ht_sub hx)
  obtain ⟨f, hfG, hfet⟩ := isSubsetEdgeCover_iff.mp hcov (e ∪ t)
    (by rw [card_union_of_disjoint (Finset.disjoint_coe.mp (hdisj.mono heC htD)), he3, ht_card])
  have hf3 : #f = 3 := G.edge_card f hfG
  obtain ⟨w₀, hw₀f⟩ := card_pos.mp (show 0 < #f by omega)
  rcases mem_union.mp (hfet hw₀f) with hw₀e | hw₀t
  · have hfC := coe_subset_component_of_mem_edges hfG hC hw₀f (heC hw₀e)
    have hfe : f ⊆ e := fun x hxf ↦ (mem_union.mp (hfet hxf)).resolve_right
      fun hxt ↦ Set.disjoint_left.mp hdisj (hfC hxf) (htD hxt)
    exact (eq_of_subset_of_card_le hfe (by omega)) ▸ hfG
  · exfalso
    have hfD := coe_subset_component_of_mem_edges hfG hD hw₀f (htD hw₀t)
    have hft : f ⊆ t := fun x hxf ↦ (mem_union.mp (hfet hxf)).resolve_left
      fun hxe ↦ Set.disjoint_left.mp hdisj (heC hxe) (hfD hxf)
    have := card_le_card hft
    omega

/-- If `H` is `K_5^{(3)}`-free, `H.compl` has `2` connected components, and `H.compl` has no
isolated vertices, then `H.compl` is the disjoint union of two complete `3`-uniform hypergraphs of
orders `c₁ ≥ 3` and `c₂ ≥ 3`. -/
theorem exists_isDisjointCompleteTwo_compl_of_componentCount_eq_two
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) (hc : componentCount H.compl = 2)
    (hiso : ∀ v : V, ¬ IsIsolated H.compl v) :
    ∃ c₁ c₂ : ℕ, 3 ≤ c₁ ∧ 3 ≤ c₂ ∧ IsDisjointCompleteTwo H.compl c₁ c₂ := by
  have hall := forall_mem_components_compl_complete_of_componentCount_eq_two hfree hc hiso
  obtain ⟨K, hKcard, hKmem⟩ := exists_finset_components H.compl
  obtain ⟨C₁, C₂, hC₁₂, hKeq⟩ := card_eq_two.mp (hKcard.trans hc)
  have hC₁ : C₁ ∈ H.compl.toHypergraph.components := (hKmem C₁).mp (hKeq ▸ mem_insert_self C₁ {C₂})
  have hC₂ : C₂ ∈ H.compl.toHypergraph.components :=
    (hKmem C₂).mp (hKeq ▸ mem_insert_of_mem (mem_singleton_self C₂))
  let A : Finset V := (Set.toFinite C₁).toFinset
  let B : Finset V := (Set.toFinite C₂).toFinset
  have hA3 : 3 ≤ #A := by
    rw [← Set.ncard_eq_toFinset_card C₁ (Set.toFinite C₁)]; exact (hall C₁ hC₁).1
  have hB3 : 3 ≤ #B := by
    rw [← Set.ncard_eq_toFinset_card C₂ (Set.toFinite C₂)]; exact (hall C₂ hC₂).1
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hvA hvB ↦ Set.disjoint_left.mp
    (H.compl.toHypergraph.pairwiseDisjoint_components hC₁ hC₂ hC₁₂)
    ((Set.toFinite C₁).mem_toFinset.mp hvA) ((Set.toFinite C₂).mem_toFinset.mp hvB)
  have hunion : A ∪ B = Finset.univ := by
    ext v; simp only [A, B, mem_union, mem_univ, iff_true, Set.Finite.mem_toFinset]
    have hvK : H.compl.toHypergraph.componentOf v ∈ K :=
      (hKmem _).mpr (H.compl.toHypergraph.componentOf_mem_components (by simp))
    rw [hKeq, mem_insert, mem_singleton] at hvK
    have hv_self := H.compl.toHypergraph.mem_componentOf_self (u := v) (by simp)
    rcases hvK with hEq | hEq
    · exact Or.inl (hEq ▸ hv_self)
    · exact Or.inr (hEq ▸ hv_self)
  have hedges : H.compl.edges = A.powersetCard 3 ∪ B.powersetCard 3 := by
    refine Subset.antisymm (fun e he ↦ ?_) (fun e he ↦ ?_)
    · have he3 : #e = 3 := H.compl.edge_card e he
      obtain ⟨w₀, hw₀e⟩ := card_pos.mp (show 0 < #e by omega)
      refine mem_union.mpr ((mem_union.mp (hunion ▸ mem_univ w₀)).imp (fun hw₀A ↦ ?_) fun hw₀B ↦ ?_)
      · have heC₁ := coe_subset_component_of_mem_edges he hC₁ hw₀e
          ((Set.toFinite C₁).mem_toFinset.mp hw₀A)
        exact mem_powersetCard.mpr ⟨fun _ hx ↦ (Set.toFinite C₁).mem_toFinset.mpr (heC₁ hx), he3⟩
      · have heC₂ := coe_subset_component_of_mem_edges he hC₂ hw₀e
          ((Set.toFinite C₂).mem_toFinset.mp hw₀B)
        exact mem_powersetCard.mpr ⟨fun _ hx ↦ (Set.toFinite C₂).mem_toFinset.mpr (heC₂ hx), he3⟩
    · refine (mem_union.mp he).elim (fun heA ↦ ?_) (fun heB ↦ ?_)
      · exact (hall C₁ hC₁).2 e (mem_powersetCard.mp heA).2
          fun _ hx ↦ (Set.toFinite C₁).mem_toFinset.mp ((mem_powersetCard.mp heA).1 hx)
      · exact (hall C₂ hC₂).2 e (mem_powersetCard.mp heB).2
          fun _ hx ↦ (Set.toFinite C₂).mem_toFinset.mp ((mem_powersetCard.mp heB).1 hx)
  exact ⟨#A, #B, hA3, hB3, isDisjointCompleteTwo_iff.mpr ⟨A, B, hdisj, hunion, rfl, rfl, hedges⟩⟩

/-- If `H` is `K_5^{(3)}`-free, `H.compl` has `2` connected components, and `u : V` is isolated in
`H.compl`, then the connected components of `H.compl` are `{u}` and `{x : V | x ≠ u}`, and
`eraseVertex H u` is `K_4^{(3)}`-free. -/
theorem not_embeds_complete_four_eraseVertex_of_componentCount_eq_two {u : V}
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) (hc : componentCount H.compl = 2)
    (hiso : IsIsolated H.compl u) :
    H.compl.toHypergraph.components = {{u}, {x : V | x ≠ u}} ∧
      ¬ (complete 3 (Fin 4)).Embeds (eraseVertex H u) := by
  refine ⟨?_, not_embeds_complete_eraseVertex_of_compl_isIsolated hiso hfree⟩
  have hu_comp : ({u} : Set V) ∈ H.compl.toHypergraph.components :=
    (isIsolated_iff_singleton_mem_components (H := H.compl) (by decide)).mp hiso
  obtain ⟨K, hKcard, hKmem⟩ := exists_finset_components H.compl
  have huK : ({u} : Set V) ∈ K := (hKmem _).mpr hu_comp
  obtain ⟨D, hD_eq⟩ :=
    card_eq_one.mp (show #(K.erase {u}) = 1 by rw [card_erase_of_mem huK, hKcard, hc])
  have hD_er : D ∈ K.erase {u} := hD_eq ▸ mem_singleton_self D
  have hdisj : Disjoint ({u} : Set V) D := H.compl.toHypergraph.pairwiseDisjoint_components
    hu_comp ((hKmem _).mp (mem_erase.mp hD_er).2) (mem_erase.mp hD_er).1.symm
  have hcomps_pair : H.compl.toHypergraph.components = {{u}, D} := by
    ext C; rw [← hKmem C, ← insert_erase huK, hD_eq]; simp
  have hD_set : D = {x : V | x ≠ u} := by
    ext x; rw [Set.mem_ofPred_eq]
    refine ⟨fun hxD hxu ↦ Set.disjoint_left.mp hdisj (Set.mem_singleton_iff.mpr hxu) hxD,
      fun hxu ↦ ?_⟩
    have hx_sUnion : x ∈ ⋃₀ H.compl.toHypergraph.components :=
      H.compl.toHypergraph.sUnion_components ▸ by simp
    rw [hcomps_pair, Set.sUnion_insert, Set.sUnion_singleton] at hx_sUnion
    exact hx_sUnion.resolve_left fun hxu' ↦ hxu (Set.mem_singleton_iff.mp hxu')
  rw [hcomps_pair, hD_set]

end ComponentsOfK5Free

/-! ### Extremal Edge Bounds and Uniqueness for Disconnected Complements -/

section MaxEdgesDisconnectedCompl

private lemma six_mul_choose_three (a : ℕ) :
    6 * a.choose 3 = a * (a - 1) * (a - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose a 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, show (3 : ℕ).factorial = 6 by decide] at h
  linarith

private lemma two_mul_choose_two (a : ℕ) :
    2 * a.choose 2 = a * (a - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose a 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    show (2 : ℕ).factorial = 2 by decide] at h
  linarith

private lemma cast_choose_two {N : ℕ} (hN : 1 ≤ N) :
    (N.choose 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hnat : ((2 * N.choose 2 : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) :=
    by exact_mod_cast two_mul_choose_two N
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hN, Nat.cast_one] at hnat
  linarith

private lemma cast_choose_three {N : ℕ} (hN : 2 ≤ N) :
    (N.choose 3 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
  have hnat : ((6 * N.choose 3 : ℕ) : ℝ) = ((N * (N - 1) * (N - 2) : ℕ) : ℝ) :=
    by exact_mod_cast six_mul_choose_three N
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ N by omega),
    Nat.cast_sub hN, Nat.cast_one] at hnat
  linarith

private lemma cast_odd_edge_bound {m : ℕ} (hm : 1 ≤ m) :
    ((m ^ 3 + m * (m - 1) / 2 : ℕ) : ℝ) = (m : ℝ) ^ 3 + (m : ℝ) ^ 2 / 2 - (m : ℝ) / 2 := by
  have heven : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
  have hnat : ((2 * (m * (m - 1) / 2) : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) :=
    by exact_mod_cast heven
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm, Nat.cast_one] at hnat
  push_cast; linarith [show (m : ℝ) * ((m : ℝ) - 1) = (m : ℝ) ^ 2 - (m : ℝ) by ring]

private lemma choose_three_two_mul {m : ℕ} (hm : 3 ≤ m) :
    (2 * m).choose 3 = 2 * m.choose 3 + m ^ 2 * (m - 1) := by
  refine (Nat.cast_inj (R := ℝ)).mp ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
    cast_choose_three (by omega), cast_choose_three (by omega)]
  push_cast; ring

private lemma choose_three_two_mul_add_one {m : ℕ} (hm : 3 ≤ m) :
    (2 * m + 1).choose 3 = (m.choose 3 + (m + 1).choose 3) + (m ^ 3 + m * (m - 1) / 2) := by
  refine (Nat.cast_inj (R := ℝ)).mp ?_
  rw [Nat.cast_add, Nat.cast_add, cast_odd_edge_bound (by omega), cast_choose_three (by omega),
    cast_choose_three (by omega), cast_choose_three (by omega)]
  push_cast; ring

private lemma two_mul_choose_three_lt_choose_sub_two {m : ℕ} (hm : 3 ≤ m) :
    2 * m.choose 3 < (2 * m - 2).choose 3 := by
  refine (Nat.cast_lt (α := ℝ)).mp ?_
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_mul, cast_choose_three (by omega), cast_choose_three (by omega),
    Nat.cast_sub (by omega : 2 ≤ 2 * m)]
  push_cast
  have hpos : 0 < ((m : ℝ) - 1) * ((m : ℝ) - 2) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  linarith [show (2 * (m : ℝ) - 2) * (2 * (m : ℝ) - 2 - 1) * (2 * (m : ℝ) - 2 - 2) / 6 -
    2 * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) = ((m : ℝ) - 1) * ((m : ℝ) - 2) ^ 2 by ring]

private lemma choose_add_choose_lt_choose_two_mul_sub_one {m : ℕ} (hm : 3 ≤ m) :
    m.choose 3 + (m + 1).choose 3 < (2 * m - 1).choose 3 := by
  refine (Nat.cast_lt (α := ℝ)).mp ?_
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_add, cast_choose_three (by omega), cast_choose_three (by omega),
    cast_choose_three (by omega), Nat.cast_sub (by omega : 1 ≤ 2 * m)]
  push_cast
  have hpos : 0 < ((m : ℝ) - 1) * ((m : ℝ) - 2) * (2 * (m : ℝ) - 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith [show (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 1 - 1) * (2 * (m : ℝ) - 1 - 2) / 6 -
    ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 +
      ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) * ((m : ℝ) + 1 - 2) / 6) =
      ((m : ℝ) - 1) * ((m : ℝ) - 2) * (2 * (m : ℝ) - 1) / 2 by ring]

private lemma choose_add_choose_lt_sub_add {x y : ℕ} (hxy : x ≤ y) :
    ∀ (d : ℕ), 1 ≤ d → 3 ≤ x - d → x.choose 3 + y.choose 3 < (x - d).choose 3 + (y + d).choose 3
  | 0, hd, _ => by omega
  | 1, _, hx => choose_add_choose_lt_of_le (by decide) (by omega) hxy
  | d + 2, _, hx => by
    have hih := choose_add_choose_lt_sub_add hxy (d + 1) (by omega) (by omega)
    have hstep := choose_add_choose_lt_of_le (r := 3) (a := x - (d + 1)) (b := y + (d + 1))
      (by decide) (by omega) (by omega)
    rw [show x - (d + 1) - 1 = x - (d + 2) by omega,
      show y + (d + 1) + 1 = y + (d + 2) by omega] at hstep
    exact hih.trans hstep

private lemma two_mul_choose_three_lt_of_add_eq_two_mul {m c₁ c₂ : ℕ}
    (hc₁ : 3 ≤ c₁) (hc₂ : 3 ≤ c₂) (hsum : c₁ + c₂ = 2 * m) (hne : c₁ ≠ m) :
    2 * m.choose 3 < c₁.choose 3 + c₂.choose 3 := by
  rw [two_mul]
  by_cases hlt : c₁ < m
  · have hd : 1 ≤ m - c₁ ∧ 3 ≤ m - (m - c₁) := by omega
    rw [show c₁ = m - (m - c₁) by omega, show c₂ = m + (m - c₁) by omega]
    exact choose_add_choose_lt_sub_add le_rfl (m - c₁) hd.1 hd.2
  · have hd : 1 ≤ m - c₂ ∧ 3 ≤ m - (m - c₂) := by omega
    rw [add_comm (c₁.choose 3) (c₂.choose 3), show c₂ = m - (m - c₂) by omega,
      show c₁ = m + (m - c₂) by omega]
    exact choose_add_choose_lt_sub_add le_rfl (m - c₂) hd.1 hd.2

private lemma choose_add_choose_lt_of_add_eq_two_mul_add_one {m c₁ c₂ : ℕ}
    (hc₁ : 3 ≤ c₁) (hc₂ : 3 ≤ c₂) (hsum : c₁ + c₂ = 2 * m + 1)
    (hnot : ¬ ((c₁ = m ∧ c₂ = m + 1) ∨ (c₁ = m + 1 ∧ c₂ = m))) :
    m.choose 3 + (m + 1).choose 3 < c₁.choose 3 + c₂.choose 3 := by
  by_cases hle : c₁ ≤ c₂
  · have hd : 1 ≤ m - c₁ ∧ 3 ≤ m - (m - c₁) := by omega
    rw [show c₁ = m - (m - c₁) by omega, show c₂ = m + 1 + (m - c₁) by omega]
    exact choose_add_choose_lt_sub_add (Nat.le_succ m) (m - c₁) hd.1 hd.2
  · have hd : 1 ≤ m - c₂ ∧ 3 ≤ m - (m - c₂) := by omega
    rw [add_comm (c₁.choose 3) (c₂.choose 3), show c₂ = m - (m - c₂) by omega,
      show c₁ = m + 1 + (m - c₂) by omega]
    exact choose_add_choose_lt_sub_add (Nat.le_succ m) (m - c₂) hd.1 hd.2

private lemma card_edges_le_choose_add_singleTuranNumber_of_compl_isIsolated
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {u : V}
    (hiso : IsIsolated H.compl u) (hfree : ¬ (complete 3 (Fin 5)).Embeds H) :
    #H.edges ≤ (Fintype.card V - 1).choose 2 +
      singleTuranNumber (complete 3 (Fin 4)) (Fintype.card V - 1) := by
  have hfree4 := not_embeds_complete_eraseVertex_of_compl_isIsolated hiso hfree
  have hsub : Fintype.card {x : V // x ≠ u} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ u), card_univ]
  rw [card_edges_eq_degree_add_card_edges_eraseVertex H u]
  exact Nat.add_le_add (degree_le_choose H u)
    (hsub ▸ card_edges_le_singleTuranNumber_of_fintype hfree4)

private lemma card_edges_le_deCaen_cubic_of_compl_isIsolated
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {N : ℕ}
    (hN : Fintype.card V - 1 = N) (hN4 : 4 ≤ N) {u : V}
    (hiso : IsIsolated H.compl u) (hfree : ¬ (complete 3 (Fin 5)).Embeds H) :
    (#H.edges : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) + 3) / 9 := by
  have hle : (#H.edges : ℝ) ≤
      (N.choose 2 : ℝ) + (singleTuranNumber (complete 3 (Fin 4)) N : ℝ) := by
    exact_mod_cast (hN ▸ card_edges_le_choose_add_singleTuranNumber_of_compl_isIsolated hiso hfree)
  have hdeCaen : (singleTuranNumber (complete 3 (Fin 4)) N : ℝ) ≤
      (1 - ((N : ℝ) - 4 + 1) / ((N : ℝ) - 3 + 1) * (1 / ((3 : ℕ) : ℝ))) * (N.choose 3 : ℝ) :=
    singleTuranNumber_complete_le_deCaen (r := 3) (k := 4) (n := N)
      (by decide) (by decide) hN4
  rw [Nat.cast_ofNat] at hdeCaen
  have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have halg : (N.choose 2 : ℝ) +
      (1 - ((N : ℝ) - 4 + 1) / ((N : ℝ) - 3 + 1) * (1 / 3)) * (N.choose 3 : ℝ) =
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) + 3) / 9 := by
    rw [cast_choose_two (by omega), cast_choose_three (by omega)]
    field_simp [show (N : ℝ) - 3 + 1 ≠ 0 by linarith]; ring
  linarith

private lemma card_edges_lt_of_compl_isIsolated_even {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {m : ℕ} (hm : 3 ≤ m) (heven : Fintype.card V = 2 * m)
    {u : V} (hiso : IsIsolated H.compl u) (hfree : ¬ (complete 3 (Fin 5)).Embeds H) :
    #H.edges < m ^ 2 * (m - 1) := by
  have hcub := card_edges_le_deCaen_cubic_of_compl_isIsolated (N := 2 * m - 1)
    (by omega) (by omega) hiso hfree
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcub
  have hgap : (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 1 - 1) * (2 * (m : ℝ) - 1 + 3) / 9 =
      (m : ℝ) ^ 2 * ((m : ℝ) - 1) - ((m : ℝ) - 1) * ((m : ℝ) - 2) ^ 2 / 9 := by ring
  have hpos : 0 < ((m : ℝ) - 1) * ((m : ℝ) - 2) ^ 2 / 9 :=
    div_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (by norm_num)
  refine (Nat.cast_lt (α := ℝ)).mp ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  linarith

private lemma card_edges_lt_of_compl_isIsolated_odd {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {m : ℕ} (hm : 3 ≤ m) (hodd : Fintype.card V = 2 * m + 1)
    {u : V} (hiso : IsIsolated H.compl u) (hfree : ¬ (complete 3 (Fin 5)).Embeds H) :
    #H.edges < m ^ 3 + m * (m - 1) / 2 := by
  rcases eq_or_lt_of_le hm with rfl | hm4
  · have hle := card_edges_le_choose_add_singleTuranNumber_of_compl_isIsolated hiso hfree
    rw [show Fintype.card V - 1 = 6 by omega, singleTuranNumber_complete_three_four_six] at hle
    have : (6 : ℕ).choose 2 = 15 := by decide
    omega
  · have hcub := card_edges_le_deCaen_cubic_of_compl_isIsolated (N := 2 * m)
      (by omega) (by omega) hiso hfree
    have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcub
    have hgap : 2 * (m : ℝ) * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) / 9 =
        ((m : ℝ) ^ 3 + (m : ℝ) ^ 2 / 2 - (m : ℝ) / 2) -
          (m : ℝ) * (2 * (m : ℝ) - 1) * ((m : ℝ) - 3) / 18 := by ring
    have hpos : 0 < (m : ℝ) * (2 * (m : ℝ) - 1) * ((m : ℝ) - 3) / 18 :=
      div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)
    refine (Nat.cast_lt (α := ℝ)).mp ?_
    rw [cast_odd_edge_bound (by omega)]
    linarith

private lemma lt_card_compl_edges_or_isDisjointCompleteTwo_of_even
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {m : ℕ}
    (hn : 6 ≤ Fintype.card V) (heven : Fintype.card V = 2 * m)
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) (hcomp : 1 < componentCount H.compl) :
    2 * m.choose 3 < #H.compl.edges ∨ IsDisjointCompleteTwo H.compl m m := by
  have hm : 3 ≤ m := by omega
  have hle3 := compl_componentCount_le_three hn hfree
  rcases (show componentCount H.compl = 3 ∨ componentCount H.compl = 2 by omega) with hc3 | hc2
  · exact Or.inl (by
      rw [card_compl_edges_eq_choose_of_componentCount_eq_three hn hfree hc3, heven]
      exact two_mul_choose_three_lt_choose_sub_two hm)
  · by_cases hex_iso : ∃ u : V, IsIsolated H.compl u
    · left; rcases hex_iso with ⟨u, hu⟩
      have hlt := card_edges_lt_of_compl_isIsolated_even hm heven hu hfree
      have hsum := H.card_edges_add_card_edges_compl
      rw [heven, choose_three_two_mul hm] at hsum; omega
    · push Not at hex_iso
      obtain ⟨c₁, c₂, hc₁, hc₂, hdisj⟩ :=
        exists_isDisjointCompleteTwo_compl_of_componentCount_eq_two hfree hc2 hex_iso
      have hadd : c₁ + c₂ = 2 * m := hdisj.add_eq_card.trans heven
      by_cases hc₁m : c₁ = m
      · right
        have hc₂m : c₂ = m := by omega
        rwa [hc₁m, hc₂m] at hdisj
      · exact Or.inl (hdisj.card_edges (by decide) ▸
          two_mul_choose_three_lt_of_add_eq_two_mul hc₁ hc₂ hadd hc₁m)

private lemma lt_card_compl_edges_or_isDisjointCompleteTwo_of_odd
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {m : ℕ}
    (hn : 6 ≤ Fintype.card V) (hodd : Fintype.card V = 2 * m + 1)
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) (hcomp : 1 < componentCount H.compl) :
    m.choose 3 + (m + 1).choose 3 < #H.compl.edges ∨
      IsDisjointCompleteTwo H.compl m (m + 1) := by
  have hm : 3 ≤ m := by omega
  have hle3 := compl_componentCount_le_three hn hfree
  rcases (show componentCount H.compl = 3 ∨ componentCount H.compl = 2 by omega) with hc3 | hc2
  · exact Or.inl (by
      rw [card_compl_edges_eq_choose_of_componentCount_eq_three hn hfree hc3, hodd,
        show 2 * m + 1 - 2 = 2 * m - 1 by omega]
      exact choose_add_choose_lt_choose_two_mul_sub_one hm)
  · by_cases hex_iso : ∃ u : V, IsIsolated H.compl u
    · left; rcases hex_iso with ⟨u, hu⟩
      have hlt := card_edges_lt_of_compl_isIsolated_odd hm hodd hu hfree
      have hsum := H.card_edges_add_card_edges_compl
      rw [hodd, choose_three_two_mul_add_one hm] at hsum; omega
    · push Not at hex_iso
      obtain ⟨c₁, c₂, hc₁, hc₂, hdisj⟩ :=
        exists_isDisjointCompleteTwo_compl_of_componentCount_eq_two hfree hc2 hex_iso
      have hadd : c₁ + c₂ = 2 * m + 1 := hdisj.add_eq_card.trans hodd
      by_cases hbal : (c₁ = m ∧ c₂ = m + 1) ∨ (c₁ = m + 1 ∧ c₂ = m)
      · right
        rcases hbal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdisj
        · exact hdisj.symm
      · exact Or.inl (hdisj.card_edges (by decide) ▸
          choose_add_choose_lt_of_add_eq_two_mul_add_one hc₁ hc₂ hadd hbal)

variable {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {m : ℕ}

/-- For a `K_5^{(3)}`-free `3`-uniform hypergraph `H` on `2 * m ≥ 6` vertices with
`1 < componentCount H.compl`, `2 * m.choose 3 ≤ #H.compl.edges`. -/
theorem two_mul_choose_le_card_compl_edges_of_even (hn : 6 ≤ Fintype.card V)
    (heven : Fintype.card V = 2 * m) (hfree : ¬ (complete 3 (Fin 5)).Embeds H)
    (hcomp : 1 < componentCount H.compl) : 2 * m.choose 3 ≤ #H.compl.edges :=
  (lt_card_compl_edges_or_isDisjointCompleteTwo_of_even hn heven hfree hcomp).elim le_of_lt
    fun hdisj ↦ by rw [hdisj.card_edges (by decide), two_mul]

/-- For a `K_5^{(3)}`-free `3`-uniform hypergraph `H` on `2 * m ≥ 6` vertices with
`1 < componentCount H.compl`, `#H.edges ≤ m ^ 2 * (m - 1)`. -/
theorem card_edges_le_of_even (hn : 6 ≤ Fintype.card V) (heven : Fintype.card V = 2 * m)
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) (hcomp : 1 < componentCount H.compl) :
    #H.edges ≤ m ^ 2 * (m - 1) := by
  have hcompl := two_mul_choose_le_card_compl_edges_of_even hn heven hfree hcomp
  have hsum := H.card_edges_add_card_edges_compl
  rw [heven, choose_three_two_mul (by omega)] at hsum; omega

/-- For a `K_5^{(3)}`-free `3`-uniform hypergraph `H` on `2 * m ≥ 6` vertices with
`1 < componentCount H.compl`, `#H.compl.edges = 2 * m.choose 3` holds if and only if `H.compl` is
the disjoint union of two copies of `K_m^{(3)}`. -/
theorem card_compl_edges_eq_two_mul_choose_iff_of_even (hn : 6 ≤ Fintype.card V)
    (heven : Fintype.card V = 2 * m) (hfree : ¬ (complete 3 (Fin 5)).Embeds H)
    (hcomp : 1 < componentCount H.compl) :
    #H.compl.edges = 2 * m.choose 3 ↔ IsDisjointCompleteTwo H.compl m m := by
  refine ⟨fun hEq ↦ ?_, fun hdisj ↦ by rw [hdisj.card_edges (by decide), two_mul]⟩
  exact (lt_card_compl_edges_or_isDisjointCompleteTwo_of_even hn heven hfree hcomp).resolve_left
    (by omega)

/-- For a `K_5^{(3)}`-free `3`-uniform hypergraph `H` on `2 * m ≥ 6` vertices with
`1 < componentCount H.compl`, `#H.edges = m ^ 2 * (m - 1)` holds if and only if `H.compl` is the
disjoint union of two copies of `K_m^{(3)}`. -/
theorem card_edges_eq_iff_isDisjointCompleteTwo_of_even (hn : 6 ≤ Fintype.card V)
    (heven : Fintype.card V = 2 * m) (hfree : ¬ (complete 3 (Fin 5)).Embeds H)
    (hcomp : 1 < componentCount H.compl) :
    #H.edges = m ^ 2 * (m - 1) ↔ IsDisjointCompleteTwo H.compl m m := by
  have hsum := H.card_edges_add_card_edges_compl
  rw [heven, choose_three_two_mul (by omega)] at hsum
  rw [← card_compl_edges_eq_two_mul_choose_iff_of_even hn heven hfree hcomp]; omega

/-- For a `K_5^{(3)}`-free `3`-uniform hypergraph `H` on `2 * m + 1 ≥ 6` vertices with
`1 < componentCount H.compl`, `m.choose 3 + (m + 1).choose 3 ≤ #H.compl.edges`. -/
theorem choose_add_choose_le_card_compl_edges_of_odd (hn : 6 ≤ Fintype.card V)
    (hodd : Fintype.card V = 2 * m + 1) (hfree : ¬ (complete 3 (Fin 5)).Embeds H)
    (hcomp : 1 < componentCount H.compl) : m.choose 3 + (m + 1).choose 3 ≤ #H.compl.edges :=
  (lt_card_compl_edges_or_isDisjointCompleteTwo_of_odd hn hodd hfree hcomp).elim le_of_lt
    fun hdisj ↦ by rw [hdisj.card_edges (by decide)]

/-- For a `K_5^{(3)}`-free `3`-uniform hypergraph `H` on `2 * m + 1 ≥ 6` vertices with
`1 < componentCount H.compl`, `#H.edges ≤ m ^ 3 + m * (m - 1) / 2`. -/
theorem card_edges_le_of_odd (hn : 6 ≤ Fintype.card V) (hodd : Fintype.card V = 2 * m + 1)
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) (hcomp : 1 < componentCount H.compl) :
    #H.edges ≤ m ^ 3 + m * (m - 1) / 2 := by
  have hcompl := choose_add_choose_le_card_compl_edges_of_odd hn hodd hfree hcomp
  have hsum := H.card_edges_add_card_edges_compl
  rw [hodd, choose_three_two_mul_add_one (by omega)] at hsum; omega

/-- Real-valued form of `card_edges_le_of_odd`: for a `K_5^{(3)}`-free `3`-uniform hypergraph `H` on
`2 * m + 1 ≥ 6` vertices with `1 < componentCount H.compl`,
`(#H.edges : ℝ) ≤ (m : ℝ) ^ 3 + (m : ℝ) ^ 2 / 2 - (m : ℝ) / 2`. -/
theorem card_edges_le_of_odd_real (hn : 6 ≤ Fintype.card V) (hodd : Fintype.card V = 2 * m + 1)
    (hfree : ¬ (complete 3 (Fin 5)).Embeds H) (hcomp : 1 < componentCount H.compl) :
    (#H.edges : ℝ) ≤ (m : ℝ) ^ 3 + (m : ℝ) ^ 2 / 2 - (m : ℝ) / 2 := by
  rw [← cast_odd_edge_bound (by omega)]
  exact_mod_cast card_edges_le_of_odd hn hodd hfree hcomp

/-- For a `K_5^{(3)}`-free `3`-uniform hypergraph `H` on `2 * m + 1 ≥ 6` vertices with
`1 < componentCount H.compl`, `#H.compl.edges = m.choose 3 + (m + 1).choose 3` holds if and only if
`H.compl` is the disjoint union of `K_m^{(3)}` and `K_{m + 1}^{(3)}`. -/
theorem card_compl_edges_eq_choose_add_choose_iff_of_odd (hn : 6 ≤ Fintype.card V)
    (hodd : Fintype.card V = 2 * m + 1) (hfree : ¬ (complete 3 (Fin 5)).Embeds H)
    (hcomp : 1 < componentCount H.compl) :
    #H.compl.edges = m.choose 3 + (m + 1).choose 3 ↔
      IsDisjointCompleteTwo H.compl m (m + 1) := by
  refine ⟨fun hEq ↦ ?_, fun hdisj ↦ hdisj.card_edges (by decide)⟩
  exact (lt_card_compl_edges_or_isDisjointCompleteTwo_of_odd hn hodd hfree hcomp).resolve_left
    (by omega)

/-- For a `K_5^{(3)}`-free `3`-uniform hypergraph `H` on `2 * m + 1 ≥ 6` vertices with
`1 < componentCount H.compl`, `#H.edges = m ^ 3 + m * (m - 1) / 2` holds if and only if `H.compl` is
the disjoint union of `K_m^{(3)}` and `K_{m + 1}^{(3)}`. -/
theorem card_edges_eq_iff_isDisjointCompleteTwo_of_odd (hn : 6 ≤ Fintype.card V)
    (hodd : Fintype.card V = 2 * m + 1) (hfree : ¬ (complete 3 (Fin 5)).Embeds H)
    (hcomp : 1 < componentCount H.compl) :
    #H.edges = m ^ 3 + m * (m - 1) / 2 ↔ IsDisjointCompleteTwo H.compl m (m + 1) := by
  have hsum := H.card_edges_add_card_edges_compl
  rw [hodd, choose_three_two_mul_add_one (by omega)] at hsum
  rw [← card_compl_edges_eq_choose_add_choose_iff_of_odd hn hodd hfree hcomp]; omega

/-- Real-valued form of `card_edges_eq_iff_isDisjointCompleteTwo_of_odd`: for a `K_5^{(3)}`-free
`3`-uniform hypergraph `H` on `2 * m + 1 ≥ 6` vertices with `1 < componentCount H.compl`,
`(#H.edges : ℝ) = (m : ℝ) ^ 3 + (m : ℝ) ^ 2 / 2 - (m : ℝ) / 2` holds if and only if `H.compl` is
the disjoint union of `K_m^{(3)}` and `K_{m + 1}^{(3)}`. -/
theorem card_edges_eq_iff_isDisjointCompleteTwo_of_odd_real (hn : 6 ≤ Fintype.card V)
    (hodd : Fintype.card V = 2 * m + 1) (hfree : ¬ (complete 3 (Fin 5)).Embeds H)
    (hcomp : 1 < componentCount H.compl) :
    (#H.edges : ℝ) = (m : ℝ) ^ 3 + (m : ℝ) ^ 2 / 2 - (m : ℝ) / 2 ↔
      IsDisjointCompleteTwo H.compl m (m + 1) := by
  rw [← cast_odd_edge_bound (by omega), Nat.cast_inj]
  exact card_edges_eq_iff_isDisjointCompleteTwo_of_odd hn hodd hfree hcomp

end MaxEdgesDisconnectedCompl

/-! ### Exact Solution for `T(n, K_5^{(3)}; m)` with `n ≥ 6` and `m ≥ 2` -/

section DualTuranCompSolution

private lemma exists_isDisjointCompleteTwo_fin_eq {n a b : ℕ} (h : a + b = n) :
    ∃ G : UniformHypergraph 3 (Fin n), IsDisjointCompleteTwo G a b := by
  subst h
  let A : Finset (Fin (a + b)) := univ.filter (fun i : Fin (a + b) ↦ i.1 < a)
  let B : Finset (Fin (a + b)) := univ.filter (fun i : Fin (a + b) ↦ a ≤ i.1)
  have hdisj : Disjoint A B := disjoint_left.mpr fun _ hiA hiB ↦ by
    have := (mem_filter.mp hiA).2; have := (mem_filter.mp hiB).2; omega
  have hunion : A ∪ B = Finset.univ := by
    ext i; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hA : #A = a := by
    have heq : A = (range a).attach.image (fun x ↦ ⟨x.1, by have := mem_range.mp x.2; omega⟩) := by
      ext i
      simp only [A, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
        mem_range, Fin.ext_iff]
      exact ⟨fun hi ↦ ⟨i.1, hi, rfl⟩, fun ⟨k, hk, hki⟩ ↦ hki ▸ hk⟩
    rw [heq, card_image_of_injective _ (fun x y h ↦ Subtype.ext (Fin.ext_iff.mp h)),
      card_attach, card_range]
  have hB : #B = b := by
    have hcard := card_union_of_disjoint hdisj
    rw [hunion, card_univ, Fintype.card_fin, hA] at hcard; omega
  exact ⟨⟨A.powersetCard 3 ∪ B.powersetCard 3, fun _ he ↦
    (mem_union.mp he).elim (fun h ↦ (mem_powersetCard.mp h).2)
      (fun h ↦ (mem_powersetCard.mp h).2)⟩,
    isDisjointCompleteTwo_iff.mpr ⟨A, B, hdisj, hunion, hA, hB, rfl⟩⟩

private lemma dualTuranComp_eq_of_witness {n m c : ℕ} {G₁ : UniformHypergraph 3 (Fin n)}
    (hcomp : componentCount G₁ = m) (hcov : IsSubsetEdgeCover 5 G₁) (hcard : #G₁.edges = c)
    (hle : ∀ G : UniformHypergraph 3 (Fin n),
      componentCount G = m → IsSubsetEdgeCover 5 G → c ≤ #G.edges) :
    dualTuranComp 3 n 5 m = c := by
  refine le_antisymm ?_ ?_
  · have h := dualTuranComp_le_card_edges hcomp hcov
    rwa [Fintype.card_fin, hcard] at h
  · obtain ⟨G, hGc, hGcov, hGcard⟩ := exists_card_edges_eq_dualTuranComp ⟨G₁, hcomp, hcov⟩
    exact hGcard ▸ hle G hGc hGcov

/-- For every `m ≥ 3`, `dualTuranComp 3 (2 * m) 5 2 = 2 * m.choose 3`. -/
theorem dualTuranComp_three_five_two_even {m : ℕ} (hm : 3 ≤ m) :
    dualTuranComp 3 (2 * m) 5 2 = 2 * m.choose 3 := by
  obtain ⟨G₁, hG₁⟩ := exists_isDisjointCompleteTwo_fin_eq (n := 2 * m) (a := m) (b := m) (by omega)
  refine dualTuranComp_eq_of_witness (hG₁.componentCount_eq_two hm hm) hG₁.isSubsetEdgeCover_five
    ((hG₁.card_edges (by decide)).trans (two_mul _).symm) fun G hGc hGcov ↦ ?_
  rw [← UniformHypergraph.compl_compl G]
  exact two_mul_choose_le_card_compl_edges_of_even (H := G.compl) (by rw [Fintype.card_fin]; omega)
    (Fintype.card_fin _) (isSubsetEdgeCover_iff_not_embeds_complete_compl.mp hGcov)
    (by rw [UniformHypergraph.compl_compl, hGc]; decide)

/-- For every `m ≥ 3`, `dualTuranComp 3 (2 * m + 1) 5 2 = m.choose 3 + (m + 1).choose 3`. -/
theorem dualTuranComp_three_five_two_odd {m : ℕ} (hm : 3 ≤ m) :
    dualTuranComp 3 (2 * m + 1) 5 2 = m.choose 3 + (m + 1).choose 3 := by
  obtain ⟨G₁, hG₁⟩ := exists_isDisjointCompleteTwo_fin_eq (n := 2 * m + 1) (a := m) (b := m + 1)
    (by omega)
  refine dualTuranComp_eq_of_witness (hG₁.componentCount_eq_two hm (by omega))
    hG₁.isSubsetEdgeCover_five (hG₁.card_edges (by decide)) fun G hGc hGcov ↦ ?_
  rw [← UniformHypergraph.compl_compl G]
  exact choose_add_choose_le_card_compl_edges_of_odd (H := G.compl)
    (by rw [Fintype.card_fin]; omega) (Fintype.card_fin _)
    (isSubsetEdgeCover_iff_not_embeds_complete_compl.mp hGcov)
    (by rw [UniformHypergraph.compl_compl, hGc]; decide)

/-- For every `n ≥ 6`, `dualTuranComp 3 n 5 3 = (n - 2).choose 3`. -/
theorem dualTuranComp_three_five_three {n : ℕ} (hn : 6 ≤ n) :
    dualTuranComp 3 n 5 3 = (n - 2).choose 3 := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let v₀ : Fin n := ⟨1, by omega⟩
  have huv : u₀ ≠ v₀ := fun h ↦ by simp [u₀, v₀, Fin.ext_iff] at h
  let S : Finset (Fin n) := Finset.univ \ {u₀, v₀}
  have hScard : #S = n - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair huv]
  let G₁ : UniformHypergraph 3 (Fin n) := ⟨S.powersetCard 3, fun _ he ↦ (mem_powersetCard.mp he).2⟩
  have hiso_of_notMem : ∀ z ∉ S, G₁.toHypergraph.componentOf z = {z} := fun z hz ↦
    componentOf_eq_singleton_of_isIsolated <| isIsolated_iff.mpr fun _ he hze ↦
      hz ((mem_powersetCard.mp he).1 hze)
  have hu₀_comp : G₁.toHypergraph.componentOf u₀ = {u₀} := hiso_of_notMem u₀ (by simp [S])
  have hv₀_comp : G₁.toHypergraph.componentOf v₀ = {v₀} := hiso_of_notMem v₀ (by simp [S])
  have hcompS : ∀ x ∈ S, G₁.toHypergraph.componentOf x = (S : Set (Fin n)) := fun x hx ↦
    componentOf_eq_coe_of_powersetCard_three_subset (by omega) Subset.rfl
      (fun _ he _ _ _ ↦ (mem_powersetCard.mp he).1) hx
  have hw₀S : (⟨2, by omega⟩ : Fin n) ∈ S :=
    mem_sdiff.mpr ⟨mem_univ _, by simp [u₀, v₀, Fin.ext_iff]⟩
  have hcomps : G₁.toHypergraph.components = {{u₀}, {v₀}, (S : Set (Fin n))} := by
    ext C
    simp only [Hypergraph.mem_components_iff, toHypergraph_vertexSet, Set.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
    · by_cases hxu : x = u₀
      · exact Or.inl (hx.symm.trans (hxu ▸ hu₀_comp))
      · by_cases hxv : x = v₀
        · exact Or.inr (Or.inl (hx.symm.trans (hxv ▸ hv₀_comp)))
        · refine Or.inr (Or.inr (hx.symm.trans (hcompS x (mem_sdiff.mpr ⟨mem_univ x, ?_⟩))))
          simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxu, hxv⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨u₀, hu₀_comp⟩
      · exact ⟨v₀, hv₀_comp⟩
      · exact ⟨⟨2, by omega⟩, hcompS _ hw₀S⟩
  have hu₀_not : ({u₀} : Set (Fin n)) ∉ ({{v₀}, (S : Set (Fin n))} : Set (Set (Fin n))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun hEq ↦ huv (Set.mem_singleton_iff.mp (hEq ▸ Set.mem_singleton u₀)),
      fun hEq ↦ (mem_sdiff.mp (Finset.mem_coe.mp (hEq ▸ Set.mem_singleton u₀))).2 (by simp)⟩
  have hv₀_neS : ({v₀} : Set (Fin n)) ≠ (S : Set (Fin n)) := fun hEq ↦
    (mem_sdiff.mp (Finset.mem_coe.mp (hEq ▸ Set.mem_singleton v₀))).2 (by simp)
  have hG₁_comp : componentCount G₁ = 3 := by
    rw [componentCount_def, Hypergraph.componentCount_def, hcomps,
      Set.ncard_insert_of_notMem hu₀_not (Set.toFinite _), Set.ncard_pair hv₀_neS]
  have hG₁_cov : IsSubsetEdgeCover 5 G₁ := isSubsetEdgeCover_iff.mpr fun s hs ↦ by
    have hsub3 : 3 ≤ #(s \ {u₀, v₀}) := by
      have := card_sdiff_add_card_inter s {u₀, v₀}
      have : #(s ∩ {u₀, v₀}) ≤ 2 :=
        (card_le_card inter_subset_right).trans (by rw [card_pair huv])
      omega
    obtain ⟨f, hf_sub, hf_card⟩ := exists_subset_card_eq hsub3
    exact ⟨f, mem_powersetCard.mpr ⟨fun x hx ↦ mem_sdiff.mpr
      ⟨mem_univ x, (mem_sdiff.mp (hf_sub hx)).2⟩, hf_card⟩, hf_sub.trans sdiff_subset⟩
  refine dualTuranComp_eq_of_witness hG₁_comp hG₁_cov (by rw [card_powersetCard, hScard])
    fun G hGc hGcov ↦ ?_
  rw [← UniformHypergraph.compl_compl G]
  have hEq := card_compl_edges_eq_choose_of_componentCount_eq_three (H := G.compl)
    (by rw [Fintype.card_fin]; exact hn)
    (isSubsetEdgeCover_iff_not_embeds_complete_compl.mp hGcov)
    (by rw [UniformHypergraph.compl_compl]; exact hGc)
  rw [Fintype.card_fin] at hEq
  exact hEq.ge

/-- For `6 ≤ n` and `4 ≤ m`, no `3`-uniform hypergraph on `Fin n` with `m` connected components
satisfies `IsSubsetEdgeCover 5`. -/
theorem not_exists_componentCount_and_isSubsetEdgeCover_five_of_four_le {n m : ℕ}
    (hn : 6 ≤ n) (hm : 4 ≤ m) :
    ¬ ∃ G : UniformHypergraph 3 (Fin n), componentCount G = m ∧ IsSubsetEdgeCover 5 G := by
  rintro ⟨G, hGc, hGcov⟩
  have hle3 := compl_componentCount_le_three (H := G.compl) (by rw [Fintype.card_fin]; exact hn)
    (isSubsetEdgeCover_iff_not_embeds_complete_compl.mp hGcov)
  rw [UniformHypergraph.compl_compl, hGc] at hle3; omega

end DualTuranCompSolution

end Papers.arxiv_2207_10052
