module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "Heuristic computation of
   exact treewidth", arXiv:2202.07793, https://arxiv.org/abs/2202.07793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07793.TreeSeparation

import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree

/-!
# Almost-Clique Separator Decompositions (`Proposition 1`, `prop:acs-dec`)

This module proves **Proposition 1** (, `main.tex:415-424`) of Hisao Tamaki,
*Heuristic computation of exact treewidth* (`arXiv:2202.07793`), together with the Bodlaender–Koster
safety property of almost-clique minimal separators (`main.tex:404-405`):

## Main results

* `torso_isMinor_of_isAlmostCliqueSepDecomp`: **Proposition 1 (Part 2)** — for every bag `A i` of
  an almost-clique separator decomposition, `torso G (A i)` is a minor of `G`.
* `exists_combined_treeDecomposition_of_isAlmostCliqueSepDecomp`: combining width-`≤ k`
  tree-decompositions of all torsos `torso G (A i)` yields a width-`≤ k` tree-decomposition of `G`
  whose bags are subsets of the torso bags.
* `treewidth_eq_sup_torso_of_isAlmostCliqueSepDecomp` and `proposition_acs_dec`:
  **Proposition 1 (`prop:acs-dec`)** — `G.treewidth` equals the maximum of
  `(torso G (A i)).treewidth` over all nodes `i` of an almost-clique separator decomposition, an
  optimal tree-decomposition of `G` is obtained by combining optimal tree-decompositions of the
  torsos, and every torso `torso G (A i)` is a minor of `G`.
* `isSafeSeparator_of_isAlmostClique_isMinimalSep`: Bodlaender–Koster safety corollary
  (`main.tex:404-405`) — every almost-clique minimal separator of a finite graph is safe.
-/

public section

namespace Papers.arxiv_2202_07793

open SimpleGraph

/-! ### 1. Proposition 1 Part 2: Every Torso `G_i` Is a Minor of `G` -/

section TorsoMinor

variable {V I : Type*}

/-- **Proposition 1 (Part 2, `prop:acs-dec`, `main.tex:422`)**: for every node `i` of an
almost-clique separator decomposition `(T, A)` of `G`, the torso graph `torso G (A i)` is a minor
of `G`. -/
theorem torso_isMinor_of_isAlmostCliqueSepDecomp {G : SimpleGraph V} {T : SimpleGraph I}
    {A : I → Set V} (hACS : IsAlmostCliqueSepDecomp G T A) (i : I) :
    IsMinor (torso G (A i)) G := by
  classical
  have hcomp_ac : ∀ C : Set V, IsComponentOf G (A i)ᶜ C →
      IsAlmostClique G (openNeighborSet G C) := fun C hC ↦ by
    obtain ⟨j, hij, hsub⟩ := exists_adj_openNeighborSet_subset hACS.isTreeDecomposition i hC
    exact (hACS.isAlmostClique hij).subset hsub
  have hex_apex : ∀ {C : Set V}, IsComponentOf G (A i)ᶜ C → ¬ G.IsClique (openNeighborSet G C) →
      ∃ v ∈ openNeighborSet G C, G.IsClique (openNeighborSet G C \ {v}) :=
    fun hC hnot ↦ (isAlmostClique_iff.mp (hcomp_ac _ hC)).resolve_left hnot
  let assign : Set V → Option V := fun C ↦
    if h : IsComponentOf G (A i)ᶜ C ∧ ¬ G.IsClique (openNeighborSet G C) then
      some (hex_apex h.1 h.2).choose
    else none
  have hassign_spec : ∀ {C : Set V} {v : V}, assign C = some v →
      IsComponentOf G (A i)ᶜ C ∧ v ∈ openNeighborSet G C ∧
        G.IsClique (openNeighborSet G C \ {v}) := by
    intro C v hv
    dsimp only [assign] at hv
    split_ifs at hv with h
    have hveq : (hex_apex h.1 h.2).choose = v := Option.some.inj hv
    exact ⟨h.1, hveq ▸ (hex_apex h.1 h.2).choose_spec⟩
  let B : A i → Set V := fun u ↦ {u.1} ∪ ⋃ (C : Set V) (_ : assign C = some u.1), C
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u
    exact ⟨u.1, Or.inl rfl⟩
  · intro u
    rw [connected_iff]
    have hto_u : ∀ x : B u, (G.induce (B u)).Reachable ⟨u.1, Or.inl rfl⟩ x := by
      rintro ⟨x, hx⟩
      rcases hx with rfl | hxU
      · exact .refl _
      · simp only [Set.mem_iUnion] at hxU
        obtain ⟨C, hCassign, hxC⟩ := hxU
        obtain ⟨hC, huN, _⟩ := hassign_spec hCassign
        obtain ⟨_, c, hcC, hcu⟩ := mem_openNeighborSet_iff.mp huN
        have hCsub : C ⊆ B u := fun z hz ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨C, hCassign, hz⟩)
        have hstep : (G.induce (B u)).Adj ⟨u.1, Or.inl rfl⟩ ⟨c, hCsub hcC⟩ := hcu.symm
        obtain ⟨p⟩ := hC.connected.preconnected ⟨c, hcC⟩ ⟨x, hxC⟩
        let φ : G.induce C →g G.induce (B u) :=
          { toFun := fun z ↦ ⟨z.1, hCsub z.2⟩, map_rel' := id }
        exact hstep.reachable.trans (p.map φ).reachable
    exact ⟨fun a b ↦ (hto_u a).symm.trans (hto_u b), ⟨⟨u.1, Or.inl rfl⟩⟩⟩
  · intro u w huw
    rw [Set.disjoint_left]
    intro x hxu hxw
    rcases hxu with rfl | hxU
    · rcases hxw with hxw | hxwU
      · exact huw (Subtype.ext hxw)
      · simp only [Set.mem_iUnion] at hxwU
        obtain ⟨C, hCassign, hxC⟩ := hxwU
        exact (hassign_spec hCassign).1.subset hxC u.2
    · simp only [Set.mem_iUnion] at hxU
      obtain ⟨C₁, hC₁assign, hxC₁⟩ := hxU
      rcases hxw with rfl | hxwU
      · exact (hassign_spec hC₁assign).1.subset hxC₁ w.2
      · simp only [Set.mem_iUnion] at hxwU
        obtain ⟨C₂, hC₂assign, hxC₂⟩ := hxwU
        have hCeq : C₁ = C₂ :=
          (hassign_spec hC₁assign).1.eq_of_mem (hassign_spec hC₂assign).1 hxC₁ hxC₂
        have hsome : some u.1 = some w.1 := by rw [← hC₁assign, hCeq, hC₂assign]
        exact huw (Subtype.ext (Option.some.inj hsome))
  · intro x y hxy
    rcases torso_adj_iff.mp hxy with ⟨hne, hadj | ⟨C, hC, hxN, hyN⟩⟩
    · exact ⟨x.1, Or.inl rfl, y.1, Or.inl rfl, hadj⟩
    · by_cases hcl : G.IsClique (openNeighborSet G C)
      · exact ⟨x.1, Or.inl rfl, y.1, Or.inl rfl, hcl hxN hyN (Subtype.coe_ne_coe.mpr hne)⟩
      · let v : V := (hex_apex hC hcl).choose
        have hCassign : assign C = some v := by
          simp only [assign, hC, hcl, not_false_eq_true, and_self, ↓reduceDIte, v]
        obtain ⟨_, hvN, hvcl⟩ := hassign_spec hCassign
        by_cases hxv : x.1 = v
        · obtain ⟨_, c, hcC, hcy⟩ := mem_openNeighborSet_iff.mp hyN
          have hcBx : c ∈ B x := Or.inr (Set.mem_iUnion₂.mpr ⟨C, hxv ▸ hCassign, hcC⟩)
          exact ⟨c, hcBx, y.1, Or.inl rfl, hcy⟩
        · by_cases hyv : y.1 = v
          · obtain ⟨_, c, hcC, hcx⟩ := mem_openNeighborSet_iff.mp hxN
            have hcBy : c ∈ B y := Or.inr (Set.mem_iUnion₂.mpr ⟨C, hyv ▸ hCassign, hcC⟩)
            exact ⟨x.1, Or.inl rfl, c, hcBy, hcx.symm⟩
          · exact ⟨x.1, Or.inl rfl, y.1, Or.inl rfl,
              hvcl ⟨hxN, hxv⟩ ⟨hyN, hyv⟩ (Subtype.coe_ne_coe.mpr hne)⟩

/-- Immediate lower bound from Proposition 1 (Part 2): every torso `torso G (A i)` has treewidth at
most `G.treewidth`. -/
theorem treewidth_torso_le_of_isAlmostCliqueSepDecomp [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {A : I → Set V} (hACS : IsAlmostCliqueSepDecomp G T A) (i : I) :
    (torso G (A i)).treewidth ≤ G.treewidth :=
  (torso_isMinor_of_isAlmostCliqueSepDecomp hACS i).treewidth_le

end TorsoMinor

/-! ### 2. Proposition 1 Part 1 and Full Statement (`prop:acs-dec`) -/

section PropositionAcsDec

variable {V I : Type*}

private def HasCliqueSideAdhesions (G : SimpleGraph V) (T : SimpleGraph I) (A : I → Set V) :
    Prop :=
  ∀ ⦃i j : I⦄, T.Adj i j →
    (torso G (⋃ t ∈ treeSide T i j, A t)).IsClique (Subtype.val ⁻¹' (A i ∩ A j)) ∨
      (torso G (⋃ t ∈ treeSide T j i, A t)).IsClique (Subtype.val ⁻¹' (A i ∩ A j))

private lemma hasCliqueSideAdhesions_of_minimalSep {G : SimpleGraph V} {T : SimpleGraph I}
    {A : I → Set V} (hTD : G.IsTreeDecomposition T A)
    (hmin : ∀ ⦃i j : I⦄, T.Adj i j → IsMinimalSep G (A i ∩ A j)) :
    HasCliqueSideAdhesions G T A := by
  intro i j hij
  let S := A i ∩ A j
  let U₁ := ⋃ t ∈ treeSide T i j, A t
  let U₂ := ⋃ t ∈ treeSide T j i, A t
  obtain ⟨C, _, hC, -, -⟩ := isMinimalSep_iff_exists_two_fullComponents.mp (hmin hij)
  obtain ⟨c₀, hc₀⟩ := hC.isComponentOf.nonempty
  have hc₀_notS : c₀ ∉ S := hC.isComponentOf.subset hc₀
  have hc₀_un : c₀ ∈ U₁ ∪ U₂ := biUnion_treeSide_union hTD hij ▸ Set.mem_univ c₀
  rcases hc₀_un with hc₀₁ | hc₀₂
  · right
    have hCU₂ : C ⊆ U₂ᶜ := by
      intro x hx hx₂
      have hx_notS : x ∉ S := hC.isComponentOf.subset hx
      obtain ⟨p⟩ := hC.isComponentOf.connected.preconnected ⟨c₀, hc₀⟩ ⟨x, hx⟩
      have hsep := isVertexSep_inter_of_adj hTD hij ⟨hc₀₁, hc₀_notS⟩ ⟨hx₂, hx_notS⟩
      obtain ⟨w, hw, hwS⟩ := hsep.2.2 (p.map (Embedding.induce C).toHom)
      have hw' : w ∈ List.map (Embedding.induce C).toHom p.support :=
        Walk.support_map (Embedding.induce C).toHom p ▸ hw
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw'
      exact hC.isComponentOf.subset z.2 hwS
    have hCU₂_comp : IsComponentOf G U₂ᶜ C :=
      isComponentOf_iff.mpr ⟨hCU₂, hC.isComponentOf.connected, fun a ha b hb hab ↦
        hC.isComponentOf.not_adj ha
          ⟨fun hbS ↦ hb.1 (Set.mem_biUnion (self_mem_treeSide T j i) hbS.2), hb.2⟩ hab⟩
    have hcl := isClique_preimage_openNeighborSet_torso (G := G) (U := U₂) hCU₂_comp
    rwa [hC.openNeighborSet_eq] at hcl
  · left
    have hCU₁ : C ⊆ U₁ᶜ := by
      intro x hx hx₁
      have hx_notS : x ∉ S := hC.isComponentOf.subset hx
      obtain ⟨p⟩ := hC.isComponentOf.connected.preconnected ⟨c₀, hc₀⟩ ⟨x, hx⟩
      have hsep := isVertexSep_inter_of_adj hTD hij.symm ⟨hc₀₂, (Set.inter_comm _ _ ▸ hc₀_notS)⟩
        ⟨hx₁, (Set.inter_comm _ _ ▸ hx_notS)⟩
      obtain ⟨w, hw, hwS⟩ := hsep.2.2 (p.map (Embedding.induce C).toHom)
      have hw' : w ∈ List.map (Embedding.induce C).toHom p.support :=
        Walk.support_map (Embedding.induce C).toHom p ▸ hw
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw'
      exact hC.isComponentOf.subset z.2 (Set.inter_comm _ _ ▸ hwS)
    have hCU₁_comp : IsComponentOf G U₁ᶜ C :=
      isComponentOf_iff.mpr ⟨hCU₁, hC.isComponentOf.connected, fun a ha b hb hab ↦
        hC.isComponentOf.not_adj ha
          ⟨fun hbS ↦ hb.1 (Set.mem_biUnion (self_mem_treeSide T i j) hbS.1), hb.2⟩ hab⟩
    have hcl := isClique_preimage_openNeighborSet_torso (G := G) (U := U₁) hCU₁_comp
    rwa [hC.openNeighborSet_eq] at hcl

private lemma treeSide_induce_imp {T : SimpleGraph I} {S : Set I} {a b : S} {t : S}
    (ht : t ∈ treeSide (T.induce S) a b) : t.1 ∈ treeSide T a.1 b.1 := by
  obtain ⟨p⟩ := mem_treeSide_iff.mp ht
  let f : (T.induce S).deleteEdges {s(a, b)} →g T :=
    (Embedding.induce S).toHom.comp (Hom.ofLE (deleteEdges_le _))
  have hno : s(a.1, b.1) ∉ (p.map f).edges := by
    intro hm
    rw [Walk.edges_map, List.mem_map] at hm
    obtain ⟨e, he, hmap⟩ := hm
    have hmem := Walk.edges_subset_edgeSet p he
    rw [edgeSet_deleteEdges] at hmem
    apply hmem.2
    rw [Set.mem_singleton_iff]
    induction e with
    | h x y =>
      have hxy : s(x.1, y.1) = s(a.1, b.1) := hmap
      rcases Sym2.eq_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [Subtype.ext hx, Subtype.ext hy]
      · rw [Subtype.ext hx, Subtype.ext hy, Sym2.eq_swap]
  exact mem_treeSide_iff.mpr (walk_lift_deleteEdges (p.map f) hno)

private lemma treeSide_induce_eq {T : SimpleGraph I} (hT : T.IsTree) {i j : I} (hij : T.Adj i j)
    {a b : treeSide T i j} (hab : (T.induce (treeSide T i j)).Adj a b) :
    ∀ t : treeSide T i j, t ∈ treeSide (T.induce (treeSide T i j)) a b ↔
      t.1 ∈ treeSide T a.1 b.1 := by
  intro t
  have hT₁ : (T.induce (treeSide T i j)).IsTree := isTree_induce_treeSide hT hij
  refine ⟨treeSide_induce_imp, fun ht ↦ ?_⟩
  rcases mem_treeSide_or_mem_treeSide_swap hT₁ hab t with h1 | h2
  · exact h1
  · exact absurd (treeSide_induce_imp h2) (Set.disjoint_left.mp (disjoint_treeSide hT hab) ht)

private lemma isTreeDecomposition_torso_treeSide {G : SimpleGraph V} {T : SimpleGraph I}
    {A : I → Set V} (hTD : G.IsTreeDecomposition T A) {i j : I} (hij : T.Adj i j) :
    (torso G (⋃ t ∈ treeSide T i j, A t)).IsTreeDecomposition
      (T.induce (treeSide T i j))
      (fun t : treeSide T i j ↦ (Subtype.val ⁻¹' A t.1 : Set (⋃ s ∈ treeSide T i j, A s))) := by
  let U₁ := ⋃ t ∈ treeSide T i j, A t
  let U₂ := ⋃ t ∈ treeSide T j i, A t
  let T₁ := T.induce (treeSide T i j)
  let A₁ : treeSide T i j → Set U₁ := fun t ↦ Subtype.val ⁻¹' A t.1
  have hT₁ : T₁.IsTree := isTree_induce_treeSide hTD.isTree hij
  refine isTreeDecomposition_iff.mpr ⟨hT₁, ?_, ?_, ?_⟩
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp x.2
    exact ⟨⟨t, ht⟩, hxt⟩
  · intro x y hxy
    rcases torso_adj_iff.mp hxy with ⟨-, hG | ⟨C, hC, hxC, hyC⟩⟩
    · obtain ⟨t, htx, hty⟩ := hTD.exists_bag_of_adj hG
      rcases mem_treeSide_or_mem_treeSide_swap hTD.isTree hij t with ht | ht
      · exact ⟨⟨t, ht⟩, htx, hty⟩
      · have hx_inter : x.1 ∈ U₁ ∩ U₂ := ⟨x.2, Set.mem_biUnion ht htx⟩
        have hy_inter : y.1 ∈ U₁ ∩ U₂ := ⟨y.2, Set.mem_biUnion ht hty⟩
        rw [biUnion_treeSide_inter hTD hij] at hx_inter hy_inter
        exact ⟨⟨i, self_mem_treeSide T i j⟩, hx_inter.1, hy_inter.1⟩
    · have hCU₂ : C ⊆ U₂ \ (A i ∩ A j) := fun z hz ↦ by
        have hz1 : z ∉ U₁ := hC.subset hz
        have hzU : z ∈ U₁ ∪ U₂ := biUnion_treeSide_union hTD hij ▸ Set.mem_univ z
        exact ⟨hzU.resolve_left hz1,
          fun hS ↦ hz1 (Set.mem_biUnion (self_mem_treeSide T i j) hS.1)⟩
      have hN_sub : openNeighborSet G C ⊆ A i := fun v hv ↦ by
        obtain ⟨_, c, hcC, hcv⟩ := mem_openNeighborSet_iff.mp hv
        have hv1 : v ∈ U₁ := hC.openNeighborSet_subset hv
        by_contra hvi
        have hv_notS : v ∉ A i ∩ A j := fun h ↦ hvi h.1
        exact not_adj_across_treeSide hTD hij ⟨hv1, hv_notS⟩ (hCU₂ hcC) hcv.symm
      exact ⟨⟨i, self_mem_treeSide T i j⟩, hN_sub hxC, hN_sub hyC⟩
  · intro x
    rw [hT₁.preconnected_induce_iff_forall_isPath_subset]
    intro a b ha hb p hp w hw
    have hp_map : (p.map (Embedding.induce (treeSide T i j)).toHom).IsPath :=
      hp.map Subtype.coe_injective
    have hw_map : w.1 ∈ (p.map (Embedding.induce (treeSide T i j)).toHom).support := by
      rw [Walk.support_map]; exact List.mem_map_of_mem hw
    exact hTD.inter_subset_of_mem_path hp_map hw_map ⟨ha, hb⟩

private lemma hasCliqueSideAdhesions_torso_treeSide {G : SimpleGraph V} {T : SimpleGraph I}
    {A : I → Set V} (hTD : G.IsTreeDecomposition T A) (hCl : HasCliqueSideAdhesions G T A)
    {i j : I} (hij : T.Adj i j) :
    HasCliqueSideAdhesions (torso G (⋃ t ∈ treeSide T i j, A t))
      (T.induce (treeSide T i j))
      (fun t : treeSide T i j ↦ (Subtype.val ⁻¹' A t.1 : Set (⋃ s ∈ treeSide T i j, A s))) := by
  let U₁ := ⋃ t ∈ treeSide T i j, A t
  let T₁ := T.induce (treeSide T i j)
  let A₁ : treeSide T i j → Set U₁ := fun t ↦ Subtype.val ⁻¹' A t.1
  have hstep_dir : ∀ {a b : treeSide T i j} (hab : T₁.Adj a b),
      i ∈ treeSide T a.1 b.1 →
      (torso (torso G U₁) (⋃ t ∈ treeSide T₁ a b, A₁ t)).IsClique
          (Subtype.val ⁻¹' (A₁ a ∩ A₁ b)) ∨
        (torso (torso G U₁) (⋃ t ∈ treeSide T₁ b a, A₁ t)).IsClique
          (Subtype.val ⁻¹' (A₁ a ∩ A₁ b)) := by
    intro a b hab hi_a
    have hside_b_sub : treeSide T b.1 a.1 ⊆ treeSide T i j := by
      intro t ht
      rcases mem_treeSide_or_mem_treeSide_swap hTD.isTree hij t with h1 | _
      · exact h1
      · obtain ⟨p⟩ := mem_treeSide_iff.mp ht
        have hp_no_ij : s(i, j) ∉ p.edges := by
          intro hm
          have hi_supp : i ∈ p.support := Walk.fst_mem_support_of_mem_edges p hm
          have hi_in_b : i ∈ treeSide T b.1 a.1 :=
            mem_treeSide_iff.mpr (Walk.reachable_of_mem_support p.start_mem_support hi_supp)
          exact Set.disjoint_left.mp (disjoint_treeSide hTD.isTree hab) hi_a hi_in_b
        have hbt : (T.deleteEdges {s(i, j)}).Reachable b.1 t :=
          walk_lift_deleteEdges (p.map (Hom.ofLE (deleteEdges_le _))) (by
            intro hm
            rw [Walk.edges_map, List.mem_map] at hm
            obtain ⟨e, he, hmap⟩ := hm
            have heq : e = s(i, j) := by
              induction e with | h x y => exact hmap
            exact hp_no_ij (heq ▸ he))
        exact mem_treeSide_iff.mpr ((mem_treeSide_iff.mp b.2).trans hbt)
    let Wa := ⋃ t ∈ treeSide T a.1 b.1, A t
    let Wb := ⋃ t ∈ treeSide T b.1 a.1, A t
    have hWb_sub : Wb ⊆ U₁ := fun v hv ↦ by
      obtain ⟨t, ht, hvt⟩ := Set.mem_iUnion₂.mp hv
      exact Set.mem_biUnion (hside_b_sub ht) hvt
    have hWb'_eq : (⋃ t ∈ treeSide T₁ b a, A₁ t) = Subtype.val ⁻¹' Wb := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_preimage, A₁]
      constructor
      · rintro ⟨t, ht, hxt⟩
        exact Set.mem_biUnion ((treeSide_induce_eq hTD.isTree hij hab.symm t).mp ht) hxt
      · intro hx
        obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx
        exact ⟨⟨t, hside_b_sub ht⟩, (treeSide_induce_eq hTD.isTree hij hab.symm _).mpr ht, hxt⟩
    have hWa'_eq : (⋃ t ∈ treeSide T₁ a b, A₁ t) = Subtype.val ⁻¹' (Wa ∩ U₁) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff, A₁]
      constructor
      · rintro ⟨t, ht, hxt⟩
        exact ⟨Set.mem_biUnion ((treeSide_induce_eq hTD.isTree hij hab t).mp ht) hxt, x.2⟩
      · rintro ⟨hxWa, _⟩
        obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hxWa
        by_cases ht1 : t ∈ treeSide T i j
        · exact ⟨⟨t, ht1⟩, (treeSide_induce_eq hTD.isTree hij hab _).mpr ht, hxt⟩
        · have ht2 : t ∈ treeSide T j i :=
            (mem_treeSide_or_mem_treeSide_swap hTD.isTree hij t).resolve_left ht1
          have hx_inter : x.1 ∈ U₁ ∩ (⋃ s ∈ treeSide T j i, A s) :=
            ⟨x.2, Set.mem_biUnion ht2 hxt⟩
          rw [biUnion_treeSide_inter hTD hij] at hx_inter
          exact ⟨⟨i, self_mem_treeSide T i j⟩,
            (treeSide_induce_eq hTD.isTree hij hab _).mpr hi_a, hx_inter.1⟩
    rcases hCl hab with hclA | hclB
    · left
      intro x hx y hy hne
      have hxS : x.1.1 ∈ A a.1 ∩ A b.1 := hx
      have hyS : y.1.1 ∈ A a.1 ∩ A b.1 := hy
      have hxWa : x.1.1 ∈ Wa := Set.mem_biUnion (self_mem_treeSide T a.1 b.1) hxS.1
      have hyWa : y.1.1 ∈ Wa := Set.mem_biUnion (self_mem_treeSide T a.1 b.1) hyS.1
      have hneW : (⟨x.1.1, hxWa⟩ : Wa) ≠ ⟨y.1.1, hyWa⟩ := fun h ↦ by
        have hv : x.1.1 = y.1.1 := congrArg (Subtype.val : Wa → V) h
        exact hne (Subtype.ext (Subtype.ext hv))
      have hadjWa := hclA hxS hyS hneW
      rcases torso_adj_iff.mp hadjWa with ⟨-, hG | ⟨C, hC, hxC, hyC⟩⟩
      · exact induce_le_torso _ _ (induce_le_torso G U₁ hG)
      · have hC_sub_Wb : C ⊆ Wb \ (A a.1 ∩ A b.1) := fun z hz ↦ by
          have hzWa : z ∉ Wa := hC.subset hz
          have hzU : z ∈ Wa ∪ Wb := biUnion_treeSide_union hTD hab ▸ Set.mem_univ z
          exact ⟨hzU.resolve_left hzWa,
            fun hS ↦ hzWa (Set.mem_biUnion (self_mem_treeSide T a.1 b.1) hS.1)⟩
        have hC_sub_U₁ : C ⊆ U₁ := fun z hz ↦ hWb_sub (hC_sub_Wb hz).1
        let C₁ : Set U₁ := Subtype.val ⁻¹' C
        have hC₁_sub : C₁ ⊆ (⋃ t ∈ treeSide T₁ a b, A₁ t)ᶜ := by
          intro z hz hzWa'
          rw [hWa'_eq] at hzWa'
          exact hC.subset hz hzWa'.1
        obtain ⟨c₀, hc₀⟩ := hC.nonempty
        let C₁' := componentOf (torso G U₁) (⋃ t ∈ treeSide T₁ a b, A₁ t)ᶜ
          ⟨c₀, hC_sub_U₁ hc₀⟩ (hC₁_sub hc₀)
        have hC₁' : IsComponentOf (torso G U₁) (⋃ t ∈ treeSide T₁ a b, A₁ t)ᶜ C₁' :=
          isComponentOf_componentOf _ _ (hC₁_sub hc₀)
        have hC₁_conn : ((torso G U₁).induce C₁).Connected := by
          rw [connected_iff]
          refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨⟨c₀, hC_sub_U₁ hc₀⟩, hc₀⟩⟩⟩
          obtain ⟨p⟩ := hC.connected.preconnected ⟨u.1, hu⟩ ⟨v.1, hv⟩
          let φ : G.induce C →g (torso G U₁).induce C₁ :=
            { toFun := fun z ↦ ⟨⟨z.1, hC_sub_U₁ z.2⟩, z.2⟩
              map_rel' := fun h ↦ induce_le_torso G U₁ h }
          exact (p.map φ).reachable
        have hC₁_in : C₁ ⊆ C₁' :=
          hC₁'.subset_of_connected hC₁_conn hC₁_sub
            ⟨⟨c₀, hC_sub_U₁ hc₀⟩, self_mem_componentOf _ _ (hC₁_sub hc₀), hc₀⟩
        obtain ⟨_, cx, hcxC, hcx⟩ := mem_openNeighborSet_iff.mp hxC
        obtain ⟨_, cy, hcyC, hcy⟩ := mem_openNeighborSet_iff.mp hyC
        exact torso_adj_iff.mpr ⟨hne, Or.inr ⟨C₁', hC₁',
          mem_openNeighborSet_iff.mpr ⟨fun h ↦ hC₁'.subset h x.2, ⟨cx, hC_sub_U₁ hcxC⟩,
            hC₁_in hcxC, induce_le_torso G U₁ hcx⟩,
          mem_openNeighborSet_iff.mpr ⟨fun h ↦ hC₁'.subset h y.2, ⟨cy, hC_sub_U₁ hcyC⟩,
            hC₁_in hcyC, induce_le_torso G U₁ hcy⟩⟩⟩
    · right
      rw [hWb'_eq]
      intro x hx y hy hne
      have hxS : x.1.1 ∈ A a.1 ∩ A b.1 := hx
      have hyS : y.1.1 ∈ A a.1 ∩ A b.1 := hy
      have hxWb : x.1.1 ∈ Wb := x.2
      have hyWb : y.1.1 ∈ Wb := y.2
      have hneW : (⟨x.1.1, hxWb⟩ : Wb) ≠ ⟨y.1.1, hyWb⟩ := fun h ↦ by
        have hv : x.1.1 = y.1.1 := congrArg (Subtype.val : Wb → V) h
        exact hne (Subtype.ext (Subtype.ext hv))
      have hadjWb := hclB hxS hyS hneW
      rcases torso_adj_iff.mp hadjWb with ⟨-, hG | ⟨C, hC, hxC, hyC⟩⟩
      · exact induce_le_torso _ _ (induce_le_torso G U₁ hG)
      · obtain ⟨_, cx, hcxC, hcx⟩ := mem_openNeighborSet_iff.mp hxC
        obtain ⟨_, cy, hcyC, hcy⟩ := mem_openNeighborSet_iff.mp hyC
        obtain ⟨p⟩ := hC.connected.preconnected ⟨cx, hcxC⟩ ⟨cy, hcyC⟩
        let q : G.Walk cx cy := p.map (Embedding.induce C).toHom
        have hq_compl : ∀ w ∈ q.support, w ∈ Wbᶜ := fun w hw ↦ by
          have hw' : w ∈ List.map (Embedding.induce C).toHom p.support :=
            Walk.support_map _ p ▸ hw
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw'
          exact hC.subset z.2
        exact torso_torso_adj_of_walk_compl hWb_sub hneW hcx.symm hcy q hq_compl
  intro a b hab
  rcases mem_treeSide_or_mem_treeSide_swap hTD.isTree hab i with hi_a | hi_b
  · exact hstep_dir hab hi_a
  · have h := hstep_dir hab.symm hi_b
    rw [Set.inter_comm] at h
    exact h.symm

private lemma exists_combined_td_aux :
    ∀ m : ℕ, ∀ {V I : Type*} [Finite V] [Fintype I], Fintype.card I = m →
      ∀ {G : SimpleGraph V} {T : SimpleGraph I} {A : I → Set V} {k : ℕ},
      G.IsTreeDecomposition T A → HasCliqueSideAdhesions G T A →
      ∀ (n_i : I → ℕ) (T_i : ∀ i, SimpleGraph (Fin (n_i i)))
        (X_i : ∀ i, Fin (n_i i) → Set (A i)),
      (∀ i : I, (torso G (A i)).IsTreeDecompositionOfWidthLe (T_i i) (X_i i) k) →
      ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (X' : Fin n → Set V),
        G.IsTreeDecompositionOfWidthLe T' X' k ∧
        ∀ t : Fin n, ∃ (i : I) (s : Fin (n_i i)), X' t ⊆ Subtype.val '' X_i i s := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V I _ _ hm G T A k hTD hCl n_i T_i X_i hW_i
    classical
    by_cases hm1 : m ≤ 1
    · obtain ⟨i₀⟩ := hTD.isTree.connected.nonempty
      have huniq : ∀ j : I, j = i₀ := by
        have hsub : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (hm ▸ hm1)
        exact fun j ↦ Subsingleton.elim j i₀
      have hAuniv : A i₀ = Set.univ := by
        ext v
        simp only [Set.mem_univ, iff_true]
        obtain ⟨j, hj⟩ := hTD.exists_mem_of_vertex v
        rwa [huniq j] at hj
      let e : A i₀ ≃ V :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, hAuniv ▸ Set.mem_univ v⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let iso : G.induce (A i₀) ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
      have hTD_ind : (G.induce (A i₀)).IsTreeDecomposition (T_i i₀) (X_i i₀) :=
        (hW_i i₀).1.anti (induce_le_torso G (A i₀))
      refine ⟨n_i i₀, T_i i₀, fun s ↦ Subtype.val '' X_i i₀ s, ⟨⟨hTD_ind.isTree, ?_, ?_, ?_⟩, ?_⟩,
        fun s ↦ ⟨i₀, s, Set.Subset.rfl⟩⟩
      · refine Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ?_
        obtain ⟨s, hs⟩ := hTD_ind.exists_mem_of_vertex (e.symm v)
        exact ⟨s, e.symm v, hs, rfl⟩
      · intro u v huv
        obtain ⟨s, hu, hv⟩ := hTD_ind.exists_bag_of_adj (iso.symm.map_adj_iff.mpr huv)
        exact ⟨s, ⟨e.symm u, hu, rfl⟩, ⟨e.symm v, hv, rfl⟩⟩
      · intro v
        have hset : {s : Fin (n_i i₀) | v ∈ Subtype.val '' X_i i₀ s} =
            {s : Fin (n_i i₀) | e.symm v ∈ X_i i₀ s} := by
          ext s
          simp only [Set.mem_ofPred_eq, Set.mem_image]
          exact ⟨fun ⟨x, hx, hxv⟩ ↦ (Subtype.ext hxv : x = e.symm v) ▸ hx,
            fun h ↦ ⟨e.symm v, h, rfl⟩⟩
        change ((T_i i₀).induce {s | v ∈ Subtype.val '' X_i i₀ s}).Preconnected
        rw [hset]
        exact hTD_ind.preconnected_fiber (e.symm v)
      · intro s
        exact ⟨((hW_i i₀).2 s).1.image Subtype.val,
          (Set.ncard_image_le ((hW_i i₀).2 s).1).trans ((hW_i i₀).2 s).2⟩
    · have _ : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, b, hab⟩ := exists_pair_ne I
      obtain ⟨p, -, -⟩ := hTD.isTree.existsUnique_path a b
      have hnot_nil : ¬ p.Nil := fun h ↦ hab (Walk.Nil.eq h)
      let i : I := a
      let j : I := p.snd
      have hij : T.Adj i j := p.adj_snd hnot_nil
      let U₁ := ⋃ t ∈ treeSide T i j, A t
      let U₂ := ⋃ t ∈ treeSide T j i, A t
      have hsub_td : ∀ {i' j' : I} (hij' : T.Adj i' j'),
          ∃ (nL : ℕ) (TL : SimpleGraph (Fin nL))
            (XL : Fin nL → Set (⋃ t ∈ treeSide T i' j', A t)),
          (torso G (⋃ t ∈ treeSide T i' j', A t)).IsTreeDecompositionOfWidthLe TL XL k ∧
          ∀ s₀ : Fin nL, ∃ (t : I) (s : Fin (n_i t)),
            Subtype.val '' XL s₀ ⊆ Subtype.val '' X_i t s := by
        intro i' j' hij'
        let S' := treeSide T i' j'
        let U' := ⋃ t ∈ S', A t
        have hcard' : Fintype.card S' < m := by
          rw [← hm]
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : S' → I)
            Subtype.coe_injective (by
              rw [Subtype.range_coe]
              exact not_mem_treeSide_of_adj hTD.isTree hij')
        let A' : S' → Set U' := fun t ↦ Subtype.val ⁻¹' A t.1
        have hsubA : ∀ t : S', A t.1 ⊆ U' := fun t _ hv ↦ Set.mem_biUnion t.2 hv
        let eA (t : S') : A' t ≃ A t.1 :=
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, hsubA t x.2⟩, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let X'_i (t : S') : Fin (n_i t.1) → Set (A' t) := fun s ↦ (eA t).symm '' X_i t.1 s
        have hW'_i : ∀ t : S', (torso (torso G U') (A' t)).IsTreeDecompositionOfWidthLe
            (T_i t.1) (X'_i t) k := by
          intro t
          have hle : torso (torso G U') (A' t) ≤ (torso G (A t.1)).comap (eA t) :=
            fun _ _ hadj ↦ torso_torso_adj_imp_torso_adj (hsubA t) hadj
          have hTD_comap : ((torso G (A t.1)).comap (eA t)).IsTreeDecomposition
              (T_i t.1) (X'_i t) := by
            refine isTreeDecomposition_iff.mpr ⟨(hW_i t.1).1.isTree, ?_, ?_, ?_⟩
            · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
              obtain ⟨s, hs⟩ := (hW_i t.1).1.exists_mem_of_vertex (eA t x)
              exact ⟨s, eA t x, hs, (eA t).symm_apply_apply x⟩
            · intro u v huv
              obtain ⟨s, hu, hv⟩ := (hW_i t.1).1.exists_bag_of_adj huv
              exact ⟨s, ⟨eA t u, hu, (eA t).symm_apply_apply u⟩,
                ⟨eA t v, hv, (eA t).symm_apply_apply v⟩⟩
            · intro x
              have hset : {s | x ∈ X'_i t s} = {s | eA t x ∈ X_i t.1 s} := by
                ext s
                simp only [Set.mem_ofPred_eq, X'_i, Set.mem_image]
                exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, (eA t).apply_symm_apply]; exact hy,
                  fun h ↦ ⟨eA t x, h, (eA t).symm_apply_apply x⟩⟩
              change ((T_i t.1).induce {s | x ∈ X'_i t s}).Preconnected
              rw [hset]
              exact (hW_i t.1).1.preconnected_fiber (eA t x)
          refine ⟨hTD_comap.anti hle, fun s ↦ ?_⟩
          exact ⟨((hW_i t.1).2 s).1.image (eA t).symm,
            (Set.ncard_image_le ((hW_i t.1).2 s).1).trans ((hW_i t.1).2 s).2⟩
        obtain ⟨nL, TL, XL, hWL, hsubL⟩ :=
          ih (Fintype.card S') hcard' rfl (isTreeDecomposition_torso_treeSide hTD hij')
            (hasCliqueSideAdhesions_torso_treeSide hTD hCl hij')
            (fun t ↦ n_i t.1) (fun t ↦ T_i t.1) X'_i hW'_i
        refine ⟨nL, TL, XL, hWL, fun s₀ ↦ ?_⟩
        obtain ⟨t, s, hsub_a⟩ := hsubL s₀
        refine ⟨t.1, s, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨x, hx, hxu⟩ := hsub_a hu
        obtain ⟨y, hy, rfl⟩ := hx
        have hvy : y.1 = u.1 := congrArg Subtype.val hxu
        exact ⟨y, hy, hvy⟩
      obtain ⟨_, _, _, hWL, hsubL⟩ := hsub_td hij
      obtain ⟨_, _, _, hWR, hsubR⟩ := hsub_td hij.symm
      have hcov : U₁ ∪ U₂ = Set.univ := biUnion_treeSide_union hTD hij
      have hinter : U₁ ∩ U₂ = A i ∩ A j := biUnion_treeSide_inter hTD hij
      have hsep : ∀ ⦃u : V⦄, u ∈ U₁ \ U₂ → ∀ ⦃v : V⦄, v ∈ U₂ \ U₁ → ¬ G.Adj u v := by
        intro u hu v hv
        exact not_adj_across_treeSide hTD hij
          ⟨hu.1, fun hS ↦ hu.2 (hinter ▸ hS).2⟩
          ⟨hv.1, fun hS ↦ hv.2 (hinter ▸ hS).1⟩
      rcases hCl hij with hcl₁ | hcl₂
      · have hcov' : U₂ ∪ U₁ = Set.univ := Set.union_comm U₁ U₂ ▸ hcov
        have hsep' : ∀ ⦃u : V⦄, u ∈ U₂ \ U₁ → ∀ ⦃v : V⦄, v ∈ U₁ \ U₂ → ¬ G.Adj u v :=
          fun _ hu _ hv h ↦ hsep hv hu h.symm
        have hcl₁' : (torso G U₁).IsClique (Subtype.val ⁻¹' (U₂ ∩ U₁)) := by
          rw [Set.inter_comm, hinter]; exact hcl₁
        obtain ⟨n, T', X', hW', hbags'⟩ := glue_td_with_components hcov' hsep' hcl₁' hWR hWL
        refine ⟨n, T', X', hW', fun t ↦ ?_⟩
        rcases hbags' t with ⟨b₀, hb₀⟩ | ⟨a₀, ha₀⟩
        · obtain ⟨r, s, hrs⟩ := hsubR b₀; exact ⟨r, s, hb₀.trans hrs⟩
        · obtain ⟨r, s, hrs⟩ := hsubL a₀; exact ⟨r, s, ha₀.trans hrs⟩
      · have hcl₂' : (torso G U₂).IsClique (Subtype.val ⁻¹' (U₁ ∩ U₂)) := by
          rw [hinter]; exact hcl₂
        obtain ⟨n, T', X', hW', hbags'⟩ := glue_td_with_components hcov hsep hcl₂' hWL hWR
        refine ⟨n, T', X', hW', fun t ↦ ?_⟩
        rcases hbags' t with ⟨a₀, ha₀⟩ | ⟨b₀, hb₀⟩
        · obtain ⟨r, s, hrs⟩ := hsubL a₀; exact ⟨r, s, ha₀.trans hrs⟩
        · obtain ⟨r, s, hrs⟩ := hsubR b₀; exact ⟨r, s, hb₀.trans hrs⟩

/-- **Combining tree-decompositions along an almost-clique separator decomposition**
(Proposition 1 Part 1, `prop:acs-dec`, `main.tex:418-421`): given width-`≤ k` tree-decompositions
of every torso `torso G (A i)`, combining them produces a width-`≤ k` tree-decomposition of `G`
whose every bag is contained in a bag of one of the torso decompositions. -/
theorem exists_combined_treeDecomposition_of_isAlmostCliqueSepDecomp [Finite V] [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} {A : I → Set V} {k : ℕ}
    (hACS : IsAlmostCliqueSepDecomp G T A)
    (n_i : I → ℕ) (T_i : ∀ i, SimpleGraph (Fin (n_i i))) (X_i : ∀ i, Fin (n_i i) → Set (A i))
    (hW_i : ∀ i : I, (torso G (A i)).IsTreeDecompositionOfWidthLe (T_i i) (X_i i) k) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (X' : Fin n → Set V),
      G.IsTreeDecompositionOfWidthLe T' X' k ∧
      ∀ t : Fin n, ∃ (i : I) (s : Fin (n_i i)), X' t ⊆ Subtype.val '' X_i i s := by
  let _ : Fintype I := Fintype.ofFinite I
  exact exists_combined_td_aux (Fintype.card I) rfl hACS.isTreeDecomposition
    (hasCliqueSideAdhesions_of_minimalSep hACS.isTreeDecomposition fun _ _ h ↦ hACS.isMinimalSep h)
    n_i T_i X_i hW_i

/-- **Proposition 1 (Part 1, `prop:acs-dec`, `main.tex:418-421`)**: for any finite almost-clique
separator decomposition `(T, A)` of a finite graph `G`, `G.treewidth` equals the maximum of
`(torso G (A i)).treewidth` over all nodes `i` of `T`. -/
theorem treewidth_eq_sup_torso_of_isAlmostCliqueSepDecomp [Finite V] [Fintype I]
    {G : SimpleGraph V} {T : SimpleGraph I} {A : I → Set V}
    (hACS : IsAlmostCliqueSepDecomp G T A) :
    G.treewidth = Finset.univ.sup (fun i : I ↦ (torso G (A i)).treewidth) := by
  classical
  apply le_antisymm
  · let k : ℕ := Finset.univ.sup (fun i : I ↦ (torso G (A i)).treewidth)
    have hle_i : ∀ i : I, (torso G (A i)).HasTreewidthLe k := fun i ↦
      (torso G (A i)).hasTreewidthLe_treewidth.mono
        (Finset.le_sup (f := fun j : I ↦ (torso G (A j)).treewidth) (Finset.mem_univ i))
    let n_i : I → ℕ := fun i ↦ (hle_i i).choose
    let T_i : ∀ i : I, SimpleGraph (Fin (n_i i)) := fun i ↦ (hle_i i).choose_spec.choose
    let X_i : ∀ i : I, Fin (n_i i) → Set (A i) :=
      fun i ↦ (hle_i i).choose_spec.choose_spec.choose
    have hW_i : ∀ i : I, (torso G (A i)).IsTreeDecompositionOfWidthLe (T_i i) (X_i i) k :=
      fun i ↦ (hle_i i).choose_spec.choose_spec.choose_spec
    obtain ⟨n, T', X', hW', -⟩ :=
      exists_combined_treeDecomposition_of_isAlmostCliqueSepDecomp hACS n_i T_i X_i hW_i
    exact treewidth_le_iff.mpr ⟨n, T', X', hW'⟩
  · exact Finset.sup_le fun i _ ↦ treewidth_torso_le_of_isAlmostCliqueSepDecomp hACS i

/-- **Proposition 1 (`prop:acs-dec`, `main.tex:415-424`, Bodlaender–Koster)**:
for any finite almost-clique separator decomposition `(T, A)` of a finite graph `G`:
1. `G.treewidth = max_i tw(G_i)` and combining optimal tree-decompositions of every `G_i` yields a
   tree-decomposition of `G` of width `G.treewidth` whose bags are subsets of the bags of the
   component decompositions;
2. `G_i` is a minor of `G` for every node `i`. -/
theorem proposition_acs_dec [Finite V] [Fintype I]
    {G : SimpleGraph V} {T : SimpleGraph I} {A : I → Set V}
    (hACS : IsAlmostCliqueSepDecomp G T A) :
    G.treewidth = Finset.univ.sup (fun i : I ↦ (torso G (A i)).treewidth) ∧
    (∀ (n_i : I → ℕ) (T_i : ∀ i, SimpleGraph (Fin (n_i i)))
      (X_i : ∀ i, Fin (n_i i) → Set (A i)),
      (∀ i : I, (torso G (A i)).IsTreeDecompositionOfWidthLe (T_i i) (X_i i)
        (torso G (A i)).treewidth) →
      ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (X' : Fin n → Set V),
        G.IsTreeDecompositionOfWidthLe T' X' G.treewidth ∧
        ∀ t : Fin n, ∃ (i : I) (s : Fin (n_i i)), X' t ⊆ Subtype.val '' X_i i s) ∧
    (∀ i : I, IsMinor (torso G (A i)) G) := by
  refine ⟨treewidth_eq_sup_torso_of_isAlmostCliqueSepDecomp hACS, ?_,
    torso_isMinor_of_isAlmostCliqueSepDecomp hACS⟩
  intro n_i T_i X_i hW_i
  have hW_i' : ∀ i : I, (torso G (A i)).IsTreeDecompositionOfWidthLe (T_i i) (X_i i) G.treewidth :=
    fun i ↦
      ⟨(hW_i i).1, fun s ↦ ⟨((hW_i i).2 s).1, ((hW_i i).2 s).2.trans
        (Nat.add_le_add_right (treewidth_torso_le_of_isAlmostCliqueSepDecomp hACS i) 1)⟩⟩
  exact exists_combined_treeDecomposition_of_isAlmostCliqueSepDecomp hACS n_i T_i X_i hW_i'

/-- **Bodlaender–Koster safety theorem** (Section 2, `main.tex:404-405`): every almost-clique
minimal separator `S` of a finite graph `G` is safe for width `G.treewidth`. -/
theorem isSafeSeparator_of_isAlmostClique_isMinimalSep [Finite V] {G : SimpleGraph V} {S : Set V}
    (hmin : IsMinimalSep G S) (hac : IsAlmostClique G S) :
    IsSafeSeparator G S := by
  classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ := isMinimalSep_iff_exists_two_fullComponents.mp hmin
  let T₂ : SimpleGraph (Fin 2) := completeGraph (Fin 2)
  let A : Fin 2 → Set V := ![C₁ ∪ S, C₁ᶜ]
  have hA0 : A 0 = C₁ ∪ S := rfl
  have hA1 : A 1 = C₁ᶜ := rfl
  have hS_sub_C₁c : S ⊆ C₁ᶜ := fun x hx hxC₁ ↦ hC₁.isComponentOf.subset hxC₁ hx
  have hinter : A 0 ∩ A 1 = S := by
    ext x
    simp only [hA0, hA1, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hx ↦ ⟨Or.inr hx, hS_sub_C₁c hx⟩⟩
  have hT₂ : T₂.IsTree := by
    refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, fun a c hc ↦ ?_⟩
    · by_cases h : a = b
      · subst h; exact .refl _
      · exact Adj.reachable h
    · have h3 : 3 ≤ c.length := hc.three_le_length
      have hle : c.support.tail.length ≤ Fintype.card (Fin 2) := by
        have hnd : c.support.tail.Nodup := hc.support_nodup
        simpa [List.toFinset_card_of_nodup hnd] using
          Finset.card_le_univ c.support.tail.toFinset
      have hlen_tail : c.support.tail.length = c.length := by
        rw [List.length_tail, Walk.length_support]; omega
      simp only [Fintype.card_fin] at hle
      omega
  have hTD_A : G.IsTreeDecomposition T₂ A := by
    refine isTreeDecomposition_iff.mpr ⟨hT₂, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hv : v ∈ C₁
      · exact ⟨0, Or.inl hv⟩
      · exact ⟨1, hv⟩
    · intro u v huv
      by_cases hu : u ∈ C₁
      · by_cases hv : v ∈ C₁
        · exact ⟨0, Or.inl hu, Or.inl hv⟩
        · by_cases hvS : v ∈ S
          · exact ⟨0, Or.inl hu, Or.inr hvS⟩
          · exact absurd huv (hC₁.isComponentOf.not_adj hu ⟨hvS, hv⟩)
      · by_cases hv : v ∈ C₁
        · by_cases huS : u ∈ S
          · exact ⟨0, Or.inr huS, Or.inl hv⟩
          · exact absurd huv.symm (hC₁.isComponentOf.not_adj hv ⟨huS, hu⟩)
        · exact ⟨1, hu, hv⟩
    · intro v a b
      by_cases hab : a = b
      · subst hab; exact .refl _
      · exact Adj.reachable (show T₂.Adj a.1 b.1 from fun h ↦ hab (Subtype.ext h))
  have hACS : IsAlmostCliqueSepDecomp G T₂ A := by
    refine isAlmostCliqueSepDecomp_iff.mpr ⟨hTD_A, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change IsMinimalSep G (A 0 ∩ A 1) ∧ IsAlmostClique G (A 0 ∩ A 1)
      rw [hinter]; exact ⟨hmin, hac⟩
    · change IsMinimalSep G (A 1 ∩ A 0) ∧ IsAlmostClique G (A 1 ∩ A 0)
      rw [Set.inter_comm, hinter]; exact ⟨hmin, hac⟩
    · exact absurd rfl hij
  have htw0 : (torso G (A 0)).HasTreewidthLe G.treewidth :=
    (torso G (A 0)).hasTreewidthLe_treewidth.mono
      (treewidth_torso_le_of_isAlmostCliqueSepDecomp hACS 0)
  have htw1 : (torso G (A 1)).HasTreewidthLe G.treewidth :=
    (torso G (A 1)).hasTreewidthLe_treewidth.mono
      (treewidth_torso_le_of_isAlmostCliqueSepDecomp hACS 1)
  obtain ⟨n₀, T₀, X₀, hW₀⟩ := htw0
  obtain ⟨n₁, T₁, X₁, hW₁⟩ := htw1
  have hC₂_comp0 : IsComponentOf G (A 0)ᶜ C₂ := by
    refine isComponentOf_iff.mpr
      ⟨fun x hx ↦ ?_, hC₂.isComponentOf.connected, fun a ha b hb hab ↦ ?_⟩
    · rintro (hx1 | hxS)
      · exact Set.disjoint_left.mp hdisj hx1 hx
      · exact hC₂.isComponentOf.subset hx hxS
    · exact hC₂.isComponentOf.not_adj ha ⟨fun hbS ↦ hb.1 (Or.inr hbS), hb.2⟩ hab
  have hC₁_comp1 : IsComponentOf G (A 1)ᶜ C₁ := by
    have heq : (A 1)ᶜ = C₁ := compl_compl C₁
    rw [heq]
    exact isComponentOf_iff.mpr ⟨Set.Subset.rfl, hC₁.isComponentOf.connected,
      fun _ _ _ hb _ ↦ hb.2 hb.1⟩
  have hcl0 : (torso G (A 0)).IsClique (Subtype.val ⁻¹' S) := by
    have hcl := isClique_preimage_openNeighborSet_torso (G := G) (U := A 0) hC₂_comp0
    rwa [hC₂.openNeighborSet_eq] at hcl
  have hcl1 : (torso G (A 1)).IsClique (Subtype.val ⁻¹' S) := by
    have hcl := isClique_preimage_openNeighborSet_torso (G := G) (U := A 1) hC₁_comp1
    rwa [hC₁.openNeighborSet_eq] at hcl
  obtain ⟨t₀, ht₀⟩ := hW₀.1.exists_subset_bag_of_isClique (Set.toFinite _) hcl0
  obtain ⟨t₁, ht₁⟩ := hW₁.1.exists_subset_bag_of_isClique (Set.toFinite _) hcl1
  let T_glue : SimpleGraph (Fin n₀ ⊕ (Unit × Fin n₁)) := glueTree T₀ T₁ (fun _ ↦ t₀) t₁
  let X_glue : Fin n₀ ⊕ (Unit × Fin n₁) → Set V := fun
    | .inl a => Subtype.val '' X₀ a
    | .inr (_, b) => Subtype.val '' X₁ b
  have hTD_glue : G.IsTreeDecomposition T_glue X_glue := by
    refine isTreeDecomposition_iff.mpr ⟨isTree_glueTree hW₀.1.isTree hW₁.1.isTree _ _, ?_, ?_, ?_⟩
    · refine Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ?_
      by_cases hv : v ∈ A 0
      · obtain ⟨a, ha⟩ := hW₀.1.exists_mem_of_vertex ⟨v, hv⟩
        exact ⟨Sum.inl a, ⟨⟨v, hv⟩, ha, rfl⟩⟩
      · have hv1 : v ∈ A 1 := fun h ↦ hv (Or.inl h)
        obtain ⟨b, hb⟩ := hW₁.1.exists_mem_of_vertex ⟨v, hv1⟩
        exact ⟨Sum.inr ((), b), ⟨⟨v, hv1⟩, hb, rfl⟩⟩
    · intro u v huv
      obtain ⟨idx, hu, hv⟩ := hTD_A.exists_bag_of_adj huv
      fin_cases idx
      · obtain ⟨a, ha, hb⟩ := hW₀.1.exists_bag_of_adj (induce_le_torso G (A 0)
          (show (G.induce (A 0)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv))
        exact ⟨Sum.inl a, ⟨⟨u, hu⟩, ha, rfl⟩, ⟨⟨v, hv⟩, hb, rfl⟩⟩
      · obtain ⟨b, ha, hb⟩ := hW₁.1.exists_bag_of_adj (induce_le_torso G (A 1)
          (show (G.induce (A 1)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv))
        exact ⟨Sum.inr ((), b), ⟨⟨u, hu⟩, ha, rfl⟩, ⟨⟨v, hv⟩, hb, rfl⟩⟩
    · intro v
      let F : Set (Fin n₀ ⊕ (Unit × Fin n₁)) := {z | v ∈ X_glue z}
      have hreach0 : ∀ {a₁ a₂ : Fin n₀} (h₁ : Sum.inl a₁ ∈ F) (h₂ : Sum.inl a₂ ∈ F),
          (T_glue.induce F).Reachable ⟨Sum.inl a₁, h₁⟩ ⟨Sum.inl a₂, h₂⟩ := by
        intro a₁ a₂ h₁ h₂
        rcases id h₁ with ⟨⟨x, hx⟩, hx₁, rfl⟩
        rcases id h₂ with ⟨⟨y, hy⟩, hy₂, hyx⟩
        have hxeq : (⟨y, hy⟩ : A 0) = ⟨x, hx⟩ := Subtype.ext hyx
        let φ₀ : T₀.induce {i | ⟨x, hx⟩ ∈ X₀ i} →g T_glue.induce F :=
          { toFun := fun i ↦ ⟨Sum.inl i.1, ⟨⟨x, hx⟩, i.2, rfl⟩⟩
            map_rel' := fun h ↦ glueTree_adj_inl_inl.mpr h }
        exact (hW₀.1.preconnected_fiber ⟨x, hx⟩ ⟨a₁, hx₁⟩ ⟨a₂, hxeq ▸ hy₂⟩).map φ₀
      have hreach1 : ∀ {b₁ b₂ : Fin n₁} (h₁ : Sum.inr ((), b₁) ∈ F) (h₂ : Sum.inr ((), b₂) ∈ F),
          (T_glue.induce F).Reachable ⟨Sum.inr ((), b₁), h₁⟩ ⟨Sum.inr ((), b₂), h₂⟩ := by
        intro b₁ b₂ h₁ h₂
        rcases id h₁ with ⟨⟨x, hx⟩, hx₁, rfl⟩
        rcases id h₂ with ⟨⟨y, hy⟩, hy₂, hyx⟩
        have hxeq : (⟨y, hy⟩ : A 1) = ⟨x, hx⟩ := Subtype.ext hyx
        let φ₁ : T₁.induce {j | ⟨x, hx⟩ ∈ X₁ j} →g T_glue.induce F :=
          { toFun := fun j ↦ ⟨Sum.inr ((), j.1), ⟨⟨x, hx⟩, j.2, rfl⟩⟩
            map_rel' := fun h ↦ glueTree_adj_inr_inr.mpr ⟨rfl, h⟩ }
        exact (hW₁.1.preconnected_fiber ⟨x, hx⟩ ⟨b₁, hx₁⟩ ⟨b₂, hxeq ▸ hy₂⟩).map φ₁
      have hcross : ∀ {a : Fin n₀} {b : Fin n₁} (ha : Sum.inl a ∈ F) (hb : Sum.inr ((), b) ∈ F),
          (T_glue.induce F).Reachable ⟨Sum.inl a, ha⟩ ⟨Sum.inr ((), b), hb⟩ := by
        intro a b ha hb
        rcases id ha with ⟨⟨x, hx0⟩, _, rfl⟩
        rcases id hb with ⟨⟨y, hy1⟩, _, hyx⟩
        have hyx' : y = x := hyx
        have hx1 : x ∈ A 1 := hyx' ▸ hy1
        have hxS : x ∈ S := hinter ▸ ⟨hx0, hx1⟩
        have h0 : Sum.inl t₀ ∈ F := ⟨⟨x, hx0⟩, ht₀ hxS, rfl⟩
        have h1 : Sum.inr ((), t₁) ∈ F := ⟨⟨x, hx1⟩, ht₁ hxS, rfl⟩
        have hbr : (T_glue.induce F).Adj ⟨Sum.inl t₀, h0⟩ ⟨Sum.inr ((), t₁), h1⟩ :=
          glueTree_adj_inl_inr.mpr ⟨rfl, rfl⟩
        exact (hreach0 ha h0).trans (hbr.reachable.trans (hreach1 h1 hb))
      rintro ⟨a₁ | ⟨⟨⟩, b₁⟩, h₁⟩ ⟨a₂ | ⟨⟨⟩, b₂⟩, h₂⟩
      · exact hreach0 h₁ h₂
      · exact hcross h₁ h₂
      · exact (hcross h₂ h₁).symm
      · exact hreach1 h₁ h₂
  have hW_glue : G.IsTreeDecompositionOfWidthLe T_glue X_glue G.treewidth := by
    refine ⟨hTD_glue, ?_⟩
    rintro (a | ⟨⟨⟩, b⟩)
    · exact ⟨(hW₀.2 a).1.image Subtype.val, (Set.ncard_image_le (hW₀.2 a).1).trans (hW₀.2 a).2⟩
    · exact ⟨(hW₁.2 b).1.image Subtype.val, (Set.ncard_image_le (hW₁.2 b).1).trans (hW₁.2 b).2⟩
  have hind : IsInducedSeparator T_glue X_glue S := by
    refine isInducedSeparator_iff.mpr
      ⟨Sum.inl t₀, Sum.inr ((), t₁), glueTree_adj_inl_inr.mpr ⟨rfl, rfl⟩, ?_⟩
    ext v
    simp only [X_glue, Set.mem_inter_iff, Set.mem_image]
    constructor
    · intro hvS
      exact ⟨⟨⟨v, Or.inr hvS⟩, ht₀ hvS, rfl⟩, ⟨⟨v, hS_sub_C₁c hvS⟩, ht₁ hvS, rfl⟩⟩
    · rintro ⟨⟨x, _, rfl⟩, ⟨y, _, hyx⟩⟩
      exact hinter ▸ ⟨x.2, hyx ▸ y.2⟩
  exact isSafeSeparator_iff.mpr (IsSafeSeparatorForWidth.of_finite hW_glue hind)

end PropositionAcsDec

end Papers.arxiv_2202_07793
