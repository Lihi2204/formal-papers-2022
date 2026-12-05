module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dixon, "Basic Elements of Logical
   Graphs", arXiv:2208.03194, https://arxiv.org/abs/2208.03194. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03194.Components

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.List.Perm.Basic

/-!
# Normal-Form Equivalence and Full Logical-Graph Decoding

Completes Section 6 of Lucas Dixon, "Basic Elements of Logical Graphs" (`arXiv:2208.03194`,
`paper.md`, Equations (21)–(22)) by proving:

1. **Full normal-form translation (`toFormulaFull`)**: distributes over graph addition
   (`toFormulaFull_add_equiv`) and graph implication (`toFormulaFull_implies_equiv`), establishing
   BOTH Equation (21) (`toGraph_toFormulaFull`) and Equation (22) (`toFormulaFull_toGraph_equiv`)
   across the entire `ValidUnit` (and `1`-free) fragment of MILL, including graphs such as
   `⟦a ⊸ (b ⊗ (c ⊸ d))⟧_G` outside the conclusion-clique fragment.
2. **Equation (22) for Section 6's conclusion-clique translation (`toFormulaClique`)**:
   `toFormulaClique_toGraph_equiv` proves `⟦⟦F⟧_G⟧_F ⇔ F` for every `ValidUnit` MILL formula `F`
   whose graph is strongly well-formed (`IsStrongLogicalGraph`).
3. **Injectivity of `toGraph` on `ValidUnit` (`millEquiv_of_toGraph_isAlphaEquiv`)**: two
   `ValidUnit` MILL formulas with vertex alpha-equivalent logical graphs are provably equivalent
   in MILL.

The Formalization Notes disproofs and Figure 1 verifications live in
`Papers.arxiv_2208_03194.Examples`.
-/

namespace Papers.arxiv_2208_03194

public section

universe u u₁ u₂ v

/-- Connected components of `G₁.addSum G₂` are a permutation of the left- and right-embedded
connected components of `G₁` and `G₂`. -/
private theorem connectedComponents_addSum_perm {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledGraph V₁ L) (G₂ : LabelledGraph V₂ L) :
    (G₁.addSum G₂).connectedComponents.Perm
      ((G₁.connectedComponents.map (Finset.map ⟨Sum.inl, Sum.inl_injective⟩)) ++
       (G₂.connectedComponents.map (Finset.map ⟨Sum.inr, Sum.inr_injective⟩))) := by
  classical
  let S := G₁.addSum G₂
  let embL : V₁ ↪ V₁ ⊕ V₂ := ⟨Sum.inl, Sum.inl_injective⟩
  let embR : V₂ ↪ V₁ ⊕ V₂ := ⟨Sum.inr, Sum.inr_injective⟩
  have hsame_fwd : ∀ x y, S.sameComp x y →
      match x, y with
      | .inl a, .inl b => G₁.sameComp a b
      | .inr a, .inr b => G₂.sameComp a b
      | _, _ => False := by
    intro x y h
    induction h with
    | @rel x y hadj =>
        cases x <;> cases y
        · exact Relation.EqvGen.rel _ _ ((LabelledGraph.addSum_adj_inl_inl G₁ G₂ _ _).mp hadj)
        · exact LabelledGraph.addSum_adj_inl_inr G₁ G₂ _ _ hadj
        · exact LabelledGraph.addSum_adj_inr_inl G₁ G₂ _ _ hadj
        · exact Relation.EqvGen.rel _ _ ((LabelledGraph.addSum_adj_inr_inr G₁ G₂ _ _).mp hadj)
    | refl x => cases x <;> exact Relation.EqvGen.refl _
    | @symm x y _ ih =>
        cases x <;> cases y
        · exact Relation.EqvGen.symm _ _ ih
        · exact False.elim ih
        · exact False.elim ih
        · exact Relation.EqvGen.symm _ _ ih
    | @trans x y z _ _ ih1 ih2 =>
        cases x <;> cases y <;> cases z <;>
          first | exact Relation.EqvGen.trans _ _ _ ih1 ih2 | exact False.elim ih1 |
            exact False.elim ih2
  have hsame_inl : ∀ a b, G₁.sameComp a b → S.sameComp (.inl a) (.inl b) := by
    intro a b h
    induction h with
    | rel _ _ hadj =>
        exact Relation.EqvGen.rel _ _ ((LabelledGraph.addSum_adj_inl_inl G₁ G₂ _ _).mpr hadj)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hsame_inr : ∀ a b, G₂.sameComp a b → S.sameComp (.inr a) (.inr b) := by
    intro a b h
    induction h with
    | rel _ _ hadj =>
        exact Relation.EqvGen.rel _ _ ((LabelledGraph.addSum_adj_inr_inr G₁ G₂ _ _).mpr hadj)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hclsL : ∀ x ∈ G₁.verts,
      S.verts.filter (fun y => S.sameComp (.inl x) y) =
        (G₁.verts.filter (fun y => G₁.sameComp x y)).map embL := by
    intro x _
    ext z
    cases z with
    | inl a =>
        simp only [Finset.mem_filter, Finset.mem_map, S, LabelledGraph.addSum_verts,
          Finset.inl_mem_disjSum, embL, Function.Embedding.coeFn_mk, Sum.inl.injEq,
          exists_eq_right]
        exact and_congr_right fun _ => ⟨fun h => hsame_fwd (.inl x) (.inl a) h, hsame_inl x a⟩
    | inr b =>
        simp only [Finset.mem_filter, Finset.mem_map, embL, Function.Embedding.coeFn_mk,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro h
        exact hsame_fwd (.inl x) (.inr b) h.2
  have hclsR : ∀ x ∈ G₂.verts,
      S.verts.filter (fun y => S.sameComp (.inr x) y) =
        (G₂.verts.filter (fun y => G₂.sameComp x y)).map embR := by
    intro x _
    ext z
    cases z with
    | inl a =>
        simp only [Finset.mem_filter, Finset.mem_map, embR, Function.Embedding.coeFn_mk,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro h
        exact hsame_fwd (.inr x) (.inl a) h.2
    | inr b =>
        simp only [Finset.mem_filter, Finset.mem_map, S, LabelledGraph.addSum_verts,
          Finset.inr_mem_disjSum, embR, Function.Embedding.coeFn_mk, Sum.inr.injEq,
          exists_eq_right]
        exact and_congr_right fun _ => ⟨fun h => hsame_fwd (.inr x) (.inr b) h, hsame_inr x b⟩
  have hndS := S.connectedComponents_spec.1
  have hndL : (G₁.connectedComponents.map (Finset.map embL)).Nodup :=
    G₁.connectedComponents_spec.1.map (Finset.map_injective embL)
  have hndR : (G₂.connectedComponents.map (Finset.map embR)).Nodup :=
    G₂.connectedComponents_spec.1.map (Finset.map_injective embR)
  have hndApp : ((G₁.connectedComponents.map (Finset.map embL)) ++
      (G₂.connectedComponents.map (Finset.map embR))).Nodup := by
    rw [List.nodup_append]
    refine ⟨hndL, hndR, ?_⟩
    intro C hCL C' hCR hEq
    subst hEq
    rw [List.mem_map] at hCL hCR
    obtain ⟨C₁, hC₁, rfl⟩ := hCL
    obtain ⟨C₂, _, hEq'⟩ := hCR
    obtain ⟨⟨a, ha⟩, _, _⟩ := G₁.connectedComponents_spec.2.1 C₁ hC₁
    have hmem : Sum.inl a ∈ C₂.map embR := hEq' ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩
    rw [Finset.mem_map] at hmem
    obtain ⟨_, _, habs⟩ := hmem
    cases habs
  refine (List.perm_ext_iff_of_nodup hndS hndApp).mpr fun C => ?_
  simp only [List.mem_append, List.mem_map, LabelledGraph.mem_connectedComponents_iff]
  constructor
  · rintro ⟨z, hz, hC⟩
    have hCeq : C = S.verts.filter (fun y => S.sameComp z y) := by
      ext y; rw [hC y, Finset.mem_filter]
    subst hCeq
    rw [LabelledGraph.addSum_verts] at hz
    cases z with
    | inl x =>
        have hx := Finset.inl_mem_disjSum.mp hz
        refine Or.inl ⟨G₁.verts.filter (fun y => G₁.sameComp x y),
          ⟨x, hx, fun y => Finset.mem_filter⟩, (hclsL x hx).symm⟩
    | inr y =>
        have hy := Finset.inr_mem_disjSum.mp hz
        refine Or.inr ⟨G₂.verts.filter (fun z => G₂.sameComp y z),
          ⟨y, hy, fun z => Finset.mem_filter⟩, (hclsR y hy).symm⟩
  · rintro (⟨C₁, ⟨x, hx, hC₁⟩, rfl⟩ | ⟨C₂, ⟨y, hy, hC₂⟩, rfl⟩)
    · have hC₁eq : C₁ = G₁.verts.filter (fun y => G₁.sameComp x y) := by
        ext z; rw [hC₁ z, Finset.mem_filter]
      rw [hC₁eq, ← hclsL x hx]
      exact ⟨.inl x, by rw [LabelledGraph.addSum_verts]; exact Finset.inl_mem_disjSum.mpr hx,
        fun z => Finset.mem_filter⟩
    · have hC₂eq : C₂ = G₂.verts.filter (fun z => G₂.sameComp y z) := by
        ext z; rw [hC₂ z, Finset.mem_filter]
      rw [hC₂eq, ← hclsR y hy]
      exact ⟨.inr y, by rw [LabelledGraph.addSum_verts]; exact Finset.inr_mem_disjSum.mpr hy,
        fun z => Finset.mem_filter⟩

/-- Alpha-equivalent graphs have the same number of connected components. -/
public theorem IsAlphaEquiv.connectedComponents_length_eq {V₁ : Type u₁} {V₂ : Type u₂}
    {L : Type v} {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L} (hα : IsAlphaEquiv G₁ G₂) :
    G₁.connectedComponents.length = G₂.connectedComponents.length := by
  classical
  obtain ⟨e⟩ := isAlphaEquiv_iff.mp hα
  let mapSet : Finset V₁ → Finset V₂ := fun S =>
    G₂.verts.filter fun y => ∃ hx : y ∈ G₂.verts, (e.toEquiv.symm ⟨y, hx⟩).val ∈ S
  have hmem : ∀ C₂, C₂ ∈ G₁.connectedComponents.map mapSet ↔ C₂ ∈ G₂.connectedComponents := by
    intro C₂
    simp only [List.mem_map, LabelledGraph.mem_connectedComponents_iff]
    constructor
    · rintro ⟨C₁, ⟨x, hx, hC₁⟩, rfl⟩
      refine ⟨(e.toEquiv ⟨x, hx⟩).val, (e.toEquiv ⟨x, hx⟩).property, fun y => ?_⟩
      simp only [mapSet, Finset.mem_filter]
      constructor
      · rintro ⟨hy, _, hy1⟩
        refine ⟨hy, ?_⟩
        have hxy := ((hC₁ _).mp hy1).2
        have hsc := (LabelledGraph.AlphaEquiv.map_sameComp e
          (x := ⟨x, hx⟩) (y := e.toEquiv.symm ⟨y, hy⟩)).mpr hxy
        have heq : (e.toEquiv (e.toEquiv.symm ⟨y, hy⟩)).val = y :=
          congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)
        rwa [heq] at hsc
      · rintro ⟨hy, hxy⟩
        refine ⟨hy, hy, (hC₁ _).mpr ⟨(e.toEquiv.symm ⟨y, hy⟩).property, ?_⟩⟩
        have hsc := (LabelledGraph.AlphaEquiv.map_sameComp e
          (x := ⟨x, hx⟩) (y := e.toEquiv.symm ⟨y, hy⟩)).mp
        have heq : (e.toEquiv (e.toEquiv.symm ⟨y, hy⟩)).val = y :=
          congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)
        rw [heq] at hsc; exact hsc hxy
    · rintro ⟨y₀, hy₀, hC₂⟩
      let x₀ := e.toEquiv.symm ⟨y₀, hy₀⟩
      refine ⟨G₁.verts.filter fun z => G₁.sameComp x₀.val z,
        ⟨x₀.val, x₀.property, fun z => Finset.mem_filter⟩, ?_⟩
      ext y
      rw [hC₂ y]
      simp only [mapSet, Finset.mem_filter]
      constructor
      · rintro ⟨hy, _, _, hxy⟩
        refine ⟨hy, ?_⟩
        have hsc := (LabelledGraph.AlphaEquiv.map_sameComp e
          (x := x₀) (y := e.toEquiv.symm ⟨y, hy⟩)).mpr hxy
        have heq1 : (e.toEquiv x₀).val = y₀ :=
          congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y₀, hy₀⟩)
        have heq2 : (e.toEquiv (e.toEquiv.symm ⟨y, hy⟩)).val = y :=
          congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)
        rwa [heq1, heq2] at hsc
      · rintro ⟨hy, hyy⟩
        refine ⟨hy, hy, (e.toEquiv.symm ⟨y, hy⟩).property, ?_⟩
        have hsc := (LabelledGraph.AlphaEquiv.map_sameComp e
          (x := x₀) (y := e.toEquiv.symm ⟨y, hy⟩)).mp
        have heq1 : (e.toEquiv x₀).val = y₀ :=
          congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y₀, hy₀⟩)
        have heq2 : (e.toEquiv (e.toEquiv.symm ⟨y, hy⟩)).val = y :=
          congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)
        rw [heq1, heq2] at hsc; exact hsc hyy
  have hnd : (G₁.connectedComponents.map mapSet).Nodup := by
    rw [List.nodup_map_iff_inj_on G₁.connectedComponents_spec.1]
    intro C₁ hC₁ C₂ hC₂ heq
    have hsub1 := (G₁.connectedComponents_spec.2.1 C₁ hC₁).2.1
    have hsub2 := (G₁.connectedComponents_spec.2.1 C₂ hC₂).2.1
    ext x
    by_cases hx : x ∈ G₁.verts
    · have hy : (e.toEquiv ⟨x, hx⟩).val ∈ mapSet C₁ ↔ (e.toEquiv ⟨x, hx⟩).val ∈ mapSet C₂ := by
        rw [heq]
      simp only [mapSet, Finset.mem_filter, (e.toEquiv ⟨x, hx⟩).property, exists_true_left,
        true_and] at hy
      have hinv := e.toEquiv.symm_apply_apply ⟨x, hx⟩
      simpa only [hinv] using hy
    · exact iff_of_false (fun h => hx (hsub1 h)) (fun h => hx (hsub2 h))
  have hperm := (List.perm_ext_iff_of_nodup hnd G₂.connectedComponents_spec.1).mpr hmem
  rw [← List.length_map mapSet, hperm.length_eq]

/-- `toFormulaFull` distributes over disjoint graph sums modulo `TensorEquiv`. -/
private theorem toFormulaFull_add_te {V : Type u} {L : Type v} [VertexNameSpace V]
    {G₁ G₂ : LabelledGraph V L} (h₁ : G₁.verts.Nonempty) (h₂ : G₂.verts.Nonempty) :
    TensorEquiv (toFormulaFull (G₁.add G₂)) (.tensor (toFormulaFull G₁) (toFormulaFull G₂)) := by
  let S := G₁.addSum G₂
  let embL : V ↪ V ⊕ V := ⟨Sum.inl, Sum.inl_injective⟩
  let embR : V ↪ V ⊕ V := ⟨Sum.inr, Sum.inr_injective⟩
  have hαS : IsAlphaEquiv (G₁.add G₂) S := (IsAlphaEquiv.of_equiv (G₁.addAlphaEquivSum G₂)).symm
  have hSne : S.verts.Nonempty := by
    obtain ⟨a, ha⟩ := h₁
    exact ⟨.inl a, by rw [LabelledGraph.addSum_verts]; exact Finset.inl_mem_disjSum.mpr ha⟩
  have hindL : ∀ C ⊆ G₁.verts, IsAlphaEquiv (S.induce (C.map embL)) (G₁.induce C) := by
    intro C _
    refine IsAlphaEquiv.of_equiv
      { toEquiv :=
          { toFun := fun ⟨y, hy⟩ =>
              have hmem := (LabelledGraph.mem_induce_verts.mp hy).2
              ⟨(Finset.mem_map.mp hmem).choose, LabelledGraph.mem_induce_verts.mpr
                ⟨by
                  have h1 := (LabelledGraph.mem_induce_verts.mp hy).1
                  have h2 := (Finset.mem_map.mp hmem).choose_spec.2
                  rw [LabelledGraph.addSum_verts] at h1
                  rw [← h2] at h1
                  exact Finset.inl_mem_disjSum.mp h1,
                 (Finset.mem_map.mp hmem).choose_spec.1⟩⟩
            invFun := fun ⟨x, hx⟩ =>
              ⟨.inl x, LabelledGraph.mem_induce_verts.mpr
                ⟨by rw [LabelledGraph.addSum_verts]
                    exact Finset.inl_mem_disjSum.mpr (LabelledGraph.mem_induce_verts.mp hx).1,
                 Finset.mem_map.mpr ⟨x, (LabelledGraph.mem_induce_verts.mp hx).2, rfl⟩⟩⟩
            left_inv := fun ⟨y, hy⟩ => by
              apply Subtype.ext
              exact (Finset.mem_map.mp (LabelledGraph.mem_induce_verts.mp hy).2).choose_spec.2
            right_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext
              have hm : Sum.inl x ∈ C.map embL :=
                Finset.mem_map.mpr ⟨x, (LabelledGraph.mem_induce_verts.mp hx).2, rfl⟩
              exact Sum.inl_injective (Finset.mem_map.mp hm).choose_spec.2 }
        map_label := fun ⟨y, hy⟩ => by
          have hm := (LabelledGraph.mem_induce_verts.mp hy).2
          have hx := (Finset.mem_map.mp hm).choose_spec
          change (G₁.induce C).label (Finset.mem_map.mp hm).choose = (S.induce (C.map embL)).label y
          rw [LabelledGraph.induce_label_of_mem hx.1, LabelledGraph.induce_label_of_mem hm]
          conv_rhs => rw [← hx.2]
          exact (LabelledGraph.addSum_label_inl G₁ G₂ _).symm
        map_adj := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => by
          have hm₁ := (LabelledGraph.mem_induce_verts.mp hy₁).2
          have hm₂ := (LabelledGraph.mem_induce_verts.mp hy₂).2
          have hx₁ := (Finset.mem_map.mp hm₁).choose_spec
          have hx₂ := (Finset.mem_map.mp hm₂).choose_spec
          change (G₁.induce C).edges.Adj (Finset.mem_map.mp hm₁).choose
            (Finset.mem_map.mp hm₂).choose ↔ (S.induce (C.map embL)).edges.Adj y₁ y₂
          simp only [LabelledGraph.induce_adj, hx₁.1, hx₂.1, hm₁, hm₂, true_and]
          conv_rhs => rw [← hx₁.2, ← hx₂.2]
          exact (LabelledGraph.addSum_adj_inl_inl G₁ G₂ _ _).symm }
  have hindR : ∀ C ⊆ G₂.verts, IsAlphaEquiv (S.induce (C.map embR)) (G₂.induce C) := by
    intro C _
    refine IsAlphaEquiv.of_equiv
      { toEquiv :=
          { toFun := fun ⟨y, hy⟩ =>
              have hmem := (LabelledGraph.mem_induce_verts.mp hy).2
              ⟨(Finset.mem_map.mp hmem).choose, LabelledGraph.mem_induce_verts.mpr
                ⟨by
                  have h1 := (LabelledGraph.mem_induce_verts.mp hy).1
                  have h2 := (Finset.mem_map.mp hmem).choose_spec.2
                  rw [LabelledGraph.addSum_verts] at h1
                  rw [← h2] at h1
                  exact Finset.inr_mem_disjSum.mp h1,
                 (Finset.mem_map.mp hmem).choose_spec.1⟩⟩
            invFun := fun ⟨x, hx⟩ =>
              ⟨.inr x, LabelledGraph.mem_induce_verts.mpr
                ⟨by rw [LabelledGraph.addSum_verts]
                    exact Finset.inr_mem_disjSum.mpr (LabelledGraph.mem_induce_verts.mp hx).1,
                 Finset.mem_map.mpr ⟨x, (LabelledGraph.mem_induce_verts.mp hx).2, rfl⟩⟩⟩
            left_inv := fun ⟨y, hy⟩ => by
              apply Subtype.ext
              exact (Finset.mem_map.mp (LabelledGraph.mem_induce_verts.mp hy).2).choose_spec.2
            right_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext
              have hm : Sum.inr x ∈ C.map embR :=
                Finset.mem_map.mpr ⟨x, (LabelledGraph.mem_induce_verts.mp hx).2, rfl⟩
              exact Sum.inr_injective (Finset.mem_map.mp hm).choose_spec.2 }
        map_label := fun ⟨y, hy⟩ => by
          have hm := (LabelledGraph.mem_induce_verts.mp hy).2
          have hx := (Finset.mem_map.mp hm).choose_spec
          change (G₂.induce C).label (Finset.mem_map.mp hm).choose = (S.induce (C.map embR)).label y
          rw [LabelledGraph.induce_label_of_mem hx.1, LabelledGraph.induce_label_of_mem hm]
          conv_rhs => rw [← hx.2]
          exact (LabelledGraph.addSum_label_inr G₁ G₂ _).symm
        map_adj := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => by
          have hm₁ := (LabelledGraph.mem_induce_verts.mp hy₁).2
          have hm₂ := (LabelledGraph.mem_induce_verts.mp hy₂).2
          have hx₁ := (Finset.mem_map.mp hm₁).choose_spec
          have hx₂ := (Finset.mem_map.mp hm₂).choose_spec
          change (G₂.induce C).edges.Adj (Finset.mem_map.mp hm₁).choose
            (Finset.mem_map.mp hm₂).choose ↔ (S.induce (C.map embR)).edges.Adj y₁ y₂
          simp only [LabelledGraph.induce_adj, hx₁.1, hx₂.1, hm₁, hm₂, true_and]
          conv_rhs => rw [← hx₁.2, ← hx₂.2]
          exact (LabelledGraph.addSum_adj_inr_inr G₁ G₂ _ _).symm }
  have h1 := toFormulaFull_congr_te hαS
  have h2 := toFormulaFull_eq_tensorList_components_te hSne
  have h3 := tensorList_perm_te
    ((connectedComponents_addSum_perm G₁ G₂).map fun C => toFormulaFull (S.induce C))
  rw [List.map_append, List.map_map, List.map_map] at h3
  have h4 := tensorList_append_te
    (G₁.connectedComponents.map ((fun C => toFormulaFull (S.induce C)) ∘ Finset.map embL))
    (G₂.connectedComponents.map ((fun C => toFormulaFull (S.induce C)) ∘ Finset.map embR))
  have hL : TensorEquiv
      (tensorList (G₁.connectedComponents.map ((fun C => toFormulaFull (S.induce C)) ∘
        Finset.map embL)))
      (toFormulaFull G₁) := by
    refine (tensorList_congr_te ?_).trans (toFormulaFull_eq_tensorList_components_te h₁).symm
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro C hC
    exact toFormulaFull_congr_te (hindL C (G₁.connectedComponents_spec.2.1 C hC).2.1)
  have hR : TensorEquiv
      (tensorList (G₂.connectedComponents.map ((fun C => toFormulaFull (S.induce C)) ∘
        Finset.map embR)))
      (toFormulaFull G₂) := by
    refine (tensorList_congr_te ?_).trans (toFormulaFull_eq_tensorList_components_te h₂).symm
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro C hC
    exact toFormulaFull_congr_te (hindR C (G₂.connectedComponents_spec.2.1 C hC).2.1)
  exact h1.trans (h2.trans (h3.trans (h4.trans (TensorEquiv.tensor hL hR))))

/-- `toFormulaFull` maps the disjoint sum `G₁ + G₂` of two nonempty graphs to the tensor of
their decoded formulas (modulo MILL equivalence). -/
public theorem toFormulaFull_add_equiv {V : Type u} {L : Type v} [VertexNameSpace V]
    {G₁ G₂ : LabelledGraph V L} (h₁ : G₁.verts.Nonempty) (h₂ : G₂.verts.Nonempty) :
    MillEquiv (toFormulaFull (G₁.add G₂)) (.tensor (toFormulaFull G₁) (toFormulaFull G₂)) :=
  (toFormulaFull_add_te h₁ h₂).toMillEquiv

/-- `toFormulaFull` distributes over graph implication `H → K` modulo `TensorEquiv` when `H, K`
are nonempty strict graphs and `K` is either a single vertex or disconnected. -/
private theorem toFormulaFull_implies_te {V : Type u} {L : Type v} [VertexNameSpace V]
    {H K : LabelledGraph V L} (hH : H.IsStrict) (hK : K.IsStrict)
    (hHne : H.verts.Nonempty) (hKne : K.verts.Nonempty)
    (hKshape : K.verts.card = 1 ∨ 2 ≤ K.connectedComponents.length) :
    TensorEquiv (toFormulaFull (H.implies K)) (.lolli (toFormulaFull H) (toFormulaFull K)) := by
  classical
  let G := H.implies K
  have hcardG : G.verts.card = H.verts.card + K.verts.card := by
    have hα := (IsAlphaEquiv.of_equiv (H.impliesAlphaEquivSum K)).card_verts
    rw [← hα, LabelledGraph.impliesSum_verts, Finset.card_disjSum]
  have hHpos : 0 < H.verts.card := Finset.card_pos.mpr hHne
  have hKpos : 0 < K.verts.card := Finset.card_pos.mpr hKne
  have hGge2 : 2 ≤ G.verts.card := by omega
  have hcomp : ¬ 2 ≤ G.connectedComponents.length := by
    rw [LabelledGraph.connectedComponents_implies_length_one hH hK hHne hKne]; omega
  obtain ⟨_, hprem, hconc⟩ := LabelledGraph.topSplit_implies hH hK hKne hKshape
  have hPne : G.topPremiseVerts.Nonempty := by
    rw [hprem]; exact Finset.Nonempty.map (f := VertexNameSpace.inl) hHne
  have hCne : G.topConclusionVerts.Nonempty := by
    rw [hconc]; exact Finset.Nonempty.map (f := VertexNameSpace.inr) hKne
  have hindH : IsAlphaEquiv (G.induce G.topPremiseVerts) H := by
    rw [hprem]
    refine IsAlphaEquiv.of_equiv
      { toEquiv :=
          { toFun := fun ⟨y, hy⟩ =>
              have hm := (LabelledGraph.mem_induce_verts.mp hy).2
              ⟨(Finset.mem_map.mp hm).choose, (Finset.mem_map.mp hm).choose_spec.1⟩
            invFun := fun ⟨x, hx⟩ =>
              ⟨VertexNameSpace.inl x, LabelledGraph.mem_induce_verts.mpr
                ⟨by rw [LabelledGraph.implies_verts, LabelledGraph.mem_add_verts]
                    exact Or.inl ⟨x, hx, rfl⟩,
                 Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩⟩
            left_inv := fun ⟨y, hy⟩ => by
              apply Subtype.ext
              exact (Finset.mem_map.mp (LabelledGraph.mem_induce_verts.mp hy).2).choose_spec.2
            right_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext
              have hm : VertexNameSpace.inl x ∈ H.verts.map VertexNameSpace.inl :=
                Finset.mem_map.mpr ⟨x, hx, rfl⟩
              exact VertexNameSpace.inl.injective (Finset.mem_map.mp hm).choose_spec.2 }
        map_label := fun ⟨y, hy⟩ => by
          have hm := (LabelledGraph.mem_induce_verts.mp hy).2
          have hx := (Finset.mem_map.mp hm).choose_spec
          change H.label (Finset.mem_map.mp hm).choose =
            (G.induce (H.verts.map VertexNameSpace.inl)).label y
          rw [LabelledGraph.induce_label_of_mem hm]
          conv_rhs => rw [← hx.2]
          dsimp only [G]
          rw [LabelledGraph.implies_label, LabelledGraph.add_label_inl]
        map_adj := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => by
          have hm₁ := (LabelledGraph.mem_induce_verts.mp hy₁).2
          have hm₂ := (LabelledGraph.mem_induce_verts.mp hy₂).2
          have hx₁ := (Finset.mem_map.mp hm₁).choose_spec
          have hx₂ := (Finset.mem_map.mp hm₂).choose_spec
          change H.edges.Adj (Finset.mem_map.mp hm₁).choose (Finset.mem_map.mp hm₂).choose ↔
            (G.induce (H.verts.map VertexNameSpace.inl)).edges.Adj y₁ y₂
          simp only [LabelledGraph.induce_adj, hm₁, hm₂, true_and]
          conv_rhs => rw [← hx₁.2, ← hx₂.2]
          dsimp only [G]
          rw [LabelledGraph.implies_adj]
          constructor
          · intro h; exact Or.inl ⟨_, _, rfl, rfl, h⟩
          · rintro (⟨a, b, ha, hb, hab⟩ | ⟨a, _, ha, _, _⟩ | ⟨_, _, _, _, _, hb⟩)
            · rw [← VertexNameSpace.inl.injective ha, ← VertexNameSpace.inl.injective hb]; exact hab
            · exact False.elim (VertexNameSpace.disjoint _ a ha.symm)
            · exact False.elim (VertexNameSpace.disjoint _ _ hb.symm) }
  have hindK : IsAlphaEquiv (G.induce G.topConclusionVerts) K := by
    rw [hconc]
    refine IsAlphaEquiv.of_equiv
      { toEquiv :=
          { toFun := fun ⟨y, hy⟩ =>
              have hm := (LabelledGraph.mem_induce_verts.mp hy).2
              ⟨(Finset.mem_map.mp hm).choose, (Finset.mem_map.mp hm).choose_spec.1⟩
            invFun := fun ⟨x, hx⟩ =>
              ⟨VertexNameSpace.inr x, LabelledGraph.mem_induce_verts.mpr
                ⟨by rw [LabelledGraph.implies_verts, LabelledGraph.mem_add_verts]
                    exact Or.inr ⟨x, hx, rfl⟩,
                 Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩⟩
            left_inv := fun ⟨y, hy⟩ => by
              apply Subtype.ext
              exact (Finset.mem_map.mp (LabelledGraph.mem_induce_verts.mp hy).2).choose_spec.2
            right_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext
              have hm : VertexNameSpace.inr x ∈ K.verts.map VertexNameSpace.inr :=
                Finset.mem_map.mpr ⟨x, hx, rfl⟩
              exact VertexNameSpace.inr.injective (Finset.mem_map.mp hm).choose_spec.2 }
        map_label := fun ⟨y, hy⟩ => by
          have hm := (LabelledGraph.mem_induce_verts.mp hy).2
          have hx := (Finset.mem_map.mp hm).choose_spec
          change K.label (Finset.mem_map.mp hm).choose =
            (G.induce (K.verts.map VertexNameSpace.inr)).label y
          rw [LabelledGraph.induce_label_of_mem hm]
          conv_rhs => rw [← hx.2]
          dsimp only [G]
          rw [LabelledGraph.implies_label, LabelledGraph.add_label_inr]
        map_adj := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => by
          have hm₁ := (LabelledGraph.mem_induce_verts.mp hy₁).2
          have hm₂ := (LabelledGraph.mem_induce_verts.mp hy₂).2
          have hx₁ := (Finset.mem_map.mp hm₁).choose_spec
          have hx₂ := (Finset.mem_map.mp hm₂).choose_spec
          change K.edges.Adj (Finset.mem_map.mp hm₁).choose (Finset.mem_map.mp hm₂).choose ↔
            (G.induce (K.verts.map VertexNameSpace.inr)).edges.Adj y₁ y₂
          simp only [LabelledGraph.induce_adj, hm₁, hm₂, true_and]
          conv_rhs => rw [← hx₁.2, ← hx₂.2]
          dsimp only [G]
          rw [LabelledGraph.implies_adj]
          constructor
          · intro h; exact Or.inr (Or.inl ⟨_, _, rfl, rfl, h⟩)
          · rintro (⟨a, _, ha, _, _⟩ | ⟨a, b, ha, hb, hab⟩ | ⟨a, _, _, _, ha, _⟩)
            · exact False.elim (VertexNameSpace.disjoint a _ ha)
            · rw [← VertexNameSpace.inr.injective ha, ← VertexNameSpace.inr.injective hb]; exact hab
            · exact False.elim (VertexNameSpace.disjoint a _ ha) }
  have hstep := toFormulaFull_of_topSplit_te hGge2 hcomp hPne hCne
  exact hstep.trans (TensorEquiv.lolli (toFormulaFull_congr_te hindH)
    (toFormulaFull_congr_te hindK))

/-- `toFormulaFull` maps `H → K` to `toFormulaFull H ⊸ toFormulaFull K` (modulo MILL equivalence)
whenever `H, K` are nonempty strict graphs and `K` is a single vertex or disconnected. -/
public theorem toFormulaFull_implies_equiv {V : Type u} {L : Type v} [VertexNameSpace V]
    {H K : LabelledGraph V L} (hH : H.IsStrict) (hK : K.IsStrict)
    (hHne : H.verts.Nonempty) (hKne : K.verts.Nonempty)
    (hKshape : K.verts.card = 1 ∨ 2 ≤ K.connectedComponents.length) :
    MillEquiv (toFormulaFull (H.implies K)) (.lolli (toFormulaFull H) (toFormulaFull K)) :=
  (toFormulaFull_implies_te hH hK hHne hKne hKshape).toMillEquiv

/-! ### Equations (21)–(22): Full Round-Trip Equivalence on `ValidUnit` MILL -/

/-- Structural size of a MILL formula. -/
@[expose]
public def Formula.size {L : Type v} : Formula L → ℕ
  | .atom _ => 1
  | .one => 1
  | .tensor A B => A.size + B.size + 1
  | .lolli A B => A.size + B.size + 1

/-- Uncurry a right-nested implication `A ⊸ (B₁ ⊸ ... ⊸ B_k)` into `((A ⊗ B₁) ⊗ ...) ⊸ B_k`
with non-implication consequent `B_k`. -/
@[expose]
public def Formula.uncurry {L : Type v} : Formula L → Formula L → Formula L × Formula L
  | A, .lolli B₁ B₂ => Formula.uncurry (.tensor A B₁) B₂
  | A, B => (A, B)

/-- Specification of `Formula.uncurry`: preserves `OneFree`, total size, `MillEquiv`, and `toGraph`
up to alpha-equivalence, while ensuring the consequent is not an implication. -/
public theorem Formula.uncurry_spec {V : Type u} {L : Type v} [VertexNameSpace V] :
    ∀ (B A : Formula L), A.OneFree → B.OneFree →
      let p := Formula.uncurry A B
      p.1.OneFree ∧ p.2.OneFree ∧
      p.1.size + p.2.size = A.size + B.size ∧
      MillEquiv (.lolli p.1 p.2) (.lolli A B) ∧
      IsAlphaEquiv (toGraph (V := V) (.lolli p.1 p.2)) (toGraph (V := V) (.lolli A B)) ∧
      ∀ X Y, p.2 ≠ .lolli X Y
  | .atom l, A, hA, _ => ⟨hA, trivial, rfl, .refl _, .refl _, fun _ _ h => by cases h⟩
  | .one, _, _, hB => False.elim hB
  | .tensor B₁ B₂, A, hA, hB => ⟨hA, hB, rfl, .refl _, .refl _, fun _ _ h => by cases h⟩
  | .lolli B₁ B₂, A, hA, hB => by
      obtain ⟨h1, h2, hsize, hme, hα, hnot⟩ :=
        Formula.uncurry_spec (V := V) B₂ (.tensor A B₁) ⟨hA, hB.1⟩ hB.2
      refine ⟨h1, h2, ?_, hme.trans (millEquiv_curry A B₁ B₂),
        hα.trans (toGraph_curry (V := V) (A := A) (B := B₁) (C := B₂) hB.2.hasAtom), hnot⟩
      dsimp only [Formula.uncurry, Formula.size] at hsize ⊢
      omega

/-- Every `1`-free non-implication formula translates to a graph that is either a single vertex
or disconnected (`≥ 2` connected components). -/
public theorem toGraph_shape_of_not_lolli {V : Type u} {L : Type v} [VertexNameSpace V]
    {B : Formula L} (hB : B.OneFree) (hnot : ∀ X Y, B ≠ .lolli X Y) :
    (toGraph (V := V) B).verts.card = 1 ∨
      2 ≤ (toGraph (V := V) B).connectedComponents.length := by
  cases B with
  | atom l =>
      left
      simp only [toGraph_atom, LabelledGraph.singleton_verts, Finset.card_singleton]
  | one => exact False.elim hB
  | lolli X Y => exact False.elim (hnot X Y rfl)
  | tensor X Y =>
      right
      have hXne : (toGraph (V := V) X).verts.Nonempty :=
        (toGraph_verts_nonempty_iff X).mpr hB.1.hasAtom
      have hYne : (toGraph (V := V) Y).verts.Nonempty :=
        (toGraph_verts_nonempty_iff Y).mpr hB.2.hasAtom
      have hlenEq := (IsAlphaEquiv.of_equiv
        ((toGraph (V := V) X).addAlphaEquivSum (toGraph (V := V) Y))).connectedComponents_length_eq
      rw [toGraph_tensor, ← hlenEq, (connectedComponents_addSum_perm _ _).length_eq,
        List.length_append, List.length_map, List.length_map]
      obtain ⟨x, hx⟩ := hXne
      obtain ⟨Cx, hCx, _⟩ := (toGraph (V := V) X).connectedComponents_spec.2.2.2.1 x hx
      obtain ⟨y, hy⟩ := hYne
      obtain ⟨Cy, hCy, _⟩ := (toGraph (V := V) Y).connectedComponents_spec.2.2.2.1 y hy
      have h1 := List.length_pos_of_mem hCx
      have h2 := List.length_pos_of_mem hCy
      omega

/-- Equation (22) on `1`-free MILL formulas: `toFormulaFull (toGraph F) ⇔ F`. -/
public theorem toFormulaFull_toGraph_equiv_oneFree {V : Type u} {L : Type v} [VertexNameSpace V] :
    ∀ (n : ℕ) (F : Formula L), F.size ≤ n → F.OneFree →
      MillEquiv (toFormulaFull (toGraph (V := V) F)) F
  | 0, F, hle, _ => by cases F <;> simp [Formula.size] at hle
  | n + 1, .atom l, _, _ => by
      rw [toGraph_atom, toFormulaFull_singleton]
      exact .refl (.atom l)
  | _ + 1, .one, _, h1 => False.elim h1
  | n + 1, .tensor A B, hle, h1 => by
      have hA : A.size ≤ n := by dsimp only [Formula.size] at hle; omega
      have hB : B.size ≤ n := by dsimp only [Formula.size] at hle; omega
      have hAne := (toGraph_verts_nonempty_iff (V := V) A).mpr h1.1.hasAtom
      have hBne := (toGraph_verts_nonempty_iff (V := V) B).mpr h1.2.hasAtom
      rw [toGraph_tensor]
      exact (toFormulaFull_add_equiv hAne hBne).trans
        (MillEquiv.tensor (toFormulaFull_toGraph_equiv_oneFree n A hA h1.1)
          (toFormulaFull_toGraph_equiv_oneFree n B hB h1.2))
  | n + 1, .lolli A B, hle, h1 => by
      obtain ⟨hA', hB', hsize, hme, hα, hnot⟩ := Formula.uncurry_spec (V := V) B A h1.1 h1.2
      set p := Formula.uncurry A B
      have hA'pos : 0 < p.1.size := by cases p.1 <;> simp [Formula.size]
      have hB'pos : 0 < p.2.size := by cases p.2 <;> simp [Formula.size]
      have hA'le : p.1.size ≤ n := by dsimp only [Formula.size] at hle; omega
      have hB'le : p.2.size ≤ n := by dsimp only [Formula.size] at hle; omega
      have hHst := (LabelledGraph.isLogicalGraph_iff.mp (toGraph_isLogicalGraph (V := V) p.1)).1
      have hKst := (LabelledGraph.isLogicalGraph_iff.mp (toGraph_isLogicalGraph (V := V) p.2)).1
      have hHne := (toGraph_verts_nonempty_iff (V := V) p.1).mpr hA'.hasAtom
      have hKne := (toGraph_verts_nonempty_iff (V := V) p.2).mpr hB'.hasAtom
      have hKsh := toGraph_shape_of_not_lolli (V := V) hB' hnot
      have hstep1 := toFormulaFull_congr hα.symm
      rw [toGraph_lolli (V := V) (A := p.1) (B := p.2)] at hstep1
      have hstep2 := toFormulaFull_implies_equiv hHst hKst hHne hKne hKsh
      have hstep3 := MillEquiv.lolli (toFormulaFull_toGraph_equiv_oneFree (V := V) n p.1 hA'le hA')
        (toFormulaFull_toGraph_equiv_oneFree (V := V) n p.2 hB'le hB')
      exact hstep1.trans (hstep2.trans (hstep3.trans hme))

/-- Section 6, Equation (22) (`paper.md:376`) across ALL `ValidUnit` MILL formulas via
`toFormulaFull`: `toFormulaFull ⟦F⟧_G ⇔ F`. -/
public theorem toFormulaFull_toGraph_equiv {V : Type u} {L : Type v} [VertexNameSpace V]
    {F : Formula L} (hV : F.ValidUnit) :
    MillEquiv (toFormulaFull (toGraph (V := V) F)) F := by
  by_cases hA : F.hasAtom = true
  · have h1 := toFormulaFull_congr (toGraph_stripOne_isAlphaEquiv (V := V) hV)
    have h2 := toFormulaFull_toGraph_equiv_oneFree (V := V) F.stripOne.size F.stripOne le_rfl
      (F.stripOne_oneFree hV hA)
    exact h1.trans (h2.trans (F.millEquiv_stripOne hV).symm)
  · have hAf : F.hasAtom = false := Bool.eq_false_iff.mpr hA
    have hemp : (toGraph (V := V) F).verts = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty, toGraph_verts_nonempty_iff]
      exact hA
    rw [toFormulaFull_empty_verts hemp]
    exact (Formula.millEquiv_one_of_hasAtom_false hAf).symm

/-- Section 6, Equation (22) (`paper.md:376`) for Section 6's conclusion-clique translation
`toFormulaClique` on all `ValidUnit` MILL formulas whose logical graph is strongly well-formed. -/
public theorem toFormulaClique_toGraph_equiv {V : Type u} {L : Type v} [VertexNameSpace V]
    {F : Formula L} (hV : F.ValidUnit) (hS : (toGraph (V := V) F).IsStrongLogicalGraph) :
    MillEquiv (toFormulaClique (toGraph (V := V) F)) F := by
  have h1 := toGraph_toFormulaClique (V := V) hS
  have h2 := toFormulaFull_congr h1
  have h3 := toFormulaFull_toGraph_equiv (V := V) (toFormulaClique_validUnit hS)
  have h4 := toFormulaFull_toGraph_equiv (V := V) hV
  exact h3.symm.trans (h2.trans h4)

/-- Injectivity of `toGraph` on `ValidUnit` MILL formulas: alpha-equivalent graphs imply provably
equivalent MILL formulas. -/
public theorem millEquiv_of_toGraph_isAlphaEquiv {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [VertexNameSpace V₁] [VertexNameSpace V₂] {F₁ F₂ : Formula L}
    (hV₁ : F₁.ValidUnit) (hV₂ : F₂.ValidUnit)
    (hα : IsAlphaEquiv (toGraph (V := V₁) F₁) (toGraph (V := V₂) F₂)) :
    MillEquiv F₁ F₂ :=
  (toFormulaFull_toGraph_equiv (V := V₁) hV₁).symm.trans
    ((toFormulaFull_congr hα).trans (toFormulaFull_toGraph_equiv (V := V₂) hV₂))

/-- `toGraph` is independent of the choice of ambient `VertexNameSpace` up to alpha-equivalence. -/
public theorem toGraph_isAlphaEquiv_changeType {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [VertexNameSpace V₁] [VertexNameSpace V₂] (F : Formula L) :
    IsAlphaEquiv (toGraph (V := V₁) F) (toGraph (V := V₂) F) := by
  induction F with
  | atom l =>
      rw [toGraph_atom, toGraph_atom]
      exact LabelledGraph.isAlphaEquiv_singleton_of_verts_eq_singleton
        (LabelledGraph.singleton_verts l) (LabelledGraph.singleton_label_base l)
        (by ext x y; simp only [LabelledGraph.singleton_adj, Digraph.bot_adj])
  | one =>
      rw [toGraph_one, toGraph_one]
      refine IsAlphaEquiv.of_equiv
        { toEquiv :=
            { toFun := fun ⟨_, hx⟩ => False.elim (by rw [LabelledGraph.empty_verts] at hx; cases hx)
              invFun := fun ⟨_,
                hx⟩ => False.elim (by rw [LabelledGraph.empty_verts] at hx; cases hx)
              left_inv := fun ⟨_, hx⟩ =>
                False.elim (by rw [LabelledGraph.empty_verts] at hx; cases hx)
              right_inv := fun ⟨_, hx⟩ =>
                False.elim (by rw [LabelledGraph.empty_verts] at hx; cases hx) }
          map_label := fun ⟨_, hx⟩ => False.elim (by rw [LabelledGraph.empty_verts] at hx; cases hx)
          map_adj := fun ⟨_, hx⟩ _ =>
            False.elim (by rw [LabelledGraph.empty_verts] at hx; cases hx) }
  | tensor A B ihA ihB =>
      rw [toGraph_tensor, toGraph_tensor]
      obtain ⟨eA⟩ := isAlphaEquiv_iff.mp ihA
      obtain ⟨eB⟩ := isAlphaEquiv_iff.mp ihB
      exact IsAlphaEquiv.of_equiv
        (((LabelledGraph.addAlphaEquivSum _ _).symm.trans (LabelledGraph.addSumCongr eA eB)).trans
          (LabelledGraph.addAlphaEquivSum _ _))
  | lolli A B ihA ihB =>
      rw [toGraph_lolli, toGraph_lolli]
      obtain ⟨eA⟩ := isAlphaEquiv_iff.mp ihA
      obtain ⟨eB⟩ := isAlphaEquiv_iff.mp ihB
      exact IsAlphaEquiv.of_equiv
        (((LabelledGraph.impliesAlphaEquivSum _ _).symm.trans
          (LabelledGraph.impliesSumCongr eA eB)).trans
          (LabelledGraph.impliesAlphaEquivSum _ _))

/-- Round-trip Equation (21) on `toGraph F` for every `1`-free MILL formula `F`. -/
private theorem toGraph_toFormulaFull_toGraph_oneFree {V : Type u} {L : Type v}
    [VertexNameSpace V] :
    ∀ (n : ℕ) (F : Formula L), F.size ≤ n → F.OneFree →
      IsAlphaEquiv (toGraph (V := V) (toFormulaFull (toGraph (V := V) F))) (toGraph (V := V) F)
  | 0, F, hle, _ => by cases F <;> simp [Formula.size] at hle
  | _ + 1, .atom l, _, _ => by
      rw [toGraph_atom, toFormulaFull_singleton, toGraph_atom]
      exact .refl _
  | _ + 1, .one, _, h1 => False.elim h1
  | n + 1, .tensor A B, hle, h1 => by
      have hA : A.size ≤ n := by dsimp only [Formula.size] at hle; omega
      have hB : B.size ≤ n := by dsimp only [Formula.size] at hle; omega
      have hAne := (toGraph_verts_nonempty_iff (V := V) A).mpr h1.1.hasAtom
      have hBne := (toGraph_verts_nonempty_iff (V := V) B).mpr h1.2.hasAtom
      rw [toGraph_tensor]
      have hadd := (toFormulaFull_add_te hAne hBne).toGraph_alphaEquiv (V := V)
      rw [toGraph_tensor] at hadd
      exact hadd.trans
        (LabelledGraph.add_congr (toGraph_toFormulaFull_toGraph_oneFree n A hA h1.1)
          (toGraph_toFormulaFull_toGraph_oneFree n B hB h1.2))
  | n + 1, .lolli A B, hle, h1 => by
      obtain ⟨hA', hB', hsize, _, hα, hnot⟩ := Formula.uncurry_spec (V := V) B A h1.1 h1.2
      set p := Formula.uncurry A B
      have hA'pos : 0 < p.1.size := by cases p.1 <;> simp [Formula.size]
      have hB'pos : 0 < p.2.size := by cases p.2 <;> simp [Formula.size]
      have hA'le : p.1.size ≤ n := by dsimp only [Formula.size] at hle; omega
      have hB'le : p.2.size ≤ n := by dsimp only [Formula.size] at hle; omega
      have hHst := (LabelledGraph.isLogicalGraph_iff.mp (toGraph_isLogicalGraph (V := V) p.1)).1
      have hKst := (LabelledGraph.isLogicalGraph_iff.mp (toGraph_isLogicalGraph (V := V) p.2)).1
      have hHne := (toGraph_verts_nonempty_iff (V := V) p.1).mpr hA'.hasAtom
      have hKne := (toGraph_verts_nonempty_iff (V := V) p.2).mpr hB'.hasAtom
      have hKsh := toGraph_shape_of_not_lolli (V := V) hB' hnot
      have hstep1 := toGraph_toFormulaFull_congr (V := V) hα.symm
      rw [toGraph_lolli (V := V) (A := p.1) (B := p.2)] at hstep1 hα
      have hstep2 :=
        (toFormulaFull_implies_te hHst hKst hHne hKne hKsh).toGraph_alphaEquiv (V := V)
      rw [toGraph_lolli (V := V)] at hstep2
      have hstep3 := LabelledGraph.implies_congr
        (toGraph_toFormulaFull_toGraph_oneFree (V := V) n p.1 hA'le hA')
        (toGraph_toFormulaFull_toGraph_oneFree (V := V) n p.2 hB'le hB')
      exact hstep1.trans (hstep2.trans (hstep3.trans hα))

/-- Predicate characterizing the exact image of `ValidUnit` MILL formulas under `toGraph` modulo
vertex alpha-equivalence (strictly larger than `IsStrongLogicalGraph` and strictly smaller than
`IsLogicalGraph`). -/
public def IsMillGraph {V : Type u} {L : Type v} (G : LabelledGraph V L) : Prop :=
  ∃ F : Formula L, F.ValidUnit ∧ IsAlphaEquiv (toGraph (V := ℕ) F) G

/-- Construct an `IsMillGraph` witness from any `ValidUnit` formula whose logical graph is
alpha-equivalent to `G`. -/
public theorem IsMillGraph.of_validUnit {V : Type u} {L : Type v} {G : LabelledGraph V L}
    {F : Formula L} (hV : F.ValidUnit) (hα : IsAlphaEquiv (toGraph (V := ℕ) F) G) :
    IsMillGraph G :=
  ⟨F, hV, hα⟩

/-- Every strongly well-formed logical graph is a MILL graph. -/
public theorem LabelledGraph.IsStrongLogicalGraph.isMillGraph {V : Type u} {L : Type v}
    [VertexNameSpace V] {G : LabelledGraph V L} (hG : G.IsStrongLogicalGraph) :
    IsMillGraph G :=
  ⟨toFormulaClique G, toFormulaClique_validUnit hG,
    (toGraph_isAlphaEquiv_changeType (V₁ := ℕ) (V₂ := V) _).trans (toGraph_toFormulaClique hG)⟩

/-- Section 6, Equation (21) (`paper.md:375`) across ALL MILL graphs (including non-strongly-WF
graphs such as `⟦a ⊸ (b ⊗ (c ⊸ d))⟧_G`): `⟦toFormulaFull G⟧_G ≃ G`. -/
public theorem toGraph_toFormulaFull {V : Type u} {V' : Type u₁} {L : Type v}
    [VertexNameSpace V'] {G : LabelledGraph V L} (hG : IsMillGraph G) :
    IsAlphaEquiv (toGraph (V := V') (toFormulaFull G)) G := by
  obtain ⟨F, hV, hα⟩ := hG
  by_cases hA : F.hasAtom = true
  · have hα1 : IsAlphaEquiv (toGraph (V := V') F.stripOne) G :=
      ((toGraph_isAlphaEquiv_changeType (V₁ := V') (V₂ := ℕ) F.stripOne).trans
        (toGraph_stripOne_isAlphaEquiv (V := ℕ) hV).symm).trans hα
    have h1 := toGraph_toFormulaFull_congr (V := V') hα1.symm
    have h2 := toGraph_toFormulaFull_toGraph_oneFree (V := V') F.stripOne.size F.stripOne le_rfl
      (F.stripOne_oneFree hV hA)
    exact h1.trans (h2.trans hα1)
  · have hempF : (toGraph (V := ℕ) F).verts = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty, toGraph_verts_nonempty_iff]; exact hA
    have hempG : G.verts = ∅ := by
      rw [← Finset.card_eq_zero, ← hα.card_verts, hempF, Finset.card_empty]
    rw [toFormulaFull_empty_verts hempG]
    have hE : (toGraph (V := ℕ) F) = toGraph (V := ℕ) .one := by
      rw [toGraph_one]
      apply LabelledGraph.ext_label_edges
      · funext x
        rw [LabelledGraph.label_eq_none_of_notMem (by rw [hempF]; exact Finset.notMem_empty x),
          LabelledGraph.empty_label]
      · ext x y
        simp only [LabelledGraph.empty_adj, iff_false]
        intro h; have hx := ((toGraph (V := ℕ) F).edges_mem h).1
        rw [hempF] at hx; exact Finset.notMem_empty x hx
    rw [hE] at hα
    exact (toGraph_isAlphaEquiv_changeType (V₁ := V') (V₂ := ℕ) .one).trans hα

end

end Papers.arxiv_2208_03194
