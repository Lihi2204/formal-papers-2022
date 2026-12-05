module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dixon, "Basic Elements of Logical
   Graphs", arXiv:2208.03194, https://arxiv.org/abs/2208.03194. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03194.Translation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.List.Perm.Basic

/-!
# Connected Components, Top-Level Implication Splits, and `toFormulaFull`

Provides the structural decomposition primitives behind the full MILL normal-form decoder
`toFormulaFull` for Lucas Dixon, "Basic Elements of Logical Graphs" (`arXiv:2208.03194`,
`paper.md`, Section 6):

- `LabelledGraph.sameComp`, `LabelledGraph.connectedComponents`, and partition specification
  `LabelledGraph.connectedComponents_spec`.
- `LabelledGraph.topImplicationSources` (`S(G) = {u | out(u) = C_G}`),
  `LabelledGraph.topPremiseVerts`, `LabelledGraph.topConclusionVerts`, and exact split on `H → K`
  (`LabelledGraph.topSplit_implies`).
- `toFormulaFullAux` and `toFormulaFull`, together with the symmetric-monoidal structural
  equivalence `TensorEquiv` (sound for both `MillEquiv` and `toGraph` alpha-equivalence) and
  alpha-equivalence invariance `toFormulaFull_congr` / `toGraph_toFormulaFull_congr`.
-/

namespace Papers.arxiv_2208_03194

public section

universe u u₁ u₂ v

namespace LabelledGraph

variable {V : Type u} {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}

/-! ### Connected Components and Top-Level Implication Decomposition -/

/-- Two vertices lie in the same undirected connected component of `G`. -/
@[expose]
public def sameComp (G : LabelledGraph V L) (u w : V) : Prop :=
  Relation.EqvGen G.edges.Adj u w

/-- Finite list of undirected connected components partitioning `G.verts`. -/
public noncomputable def connectedComponents (G : LabelledGraph V L) : List (Finset V) := by
  classical
  exact (G.verts.image fun x => G.verts.filter fun y => G.sameComp x y).toList

/-- Membership characterization for `connectedComponents`. -/
public theorem mem_connectedComponents_iff (G : LabelledGraph V L) (C : Finset V) :
    C ∈ G.connectedComponents ↔ ∃ x ∈ G.verts, ∀ y, y ∈ C ↔ y ∈ G.verts ∧ G.sameComp x y := by
  classical
  simp only [connectedComponents, Finset.mem_toList, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, fun y => Finset.mem_filter⟩
  · rintro ⟨x, hx, hC⟩
    refine ⟨x, hx, ?_⟩
    ext y
    exact (Finset.mem_filter.trans (hC y).symm)

/-- Basic partition specification for `connectedComponents`. -/
public theorem connectedComponents_spec (G : LabelledGraph V L) :
    G.connectedComponents.Nodup ∧
    (∀ C ∈ G.connectedComponents, C.Nonempty ∧ C ⊆ G.verts ∧
      ∀ x ∈ C, ∀ y ∈ C, G.sameComp x y) ∧
    (∀ C₁ ∈ G.connectedComponents, ∀ C₂ ∈ G.connectedComponents, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
    (∀ x ∈ G.verts, ∃ C ∈ G.connectedComponents, x ∈ C) ∧
    (∀ C ∈ G.connectedComponents, ∀ x y, G.edges.Adj x y → (x ∈ C ↔ y ∈ C)) := by
  classical
  let cls : V → Finset V := fun x => G.verts.filter fun y => G.sameComp x y
  have hmem : ∀ C, C ∈ G.connectedComponents ↔ ∃ x ∈ G.verts, cls x = C := fun C => by
    simp only [connectedComponents, Finset.mem_toList, Finset.mem_image, cls]
  refine ⟨Finset.nodup_toList _, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := (hmem C).mp hC
    refine ⟨⟨x, Finset.mem_filter.mpr ⟨hx, Relation.EqvGen.refl x⟩⟩,
      fun y hy => (Finset.mem_filter.mp hy).1, ?_⟩
    intro a ha b hb
    exact Relation.EqvGen.trans _ x _ (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp ha).2)
      (Finset.mem_filter.mp hb).2
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := (hmem C₁).mp hC₁
    obtain ⟨x₂, hx₂, rfl⟩ := (hmem C₂).mp hC₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    have h12 : G.sameComp x₁ x₂ :=
      Relation.EqvGen.trans _ z _ (Finset.mem_filter.mp hz₁).2
        (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp hz₂).2)
    ext w
    simp only [cls, Finset.mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun h => Relation.EqvGen.trans _ x₁ _ (Relation.EqvGen.symm _ _ h12) h,
       fun h => Relation.EqvGen.trans _ x₂ _ h12 h⟩
  · intro x hx
    exact ⟨cls x, (hmem _).mpr ⟨x, hx, rfl⟩,
      Finset.mem_filter.mpr ⟨hx, Relation.EqvGen.refl x⟩⟩
  · intro C hC x y hxy
    obtain ⟨r, _, rfl⟩ := (hmem C).mp hC
    simp only [cls, Finset.mem_filter, (G.edges_mem hxy).1, (G.edges_mem hxy).2, true_and]
    exact ⟨fun h => Relation.EqvGen.trans _ x _ h (Relation.EqvGen.rel _ _ hxy),
      fun h => Relation.EqvGen.trans _ y _ h
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hxy))⟩

/-- Every proper connected component of a multi-component graph has strictly fewer vertices. -/
public theorem connectedComponents_card_lt {G : LabelledGraph V L}
    (hge : 2 ≤ G.connectedComponents.length) {C : Finset V} (hC : C ∈ G.connectedComponents) :
    C.card < G.verts.card := by
  obtain ⟨hnd, hspec, hdisj, _, _⟩ := G.connectedComponents_spec
  obtain ⟨_, hCsub, _⟩ := hspec C hC
  have hother : ∃ C' ∈ G.connectedComponents, C' ≠ C := by
    cases hcs : G.connectedComponents with
    | nil => rw [hcs] at hge; simp at hge
    | cons A rest =>
        cases rest with
        | nil => rw [hcs] at hge; simp at hge
        | cons B bs =>
            rw [hcs, List.nodup_cons] at hnd
            by_cases hCA : C = A
            · subst hCA
              exact ⟨B, List.mem_cons_of_mem C List.mem_cons_self,
                fun h => hnd.1 (h ▸ List.mem_cons_self)⟩
            · exact ⟨A, List.mem_cons_self, Ne.symm hCA⟩
  obtain ⟨C', hC', hne⟩ := hother
  obtain ⟨⟨y, hy⟩, hC'sub, _⟩ := hspec C' hC'
  have hy_notC : y ∉ C := Finset.disjoint_left.mp (hdisj C' hC' C hC hne) hy
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  exact ⟨hCsub, fun heq => hy_notC (heq ▸ hC'sub hy)⟩

/-- `AlphaEquiv` preserves `sameComp`. -/
public theorem AlphaEquiv.map_sameComp {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L}
    (e : AlphaEquiv G H) {x y : {x // x ∈ G.verts}} :
    H.sameComp (e.toEquiv x).val (e.toEquiv y).val ↔ G.sameComp x.val y.val := by
  constructor
  · intro h
    suffices ∀ a b : V₂, Relation.EqvGen H.edges.Adj a b →
        ∀ (ha : a ∈ H.verts) (hb : b ∈ H.verts),
          Relation.EqvGen G.edges.Adj (e.toEquiv.symm ⟨a, ha⟩).val
            (e.toEquiv.symm ⟨b, hb⟩).val by
      have h' := this _ _ h (e.toEquiv x).property (e.toEquiv y).property
      have hx := e.toEquiv.symm_apply_apply x
      have hy := e.toEquiv.symm_apply_apply y
      rw [hx, hy] at h'
      exact h'
    intro a b hab
    induction hab with
    | @rel a b h1 =>
        intro ha hb
        have hm := (e.map_adj (e.toEquiv.symm ⟨a, ha⟩) (e.toEquiv.symm ⟨b, hb⟩)).mp
        rw [congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨a, ha⟩),
          congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨b, hb⟩)] at hm
        exact Relation.EqvGen.rel _ _ (hm h1)
    | refl a =>
        intro _ _
        exact Relation.EqvGen.refl _
    | symm _ _ _ ih =>
        intro ha hb
        exact Relation.EqvGen.symm _ _ (ih hb ha)
    | @trans a b c h1 h2 ih1 ih2 =>
        intro ha hc
        by_cases hb : b ∈ H.verts
        · exact Relation.EqvGen.trans _ _ _ (ih1 ha hb) (ih2 hb hc)
        · -- A vertex outside `H.verts` has no incident edges, so `a = b` and `b = c`
          have hno : ∀ u v, Relation.EqvGen H.edges.Adj u v → (u ∈ H.verts ↔ v ∈ H.verts) := by
            intro u v huv
            induction huv with
            | rel _ _ hadj => simp only [(H.edges_mem hadj).1, (H.edges_mem hadj).2]
            | refl _ => rfl
            | symm _ _ _ ihu => exact ihu.symm
            | trans _ _ _ _ _ ihu1 ihu2 => exact ihu1.trans ihu2
          exact False.elim (hb ((hno a b h1).mp ha))
  · intro h
    suffices ∀ a b : V₁, Relation.EqvGen G.edges.Adj a b →
        ∀ (ha : a ∈ G.verts) (hb : b ∈ G.verts),
          Relation.EqvGen H.edges.Adj (e.toEquiv ⟨a, ha⟩).val (e.toEquiv ⟨b, hb⟩).val by
      exact this _ _ h x.property y.property
    intro a b hab
    induction hab with
    | @rel a b h1 =>
        intro ha hb
        exact Relation.EqvGen.rel _ _ ((e.map_adj ⟨a, ha⟩ ⟨b, hb⟩).mpr h1)
    | refl _ =>
        intro _ _
        exact Relation.EqvGen.refl _
    | symm _ _ _ ih =>
        intro ha hb
        exact Relation.EqvGen.symm _ _ (ih hb ha)
    | @trans a b c h1 _ ih1 ih2 =>
        intro ha hc
        have hno : ∀ u v, Relation.EqvGen G.edges.Adj u v → (u ∈ G.verts ↔ v ∈ G.verts) := by
          intro u v huv
          induction huv with
          | rel _ _ hadj => simp only [(G.edges_mem hadj).1, (G.edges_mem hadj).2]
          | refl _ => rfl
          | symm _ _ _ ihu => exact ihu.symm
          | trans _ _ _ _ _ ihu1 ihu2 => exact ihu1.trans ihu2
        have hb : b ∈ G.verts := (hno a b h1).mp ha
        exact Relation.EqvGen.trans _ _ _ (ih1 ha hb) (ih2 hb hc)

/-- Top-level implication sources `S(G) = {u ∈ V_G | out(u) = C_G}`: vertices whose outgoing
neighborhood equals the entire set of conclusions of `G`. -/
public noncomputable def topImplicationSources (G : LabelledGraph V L) : Finset V := by
  classical
  exact G.verts.filter fun u => ∀ w, G.edges.Adj u w ↔ w ∈ G.conclusions

/-- Premise vertex set of the top-level implication split: `⋃_{u ∈ S(G)} V(u gtrdot G)`. -/
public noncomputable def topPremiseVerts (G : LabelledGraph V L) : Finset V := by
  classical
  exact G.verts.filter fun x => ∃ u ∈ G.topImplicationSources, Relation.ReflTransGen G.edges.Adj x u

/-- Consequent vertex set of the top-level implication split: `V_G \ topPremiseVerts G`. -/
public noncomputable def topConclusionVerts (G : LabelledGraph V L) : Finset V := by
  classical
  exact G.verts \ G.topPremiseVerts

/-- `AlphaEquiv` preserves `topImplicationSources`, `topPremiseVerts`, and `topConclusionVerts`. -/
public theorem AlphaEquiv.map_topSplit {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L}
    (e : AlphaEquiv G H) (x : {x // x ∈ G.verts}) :
    ((e.toEquiv x).val ∈ H.topImplicationSources ↔ x.val ∈ G.topImplicationSources) ∧
    ((e.toEquiv x).val ∈ H.topPremiseVerts ↔ x.val ∈ G.topPremiseVerts) ∧
    ((e.toEquiv x).val ∈ H.topConclusionVerts ↔ x.val ∈ G.topConclusionVerts) := by
  classical
  have hsrc : ∀ a : {a // a ∈ G.verts},
      (e.toEquiv a).val ∈ H.topImplicationSources ↔ a.val ∈ G.topImplicationSources := by
    intro a
    simp only [topImplicationSources, Finset.mem_filter, a.property, (e.toEquiv a).property,
      true_and]
    constructor
    · intro h w
      by_cases hw : w ∈ G.verts
      · rw [← e.map_adj a ⟨w, hw⟩, h (e.toEquiv ⟨w, hw⟩).val, map_conclusions_alphaEquiv e ⟨w, hw⟩]
      · exact iff_of_false (fun hadj => hw (G.edges_mem hadj).2)
          (fun hc => hw (G.conclusions_subset_verts hc))
    · intro h w
      by_cases hw : w ∈ H.verts
      · have heq := e.toEquiv.apply_symm_apply ⟨w, hw⟩
        have h1 : H.edges.Adj (e.toEquiv a).val w ↔
            G.edges.Adj a.val (e.toEquiv.symm ⟨w, hw⟩).val := by
          have := e.map_adj a (e.toEquiv.symm ⟨w, hw⟩)
          rwa [heq] at this
        have h2 : w ∈ H.conclusions ↔ (e.toEquiv.symm ⟨w, hw⟩).val ∈ G.conclusions := by
          have := map_conclusions_alphaEquiv e (e.toEquiv.symm ⟨w, hw⟩)
          rwa [heq] at this
        rw [h1, h2]
        exact h _
      · exact iff_of_false (fun hadj => hw (H.edges_mem hadj).2)
          (fun hc => hw (H.conclusions_subset_verts hc))
  have hrt : ∀ a b : {a // a ∈ G.verts},
      Relation.ReflTransGen H.edges.Adj (e.toEquiv a).val (e.toEquiv b).val ↔
        Relation.ReflTransGen G.edges.Adj a.val b.val := by
    intro a b
    rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen,
      e.map_transGen]
    apply or_congr_left
    constructor
    · intro heq
      exact congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext heq))
    · intro heq
      have hsub : b = a := Subtype.ext heq
      rw [hsub]
  have hprem : (e.toEquiv x).val ∈ H.topPremiseVerts ↔ x.val ∈ G.topPremiseVerts := by
    simp only [topPremiseVerts, Finset.mem_filter, x.property, (e.toEquiv x).property, true_and]
    constructor
    · rintro ⟨u, hu, hxu⟩
      have huV : u ∈ H.verts := (Finset.mem_filter.mp hu).1
      let u' := e.toEquiv.symm ⟨u, huV⟩
      have hu_eq : (e.toEquiv u').val = u := congr_arg Subtype.val (e.toEquiv.apply_symm_apply _)
      rw [← hu_eq] at hu hxu
      exact ⟨u'.val, (hsrc u').mp hu, (hrt x u').mp hxu⟩
    · rintro ⟨u, hu, hxu⟩
      have huV : u ∈ G.verts := (Finset.mem_filter.mp hu).1
      exact ⟨(e.toEquiv ⟨u, huV⟩).val, (hsrc ⟨u, huV⟩).mpr hu, (hrt x ⟨u, huV⟩).mpr hxu⟩
  refine ⟨hsrc x, hprem, ?_⟩
  simp only [topConclusionVerts, Finset.mem_sdiff, x.property, (e.toEquiv x).property, true_and,
    hprem]

/-- `H → K` is connected (has exactly 1 connected component) whenever both `H` and `K` are
nonempty strict graphs. -/
public theorem connectedComponents_implies_length_one [VertexNameSpace V]
    {H K : LabelledGraph V L} (hH : H.IsStrict) (hK : K.IsStrict)
    (hHne : H.verts.Nonempty) (hKne : K.verts.Nonempty) :
    (H.implies K).connectedComponents.length = 1 := by
  obtain ⟨cH, hcH⟩ := hH.conclusions_nonempty hHne
  obtain ⟨cK, hcK⟩ := hK.conclusions_nonempty hKne
  have hall : ∀ x ∈ (H.implies K).verts, (H.implies K).sameComp x (VertexNameSpace.inr cK) := by
    have hpath : ∀ a b, Relation.ReflTransGen (H.implies K).edges.Adj a b →
        (H.implies K).sameComp a b := by
      intro a b hab
      induction hab with
      | refl => exact Relation.EqvGen.refl a
      | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)
    intro x hx
    rw [implies_verts, mem_add_verts] at hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨v, hv, huv⟩ := hH.exists_path_to_conclusion hu
      have h1 : Relation.ReflTransGen (H.implies K).edges.Adj (VertexNameSpace.inl u)
          (VertexNameSpace.inl v) := by
        clear hv
        induction huv with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail (implies_adj.mpr (Or.inl ⟨_, _, rfl, rfl, hstep⟩))
      have h2 : (H.implies K).edges.Adj (VertexNameSpace.inl v) (VertexNameSpace.inr cK) :=
        implies_adj.mpr (Or.inr (Or.inr ⟨v, hv, cK, hcK, rfl, rfl⟩))
      exact hpath _ _ (h1.tail h2)
    · obtain ⟨v, hv, hwv⟩ := hK.exists_path_to_conclusion hw
      have h1 : Relation.ReflTransGen (H.implies K).edges.Adj (VertexNameSpace.inr w)
          (VertexNameSpace.inr v) := by
        clear hv
        induction hwv with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail (implies_adj.mpr (Or.inr (Or.inl ⟨_, _, rfl, rfl,
          hstep⟩)))
      have h2 : (H.implies K).edges.Adj (VertexNameSpace.inl cH) (VertexNameSpace.inr v) :=
        implies_adj.mpr (Or.inr (Or.inr ⟨cH, hcH, v, hv, rfl, rfl⟩))
      have h3 : (H.implies K).edges.Adj (VertexNameSpace.inl cH) (VertexNameSpace.inr cK) :=
        implies_adj.mpr (Or.inr (Or.inr ⟨cH, hcH, cK, hcK, rfl, rfl⟩))
      exact Relation.EqvGen.trans _ (VertexNameSpace.inr v) _ (hpath _ _ h1)
        (Relation.EqvGen.trans _ (VertexNameSpace.inl cH) _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h2)) (Relation.EqvGen.rel _ _ h3))
  have heq : (H.implies K).connectedComponents = [(H.implies K).verts] := by
    classical
    have himg : ((H.implies K).verts.image fun x =>
        (H.implies K).verts.filter fun y => (H.implies K).sameComp x y) =
          {(H.implies K).verts} := by
      ext S
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        ext y
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hy
        exact Relation.EqvGen.trans _ (VertexNameSpace.inr cK) _ (hall x hx)
          (Relation.EqvGen.symm _ _ (hall y hy))
      · rintro rfl
        refine ⟨VertexNameSpace.inr cK,
          by rw [implies_verts, mem_add_verts]; exact Or.inr ⟨cK, K.conclusions_subset_verts hcK,
            rfl⟩,
          ?_⟩
        ext y
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hy
        exact Relation.EqvGen.symm _ _ (hall y hy)
    unfold connectedComponents
    rw [himg, Finset.toList_singleton]
  rw [heq]
  rfl

/-- Exact top-level split of `H → K` when `H, K` are nonempty strict and `K` is either a single
vertex or disconnected: `topPremiseVerts = inl(V_H)` and `topConclusionVerts = inr(V_K)`. -/
public theorem topSplit_implies [VertexNameSpace V] {H K : LabelledGraph V L}
    (hH : H.IsStrict) (hK : K.IsStrict) (hKne : K.verts.Nonempty)
    (hKshape : K.verts.card = 1 ∨ 2 ≤ K.connectedComponents.length) :
    (H.implies K).topImplicationSources = H.conclusions.map VertexNameSpace.inl ∧
    (H.implies K).topPremiseVerts = H.verts.map VertexNameSpace.inl ∧
    (H.implies K).topConclusionVerts = K.verts.map VertexNameSpace.inr := by
  classical
  have hKconc_ne : K.conclusions.Nonempty := hK.conclusions_nonempty hKne
  have hsrc : (H.implies K).topImplicationSources = H.conclusions.map VertexNameSpace.inl := by
    ext x
    simp only [topImplicationSources, Finset.mem_filter, Finset.mem_map, implies_verts,
      mem_add_verts]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩, hout⟩
      · refine ⟨u, ?_, rfl⟩
        rw [mem_conclusions, isConclusion_iff]
        refine ⟨hu, fun v huv => ?_⟩
        have hmem := (hout (VertexNameSpace.inl v)).mp (implies_adj.mpr (Or.inl ⟨u, v, rfl, rfl,
          huv⟩))
        rw [mem_conclusions_implies_of_nonempty hKconc_ne] at hmem
        obtain ⟨k, _, hk⟩ := hmem
        exact VertexNameSpace.disjoint v k hk.symm
      · exfalso
        rcases hKshape with h1 | h2
        · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h1
          have hw_eq : w = k₀ := Finset.mem_singleton.mp (hk₀ ▸ hw)
          subst w
          have hk₀C : k₀ ∈ K.conclusions := by
            obtain ⟨c, hc⟩ := hKconc_ne
            have hce : c = k₀ := Finset.mem_singleton.mp (hk₀ ▸ K.conclusions_subset_verts hc)
            rwa [← hce]
          have hloop := (hout (VertexNameSpace.inr k₀)).mpr
            ((mem_conclusions_implies_of_nonempty hKconc_ne).mpr ⟨k₀, hk₀C, rfl⟩)
          rw [implies_adj] at hloop
          rcases hloop with ⟨a, _, ha, _, _⟩ | ⟨a, b, ha, hb, hab⟩ | ⟨a, _, _, _, ha, _⟩
          · exact VertexNameSpace.disjoint a k₀ ha
          · rw [VertexNameSpace.inr.injective ha, VertexNameSpace.inr.injective hb] at hab
            exact hK.adj_irrefl k₀ hab
          · exact VertexNameSpace.disjoint a k₀ ha
        · obtain ⟨hnd, hspec, hdisj, hcov, hcl⟩ := K.connectedComponents_spec
          obtain ⟨C₁, hC₁, hwC₁⟩ := hcov w hw
          have hex : ∃ C₂ ∈ K.connectedComponents, C₂ ≠ C₁ := by
            cases hcs : K.connectedComponents with
            | nil => rw [hcs] at h2; simp at h2
            | cons A rest =>
                cases rest with
                | nil => rw [hcs] at h2; simp at h2
                | cons B bs =>
                    rw [hcs, List.nodup_cons] at hnd
                    by_cases hA : C₁ = A
                    · subst hA
                      exact ⟨B, List.mem_cons_of_mem C₁ List.mem_cons_self,
                        fun h => hnd.1 (h ▸ List.mem_cons_self)⟩
                    · exact ⟨A, List.mem_cons_self, Ne.symm hA⟩
          obtain ⟨C₂, hC₂, hne⟩ := hex
          obtain ⟨⟨y₂, hy₂⟩, hC₂sub, _⟩ := hspec C₂ hC₂
          obtain ⟨c₂, hc₂, hy₂c₂⟩ := hK.exists_path_to_conclusion (hC₂sub hy₂)
          have hc₂_C₂ : c₂ ∈ C₂ := by
            clear hc₂
            induction hy₂c₂ with
            | refl => exact hy₂
            | tail _ hstep ih => exact (hcl C₂ hC₂ _ _ hstep).mp ih
          have hwc₂ := (hout (VertexNameSpace.inr c₂)).mpr
            ((mem_conclusions_implies_of_nonempty hKconc_ne).mpr ⟨c₂, hc₂, rfl⟩)
          rw [implies_adj] at hwc₂
          rcases hwc₂ with ⟨a, _, ha, _, _⟩ | ⟨a, b, ha, hb, hab⟩ | ⟨a, _, _, _, ha, _⟩
          · exact VertexNameSpace.disjoint a w ha
          · rw [VertexNameSpace.inr.injective ha, VertexNameSpace.inr.injective hb] at hab
            have hc₂_C₁ : c₂ ∈ C₁ := (hcl C₁ hC₁ w c₂ hab).mp hwC₁
            exact Finset.disjoint_left.mp (hdisj C₂ hC₂ C₁ hC₁ hne) hc₂_C₂ hc₂_C₁
          · exact VertexNameSpace.disjoint a w ha
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Or.inl ⟨u, H.conclusions_subset_verts hu, rfl⟩, fun w => ?_⟩
      rw [implies_adj, mem_conclusions_implies_of_nonempty hKconc_ne]
      constructor
      · rintro (⟨a, b, ha, _, hab⟩ | ⟨a, _, ha, _, _⟩ | ⟨_, _, z, hz, _, rfl⟩)
        · exact False.elim ((isConclusion_iff.mp (mem_conclusions.mp hu)).2 b
            (VertexNameSpace.inl.injective ha ▸ hab))
        · exact False.elim (VertexNameSpace.disjoint u a ha.symm)
        · exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact Or.inr (Or.inr ⟨u, hu, z, hz, rfl, rfl⟩)
  have hprem : (H.implies K).topPremiseVerts = H.verts.map VertexNameSpace.inl := by
    ext x
    simp only [topPremiseVerts, Finset.mem_filter, Finset.mem_map, hsrc, implies_verts,
      mem_add_verts]
    constructor
    · rintro ⟨_, u', ⟨u, _, rfl⟩, hxu'⟩
      cases hxu' with
      | refl => exact ⟨u, H.conclusions_subset_verts ‹_›, rfl⟩
      | tail h1 h2 =>
          have htr := Relation.TransGen.tail' h1 h2
          rcases transGen_implies_cases_pub htr with ⟨a, _, rfl, _, ha⟩ | ⟨_, b, _, hb, _⟩ |
            ⟨_, b, _, hb⟩
          · have hdom : ∀ p q, Relation.TransGen H.edges.Adj p q → p ∈ H.verts := by
              intro p q hpq
              induction hpq with
              | single h => exact (H.edges_mem h).1
              | tail _ _ ih => exact ih
            exact ⟨a, hdom _ _ ha, rfl⟩
          · exact False.elim (VertexNameSpace.disjoint u b hb.symm)
          · exact False.elim (VertexNameSpace.disjoint u b hb.symm)
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨c, hc, huc⟩ := hH.exists_path_to_conclusion hu
      refine ⟨Or.inl ⟨u, hu, rfl⟩, VertexNameSpace.inl c, ⟨c, hc, rfl⟩, ?_⟩
      clear hc
      induction huc with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (implies_adj.mpr (Or.inl ⟨_, _, rfl, rfl, hstep⟩))
  have hconc : (H.implies K).topConclusionVerts = K.verts.map VertexNameSpace.inr := by
    ext x
    simp only [topConclusionVerts, Finset.mem_sdiff, hprem, implies_verts, mem_add_verts,
      Finset.mem_map]
    constructor
    · rintro ⟨hL | hR, hnotL⟩
      · exact False.elim (hnotL hL)
      · exact hR
    · rintro ⟨w, hw, rfl⟩
      refine ⟨Or.inr ⟨w, hw, rfl⟩, ?_⟩
      rintro ⟨u, _, hu⟩
      exact VertexNameSpace.disjoint u w hu
  exact ⟨hsrc, hprem, hconc⟩
where
  transGen_implies_cases_pub {H K : LabelledGraph V L} {x y : V}
      (h : Relation.TransGen (H.implies K).edges.Adj x y) :
      (∃ u v, VertexNameSpace.inl u = x ∧ VertexNameSpace.inl v = y ∧
          Relation.TransGen H.edges.Adj u v) ∨
      (∃ u v, VertexNameSpace.inr u = x ∧ VertexNameSpace.inr v = y ∧
          Relation.TransGen K.edges.Adj u v) ∨
      (∃ u w, VertexNameSpace.inl u = x ∧ VertexNameSpace.inr w = y) := by
    induction h with
    | single h1 =>
        rw [implies_adj] at h1
        rcases h1 with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩ | ⟨u, _, w, _, rfl, rfl⟩
        · exact Or.inl ⟨u, v, rfl, rfl, .single huv⟩
        · exact Or.inr (Or.inl ⟨u, v, rfl, rfl, .single huv⟩)
        · exact Or.inr (Or.inr ⟨u, w, rfl, rfl⟩)
    | tail _ h2 ih =>
        rw [implies_adj] at h2
        rcases ih with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩ | ⟨u, w, rfl, rfl⟩
        · rcases h2 with ⟨a, b, ha, rfl, hab⟩ | ⟨a, _, ha, _, _⟩ | ⟨a, _, b, _, ha, rfl⟩
          · exact Or.inl ⟨u, b, rfl, rfl, huv.tail (VertexNameSpace.inl.injective ha ▸ hab)⟩
          · exact False.elim (VertexNameSpace.disjoint v a ha.symm)
          · exact Or.inr (Or.inr ⟨u, b, rfl, rfl⟩)
        · rcases h2 with ⟨a, _, ha, _, _⟩ | ⟨a, b, ha, rfl, hab⟩ | ⟨a, _, _, _, ha, _⟩
          · exact False.elim (VertexNameSpace.disjoint a v ha)
          · exact Or.inr (Or.inl ⟨u, b, rfl, rfl,
            huv.tail (VertexNameSpace.inr.injective ha ▸ hab)⟩)
          · exact False.elim (VertexNameSpace.disjoint a v ha)
        · rcases h2 with ⟨a, _, ha, _, _⟩ | ⟨a, b, ha, rfl, _⟩ | ⟨a, _, _, _, ha, _⟩
          · exact False.elim (VertexNameSpace.disjoint a w ha)
          · exact Or.inr (Or.inr ⟨u, b, rfl, rfl⟩)
          · exact False.elim (VertexNameSpace.disjoint a w ha)

end LabelledGraph

/-! ### Full Normal-Form Decoder `toFormulaFull` -/

/-- Auxiliary fuel-bounded full decoder using connected components and top-level implication
splits (`S(G) = {u | out(u) = C_G}`). -/
public noncomputable def toFormulaFullAux {V : Type u} {L : Type v} :
    ℕ → LabelledGraph V L → Formula L
  | 0, _ => .one
  | n + 1, G => by
      classical
      exact
        if G.verts = ∅ then .one
        else if 2 ≤ G.connectedComponents.length then
          tensorList (G.connectedComponents.map fun C => toFormulaFullAux n (G.induce C))
        else if h1 : G.verts.card = 1 then
          let v := (Finset.card_eq_one.mp h1).choose
          match G.label v with
          | some l => .atom l
          | none => .one
        else if G.topPremiseVerts.Nonempty ∧ G.topConclusionVerts.Nonempty then
          .lolli (toFormulaFullAux n (G.induce G.topPremiseVerts))
            (toFormulaFullAux n (G.induce G.topConclusionVerts))
        else .one

/-- Full normal-form graph-to-MILL decoder (`toFormulaFull`), faithfully inverting `toGraph`
across all `ValidUnit` (and `1`-free) MILL formulas — including `a ⊸ (b ⊗ (c ⊸ d))`. -/
public noncomputable def toFormulaFull {V : Type u} {L : Type v}
    (G : LabelledGraph V L) : Formula L :=
  toFormulaFullAux G.verts.card G

/-- Structural tensor/unit/implication congruence on MILL formulas, simultaneously sound for
`MillEquiv` and for `IsAlphaEquiv` after applying `toGraph`. -/
public inductive TensorEquiv {L : Type v} : Formula L → Formula L → Prop
  | refl (A) : TensorEquiv A A
  | symm {A B} : TensorEquiv A B → TensorEquiv B A
  | trans {A B C} : TensorEquiv A B → TensorEquiv B C → TensorEquiv A C
  | tensor_comm (A B) : TensorEquiv (.tensor A B) (.tensor B A)
  | tensor_assoc (A B C) : TensorEquiv (.tensor (.tensor A B) C) (.tensor A (.tensor B C))
  | one_tensor (A) : TensorEquiv (.tensor .one A) A
  | tensor_one (A) : TensorEquiv (.tensor A .one) A
  | tensor {A₁ A₂ B₁ B₂} : TensorEquiv A₁ A₂ → TensorEquiv B₁ B₂ →
      TensorEquiv (.tensor A₁ B₁) (.tensor A₂ B₂)
  | lolli {A₁ A₂ B₁ B₂} : TensorEquiv A₁ A₂ → TensorEquiv B₁ B₂ →
      TensorEquiv (.lolli A₁ B₁) (.lolli A₂ B₂)

/-- `TensorEquiv` implies MILL provable equivalence. -/
public theorem TensorEquiv.toMillEquiv {L : Type v} {A B : Formula L} (h : TensorEquiv A B) :
    MillEquiv A B := by
  induction h with
  | refl A => exact .refl A
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tensor_comm A B => exact millEquiv_tensor_comm A B
  | tensor_assoc A B C => exact millEquiv_tensor_assoc A B C
  | one_tensor A => exact millEquiv_one_tensor A
  | tensor_one A => exact millEquiv_tensor_one A
  | tensor _ _ ih₁ ih₂ => exact MillEquiv.tensor ih₁ ih₂
  | lolli _ _ ih₁ ih₂ => exact MillEquiv.lolli ih₁ ih₂

/-- `TensorEquiv` preserves `toGraph` up to vertex alpha-equivalence. -/
public theorem TensorEquiv.toGraph_alphaEquiv {V : Type u} {L : Type v} [VertexNameSpace V]
    {A B : Formula L} (h : TensorEquiv A B) :
    IsAlphaEquiv (toGraph (V := V) A) (toGraph (V := V) B) := by
  induction h with
  | refl A => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tensor_comm A B => exact toGraph_tensor_comm A B
  | tensor_assoc A B C => exact toGraph_tensor_assoc A B C
  | one_tensor A =>
      rw [toGraph_tensor, toGraph_one]
      exact LabelledGraph.eq9_empty_add (toGraph (V := V) A)
  | tensor_one A =>
      rw [toGraph_tensor, toGraph_one]
      exact LabelledGraph.add_empty (toGraph (V := V) A)
  | tensor _ _ ih₁ ih₂ =>
      rw [toGraph_tensor, toGraph_tensor]
      exact LabelledGraph.add_congr ih₁ ih₂
  | lolli _ _ ih₁ ih₂ =>
      rw [toGraph_lolli, toGraph_lolli]
      exact LabelledGraph.implies_congr ih₁ ih₂

/-- `tensorList (A :: As)` is structurally `TensorEquiv` to `A ⊗ tensorList As`. -/
public theorem tensorList_cons_te {L : Type v} (A : Formula L) (As : List (Formula L)) :
    TensorEquiv (tensorList (A :: As)) (.tensor A (tensorList As)) := by
  cases As with
  | nil =>
      rw [tensorList_singleton, tensorList_nil]
      exact (TensorEquiv.tensor_one A).symm
  | cons B Bs =>
      rw [tensorList_cons_cons]
      exact .refl _

/-- `tensorList` respects `TensorEquiv` pointwise along two lists. -/
public theorem tensorList_congr_te {L : Type v} {As Bs : List (Formula L)}
    (h : List.Forall₂ TensorEquiv As Bs) : TensorEquiv (tensorList As) (tensorList Bs) := by
  induction h with
  | nil => exact .refl (tensorList [])
  | cons hhead _ ih =>
      exact (tensorList_cons_te _ _).trans
        ((TensorEquiv.tensor hhead ih).trans (tensorList_cons_te _ _).symm)

/-- `tensorList` is invariant under list permutations modulo `TensorEquiv`. -/
public theorem tensorList_perm_te {L : Type v} {As Bs : List (Formula L)}
    (h : As.Perm Bs) : TensorEquiv (tensorList As) (tensorList Bs) := by
  induction h with
  | nil => exact .refl (tensorList [])
  | cons x _ ih =>
      exact (tensorList_cons_te x _).trans
        ((TensorEquiv.tensor (.refl x) ih).trans (tensorList_cons_te x _).symm)
  | swap x y l =>
      have h1 := (tensorList_cons_te y (x :: l)).trans
        (TensorEquiv.tensor (.refl y) (tensorList_cons_te x l))
      have h2 := (tensorList_cons_te x (y :: l)).trans
        (TensorEquiv.tensor (.refl x) (tensorList_cons_te y l))
      have hmid : TensorEquiv (.tensor y (.tensor x (tensorList l)))
          (.tensor x (.tensor y (tensorList l))) :=
        (TensorEquiv.tensor_assoc y x (tensorList l)).symm.trans
          ((TensorEquiv.tensor (TensorEquiv.tensor_comm y x) (.refl _)).trans
            (TensorEquiv.tensor_assoc x y (tensorList l)))
      exact h1.trans (hmid.trans h2.symm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `tensorList (As ++ Bs)` is structurally `TensorEquiv` to `tensorList As ⊗ tensorList Bs`. -/
public theorem tensorList_append_te {L : Type v} (As Bs : List (Formula L)) :
    TensorEquiv (tensorList (As ++ Bs)) (.tensor (tensorList As) (tensorList Bs)) := by
  induction As with
  | nil =>
      simp only [List.nil_append, tensorList_nil]
      exact (TensorEquiv.one_tensor (tensorList Bs)).symm
  | cons A As ih =>
      exact (tensorList_cons_te A (As ++ Bs)).trans
        ((TensorEquiv.tensor (.refl A) ih).trans
          ((TensorEquiv.tensor_assoc A (tensorList As) (tensorList Bs)).symm.trans
            (TensorEquiv.tensor (tensorList_cons_te A As).symm (.refl _))))

/-- `toFormulaFullAux` respects fuel and vertex alpha-equivalence modulo `TensorEquiv`. -/
public theorem toFormulaFullAux_congr_te {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v} :
    ∀ (n₁ n₂ : ℕ) {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L},
      IsAlphaEquiv G₁ G₂ → G₁.verts.card ≤ n₁ → G₂.verts.card ≤ n₂ →
      TensorEquiv (toFormulaFullAux n₁ G₁) (toFormulaFullAux n₂ G₂)
  | 0, n₂, G₁, G₂, hα, h1, _ => by
      have hcard := hα.card_verts
      have he1 : G₁.verts = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h1)
      have he2 : G₂.verts = ∅ :=
        Finset.card_eq_zero.mp (by rw [← hcard]; exact Nat.eq_zero_of_le_zero h1)
      cases n₂ with
      | zero => exact .refl .one
      | succ m =>
          simp only [toFormulaFullAux, he2, ↓reduceIte]
          exact .refl .one
  | n₁ + 1, 0, G₁, G₂, hα, _, h2 => by
      have hcard := hα.card_verts
      have he2 : G₂.verts = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h2)
      have he1 : G₁.verts = ∅ :=
        Finset.card_eq_zero.mp (by rw [hcard]; exact Nat.eq_zero_of_le_zero h2)
      simp only [toFormulaFullAux, he1, ↓reduceIte]
      exact .refl .one
  | n₁ + 1, n₂ + 1, G₁, G₂, hα, h1, h2 => by
      classical
      obtain ⟨e⟩ := isAlphaEquiv_iff.mp hα
      have hcard : G₁.verts.card = G₂.verts.card := e.card_verts
      have hemp_iff : G₁.verts = ∅ ↔ G₂.verts = ∅ := by
        rw [← Finset.card_eq_zero, ← Finset.card_eq_zero, hcard]
      by_cases hemp1 : G₁.verts = ∅
      · have hemp2 : G₂.verts = ∅ := hemp_iff.mp hemp1
        simp only [toFormulaFullAux, hemp1, hemp2, ↓reduceIte]
        exact .refl .one
      · have hemp2 : G₂.verts ≠ ∅ := mt hemp_iff.mpr hemp1
        -- Map connected components of `G₁` bijectively to those of `G₂`
        let mapSet : Finset V₁ → Finset V₂ := fun S =>
          G₂.verts.filter fun y => ∃ hx : y ∈ G₂.verts, (e.toEquiv.symm ⟨y, hx⟩).val ∈ S
        have hmap_induce : ∀ S : Finset V₁, S ⊆ G₁.verts →
            IsAlphaEquiv (G₁.induce S) (G₂.induce (mapSet S)) := by
          intro S hS
          refine IsAlphaEquiv.of_equiv
            { toEquiv :=
                { toFun := fun ⟨x, hx⟩ =>
                    have hx1 := (LabelledGraph.mem_induce_verts.mp hx).1
                    have hxS := (LabelledGraph.mem_induce_verts.mp hx).2
                    ⟨(e.toEquiv ⟨x, hx1⟩).val, LabelledGraph.mem_induce_verts.mpr
                      ⟨(e.toEquiv ⟨x, hx1⟩).property, Finset.mem_filter.mpr
                        ⟨(e.toEquiv ⟨x, hx1⟩).property, (e.toEquiv ⟨x, hx1⟩).property, by
                          have heq := e.toEquiv.symm_apply_apply ⟨x, hx1⟩
                          simpa only [heq] using hxS⟩⟩⟩
                  invFun := fun ⟨y, hy⟩ =>
                    have hy2 := (LabelledGraph.mem_induce_verts.mp hy).1
                    have hyS := (Finset.mem_filter.mp (LabelledGraph.mem_induce_verts.mp hy).2).2
                    ⟨(e.toEquiv.symm ⟨y, hy2⟩).val, LabelledGraph.mem_induce_verts.mpr
                      ⟨(e.toEquiv.symm ⟨y, hy2⟩).property, hyS.snd⟩⟩
                  left_inv := fun ⟨x, hx⟩ => by
                    apply Subtype.ext
                    dsimp only
                    exact congr_arg Subtype.val
                      (e.toEquiv.symm_apply_apply ⟨x, (LabelledGraph.mem_induce_verts.mp hx).1⟩)
                  right_inv := fun ⟨y, hy⟩ => by
                    apply Subtype.ext
                    dsimp only
                    exact congr_arg Subtype.val
                      (e.toEquiv.apply_symm_apply ⟨y, (LabelledGraph.mem_induce_verts.mp hy).1⟩) }
              map_label := fun ⟨x, hx⟩ => by
                have hx1 := (LabelledGraph.mem_induce_verts.mp hx).1
                have hxS := (LabelledGraph.mem_induce_verts.mp hx).2
                have hyM : (e.toEquiv ⟨x, hx1⟩).val ∈ mapSet S :=
                  Finset.mem_filter.mpr ⟨(e.toEquiv ⟨x, hx1⟩).property,
                    (e.toEquiv ⟨x, hx1⟩).property, by
                      have heq := e.toEquiv.symm_apply_apply ⟨x, hx1⟩
                      simpa only [heq] using hxS⟩
                change (G₂.induce (mapSet S)).label (e.toEquiv ⟨x, hx1⟩).val =
                  (G₁.induce S).label x
                rw [LabelledGraph.induce_label_of_mem hyM, LabelledGraph.induce_label_of_mem hxS]
                exact e.map_label ⟨x, hx1⟩
              map_adj := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
                have hx1 := (LabelledGraph.mem_induce_verts.mp hx).1
                have hxS := (LabelledGraph.mem_induce_verts.mp hx).2
                have hy1 := (LabelledGraph.mem_induce_verts.mp hy).1
                have hyS := (LabelledGraph.mem_induce_verts.mp hy).2
                have hxM : (e.toEquiv ⟨x, hx1⟩).val ∈ mapSet S :=
                  Finset.mem_filter.mpr ⟨(e.toEquiv ⟨x, hx1⟩).property,
                    (e.toEquiv ⟨x, hx1⟩).property, by
                      have heq := e.toEquiv.symm_apply_apply ⟨x, hx1⟩
                      simpa only [heq] using hxS⟩
                have hyM : (e.toEquiv ⟨y, hy1⟩).val ∈ mapSet S :=
                  Finset.mem_filter.mpr ⟨(e.toEquiv ⟨y, hy1⟩).property,
                    (e.toEquiv ⟨y, hy1⟩).property, by
                      have heq := e.toEquiv.symm_apply_apply ⟨y, hy1⟩
                      simpa only [heq] using hyS⟩
                change (G₂.induce (mapSet S)).edges.Adj (e.toEquiv ⟨x, hx1⟩).val
                  (e.toEquiv ⟨y, hy1⟩).val ↔ (G₁.induce S).edges.Adj x y
                simp only [LabelledGraph.induce_adj, hxS, hyS, hxM, hyM, true_and]
                exact e.map_adj ⟨x, hx1⟩ ⟨y, hy1⟩ }
        have hperm_comps : (G₁.connectedComponents.map mapSet).Perm G₂.connectedComponents := by
          obtain ⟨hnd1, hspec1, _, _, _⟩ := G₁.connectedComponents_spec
          obtain ⟨hnd2, _, _, _, _⟩ := G₂.connectedComponents_spec
          have hmem_map : ∀ C₂, C₂ ∈ G₁.connectedComponents.map mapSet ↔
              C₂ ∈ G₂.connectedComponents := by
            intro C₂
            simp only [List.mem_map, LabelledGraph.connectedComponents, Finset.mem_toList,
              Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
              refine ⟨(e.toEquiv ⟨x, hx⟩).val, (e.toEquiv ⟨x, hx⟩).property, ?_⟩
              ext y
              simp only [mapSet, Finset.mem_filter]
              constructor
              · rintro ⟨hy, hxy⟩
                refine ⟨hy, hy, (e.toEquiv.symm ⟨y, hy⟩).property, ?_⟩
                have hsc := (LabelledGraph.AlphaEquiv.map_sameComp e
                  (x := ⟨x, hx⟩) (y := e.toEquiv.symm ⟨y, hy⟩)).mp
                have heq : (e.toEquiv (e.toEquiv.symm ⟨y, hy⟩)).val = y :=
                  congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)
                rw [heq] at hsc
                exact hsc hxy
              · rintro ⟨hy, _, _, hxy⟩
                refine ⟨hy, ?_⟩
                have hsc := (LabelledGraph.AlphaEquiv.map_sameComp e
                  (x := ⟨x, hx⟩) (y := e.toEquiv.symm ⟨y, hy⟩)).mpr hxy
                have heq : (e.toEquiv (e.toEquiv.symm ⟨y, hy⟩)).val = y :=
                  congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)
                rwa [heq] at hsc
            · rintro ⟨y₀, hy₀, rfl⟩
              let x₀ := e.toEquiv.symm ⟨y₀, hy₀⟩
              refine ⟨G₁.verts.filter fun z => G₁.sameComp x₀.val z, ⟨x₀.val, x₀.property, rfl⟩, ?_⟩
              ext y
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
                rw [heq1, heq2] at hsc
                exact hsc hyy
          have hnd_map : (G₁.connectedComponents.map mapSet).Nodup := by
            rw [List.nodup_map_iff_inj_on hnd1]
            intro C₁ hC₁ C₂ hC₂ heq
            have hsub1 := (hspec1 C₁ hC₁).2.1
            have hsub2 := (hspec1 C₂ hC₂).2.1
            ext x
            by_cases hx : x ∈ G₁.verts
            · have hy : (e.toEquiv ⟨x, hx⟩).val ∈ mapSet C₁ ↔
                  (e.toEquiv ⟨x, hx⟩).val ∈ mapSet C₂ := by rw [heq]
              simp only [mapSet, Finset.mem_filter, (e.toEquiv ⟨x, hx⟩).property,
                exists_true_left, true_and] at hy
              have hinv : e.toEquiv.symm (e.toEquiv ⟨x, hx⟩) = ⟨x, hx⟩ :=
                e.toEquiv.symm_apply_apply ⟨x, hx⟩
              simpa only [hinv] using hy
            · exact iff_of_false (fun h => hx (hsub1 h)) (fun h => hx (hsub2 h))
          exact (List.perm_ext_iff_of_nodup hnd_map hnd2).mpr hmem_map
        have hlen : G₁.connectedComponents.length = G₂.connectedComponents.length := by
          rw [← List.length_map mapSet, hperm_comps.length_eq]
        by_cases hcomp1 : 2 ≤ G₁.connectedComponents.length
        · have hcomp2 : 2 ≤ G₂.connectedComponents.length := hlen ▸ hcomp1
          simp only [toFormulaFullAux, hemp1, hemp2, hcomp1, hcomp2, ↓reduceIte]
          have hperm_f : (G₁.connectedComponents.map fun C =>
              toFormulaFullAux n₂ (G₂.induce (mapSet C))).Perm
              (G₂.connectedComponents.map fun C => toFormulaFullAux n₂ (G₂.induce C)) := by
            simpa only [List.map_map, Function.comp_def] using
              hperm_comps.map (fun C => toFormulaFullAux n₂ (G₂.induce C))
          refine (tensorList_congr_te ?_).trans (tensorList_perm_te hperm_f)
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
          intro C hC
          have hCsub := (G₁.connectedComponents_spec.2.1 C hC).2.1
          have hCα := hmap_induce C hCsub
          have hCcard1 : (G₁.induce C).verts.card ≤ n₁ := by
            have hlt := G₁.connectedComponents_card_lt hcomp1 hC
            have heqC : (G₁.induce C).verts = C := by
              ext x; simp only [LabelledGraph.mem_induce_verts, and_iff_right_iff_imp]
              exact fun hx => hCsub hx
            rw [heqC]; omega
          have hCcard2 : (G₂.induce (mapSet C)).verts.card ≤ n₂ := by
            rw [← hCα.card_verts]
            have hlt := G₁.connectedComponents_card_lt hcomp1 hC
            have heqC : (G₁.induce C).verts = C := by
              ext x; simp only [LabelledGraph.mem_induce_verts, and_iff_right_iff_imp]
              exact fun hx => hCsub hx
            rw [heqC]; omega
          exact toFormulaFullAux_congr_te n₁ n₂ hCα hCcard1 hCcard2
        · have hcomp2 : ¬ 2 ≤ G₂.connectedComponents.length := hlen ▸ hcomp1
          by_cases hcard1 : G₁.verts.card = 1
          · have hcard2 : G₂.verts.card = 1 := hcard ▸ hcard1
            simp only [toFormulaFullAux, hemp1, hemp2, hcomp1, hcomp2, hcard1, hcard2,
              ↓reduceIte, ↓reduceDIte]
            let v₁ := (Finset.card_eq_one.mp hcard1).choose
            let v₂ := (Finset.card_eq_one.mp hcard2).choose
            have hv₁_eq : G₁.verts = {v₁} := (Finset.card_eq_one.mp hcard1).choose_spec
            have hv₂_eq : G₂.verts = {v₂} := (Finset.card_eq_one.mp hcard2).choose_spec
            have hv₁_mem : v₁ ∈ G₁.verts := hv₁_eq ▸ Finset.mem_singleton_self v₁
            have hev₁ : (e.toEquiv ⟨v₁, hv₁_mem⟩).val = v₂ :=
              Finset.mem_singleton.mp (hv₂_eq ▸ (e.toEquiv ⟨v₁, hv₁_mem⟩).property)
            have hlab : G₂.label v₂ = G₁.label v₁ := by
              rw [← hev₁]; exact e.map_label ⟨v₁, hv₁_mem⟩
            rw [hlab]
            exact .refl _
          · have hcard2 : G₂.verts.card ≠ 1 := fun h => hcard1 (hcard.trans h)
            have hmap_prem : mapSet G₁.topPremiseVerts = G₂.topPremiseVerts := by
              ext y
              simp only [mapSet, Finset.mem_filter]
              constructor
              · rintro ⟨hy, _, hprem1⟩
                have hm := (LabelledGraph.AlphaEquiv.map_topSplit e
                  (e.toEquiv.symm ⟨y, hy⟩)).2.1.mpr hprem1
                have heq : (e.toEquiv (e.toEquiv.symm ⟨y, hy⟩)).val = y :=
                  congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)
                rwa [heq] at hm
              · intro hy
                have hyV : y ∈ G₂.verts := (Finset.mem_filter.mp hy).1
                refine ⟨hyV, hyV, ?_⟩
                have hm := (LabelledGraph.AlphaEquiv.map_topSplit e
                  (e.toEquiv.symm ⟨y, hyV⟩)).2.1.mp
                have heq : (e.toEquiv (e.toEquiv.symm ⟨y, hyV⟩)).val = y :=
                  congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hyV⟩)
                rw [heq] at hm
                exact hm hy
            have hmap_conc : mapSet G₁.topConclusionVerts = G₂.topConclusionVerts := by
              ext y
              simp only [mapSet, Finset.mem_filter]
              constructor
              · rintro ⟨hy, _, hconc1⟩
                have hm := (LabelledGraph.AlphaEquiv.map_topSplit e
                  (e.toEquiv.symm ⟨y, hy⟩)).2.2.mpr hconc1
                have heq : (e.toEquiv (e.toEquiv.symm ⟨y, hy⟩)).val = y :=
                  congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)
                rwa [heq] at hm
              · intro hy
                have hyV : y ∈ G₂.verts := (Finset.mem_sdiff.mp hy).1
                refine ⟨hyV, hyV, ?_⟩
                have hm := (LabelledGraph.AlphaEquiv.map_topSplit e
                  (e.toEquiv.symm ⟨y, hyV⟩)).2.2.mp
                have heq : (e.toEquiv (e.toEquiv.symm ⟨y, hyV⟩)).val = y :=
                  congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hyV⟩)
                rw [heq] at hm
                exact hm hy
            have hprem_sub : G₁.topPremiseVerts ⊆ G₁.verts :=
              fun _ hx => (Finset.mem_filter.mp hx).1
            have hconc_sub : G₁.topConclusionVerts ⊆ G₁.verts := Finset.sdiff_subset
            have hαP : IsAlphaEquiv (G₁.induce G₁.topPremiseVerts) (G₂.induce G₂.topPremiseVerts)
              := by
              rw [← hmap_prem]; exact hmap_induce G₁.topPremiseVerts hprem_sub
            have hαC : IsAlphaEquiv (G₁.induce G₁.topConclusionVerts)
                (G₂.induce G₂.topConclusionVerts) := by
              rw [← hmap_conc]; exact hmap_induce G₁.topConclusionVerts hconc_sub
            have hPne_iff : G₁.topPremiseVerts.Nonempty ↔ G₂.topPremiseVerts.Nonempty := by
              have h1v : (G₁.induce G₁.topPremiseVerts).verts = G₁.topPremiseVerts := by
                ext x; simp only [LabelledGraph.mem_induce_verts, and_iff_right_iff_imp]
                exact fun hx => hprem_sub hx
              have h2v : (G₂.induce G₂.topPremiseVerts).verts = G₂.topPremiseVerts := by
                ext x; simp only [LabelledGraph.mem_induce_verts, and_iff_right_iff_imp]
                exact fun hx => (Finset.mem_filter.mp hx).1
              rw [← Finset.card_pos, ← Finset.card_pos, ← h1v, ← h2v, hαP.card_verts]
            have hCne_iff : G₁.topConclusionVerts.Nonempty ↔ G₂.topConclusionVerts.Nonempty := by
              have h1v : (G₁.induce G₁.topConclusionVerts).verts = G₁.topConclusionVerts := by
                ext x; simp only [LabelledGraph.mem_induce_verts, and_iff_right_iff_imp]
                exact fun hx => hconc_sub hx
              have h2v : (G₂.induce G₂.topConclusionVerts).verts = G₂.topConclusionVerts := by
                ext x; simp only [LabelledGraph.mem_induce_verts, and_iff_right_iff_imp]
                exact fun hx => (Finset.mem_sdiff.mp hx).1
              rw [← Finset.card_pos, ← Finset.card_pos, ← h1v, ← h2v, hαC.card_verts]
            by_cases hsplit1 : G₁.topPremiseVerts.Nonempty ∧ G₁.topConclusionVerts.Nonempty
            · have hsplit2 : G₂.topPremiseVerts.Nonempty ∧ G₂.topConclusionVerts.Nonempty :=
                ⟨hPne_iff.mp hsplit1.1, hCne_iff.mp hsplit1.2⟩
              simp only [toFormulaFullAux, hemp1, hemp2, hcomp1, hcomp2, hcard1, hcard2,
                hsplit1, hsplit2, ↓reduceIte, ↓reduceDIte]
              have hPlt : (G₁.induce G₁.topPremiseVerts).verts.card < G₁.verts.card := by
                have hlt : G₁.topPremiseVerts.card < G₁.verts.card := by
                  apply Finset.card_lt_card
                  rw [Finset.ssubset_iff_subset_ne]
                  obtain ⟨y, hy⟩ := hsplit1.2
                  exact ⟨hprem_sub,
                    fun heq => (Finset.mem_sdiff.mp hy).2 (heq ▸ (Finset.mem_sdiff.mp hy).1)⟩
                have heqv : (G₁.induce G₁.topPremiseVerts).verts = G₁.topPremiseVerts := by
                  ext x; simp only [LabelledGraph.mem_induce_verts, and_iff_right_iff_imp]
                  exact fun hx => hprem_sub hx
                rw [heqv]; exact hlt
              have hClt : (G₁.induce G₁.topConclusionVerts).verts.card < G₁.verts.card := by
                have hlt : G₁.topConclusionVerts.card < G₁.verts.card := by
                  apply Finset.card_lt_card
                  rw [Finset.ssubset_iff_subset_ne]
                  obtain ⟨y, hy⟩ := hsplit1.1
                  exact ⟨hconc_sub, fun heq => (Finset.mem_sdiff.mp (heq ▸ hprem_sub hy)).2 hy⟩
                have heqv : (G₁.induce G₁.topConclusionVerts).verts = G₁.topConclusionVerts := by
                  ext x; simp only [LabelledGraph.mem_induce_verts, and_iff_right_iff_imp]
                  exact fun hx => hconc_sub hx
                rw [heqv]; exact hlt
              have hPcard1 : (G₁.induce G₁.topPremiseVerts).verts.card ≤ n₁ := by omega
              have hCcard1 : (G₁.induce G₁.topConclusionVerts).verts.card ≤ n₁ := by omega
              have hPcard2 : (G₂.induce G₂.topPremiseVerts).verts.card ≤ n₂ := by
                rw [← hαP.card_verts]; omega
              have hCcard2 : (G₂.induce G₂.topConclusionVerts).verts.card ≤ n₂ := by
                rw [← hαC.card_verts]; omega
              exact TensorEquiv.lolli (toFormulaFullAux_congr_te n₁ n₂ hαP hPcard1 hPcard2)
                (toFormulaFullAux_congr_te n₁ n₂ hαC hCcard1 hCcard2)
            · have hsplit2 : ¬ (G₂.topPremiseVerts.Nonempty ∧ G₂.topConclusionVerts.Nonempty) :=
                fun h => hsplit1 ⟨hPne_iff.mpr h.1, hCne_iff.mpr h.2⟩
              simp only [toFormulaFullAux, hemp1, hemp2, hcomp1, hcomp2, hcard1, hcard2,
                hsplit1, hsplit2, ↓reduceIte, ↓reduceDIte]
              exact .refl .one

/-- `toFormulaFullAux` is independent of the fuel bound once `G.verts.card ≤ n` and invariant
under vertex alpha-equivalence modulo `MillEquiv`. -/
public theorem toFormulaFullAux_congr {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (n₁ n₂ : ℕ) {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L}
    (hα : IsAlphaEquiv G₁ G₂) (h1 : G₁.verts.card ≤ n₁) (h2 : G₂.verts.card ≤ n₂) :
    MillEquiv (toFormulaFullAux n₁ G₁) (toFormulaFullAux n₂ G₂) :=
  (toFormulaFullAux_congr_te n₁ n₂ hα h1 h2).toMillEquiv

/-- `toFormulaFull` respects vertex alpha-equivalence modulo `TensorEquiv`. -/
public theorem toFormulaFull_congr_te {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L} (hα : IsAlphaEquiv G₁ G₂) :
    TensorEquiv (toFormulaFull G₁) (toFormulaFull G₂) :=
  toFormulaFullAux_congr_te G₁.verts.card G₂.verts.card hα le_rfl le_rfl

/-- `toFormulaFull` respects vertex alpha-equivalence modulo MILL provable equivalence. -/
public theorem toFormulaFull_congr {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L} (hα : IsAlphaEquiv G₁ G₂) :
    MillEquiv (toFormulaFull G₁) (toFormulaFull G₂) :=
  (toFormulaFullAux_congr_te G₁.verts.card G₂.verts.card hα le_rfl le_rfl).toMillEquiv

/-- `toGraph (toFormulaFull ·)` respects vertex alpha-equivalence. -/
public theorem toGraph_toFormulaFull_congr {V : Type u} {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [VertexNameSpace V] {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L}
    (hα : IsAlphaEquiv G₁ G₂) :
    IsAlphaEquiv (toGraph (V := V) (toFormulaFull G₁)) (toGraph (V := V) (toFormulaFull G₂)) :=
  (toFormulaFullAux_congr_te G₁.verts.card G₂.verts.card hα le_rfl le_rfl).toGraph_alphaEquiv

/-- Any nonempty graph `G` decodes structurally to the tensor of its connected components. -/
public theorem toFormulaFull_eq_tensorList_components_te {V : Type u} {L : Type v}
    {G : LabelledGraph V L} (hne : G.verts.Nonempty) :
    TensorEquiv (toFormulaFull G)
      (tensorList (G.connectedComponents.map fun C => toFormulaFull (G.induce C))) := by
  classical
  have hne' : G.verts ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
  have hpos : 0 < G.verts.card := Finset.card_pos.mpr hne
  by_cases hcomp : 2 ≤ G.connectedComponents.length
  · have hsucc : G.verts.card = (G.verts.card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    unfold toFormulaFull
    conv_lhs => rw [hsucc]
    simp only [toFormulaFullAux, hne', hcomp, ↓reduceIte]
    apply tensorList_congr_te
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro C hC
    have hCsub := (G.connectedComponents_spec.2.1 C hC).2.1
    have hlt := G.connectedComponents_card_lt hcomp hC
    have hCv : (G.induce C).verts = C := by
      ext x; simp only [LabelledGraph.mem_induce_verts,
        and_iff_right_iff_imp]; exact fun hx => hCsub hx
    exact toFormulaFullAux_congr_te (G.verts.card - 1) (G.induce C).verts.card (.refl _)
      (by rw [hCv]; omega) le_rfl
  · obtain ⟨_, hspec, _, hcov, _⟩ := G.connectedComponents_spec
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨C₀, hC₀, _⟩ := hcov x₀ hx₀
    have hlen1 : G.connectedComponents.length = 1 := by
      have hposL : 0 < G.connectedComponents.length :=
        List.length_pos_of_mem hC₀
      omega
    obtain ⟨C, hCeq⟩ := List.length_eq_one_iff.mp hlen1
    have hCverts : C = G.verts := by
      ext y
      constructor
      · exact fun hy => (hspec C (by rw [hCeq]; exact List.mem_singleton_self C)).2.1 hy
      · intro hy
        obtain ⟨C', hC', hyC'⟩ := hcov y hy
        rw [hCeq, List.mem_singleton] at hC'
        rwa [← hC']
    have hind : G.induce G.verts = G := by
      apply LabelledGraph.ext_label_edges
      · funext x
        by_cases hx : x ∈ G.verts
        · exact LabelledGraph.induce_label_of_mem hx
        · rw [LabelledGraph.induce_label_of_notMem hx, LabelledGraph.label_eq_none_of_notMem hx]
      · ext x y
        rw [LabelledGraph.induce_adj]
        exact ⟨fun h => h.2.2, fun h => ⟨(G.edges_mem h).1, (G.edges_mem h).2, h⟩⟩
    rw [hCeq, hCverts, List.map_singleton, tensorList_singleton, hind]
    exact .refl _

/-- `toFormulaFull` maps any graph with empty vertex set to `1`. -/
public theorem toFormulaFull_empty_verts {V : Type u} {L : Type v} {G : LabelledGraph V L}
    (hemp : G.verts = ∅) : toFormulaFull G = .one := by
  unfold toFormulaFull
  rw [hemp, Finset.card_empty]
  rfl

/-- On a singleton graph `singleton l`, `toFormulaFull` returns `.atom l`. -/
public theorem toFormulaFull_singleton {V : Type u} {L : Type v} [VertexNameSpace V] (l : L) :
    toFormulaFull (LabelledGraph.singleton (V := V) l) = .atom l := by
  classical
  have hcard : (LabelledGraph.singleton (V := V) l).verts.card = 1 := by
    simp only [LabelledGraph.singleton_verts, Finset.card_singleton]
  have hne : (LabelledGraph.singleton (V := V) l).verts ≠ ∅ := by
    simp only [LabelledGraph.singleton_verts, ne_eq, Finset.singleton_ne_empty, not_false_eq_true]
  have hcomp : ¬ 2 ≤ (LabelledGraph.singleton (V := V) l).connectedComponents.length := by
    have h1 : (LabelledGraph.singleton (V := V) l).connectedComponents.length = 1 := by
      unfold LabelledGraph.connectedComponents
      have himg : ((LabelledGraph.singleton (V := V) l).verts.image fun x =>
          (LabelledGraph.singleton (V := V) l).verts.filter fun y =>
            (LabelledGraph.singleton (V := V) l).sameComp x y) =
          {{VertexNameSpace.base}} := by
        ext S
        simp only [LabelledGraph.singleton_verts, Finset.image_singleton, Finset.mem_singleton]
        constructor
        · rintro rfl
          ext z
          simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl
          exact Relation.EqvGen.refl _
        · rintro rfl
          ext z
          simp only [Finset.mem_filter, Finset.mem_singleton, iff_self_and]
          rintro rfl
          exact Relation.EqvGen.refl _
      rw [himg, Finset.toList_singleton]; rfl
    omega
  unfold toFormulaFull
  rw [hcard]
  simp only [toFormulaFullAux, hne, hcomp, hcard, ↓reduceIte, ↓reduceDIte]
  have hch : (Finset.card_eq_one.mp hcard).choose = VertexNameSpace.base :=
    (Finset.singleton_injective
      ((LabelledGraph.singleton_verts l).symm.trans (Finset.card_eq_one.mp hcard).choose_spec)).symm
  rw [hch, LabelledGraph.singleton_label_base]

/-- On a connected graph with `≥ 2` vertices and nonempty top-level premise/consequent split,
`toFormulaFull` decodes to the implication of the two induced subgraphs modulo `TensorEquiv`. -/
public theorem toFormulaFull_of_topSplit_te {V : Type u} {L : Type v} {G : LabelledGraph V L}
    (hcard : 2 ≤ G.verts.card) (hcomp : ¬ 2 ≤ G.connectedComponents.length)
    (hPne : G.topPremiseVerts.Nonempty) (hCne : G.topConclusionVerts.Nonempty) :
    TensorEquiv (toFormulaFull G)
      (.lolli (toFormulaFull (G.induce G.topPremiseVerts))
        (toFormulaFull (G.induce G.topConclusionVerts))) := by
  classical
  have hGne : G.verts ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
  have hGcard1 : G.verts.card ≠ 1 := by omega
  have hsucc : G.verts.card = (G.verts.card - 1) + 1 := by omega
  have hprem_sub : G.topPremiseVerts ⊆ G.verts := fun _ hx => (Finset.mem_filter.mp hx).1
  have hconc_sub : G.topConclusionVerts ⊆ G.verts := Finset.sdiff_subset
  have hPcard : (G.induce G.topPremiseVerts).verts.card ≤ G.verts.card - 1 := by
    have hlt : G.topPremiseVerts.card < G.verts.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      obtain ⟨y, hy⟩ := hCne
      exact ⟨hprem_sub, fun heq => (Finset.mem_sdiff.mp hy).2 (heq ▸ (Finset.mem_sdiff.mp hy).1)⟩
    have heqv : (G.induce G.topPremiseVerts).verts = G.topPremiseVerts := by
      ext x; simp only [LabelledGraph.mem_induce_verts, and_iff_right_iff_imp]
      exact fun hx => hprem_sub hx
    rw [heqv]; omega
  have hCcard : (G.induce G.topConclusionVerts).verts.card ≤ G.verts.card - 1 := by
    have hlt : G.topConclusionVerts.card < G.verts.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      obtain ⟨y, hy⟩ := hPne
      exact ⟨hconc_sub, fun heq => (Finset.mem_sdiff.mp (heq ▸ hprem_sub hy)).2 hy⟩
    have heqv : (G.induce G.topConclusionVerts).verts = G.topConclusionVerts := by
      ext x; simp only [LabelledGraph.mem_induce_verts, and_iff_right_iff_imp]
      exact fun hx => hconc_sub hx
    rw [heqv]; omega
  unfold toFormulaFull
  conv_lhs => rw [hsucc]
  simp only [toFormulaFullAux, hGne, hcomp, hGcard1, hPne, hCne, and_self, ↓reduceIte, ↓reduceDIte]
  exact TensorEquiv.lolli
    (toFormulaFullAux_congr_te (G.verts.card - 1) (G.induce G.topPremiseVerts).verts.card
      (.refl _) hPcard le_rfl)
    (toFormulaFullAux_congr_te (G.verts.card - 1) (G.induce G.topConclusionVerts).verts.card
      (.refl _) hCcard le_rfl)

end

end Papers.arxiv_2208_03194
