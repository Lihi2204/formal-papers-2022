module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09800.PlaneFaceExistence
public import Papers.arxiv_2209_09800.TriangularLattice
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Planar Geometry and Graph Connectivity Lemmas for Matchstick Graph Bounds

Graph-connectivity, vertex-deletion, cut-vertex splitting, disconnected matchstick augmentation,
and $F = 0$ triangular-lattice rigidity lemmas for Jérémy Lavollée and Konrad Swanepoel,
*A tight bound for the number of edges of matchstick graphs* (`arXiv:2209.09800`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Vertex deletion, cut-vertex splitting, and $2$-connectivity**:
  `ncard_edgeSet_eq_induce_compl_singleton_add`, `natCard_edgeSet_induce_compl_singleton_le`,
  `ncard_edgeSet_sup_fromEdgeSet_singleton`, `exists_cutVertex_cover_split`,
  `isVertexConnected_two_sup_of_two_mem_inter`, `cycleSubgraph`,
  `isVertexConnected_two_cycleSubgraph`, `isVertexConnected_two_sup_cycle_of_two_mem_inter`,
  `isVertexConnected_two_sup_walkCycle_of_two_mem_inter`,
  `natCard_connectedComponent_le_add_one_of_edge_sdiff`.
- **Disconnected augmentation**: `exists_matchstick_sup_edge_of_not_connected`.
- **Edge-face incidence and $F = 0$ triangular-lattice rigidity**:
  `MatchstickFaceDecomp.exists_innerFace_mem_edge`,
  `MatchstickFaceDecomp.exists_other_innerFace_mem_edge`,
  `forall_mem_isTriangularLattice_of_length_eq_three`,
  `liesOnTriangularLattice_of_faceExcess_eq_zero`.

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Claims 1–2 (`main.tex:147–178`): vertex deletion, disconnected matchstick augmentation,
  cut-vertex cover splitting.
- Claim 5 (`main.tex:220–221`): $F = 0$ triangular-lattice rigidity.
- Claims 7–11 (`main.tex:336, 365–366`): $2$-connectivity closure under two-vertex intersections
  and component bound via deleted edges.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open EuclideanGeometry Function MeasureTheory Set SimpleGraph
open scoped Real unitInterval

/-! ### 1. Graph connectivity, vertex deletion, cut-vertex splits, and component bounds -/

section GraphConnectivity

variable {V W : Type*}

/-- Mapping edges of `G.induce s` into `Sym2 V` via `Subtype.val` is injective. -/
private lemma injective_sym2Map_val (s : Set V) :
    Function.Injective (Sym2.map (Subtype.val : s → V)) :=
  Sym2.map.injective Subtype.val_injective

/-- Image of `(G.induce s).edgeSet` in `Sym2 V` under `Sym2.map Subtype.val`. -/
private lemma image_edgeSet_induce (G : SimpleGraph V) (s : Set V) :
    Sym2.map (Subtype.val : s → V) '' (G.induce s).edgeSet =
      {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ s} := by
  ext e
  refine ⟨?_, ?_⟩
  · rintro ⟨e', he', rfl⟩
    refine Sym2.ind (fun x y he' ↦ ?_) e' he'
    simp only [Sym2.map_mk, mem_edgeSet, comap_adj, Function.Embedding.coe_subtype] at he' ⊢
    refine ⟨he', fun z hz ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Subtype.coe_prop _
  · rintro ⟨heG, hmem⟩
    refine Sym2.ind (fun x y heG hmem ↦ ?_) e heG hmem
    have hx : x ∈ s := hmem x (Sym2.mem_mk_left x y)
    have hy : y ∈ s := hmem y (Sym2.mem_mk_right x y)
    exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), heG, rfl⟩

/-- Exact edge decomposition under removing a single vertex `v`. -/
theorem ncard_edgeSet_eq_induce_compl_singleton_add [Finite V] (G : SimpleGraph V) (v : V) :
    G.edgeSet.ncard = (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + (G.neighborSet v).ncard := by
  let E₁ : Set (Sym2 V) := Sym2.map (Subtype.val : ({v}ᶜ : Set V) → V) ''
    (G.induce ({v}ᶜ : Set V)).edgeSet
  let E₂ : Set (Sym2 V) := (fun w : V ↦ s(v, w)) '' G.neighborSet v
  have hE₁ : E₁ = {e ∈ G.edgeSet | v ∉ e} := by
    dsimp only [E₁]; rw [image_edgeSet_induce]
    ext e; simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun ⟨h, hmem⟩ ↦ ⟨h, fun hv ↦ hmem v hv rfl⟩,
      fun ⟨h, hnot⟩ ↦ ⟨h, fun z hz heq ↦ hnot (heq ▸ hz)⟩⟩
  have hE₂ : E₂ = {e ∈ G.edgeSet | v ∈ e} := by
    ext e; simp only [E₂, mem_image, mem_neighborSet, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hvw, rfl⟩; exact ⟨hvw, Sym2.mem_mk_left v w⟩
    · rintro ⟨heG, hve⟩
      refine Sym2.ind (fun x y heG hve ↦ ?_) e heG hve
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨y, heG, rfl⟩
      · exact ⟨x, heG.symm, Sym2.eq_swap⟩
  have hinj₂ : Function.Injective (fun w : V ↦ s(v, w)) := fun a b hab ↦ by
    rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hunion : E₁ ∪ E₂ = G.edgeSet := by
    rw [hE₁, hE₂]; ext e; simp only [mem_union, mem_ofPred_eq]; tauto
  have hdisj : Disjoint E₁ E₂ := by
    rw [hE₁, hE₂, Set.disjoint_left]; intro e h1 h2; exact h1.2 h2.2
  rw [← hunion, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ (injective_sym2Map_val _),
    Set.ncard_image_of_injective _ hinj₂]

/-- **Claim 1 vertex-deletion edge bound**: removing a vertex `v` decreases the edge count by at
most the degree of `v` (`main.tex:151–154`). -/
theorem natCard_edgeSet_induce_compl_singleton_le [Finite V] (G : SimpleGraph V) (v : V) :
    G.edgeSet.ncard ≤ (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + (G.neighborSet v).ncard :=
  (ncard_edgeSet_eq_induce_compl_singleton_add G v).le

/-- Adding a single missing edge `s(a, b)` increases `G.edgeSet.ncard` by `1`. -/
theorem ncard_edgeSet_sup_fromEdgeSet_singleton [Finite V] (G : SimpleGraph V) {a b : V}
    (hne : a ≠ b) (hnadj : ¬ G.Adj a b) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  have hfrom : (SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet = {s(a, b)} := by
    ext e; refine Sym2.ind (fun x y ↦ ?_) e
    simp only [mem_edgeSet, fromEdgeSet_adj, mem_singleton_iff]
    constructor
    · rintro ⟨h, _⟩; exact h
    · rintro h; refine ⟨h, ?_⟩
      intro hdiag
      have hxy : x = y := by simpa using hdiag
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne hxy
      · exact hne hxy.symm
  have hsup : (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet = insert s(a, b) G.edgeSet := by
    rw [edgeSet_sup, hfrom, union_singleton]
  rw [hsup, Set.ncard_insert_of_notMem (by simpa [mem_edgeSet] using hnadj)]

/-- **Claim 2 cut-vertex split**: if `v` is a cut vertex of a finite simple graph `G`, then `V` is
covered by two subsets `A, B` meeting only at `{v}`, each of cardinality at least `2`, such that
`G.induce A` and `G.induce B` partition the edges of `G` (`main.tex:168–172`). -/
theorem exists_cutVertex_cover_split [Finite V] {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) :
    ∃ A B : Set V, A ∪ B = Set.univ ∧ A ∩ B = {v} ∧ 2 ≤ Nat.card A ∧ 2 ≤ Nat.card B ∧
      Nat.card A + Nat.card B = Nat.card V + 1 ∧
      G.edgeSet.ncard = (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
  obtain ⟨u, w, huv, hwv, -, hall⟩ :=
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  let G' := G.induce ({v}ᶜ : Set V)
  let C : G'.ConnectedComponent := G'.connectedComponentMk ⟨u, huv⟩
  have hw_notC : (⟨w, hwv⟩ : ({v}ᶜ : Set V)) ∉ C.supp := by
    intro hmem
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hmem
    obtain ⟨p⟩ := hmem
    have hv_supp := hall (p.reverse.map (Embedding.induce ({v}ᶜ : Set V)).toHom)
    erw [Walk.support_map, List.mem_map] at hv_supp
    obtain ⟨x, _, hxv⟩ := hv_supp
    exact x.2 hxv
  let A : Set V := {v} ∪ (Subtype.val '' C.supp)
  let B : Set V := {v} ∪ (Subtype.val '' C.suppᶜ)
  have huA : u ∈ A := .inr ⟨⟨u, huv⟩, (ConnectedComponent.mem_supp_iff C _).mpr rfl, rfl⟩
  have hwB : w ∈ B := .inr ⟨⟨w, hwv⟩, hw_notC, rfl⟩
  have hunion : A ∪ B = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true, A, B, mem_singleton_iff, mem_image, mem_compl_iff]
    by_cases hxv : x = v
    · exact .inl (.inl hxv)
    · by_cases hxC : (⟨x, hxv⟩ : ({v}ᶜ : Set V)) ∈ C.supp
      · exact .inl (.inr ⟨⟨x, hxv⟩, hxC, rfl⟩)
      · exact .inr (.inr ⟨⟨x, hxv⟩, hxC, rfl⟩)
  have hinter : A ∩ B = {v} := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, A, B, mem_union, mem_image, mem_compl_iff]
    constructor
    · rintro ⟨hx1 | ⟨a, ha, rfl⟩, hx2 | ⟨b, hb, hab⟩⟩
      · exact hx1
      · exact hx1
      · exact hx2
      · have : a = b := Subtype.ext hab.symm; subst this; exact (hb ha).elim
    · rintro rfl; exact ⟨.inl rfl, .inl rfl⟩
  have hcardA : 2 ≤ Nat.card A := by
    rw [Nat.card_coe_set_eq]
    have hsub : ({v, u} : Set V) ⊆ A := by
      rintro x (rfl | rfl)
      · exact .inl rfl
      · exact huA
    rw [← Set.ncard_pair huv.symm]
    exact Set.ncard_le_ncard hsub
  have hcardB : 2 ≤ Nat.card B := by
    rw [Nat.card_coe_set_eq]
    have hsub : ({v, w} : Set V) ⊆ B := by
      rintro x (rfl | rfl)
      · exact .inl rfl
      · exact hwB
    rw [← Set.ncard_pair hwv.symm]
    exact Set.ncard_le_ncard hsub
  have hsumV : Nat.card A + Nat.card B = Nat.card V + 1 := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    have h := Set.ncard_union_add_ncard_inter A B
    rwa [hunion, hinter, Set.ncard_univ, Set.ncard_singleton, eq_comm] at h
  have hedge : G.edgeSet.ncard = (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
    let E_A : Set (Sym2 V) := Sym2.map (Subtype.val : A → V) '' (G.induce A).edgeSet
    let E_B : Set (Sym2 V) := Sym2.map (Subtype.val : B → V) '' (G.induce B).edgeSet
    have hEA : E_A = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ A} := image_edgeSet_induce G A
    have hEB : E_B = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ B} := image_edgeSet_induce G B
    have hunionE : E_A ∪ E_B = G.edgeSet := by
      rw [hEA, hEB]; ext e
      refine Sym2.ind (fun x y ↦ ?_) e
      simp only [mem_union, mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hxy ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyAB : y ∈ A ∨ y ∈ B := by
          have hyu : y ∈ A ∪ B := hunion ▸ mem_univ y; exact hyu
        rcases hyAB with hyA | hyB
        · exact .inl ⟨hxy, fun z hz ↦ hz.elim (· ▸ .inl rfl) (· ▸ hyA)⟩
        · exact .inr ⟨hxy, fun z hz ↦ hz.elim (· ▸ .inl rfl) (· ▸ hyB)⟩
      · by_cases hyv : y = v
        · subst hyv
          have hxAB : x ∈ A ∨ x ∈ B := by
            have hxu : x ∈ A ∪ B := hunion ▸ mem_univ x; exact hxu
          rcases hxAB with hxA | hxB
          · exact .inl ⟨hxy, fun z hz ↦ hz.elim (· ▸ hxA) (· ▸ .inl rfl)⟩
          · exact .inr ⟨hxy, fun z hz ↦ hz.elim (· ▸ hxB) (· ▸ .inl rfl)⟩
        · have hadj' : G'.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := hxy
          have hcomp : G'.connectedComponentMk ⟨x, hxv⟩ = G'.connectedComponentMk ⟨y, hyv⟩ :=
            ConnectedComponent.sound (Adj.reachable hadj')
          by_cases hxC : (⟨x, hxv⟩ : ({v}ᶜ : Set V)) ∈ C.supp
          · have hyC : (⟨y, hyv⟩ : ({v}ᶜ : Set V)) ∈ C.supp := by
              rw [ConnectedComponent.mem_supp_iff, ← hcomp]
              exact (ConnectedComponent.mem_supp_iff C _).mp hxC
            exact .inl ⟨hxy, fun z hz ↦ hz.elim (· ▸ .inr ⟨_, hxC, rfl⟩) (· ▸ .inr ⟨_, hyC, rfl⟩)⟩
          · have hyC : (⟨y, hyv⟩ : ({v}ᶜ : Set V)) ∉ C.supp := by
              rw [ConnectedComponent.mem_supp_iff, ← hcomp]
              exact mt (ConnectedComponent.mem_supp_iff C _).mpr hxC
            exact .inr ⟨hxy, fun z hz ↦ hz.elim (· ▸ .inr ⟨_, hxC, rfl⟩) (· ▸ .inr ⟨_, hyC, rfl⟩)⟩
    have hdisjE : Disjoint E_A E_B := by
      rw [hEA, hEB, Set.disjoint_left]
      intro e h1 h2
      refine Sym2.ind (fun x y h1 h2 ↦ ?_) e h1 h2
      have hx : x ∈ A ∩ B := ⟨h1.2 x (Sym2.mem_mk_left x y), h2.2 x (Sym2.mem_mk_left x y)⟩
      have hy : y ∈ A ∩ B := ⟨h1.2 y (Sym2.mem_mk_right x y), h2.2 y (Sym2.mem_mk_right x y)⟩
      rw [hinter, mem_singleton_iff] at hx hy
      exact h1.1.ne (hx.trans hy.symm)
    rw [← hunionE, Set.ncard_union_eq hdisjE,
      Set.ncard_image_of_injective _ (injective_sym2Map_val A),
      Set.ncard_image_of_injective _ (injective_sym2Map_val B)]
  exact ⟨A, B, hunion, hinter, hcardA, hcardB, hsumV, hedge⟩

private lemma reachable_induce_compl_sup_of_sub {G : SimpleGraph V} {K M : G.Subgraph}
    (hKM : K ≤ M) (hK : K.coe.IsVertexConnected 2) {s : Set M.verts} (hs : s.encard < 2)
    {x w : K.verts} (hx : (⟨x.1, hKM.1 x.2⟩ : M.verts) ∉ s)
    (hw : (⟨w.1, hKM.1 w.2⟩ : M.verts) ∉ s) :
    (M.coe.induce sᶜ).Reachable ⟨⟨x.1, hKM.1 x.2⟩, hx⟩ ⟨⟨w.1, hKM.1 w.2⟩, hw⟩ := by
  let f : K.verts → M.verts := fun z ↦ ⟨z.1, hKM.1 z.2⟩
  have hf_inj : Function.Injective f :=
    fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : M.verts → V) hab)
  let sK : Set K.verts := f ⁻¹' s
  have hsK : sK.encard < 2 := by
    have hle : (f '' sK).encard ≤ s.encard := Set.encard_le_encard (Set.image_preimage_subset f s)
    rw [hf_inj.encard_image sK] at hle
    exact lt_of_le_of_lt hle hs
  have hpre := (isVertexConnected_iff.mp hK).2 hsK
  obtain ⟨p⟩ := hpre ⟨x, hx⟩ ⟨w, hw⟩
  let φ : K.coe.induce sKᶜ →g M.coe.induce sᶜ :=
    { toFun := fun z ↦ ⟨f z.1, z.2⟩
      map_rel' := fun hadj ↦ hKM.2 hadj }
  exact ⟨p.map φ⟩

/-- The union of two $2$-vertex-connected subgraphs sharing at least two distinct vertices is
$2$-vertex-connected (`main.tex:336`). -/
theorem isVertexConnected_two_sup_of_two_mem_inter {G : SimpleGraph V} {H₁ H₂ : G.Subgraph}
    (h₁ : H₁.coe.IsVertexConnected 2) (h₂ : H₂.coe.IsVertexConnected 2)
    (hinter : ∃ u v : V, u ≠ v ∧ u ∈ H₁.verts ∧ u ∈ H₂.verts ∧ v ∈ H₁.verts ∧ v ∈ H₂.verts) :
    (H₁ ⊔ H₂).coe.IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs x y ↦ ?_⟩
  · have h3 : (2 : ℕ∞) + 1 ≤ ENat.card H₁.verts := h₁.add_one_le_card
    have hle : ENat.card H₁.verts ≤ ENat.card (H₁ ⊔ H₂).verts := by
      have hinj : Function.Injective (fun z : H₁.verts ↦ (⟨z.1, Or.inl z.2⟩ : (H₁ ⊔ H₂).verts)) :=
        fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : (H₁ ⊔ H₂).verts → V) hab)
      exact ENat.card_le_card_of_injective hinj
    exact h3.trans hle
  · obtain ⟨u, v, huv, hu1, hu2, hv1, hv2⟩ := hinter
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    have hmem_w₀ : ∃ w₀ : V, ∃ hw₁ : w₀ ∈ H₁.verts, ∃ hw₂ : w₀ ∈ H₂.verts,
        (⟨w₀, Or.inl hw₁⟩ : (H₁ ⊔ H₂).verts) ∉ s := by
      by_cases hu_s : (⟨u, Or.inl hu1⟩ : (H₁ ⊔ H₂).verts) ∈ s
      · refine ⟨v, hv1, hv2, fun hv_s ↦ huv ?_⟩
        exact congrArg (Subtype.val : (H₁ ⊔ H₂).verts → V) (hsub hu_s hv_s)
      · exact ⟨u, hu1, hu2, hu_s⟩
    obtain ⟨w₀, hw₁, hw₂, hws⟩ := hmem_w₀
    let wM : ↑(sᶜ : Set (H₁ ⊔ H₂).verts) := ⟨⟨w₀, Or.inl hw₁⟩, hws⟩
    have hreach_w : ∀ z : ↑(sᶜ : Set (H₁ ⊔ H₂).verts),
        ((H₁ ⊔ H₂).coe.induce sᶜ).Reachable z wM := fun z ↦ by
      rcases z.1.2 with hz1 | hz2
      · exact reachable_induce_compl_sup_of_sub le_sup_left h₁ hs (x := ⟨z.1.1, hz1⟩)
          (w := ⟨w₀, hw₁⟩) z.2 hws
      · exact reachable_induce_compl_sup_of_sub le_sup_right h₂ hs (x := ⟨z.1.1, hz2⟩)
          (w := ⟨w₀, hw₂⟩) z.2 hws
    exact (hreach_w x).trans (hreach_w y).symm

/-- Subgraph of `G` formed by the vertices and edges of a vertex list `C`. -/
def cycleSubgraph (G : SimpleGraph V) (C : List V) : G.Subgraph where
  verts := {x | x ∈ C}
  Adj u v := G.Adj u v ∧ s(u, v) ∈ ChenYuPlanar.cycleEdgeSet C
  adj_sub h := h.1
  edge_vert h := (ChenYuPlanar.mem_of_mem_cycleEdgeSet h.2).1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩

/-- Vertex set of `cycleSubgraph G C`. -/
@[simp, grind =]
theorem cycleSubgraph_verts (G : SimpleGraph V) (C : List V) :
    (cycleSubgraph G C).verts = {x | x ∈ C} := by rfl

/-- Adjacency characterization for `cycleSubgraph G C`. -/
@[simp, grind =]
theorem cycleSubgraph_adj (G : SimpleGraph V) (C : List V) {u v : V} :
    (cycleSubgraph G C).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ ChenYuPlanar.cycleEdgeSet C := by rfl

/-- Edge set of `cycleSubgraph G C` for any simple cycle `C` of `G`. -/
@[simp, grind =]
theorem cycleSubgraph_edgeSet_of_isSimpleCycle {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    (cycleSubgraph G C).edgeSet = ChenYuPlanar.cycleEdgeSet C := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [Subgraph.mem_edgeSet, cycleSubgraph_adj]
  exact ⟨And.right, fun he ↦ ⟨hC.adj_of_mem_cycleEdgeSet he, he⟩⟩

private lemma path_eq_of_mem_endpoint_edge' {G : SimpleGraph V} {a b : V} {P : G.Walk a b}
    (hP : P.IsPath) (he : s(a, b) ∈ P.edges) : P.support = [a, b] ∧ P.edges = [s(a, b)] := by
  cases P with
  | nil => simp at he
  | @cons _ w _ hstep q =>
    have hnd := hP.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with hEq | htail
    · have hbw : b = w := by
        rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hstep.ne rfl).elim
      subst hbw
      cases q with
      | nil => simp
      | cons _ r =>
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact (hnd.2.1 r.end_mem_support).elim
    · exact (hnd.1 (q.fst_mem_support_of_mem_edges htail)).elim

/-- Every `ChenYuPlanar.IsSimpleCycle G C` is realized by a cycle walk `c.IsCycle` whose
`c.toSubgraph` equals `cycleSubgraph G C`. -/
private lemma exists_cycle_walk_eq_cycleSubgraph {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.toSubgraph = cycleSubgraph G C := by
  have hn := hC.2.1
  let a := C[0]'(by omega); let b := C[1]'(by omega)
  have hab : G.Adj a b := by
    simpa [a, b, Nat.mod_eq_of_lt (by omega : 1 < C.length)] using hC.2.2 0 (by omega)
  have hsab : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C :=
    ⟨0, by omega, by simp [a, b, Nat.mod_eq_of_lt (by omega : 1 < C.length)]⟩
  obtain ⟨P₁, P₂, hP₁, hP₂, _, hcovV, hcovE, hE₁₂⟩ :=
    hC.split_at (List.getElem_mem _) (List.getElem_mem _) hab.ne
  have hexQ : ∃ Q : G.Walk a b, Q.IsPath ∧ s(a, b) ∉ Q.edges ∧
      (∀ x, x ∈ C ↔ x ∈ Q.support) ∧
      (∀ e, e ∈ ChenYuPlanar.cycleEdgeSet C ↔ e = s(a, b) ∨ e ∈ Q.edges) := by
    rcases (hcovE s(a, b)).mp hsab with he1 | he2
    · obtain ⟨hsup1, hedg1⟩ := path_eq_of_mem_endpoint_edge' hP₁ he1
      refine ⟨P₂, hP₂, hE₁₂ _ he1, fun x ↦ ?_, fun e ↦ ?_⟩
      · rw [hcovV, hsup1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (· ▸ P₂.start_mem_support)
          (· ▸ P₂.end_mem_support)) id, Or.inr⟩
      · rw [hcovE, hedg1]; simp [a, b]
    · obtain ⟨hsup2, hedg2⟩ := path_eq_of_mem_endpoint_edge' hP₂ he2
      refine ⟨P₁, hP₁, fun h1 ↦ hE₁₂ _ h1 he2, fun x ↦ ?_, fun e ↦ ?_⟩
      · rw [hcovV, hsup2]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h ↦ h.elim id (fun h' ↦ h'.elim (· ▸ P₁.start_mem_support)
          (· ▸ P₁.end_mem_support)), Or.inl⟩
      · rw [hcovE, hedg2]; simp [a, b, or_comm]
  obtain ⟨Q, hQ, hsab_not, hQV, hQE⟩ := hexQ
  let c : G.Walk a a := Walk.cons hab Q.reverse
  have hc : c.IsCycle := (Walk.cons_isCycle_iff Q.reverse hab).mpr
    ⟨hQ.reverse, by rw [Walk.edges_reverse, List.mem_reverse]; exact hsab_not⟩
  refine ⟨a, c, hc, Subgraph.ext (Set.ext fun x ↦ ?_) (funext₂ fun u v ↦ propext ?_)⟩
  · simp only [c, Walk.mem_verts_toSubgraph, Walk.support_cons, List.mem_cons,
      Walk.support_reverse, List.mem_reverse, cycleSubgraph_verts, mem_ofPred_eq, hQV]
    exact ⟨fun h ↦ h.elim (· ▸ Q.start_mem_support) id, Or.inr⟩
  · change s(u, v) ∈ c.toSubgraph.edgeSet ↔ G.Adj u v ∧ s(u, v) ∈ ChenYuPlanar.cycleEdgeSet C
    rw [Walk.mem_edges_toSubgraph]
    simp only [c, Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse, ← hQE]
    exact ⟨fun h ↦ ⟨hC.adj_of_mem_cycleEdgeSet h, h⟩, And.right⟩

/-- Any `ChenYuPlanar.IsSimpleCycle G C` induces a $2$-vertex-connected subgraph. -/
theorem isVertexConnected_two_cycleSubgraph {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) : (cycleSubgraph G C).coe.IsVertexConnected 2 := by
  obtain ⟨_, c, hc, hEq⟩ := exists_cycle_walk_eq_cycleSubgraph hC
  rw [← hEq]
  exact hc.isVertexConnected_two_toSubgraph

/-- Adjoining a simple cycle sharing at least two distinct vertices with a $2$-vertex-connected
subgraph preserves $2$-vertex-connectivity. -/
theorem isVertexConnected_two_sup_cycle_of_two_mem_inter {G : SimpleGraph V} {H : G.Subgraph}
    (hH : H.coe.IsVertexConnected 2) {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C)
    (hinter : ∃ u v : V, u ≠ v ∧ u ∈ H.verts ∧ u ∈ C ∧ v ∈ H.verts ∧ v ∈ C) :
    (H ⊔ cycleSubgraph G C).coe.IsVertexConnected 2 :=
  isVertexConnected_two_sup_of_two_mem_inter hH (isVertexConnected_two_cycleSubgraph hC) hinter

/-- Adjoining a cycle walk sharing at least two distinct vertices with a $2$-vertex-connected
subgraph preserves $2$-vertex-connectivity. -/
theorem isVertexConnected_two_sup_walkCycle_of_two_mem_inter {G : SimpleGraph V} {H : G.Subgraph}
    (hH : H.coe.IsVertexConnected 2) {w : V} {c : G.Walk w w} (hc : c.IsCycle)
    (hinter : ∃ u v : V, u ≠ v ∧ u ∈ H.verts ∧ u ∈ c.support ∧ v ∈ H.verts ∧ v ∈ c.support) :
    (H ⊔ c.toSubgraph).coe.IsVertexConnected 2 :=
  isVertexConnected_two_sup_of_two_mem_inter hH hc.isVertexConnected_two_toSubgraph
    (by simpa [Walk.mem_verts_toSubgraph] using hinter)

/-- **Claim 8 component bound**: if `T ≤ F` on a finite vertex type `W` and `F` is connected, then
the number of connected components of `T` is at most `|E(F) \ E(T)| + 1` (`main.tex:365–366`). -/
theorem natCard_connectedComponent_le_add_one_of_edge_sdiff [Finite W] {F T : SimpleGraph W}
    (hle : T ≤ F) (hF : F.Connected) :
    Nat.card T.ConnectedComponent ≤ (F.edgeSet \ T.edgeSet).ncard + 1 := by
  classical
  have : Nonempty W := hF.nonempty
  suffices h : ∀ k : ℕ, ∀ T : SimpleGraph W, T ≤ F → (F.edgeSet \ T.edgeSet).ncard = k →
      Nat.card T.ConnectedComponent ≤ k + 1 from h _ T hle rfl
  intro k
  induction k with
  | zero =>
    intro T hle hk
    have hemp : F.edgeSet \ T.edgeSet = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp hk
    have hEq : T = F := le_antisymm hle fun u v huv ↦ by
      by_contra hnot
      have : s(u, v) ∈ F.edgeSet \ T.edgeSet := ⟨huv, hnot⟩
      rw [hemp] at this; exact this
    have hsub : Subsingleton T.ConnectedComponent := by
      refine ⟨fun C₁ C₂ ↦ ?_⟩
      induction C₁ using ConnectedComponent.ind with | h a =>
      induction C₂ using ConnectedComponent.ind with | h b =>
      exact ConnectedComponent.sound (hEq ▸ hF.preconnected a b)
    exact (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩).le
  | succ k ih =>
    intro T hle hk
    have hne : (F.edgeSet \ T.edgeSet).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e, heF, heT⟩ := hne
    refine Sym2.ind (fun u v heF heT ↦ ?_) e heF heT
    have huv_F : F.Adj u v := by simpa only [mem_edgeSet] using heF
    have huv_notT : ¬ T.Adj u v := by simpa only [mem_edgeSet] using heT
    let T' : SimpleGraph W := T ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hT_le : T ≤ T' := le_sup_left
    have hT'_le : T' ≤ F := sup_le hle fun a b hab ↦ by
      rw [fromEdgeSet_adj] at hab
      rcases Sym2.eq_iff.mp hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv_F
      · exact huv_F.symm
    have hT'_edge : T'.edgeSet = insert s(u, v) T.edgeSet := by
      have hfrom : (SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet = {s(u, v)} := by
        ext e'; refine Sym2.ind (fun x y ↦ ?_) e'
        simp only [mem_edgeSet, fromEdgeSet_adj, mem_singleton_iff]
        refine ⟨And.left, fun h ↦ ⟨h, fun hdiag ↦ ?_⟩⟩
        have hxy : x = y := by simpa using hdiag
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact huv_F.ne hxy; exact huv_F.ne hxy.symm]
      rw [edgeSet_sup, hfrom, union_singleton]
    have hk' : (F.edgeSet \ T'.edgeSet).ncard = k := by
      have hsdiff : F.edgeSet \ T.edgeSet = insert s(u, v) (F.edgeSet \ T'.edgeSet) := by
        ext e'; simp only [hT'_edge, Set.mem_sdiff, mem_insert_iff]
        constructor
        · rintro ⟨hF', hnot⟩
          by_cases heq : e' = s(u, v)
          · exact .inl heq
          · exact .inr ⟨hF', fun h ↦ h.elim heq hnot⟩
        · rintro (rfl | ⟨hF', hnot⟩)
          · exact ⟨heF, heT⟩
          · exact ⟨hF', fun h ↦ hnot (.inr h)⟩
      have hnot_mem : s(u, v) ∉ F.edgeSet \ T'.edgeSet := fun h ↦ h.2 (hT'_edge ▸ mem_insert _ _)
      rw [hsdiff, Set.ncard_insert_of_notMem hnot_mem] at hk
      omega
    have hIH := ih T' hT'_le hk'
    by_cases hreach : T.Reachable u v
    · have hreach_eq : T.Reachable = T'.Reachable := by
        ext a b; refine ⟨fun h ↦ h.mono hT_le, fun h ↦ ?_⟩
        obtain ⟨p⟩ := h
        induction p with
        | nil => exact .rfl
        | @cons a b c hab _ ihp =>
          rcases hab with hT | hfrom
          · exact (Adj.reachable hT).trans ihp
          · rw [fromEdgeSet_adj] at hfrom
            rcases Sym2.eq_iff.mp hfrom.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach.trans ihp
            · exact hreach.symm.trans ihp
      let eComp := T.connectedComponentEquivOfReachableEq hreach_eq
      rw [Nat.card_congr eComp]
      exact hIH.trans (Nat.le_succ _)
    · let f : T.ConnectedComponent → T'.ConnectedComponent :=
        ConnectedComponent.map (SimpleGraph.Hom.ofLE hT_le)
      have hf_surj : Function.Surjective f := fun C' ↦ by
        induction C' using ConnectedComponent.ind with | h a =>
        exact ⟨T.connectedComponentMk a, rfl⟩
      have hsplit_walk : ∀ {a b : W}, T'.Reachable a b → ¬ T.Reachable a b →
          (T.Reachable a u ∨ T.Reachable a v) ∧ (T.Reachable b u ∨ T.Reachable b v) := by
        intro a b hT' hnot
        obtain ⟨p⟩ := hT'
        induction p with
        | nil => exact (hnot .rfl).elim
        | @cons a b c hab q ihp =>
          rcases hab with hT | hfrom
          · obtain ⟨ha, hc⟩ := ihp (fun hbc ↦ hnot ((Adj.reachable hT).trans hbc))
            exact ⟨ha.imp (fun h ↦ (Adj.reachable hT).trans h)
              (fun h ↦ (Adj.reachable hT).trans h), hc⟩
          · rw [fromEdgeSet_adj] at hfrom
            have ha_uv : T.Reachable a u ∨ T.Reachable a v := by
              rcases Sym2.eq_iff.mp hfrom.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact .inl .rfl
              · exact .inr .rfl
            by_cases hbc : T.Reachable b c
            · have hb_uv : T.Reachable b u ∨ T.Reachable b v := by
                rcases Sym2.eq_iff.mp hfrom.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact .inr .rfl
                · exact .inl .rfl
              exact ⟨ha_uv, hb_uv.imp (fun h ↦ hbc.symm.trans h) (fun h ↦ hbc.symm.trans h)⟩
            · exact ⟨ha_uv, (ihp hbc).2⟩
      let Cv : T.ConnectedComponent := T.connectedComponentMk v
      let Cu : T.ConnectedComponent := T.connectedComponentMk u
      have hCuv : Cu ≠ Cv := fun heq ↦ hreach (ConnectedComponent.eq.mp heq)
      have hf_uv : f Cu = f Cv :=
        ConnectedComponent.sound (Adj.reachable (Or.inr ⟨rfl, huv_F.ne⟩))
      have hf_injOn : Set.InjOn f ({Cv}ᶜ : Set T.ConnectedComponent) := by
        intro C₁ hC₁ C₂ hC₂ hEq
        by_contra hne
        induction C₁ using ConnectedComponent.ind with | h a =>
        induction C₂ using ConnectedComponent.ind with | h b =>
        have hT' : T'.Reachable a b := ConnectedComponent.eq.mp hEq
        have hnotT : ¬ T.Reachable a b := fun h ↦ hne (ConnectedComponent.sound h)
        obtain ⟨ha, hb⟩ := hsplit_walk hT' hnotT
        have ha_u : T.Reachable a u := ha.resolve_right fun hv' ↦
          hC₁ (ConnectedComponent.sound hv')
        have hb_u : T.Reachable b u := hb.resolve_right fun hv' ↦
          hC₂ (ConnectedComponent.sound hv')
        exact hnotT (ha_u.trans hb_u.symm)
      have hf_surj_compl : f '' ({Cv}ᶜ : Set T.ConnectedComponent) = Set.univ := by
        ext C'; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
        obtain ⟨C, rfl⟩ := hf_surj C'
        by_cases hC : C = Cv
        · subst hC; exact ⟨Cu, hCuv, hf_uv⟩
        · exact ⟨C, hC, rfl⟩
      have hcompl_card : ({Cv}ᶜ : Set T.ConnectedComponent).ncard =
          Nat.card T'.ConnectedComponent := by
        rw [← hf_injOn.ncard_image, hf_surj_compl, Set.ncard_univ]
      have htot : ({Cv}ᶜ : Set T.ConnectedComponent).ncard + 1 =
          Nat.card T.ConnectedComponent := by
        have h := Set.ncard_sdiff_singleton_add_one (mem_univ Cv) (Set.toFinite (Set.univ :
          Set T.ConnectedComponent))
        rwa [← Set.compl_eq_univ_sdiff, Set.ncard_univ] at h
      omega

end GraphConnectivity

/-! ### 2. Disconnected matchstick augmentation (Claim 2) -/

section DisconnectedAugmentation

variable {V : Type*}

/-- **Claim 2 disconnected augmentation**: any finite nonempty disconnected matchstick drawing
can be augmented by a new edge between two distinct components while remaining a matchstick graph
with one more edge (`main.tex:166`). -/
theorem exists_matchstick_sup_edge_of_not_connected [Finite V] [Nonempty V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hconn : ¬ G.Connected) (hD : IsMatchstickDrawing G p) :
    ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b ∧
      IsMatchstickGraph (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) ∧
      (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let v₀ : V := Classical.arbitrary V
  let S : G.ConnectedComponent := G.connectedComponentMk v₀
  have hv₁ : ∃ v₁ : V, v₁ ∉ S.supp := by
    by_contra hall; push Not at hall
    apply hconn
    rw [connected_iff_exists_forall_reachable]
    exact ⟨v₀, fun w ↦
      ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff S w).mp (hall w)).symm⟩
  let A_fin : Finset V := Finset.univ.filter (· ∈ S.supp)
  let B_fin : Finset V := Finset.univ.filter (· ∉ S.supp)
  have hA_ne : A_fin.Nonempty :=
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ConnectedComponent.mem_supp_iff S v₀).mpr rfl⟩⟩
  have hB_ne : B_fin.Nonempty :=
    let ⟨v₁, hv₁⟩ := hv₁; ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩⟩
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := A_fin.exists_min_image (fun v ↦ (p v) 0) hA_ne
  obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := B_fin.exists_max_image (fun v ↦ (p v) 0) hB_ne
  have ha₀S : a₀ ∈ S.supp := (Finset.mem_filter.mp ha₀_mem).2
  have hb₀S : b₀ ∉ S.supp := (Finset.mem_filter.mp hb₀_mem).2
  have ha₀b₀_ne : a₀ ≠ b₀ := fun heq ↦ hb₀S (heq ▸ ha₀S)
  have ha₀b₀_nadj : ¬ G.Adj a₀ b₀ := fun hadj ↦
    hb₀S ((ConnectedComponent.mem_supp_iff S b₀).mpr
      ((ConnectedComponent.sound hadj.reachable).symm.trans
        ((ConnectedComponent.mem_supp_iff S a₀).mp ha₀S)))
  let v_shift : EuclideanSpace ℝ (Fin 2) := (p b₀ - p a₀) + !₂[(1 : ℝ), 0]
  let q : V → EuclideanSpace ℝ (Fin 2) := fun v ↦ if v ∈ S.supp then p v + v_shift else p v
  have hq_in : ∀ {v : V}, v ∈ S.supp → (p b₀) 0 + 1 ≤ (q v) 0 := fun {v} hv ↦ by
    have hmin := ha₀_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    simp only [q, hv, ↓reduceIte, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero, v_shift]
    linarith
  have hq_out : ∀ {v : V}, v ∉ S.supp → (q v) 0 ≤ (p b₀) 0 := fun {v} hv ↦ by
    have hmax := hb₀_max v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    simp only [q, hv, ↓reduceIte]; exact hmax
  have hqa₀ : q a₀ = p b₀ + !₂[(1 : ℝ), 0] := by
    simp only [q, ha₀S, ↓reduceIte, v_shift]; ext i; simp; ring
  have hqb₀ : q b₀ = p b₀ := by simp only [q, hb₀S, ↓reduceIte]
  have hdist_ab : Dist.dist (q a₀) (q b₀) = 1 := by
    rw [dist_eq_norm, hqa₀, hqb₀, add_sub_cancel_left]
    have hsq : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
  have hseg_in : ∀ {u v : V}, u ∈ S.supp → v ∈ S.supp → ∀ z ∈ openSegment ℝ (q u) (q v),
      (p b₀) 0 + 1 ≤ z 0 := by
    rintro u v hu hv z ⟨a, b, ha, hb, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : a * ((p b₀) 0 + 1) ≤ a * (q u) 0 := mul_le_mul_of_nonneg_left (hq_in hu) ha.le
    have h2 : b * ((p b₀) 0 + 1) ≤ b * (q v) 0 := mul_le_mul_of_nonneg_left (hq_in hv) hb.le
    have hcomb : a * ((p b₀) 0 + 1) + b * ((p b₀) 0 + 1) = (p b₀) 0 + 1 := by
      linear_combination ((p b₀) 0 + 1) * hab
    linarith
  have hseg_out : ∀ {u v : V}, u ∉ S.supp → v ∉ S.supp → ∀ z ∈ openSegment ℝ (q u) (q v),
      z 0 ≤ (p b₀) 0 := by
    rintro u v hu hv z ⟨a, b, ha, hb, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : a * (q u) 0 ≤ a * (p b₀) 0 := mul_le_mul_of_nonneg_left (hq_out hu) ha.le
    have h2 : b * (q v) 0 ≤ b * (p b₀) 0 := mul_le_mul_of_nonneg_left (hq_out hv) hb.le
    have hcomb : a * (p b₀) 0 + b * (p b₀) 0 = (p b₀) 0 := by
      linear_combination (p b₀) 0 * hab
    linarith
  have hseg_ab : ∀ z ∈ openSegment ℝ (q a₀) (q b₀),
      (p b₀) 0 < z 0 ∧ z 0 < (p b₀) 0 + 1 := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    simp only [hqa₀, hqb₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    have hcomb : a * (p b₀) 0 + b * (p b₀) 0 = (p b₀) 0 := by
      linear_combination (p b₀) 0 * hab
    constructor <;> linarith
  have hadj_same : ∀ {u v : V}, G.Adj u v → (u ∈ S.supp ↔ v ∈ S.supp) := fun hadj ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.sound hadj.reachable]
  have hfrom_eq : ∀ {u v : V}, (SimpleGraph.fromEdgeSet {s(a₀, b₀)}).Adj u v →
      (u = a₀ ∧ v = b₀) ∨ (u = b₀ ∧ v = a₀) := fun h ↦ by
    rw [fromEdgeSet_adj, mem_singleton_iff] at h
    exact Sym2.eq_iff.mp h.1
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(a₀, b₀)}
  have hq_draw : IsMatchstickDrawing G' q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v hq_eq
      by_cases hu : u ∈ S.supp <;> by_cases hv : v ∈ S.supp
      · simp only [q, hu, hv, ↓reduceIte, add_left_inj] at hq_eq
        exact hD.injective hq_eq
      · exfalso
        linarith [hq_in hu, hq_out hv, congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hq_eq]
      · exfalso
        linarith [hq_out hu, hq_in hv, congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hq_eq]
      · simp only [q, hu, hv, ↓reduceIte] at hq_eq; exact hD.injective hq_eq
    · intro u v hadj
      rcases hadj with hG | hfrom
      · by_cases hu : u ∈ S.supp
        · have hv := (hadj_same hG).mp hu
          simpa only [q, hu, hv, ↓reduceIte, dist_add_right] using hD.dist_eq_one hG
        · have hv := (hadj_same hG).not.mp hu
          simpa only [q, hu, hv, ↓reduceIte] using hD.dist_eq_one hG
      · rcases hfrom_eq hfrom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdist_ab
        · rwa [_root_.dist_comm]
    · intro u v hadj w hw_mem
      rcases hadj with hG | hfrom
      · by_cases hu : u ∈ S.supp
        · have hv := (hadj_same hG).mp hu
          have hz_ge := hseg_in hu hv (q w) hw_mem
          by_cases hw : w ∈ S.supp
          · simp only [q, hu, hv, hw, ↓reduceIte] at hw_mem
            have hp_mem : p w ∈ openSegment ℝ (p u) (p v) := by
              rcases hw_mem with ⟨a, b, ha, hb, hab, h⟩
              refine ⟨a, b, ha, hb, hab, ?_⟩
              have h1 : a • (p u + v_shift) + b • (p v + v_shift) =
                  (a • p u + b • p v) + v_shift := by
                calc a • (p u + v_shift) + b • (p v + v_shift)
                    = (a • p u + b • p v) + (a + b) • v_shift := by module
                  _ = (a • p u + b • p v) + v_shift := by rw [hab, one_smul]
              rw [h1] at h; exact add_right_cancel h
            exact hD.vertex_notMem_openSegment hG w hp_mem
          · linarith [hq_out hw]
        · have hv := (hadj_same hG).not.mp hu
          have hz_le := hseg_out hu hv (q w) hw_mem
          by_cases hw : w ∈ S.supp
          · linarith [hq_in hw]
          · simp only [q, hu, hv, hw, ↓reduceIte] at hw_mem
            exact hD.vertex_notMem_openSegment hG w hw_mem
      · have hopen_ab : q w ∈ openSegment ℝ (q a₀) (q b₀) := by
          rcases hfrom_eq hfrom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw_mem
          · rwa [openSegment_symm]
        obtain ⟨hgt, hlt⟩ := hseg_ab (q w) hopen_ab
        by_cases hw : w ∈ S.supp
        · linarith [hq_in hw]
        · linarith [hq_out hw]
    · intro u v u' v' hadj hadj' hne
      refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
      rcases hadj with hG | hfrom <;> rcases hadj' with hG' | hfrom'
      · by_cases hu : u ∈ S.supp <;> by_cases hu' : u' ∈ S.supp
        · have hv := (hadj_same hG).mp hu
          have hv' := (hadj_same hG').mp hu'
          simp only [q, hu, hv, hu', hv', ↓reduceIte] at hz hz'
          have hsub_mem : ∀ {x y : V},
              z ∈ openSegment ℝ (p x + v_shift) (p y + v_shift) →
              z - v_shift ∈ openSegment ℝ (p x) (p y) := fun {x y} ⟨a, b, ha, hb, hab, h⟩ ↦
            ⟨a, b, ha, hb, hab, by
              have h1 : a • (p x + v_shift) + b • (p y + v_shift) =
                  (a • p x + b • p y) + v_shift := by
                calc a • (p x + v_shift) + b • (p y + v_shift)
                    = (a • p x + b • p y) + (a + b) • v_shift := by module
                  _ = (a • p x + b • p y) + v_shift := by rw [hab, one_smul]
              rw [← h, h1, add_sub_cancel_right]⟩
          exact Set.disjoint_left.mp (hD.disjoint_openSegment hG hG' hne)
            (hsub_mem hz) (hsub_mem hz')
        · have hv := (hadj_same hG).mp hu
          have hv' := (hadj_same hG').not.mp hu'
          linarith [hseg_in hu hv z hz, hseg_out hu' hv' z hz']
        · have hv := (hadj_same hG).not.mp hu
          have hv' := (hadj_same hG').mp hu'
          linarith [hseg_out hu hv z hz, hseg_in hu' hv' z hz']
        · have hv := (hadj_same hG).not.mp hu
          have hv' := (hadj_same hG').not.mp hu'
          simp only [q, hu, hv, hu', hv', ↓reduceIte] at hz hz'
          exact Set.disjoint_left.mp (hD.disjoint_openSegment hG hG' hne) hz hz'
      · have hz_ab : z ∈ openSegment ℝ (q a₀) (q b₀) := by
          rcases hfrom_eq hfrom' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz'
          · rwa [openSegment_symm]
        obtain ⟨hgt, hlt⟩ := hseg_ab z hz_ab
        by_cases hu : u ∈ S.supp
        · linarith [hseg_in hu ((hadj_same hG).mp hu) z hz]
        · linarith [hseg_out hu ((hadj_same hG).not.mp hu) z hz]
      · have hz_ab : z ∈ openSegment ℝ (q a₀) (q b₀) := by
          rcases hfrom_eq hfrom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz
          · rwa [openSegment_symm]
        obtain ⟨hgt, hlt⟩ := hseg_ab z hz_ab
        by_cases hu' : u' ∈ S.supp
        · linarith [hseg_in hu' ((hadj_same hG').mp hu') z hz']
        · linarith [hseg_out hu' ((hadj_same hG').not.mp hu') z hz']
      · apply hne
        rcases hfrom_eq hfrom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hfrom_eq hfrom' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | rfl | exact Sym2.eq_swap
  exact ⟨a₀, b₀, ha₀b₀_ne, ha₀b₀_nadj, hq_draw.isMatchstickGraph,
    ncard_edgeSet_sup_fromEdgeSet_singleton G ha₀b₀_ne ha₀b₀_nadj⟩

end DisconnectedAugmentation

/-! ### 3. Edge-face incidence and triangular-lattice rigidity when `F = 0` (`Claim 5`) -/

section LatticeRigidity

variable {V : Type*} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}

/-- Every edge of `G` in a polygonal face decomposition belongs to at least one inner face. -/
theorem MatchstickFaceDecomp.exists_innerFace_mem_edge
    (D : MatchstickFaceDecomp G p) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ C ∈ D.innerFaces, e ∈ ChenYuPlanar.cycleEdgeSet C := by
  classical
  have hpos : 0 < (D.innerFaces.filter (fun C ↦ e ∈ ChenYuPlanar.cycleEdgeSet C)).card := by
    by_cases hOut : e ∈ ChenYuPlanar.cycleEdgeSet D.outerCycle
    · rw [D.outer_edge_unique_inner e he hOut]; decide
    · rw [D.interior_edge_two_inner e he hOut]; decide
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
  exact ⟨C, (Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2⟩

/-- Every interior edge of `G` (not on `D.outerCycle`) belonging to an inner face `C₁` also
belongs to a second distinct inner face `C₂ ≠ C₁`. -/
theorem MatchstickFaceDecomp.exists_other_innerFace_mem_edge
    (D : MatchstickFaceDecomp G p) {C₁ : List V} (hC₁ : C₁ ∈ D.innerFaces)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (he₁ : e ∈ ChenYuPlanar.cycleEdgeSet C₁)
    (hnot : e ∉ ChenYuPlanar.cycleEdgeSet D.outerCycle) :
    ∃ C₂ ∈ D.innerFaces, C₂ ≠ C₁ ∧ e ∈ ChenYuPlanar.cycleEdgeSet C₂ := by
  classical
  let S := D.innerFaces.filter (fun C ↦ e ∈ ChenYuPlanar.cycleEdgeSet C)
  have hS2 : S.card = 2 := D.interior_edge_two_inner e he hnot
  have hC₁S : C₁ ∈ S := Finset.mem_filter.mpr ⟨hC₁, he₁⟩
  have hcard : 0 < (S.erase C₁).card := by
    have := Finset.card_erase_add_one hC₁S
    omega
  obtain ⟨C₂, hC₂⟩ := Finset.card_pos.mp hcard
  obtain ⟨hne, hC₂S⟩ := Finset.mem_erase.mp hC₂
  obtain ⟨hC₂_in, he₂⟩ := Finset.mem_filter.mp hC₂S
  exact ⟨C₂, hC₂_in, hne, he₂⟩

/-- If `C` is a triangular simple cycle (`C.length = 3`) in a matchstick drawing `(G, p)` and two
distinct vertices `u ≠ v` of `C` map into a triangular lattice `L`, then every vertex of `C` maps
into `L`. -/
theorem forall_mem_isTriangularLattice_of_length_eq_three
    (hD : IsMatchstickDrawing G p)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsTriangularLattice L)
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C) (hlen : C.length = 3)
    {u v : V} (huv : u ≠ v) (huC : u ∈ C) (hvC : v ∈ C) (huL : p u ∈ L) (hvL : p v ∈ L) :
    ∀ x ∈ C, p x ∈ L := by
  intro x hxC
  by_cases hxu : x = u
  · exact hxu ▸ huL
  · by_cases hxv : x = v
    · exact hxv ▸ hvL
    · have hadj : ∀ {a b : V}, a ∈ C → b ∈ C → a ≠ b → G.Adj a b := by
        intro a b ha hb hab
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
        have hstep := fun k (hk : k < C.length) ↦ hC.2.2 k hk
        have h01 : G.Adj (C[0]'(by omega)) (C[1]'(by omega)) := by
          simpa [hlen] using hstep 0 (by omega)
        have h12 : G.Adj (C[1]'(by omega)) (C[2]'(by omega)) := by
          simpa [hlen] using hstep 1 (by omega)
        have h20 : G.Adj (C[2]'(by omega)) (C[0]'(by omega)) := by
          simpa [hlen] using hstep 2 (by omega)
        rw [hlen] at hi hj
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact (hij rfl).elim
        · exact h01
        · exact h20.symm
        · exact h01.symm
        · exact (hij rfl).elim
        · exact h12
        · exact h20
        · exact h12.symm
        · exact (hij rfl).elim
      exact mem_of_isTriangularLattice_of_dist_eq_one hL huL hvL (hD.injective.ne huv)
        (hD.dist_eq_one (hadj hxC huC hxu)) (hD.dist_eq_one (hadj hxC hvC hxv))

/-- **Claim 5 ($F = 0$) lattice rigidity (`main.tex:220–221`)**: if `G` is connected and admits a
matchstick face decomposition `D` with face excess `0` (all inner faces are triangles), then all
placed vertices of `(G, p)` lie on a single triangular lattice. -/
theorem liesOnTriangularLattice_of_faceExcess_eq_zero
    (hconn : G.Connected) (D : MatchstickFaceDecomp G p) (hF : D.faceExcess = 0) :
    LiesOnTriangularLattice (Set.range p) := by
  have hall3 : ∀ C ∈ D.innerFaces, C.length = 3 := D.faceExcess_eq_zero_iff.mp hF
  obtain ⟨C₀, hC₀⟩ := D.innerFaces_nonempty
  have hC₀_cyc := D.inner_isSimpleCycle C₀ hC₀
  have hC₀_len := hall3 C₀ hC₀
  let a := C₀[0]'(by omega)
  let b := C₀[1]'(by omega)
  have hab : G.Adj a b := by
    simpa [a, b, Nat.mod_eq_of_lt (by omega : 1 < C₀.length)] using hC₀_cyc.2.2 0 (by omega)
  obtain ⟨L, ⟨hL, haL, hbL⟩, -⟩ :=
    existsUnique_isTriangularLattice_of_dist_eq_one (D.matchstick.dist_eq_one hab)
  have hC₀_sub : ∀ x ∈ C₀, p x ∈ L :=
    forall_mem_isTriangularLattice_of_length_eq_three D.matchstick hL hC₀_cyc hC₀_len hab.ne
      (List.getElem_mem _) (List.getElem_mem _) haL hbL
  have hface_sub : ∀ C ∈ D.innerFaces, ∀ x ∈ C, p x ∈ L := by
    intro C hC
    have hrel := D.innerFaces_connected hC₀ hC
    clear hC
    induction hrel with
    | refl => exact hC₀_sub
    | @tail B C _ hBC ih =>
      obtain ⟨_, hC_mem, e, heB, heC⟩ := hBC
      refine Sym2.ind (fun u v heB heC ↦ ?_) e heB heC
      have huB := (ChenYuPlanar.mem_of_mem_cycleEdgeSet heB).1
      have hvB := (ChenYuPlanar.mem_of_mem_cycleEdgeSet heB).2
      have huC := (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).1
      have hvC := (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).2
      have huv : u ≠ v := ((D.inner_isSimpleCycle C hC_mem).adj_of_mem_cycleEdgeSet heC).ne
      exact forall_mem_isTriangularLattice_of_length_eq_three D.matchstick hL
        (D.inner_isSimpleCycle C hC_mem) (hall3 C hC_mem) huv huC hvC (ih u huB) (ih v hvB)
  rw [liesOnTriangularLattice_iff]
  refine ⟨L, hL, ?_⟩
  rintro _ ⟨v, rfl⟩
  have hinc : ∃ w : V, G.Adj v w := by
    by_cases hva : v = a
    · exact ⟨b, hva ▸ hab⟩
    · obtain ⟨q⟩ := hconn.preconnected v a
      cases q with
      | nil => exact (hva rfl).elim
      | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨w, hvw⟩ := hinc
  obtain ⟨C, hC, heC⟩ := D.exists_innerFace_mem_edge (G.mem_edgeSet.mpr hvw)
  exact hface_sub C hC v (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).1

end LatticeRigidity

end Papers.arxiv_2209_09800
