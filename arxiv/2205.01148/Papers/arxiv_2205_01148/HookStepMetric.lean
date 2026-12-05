module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Random multi-hooking networks", arXiv:2205.01148 (v1),
   https://arxiv.org/abs/2205.01148v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01148.MultigraphHooking
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Distance, Eccentricity, and Diameter in Multi-Hooking Networks

This module formalizes the deterministic shortest-path metric structure, single-step total path
length recurrence, vertex eccentricity transitions, and graph diameter transitions from Sections
5.1, 6, and 7 of Bhutani, Kalpathy, and Mahmoud, *Random multi-hooking networks*
(`arXiv:2205.01148v1`):

* connectedness of `(hookStep G G₀ h L).toSimpleGraph` and exact four-block shortest-path
  distance formulas via host and copy graph homomorphisms and 1-Lipschitz retractions;
* the deterministic single-step total path length recurrence `totalPathLength_hookStep`;
* the maximum latch-distance functional `maxDistToLatches` ($d_v^{\#}$), exact step eccentricity
  formulas (`natEccent_hookStep_inl`, `natEccent_hookStep_inr`), and latch specializations
  (`natEccent_hookStep_latch`, `natEccent_hookStep_latch_of_ncard_eq_one`);
* `latchPairDiam` ($q_{n-1}$), `latchMaxEccent` ($\alpha_{n-1}$), step diameter transitions
  (`graphDiam_hookStep_general`, `graphDiam_hookStep`, `graphDiam_hookingGraph_succ`), and the
  closed-form linear diameter trajectory `graphDiam_hookingGraph_of_diametral_latches`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `connected_toSimpleGraph_hookStep`, `dist_hookStep_inl_inl`, `dist_hookStep_inl_inr`,
  `dist_hookStep_inr_inr_same`, `dist_hookStep_fuseVertex_ne`: connectedness and exact four-block
  shortest-path distances on `hookStep`.
* `totalPathLength_hookStep`: deterministic single-step total path length transition.
* `maxDistToLatches`, `natEccent_hookStep_inl`, `natEccent_hookStep_inr`,
  `natEccent_hookStep_latch`: maximum latch distance and vertex eccentricity transitions.
* `latchPairDiam`, `latchMaxEccent`, `graphDiam_hookStep`, `graphDiam_hookingGraph_succ`,
  `graphDiam_hookingGraph_of_diametral_latches`: step and trajectory diameter formulas.

## Source correspondence

* Section 5.1 (conditional total path length recurrence): `totalPathLength_hookStep`.
* Section 6 (`\label{Sec:ecc}`, Remark 6.1):
  `maxDistToLatches`, `natEccent_hookStep_inl`, `natEccent_hookStep_inr`,
  `natEccent_hookStep_latch`, `natEccent_hookStep_latch_of_ncard_eq_one`.
* Section 7:
  `latchPairDiam`, `latchMaxEccent`, `latchPairDiam_eq_maxDistToLatches`,
  `graphDiam_hookStep_general`, `graphDiam_hookStep`, `graphDiam_hookingGraph_succ`,
  `graphDiam_hookingGraph_of_diametral_latches`.

## Formalization Notes

None.
-/

public section

open Finset Set
open scoped Graph

namespace Papers.arxiv_2205_01148

/-! ### Basic distance, eccentricity, and diameter lemmas on multigraphs -/

/-- Symmetry of shortest-path node depth: `nodeDepth G u v = nodeDepth G v u`. -/
theorem nodeDepth_comm {α β : Type*} (G : Graph α β) (u v : α) :
    nodeDepth G u v = nodeDepth G v u := by
  by_cases hu : u ∈ V(G)
  · by_cases hv : v ∈ V(G)
    · rw [nodeDepth_of_mem hu hv, nodeDepth_of_mem hv hu, SimpleGraph.dist_comm]
    · rw [nodeDepth_of_notMem_right hv, nodeDepth_of_notMem_left hv]
  · rw [nodeDepth_of_notMem_left hu, nodeDepth_of_notMem_right hu]

/-- Triangle inequality for `nodeDepth` in a multigraph with connected underlying simple graph. -/
theorem nodeDepth_triangle {α β : Type*} {G : Graph α β}
    (hG : G.toSimpleGraph.Connected) {u v w : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) (hw : w ∈ V(G)) :
    nodeDepth G u w ≤ nodeDepth G u v + nodeDepth G v w := by
  rw [nodeDepth_of_mem hu hw, nodeDepth_of_mem hu hv, nodeDepth_of_mem hv hw]
  exact hG.dist_triangle

/-- Positive distance between distinct vertices in a connected multigraph. -/
theorem nodeDepth_pos_of_ne {α β : Type*} {G : Graph α β}
    (hG : G.toSimpleGraph.Connected) {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) (hne : u ≠ v) :
    0 < nodeDepth G u v := by
  rw [nodeDepth_of_mem hu hv]
  exact hG.pos_dist_of_ne fun hEq ↦ hne (Subtype.ext_iff.mp hEq)

/-- In a finite connected multigraph, every vertex `v ∈ V(G)` has a vertex `u ∈ V(G)` attaining
`nodeDepth G v u = natEccent G v`. -/
theorem exists_nodeDepth_eq_natEccent {α β : Type*} {G : Graph α β}
    (hV : V(G).Finite) (hG : G.toSimpleGraph.Connected) {v : α} (hv : v ∈ V(G)) :
    ∃ u ∈ V(G), nodeDepth G v u = natEccent G v := by
  have : Finite V(G) := hV
  obtain ⟨u₀, hu₀⟩ := G.toSimpleGraph.exists_edist_eq_eccent_of_finite ⟨v, hv⟩
  have hdist : (G.toSimpleGraph.dist ⟨v, hv⟩ u₀ : ℕ∞) = G.toSimpleGraph.edist ⟨v, hv⟩ u₀ :=
    (hG ⟨v, hv⟩ u₀).coe_dist_eq_edist
  exact ⟨u₀.1, u₀.2, by
    rw [nodeDepth_of_mem hv u₀.2, natEccent_of_mem hv, ← hu₀, ← hdist, ENat.toNat_natCast]⟩

/-- In a finite connected multigraph, `nodeDepth G v u ≤ natEccent G v` for all `v, u ∈ V(G)`. -/
theorem nodeDepth_le_natEccent {α β : Type*} {G : Graph α β}
    (hV : V(G).Finite) (hG : G.toSimpleGraph.Connected)
    {v u : α} (hv : v ∈ V(G)) (hu : u ∈ V(G)) :
    nodeDepth G v u ≤ natEccent G v := by
  have : Finite V(G) := hV
  obtain ⟨u₀, hu₀⟩ := G.toSimpleGraph.exists_edist_eq_eccent_of_finite ⟨v, hv⟩
  have hd₀ : (G.toSimpleGraph.dist ⟨v, hv⟩ u₀ : ℕ∞) = G.toSimpleGraph.edist ⟨v, hv⟩ u₀ :=
    (hG ⟨v, hv⟩ u₀).coe_dist_eq_edist
  have hdu :
      (G.toSimpleGraph.dist ⟨v, hv⟩ ⟨u, hu⟩ : ℕ∞) = G.toSimpleGraph.edist ⟨v, hv⟩ ⟨u, hu⟩ :=
    (hG ⟨v, hv⟩ ⟨u, hu⟩).coe_dist_eq_edist
  have hle :
      (G.toSimpleGraph.dist ⟨v, hv⟩ ⟨u, hu⟩ : ℕ∞) ≤ (G.toSimpleGraph.dist ⟨v, hv⟩ u₀ : ℕ∞) := by
    rw [hdu, hd₀, hu₀]
    exact G.toSimpleGraph.edist_le_eccent
  rw [nodeDepth_of_mem hv hu, natEccent_of_mem hv, ← hu₀, ← hd₀, ENat.toNat_natCast]
  exact Nat.cast_le.mp hle

/-- Characterization of upper bounds on `natEccent G v` in a finite connected multigraph. -/
theorem natEccent_le_iff {α β : Type*} {G : Graph α β}
    (hV : V(G).Finite) (hG : G.toSimpleGraph.Connected) {v : α} (hv : v ∈ V(G)) (k : ℕ) :
    natEccent G v ≤ k ↔ ∀ u ∈ V(G), nodeDepth G v u ≤ k :=
  ⟨fun hle _ hu ↦ (nodeDepth_le_natEccent hV hG hv hu).trans hle, fun hall ↦ by
    obtain ⟨u, hu, heq⟩ := exists_nodeDepth_eq_natEccent hV hG hv
    exact heq ▸ hall u hu⟩

/-- In a finite connected multigraph, `nodeDepth G u v ≤ graphDiam G` for all `u, v ∈ V(G)`. -/
theorem nodeDepth_le_graphDiam {α β : Type*} {G : Graph α β}
    (hV : V(G).Finite) (hG : G.toSimpleGraph.Connected)
    {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    nodeDepth G u v ≤ graphDiam G := by
  have : Finite V(G) := hV
  have : Nonempty V(G) := hG.nonempty
  rw [nodeDepth_of_mem hu hv, graphDiam_def]
  exact G.toSimpleGraph.dist_le_diam (G.toSimpleGraph.connected_iff_ediam_ne_top.mp hG)

/-- In a connected multigraph, some pair of vertices in `V(G)` attains `graphDiam G`. -/
theorem exists_nodeDepth_eq_graphDiam {α β : Type*} {G : Graph α β}
    (hG : G.toSimpleGraph.Connected) :
    ∃ u ∈ V(G), ∃ v ∈ V(G), nodeDepth G u v = graphDiam G := by
  have : Nonempty V(G) := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.toSimpleGraph.exists_dist_eq_diam
  exact ⟨u.1, u.2, v.1, v.2, (nodeDepth_of_mem u.2 v.2).trans (huv.trans (graphDiam_def G).symm)⟩

/-- In a finite connected multigraph, `natEccent G v ≤ graphDiam G` for every `v ∈ V(G)`. -/
theorem natEccent_le_graphDiam {α β : Type*} {G : Graph α β}
    (hV : V(G).Finite) (hG : G.toSimpleGraph.Connected) {v : α} (hv : v ∈ V(G)) :
    natEccent G v ≤ graphDiam G :=
  (natEccent_le_iff hV hG hv (graphDiam G)).mpr fun _ hu ↦ nodeDepth_le_graphDiam hV hG hv hu

/-- Characterization of upper bounds on `graphDiam G` in a finite connected multigraph. -/
theorem graphDiam_le_iff {α β : Type*} {G : Graph α β}
    (hV : V(G).Finite) (hG : G.toSimpleGraph.Connected) (k : ℕ) :
    graphDiam G ≤ k ↔ ∀ u ∈ V(G), ∀ v ∈ V(G), nodeDepth G u v ≤ k :=
  ⟨fun hle _ hu _ hv ↦ (nodeDepth_le_graphDiam hV hG hu hv).trans hle, fun hall ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := exists_nodeDepth_eq_graphDiam hG
    exact huv ▸ hall u hu v hv⟩

/-! ### Connectedness and 4-case shortest-path distances on `hookStep` -/

/-- If `V(G)` is nonempty, then `V(hookStep G G₀ h L)` is nonempty. -/
theorem nonempty_vertexSet_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α} (hne : V(G).Nonempty) :
    Nonempty V(hookStep G G₀ h L) := by
  obtain ⟨v, hv⟩ := hne
  exact ⟨⟨Sum.inl v, mem_vertexSet_hookStep_inl.mpr hv⟩⟩

private noncomputable def inlHom {α β α₀ β₀ : Type*}
    (G : Graph α β) (G₀ : Graph α₀ β₀) (h : α₀) (L : Set α) :
    G.toSimpleGraph →g (hookStep G G₀ h L).toSimpleGraph where
  toFun x := ⟨Sum.inl x.1, mem_vertexSet_hookStep_inl.mpr x.2⟩
  map_rel' {x y} hadj := by
    obtain ⟨hne, e', he'⟩ := hadj
    exact ⟨fun hEq ↦ hne (Subtype.ext (Sum.inl.inj (Subtype.ext_iff.mp hEq))),
      Sum.inl e', (isLink_hookStep_inl e' _ _).mpr ⟨x.1, y.1, he', rfl, rfl⟩⟩

private noncomputable def copyHom {α β α₀ β₀ : Type*}
    (G : Graph α β) (G₀ : Graph α₀ β₀) (h : α₀) (L : Set α)
    {ℓ : α} (hℓ : ℓ ∈ L ∩ V(G)) :
    G₀.toSimpleGraph →g (hookStep G G₀ h L).toSimpleGraph where
  toFun u := ⟨fuseVertex h ℓ u.1, fuseVertex_mem_vertexSet_hookStep hℓ u.2⟩
  map_rel' {u v} hadj := by
    obtain ⟨hne, e₀, he₀⟩ := hadj
    exact ⟨fun hEq ↦ hne (Subtype.ext (fuseVertex_injective h ℓ (Subtype.ext_iff.mp hEq))),
      Sum.inr (ℓ, e₀), (isLink_hookStep_inr ℓ e₀ _ _).mpr ⟨hℓ, u.1, v.1, he₀, rfl, rfl⟩⟩

/-- If `G.toSimpleGraph` and `G₀.toSimpleGraph` are connected and `h ∈ V(G₀)`, then
`(hookStep G G₀ h L).toSimpleGraph` is connected. -/
theorem connected_toSimpleGraph_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀)) :
    (hookStep G G₀ h L).toSimpleGraph.Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  have hreach : ∀ z : V(hookStep G G₀ h L),
      (hookStep G G₀ h L).toSimpleGraph.Reachable (inlHom G G₀ h L v₀) z := by
    rintro ⟨v | ⟨ℓ, u⟩, hz⟩
    · obtain ⟨p⟩ := hG v₀ ⟨v, mem_vertexSet_hookStep_inl.mp hz⟩
      exact ⟨p.map (inlHom G G₀ h L)⟩
    · obtain ⟨hℓ, hu, huh⟩ := mem_vertexSet_hookStep_inr.mp hz
      obtain ⟨p₁⟩ := hG v₀ ⟨ℓ, hℓ.2⟩
      obtain ⟨p₂⟩ := hG₀ ⟨h, hh⟩ ⟨u, hu⟩
      have hr₁ : (hookStep G G₀ h L).toSimpleGraph.Reachable
          (inlHom G G₀ h L v₀) (inlHom G G₀ h L ⟨ℓ, hℓ.2⟩) := ⟨p₁.map (inlHom G G₀ h L)⟩
      have hr₂ : (hookStep G G₀ h L).toSimpleGraph.Reachable
          (copyHom G G₀ h L hℓ ⟨h, hh⟩) (copyHom G G₀ h L hℓ ⟨u, hu⟩) :=
        ⟨p₂.map (copyHom G G₀ h L hℓ)⟩
      have hstart : copyHom G G₀ h L hℓ ⟨h, hh⟩ = inlHom G G₀ h L ⟨ℓ, hℓ.2⟩ :=
        Subtype.ext (fuseVertex_hook h ℓ)
      have hend : copyHom G G₀ h L hℓ ⟨u, hu⟩ = ⟨Sum.inr (ℓ, u), hz⟩ :=
        Subtype.ext (fuseVertex_of_ne huh ℓ)
      exact hr₁.trans (hstart ▸ hend ▸ hr₂)
  exact {
    preconnected := fun z₁ z₂ ↦ (hreach z₁).symm.trans (hreach z₂)
    nonempty := ⟨inlHom G G₀ h L v₀⟩
  }

private def hostProjVal {α α₀ : Type*} : α ⊕ (α × α₀) → α
  | Sum.inl v => v
  | Sum.inr (ℓ, _) => ℓ

private noncomputable def hostProj {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (z : V(hookStep G G₀ h L)) : V(G) :=
  match z with
  | ⟨Sum.inl v, hz⟩ => ⟨v, mem_vertexSet_hookStep_inl.mp hz⟩
  | ⟨Sum.inr (ℓ, _), hz⟩ => ⟨ℓ, (mem_vertexSet_hookStep_inr.mp hz).1.2⟩

private lemma hostProj_coe {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (z : V(hookStep G G₀ h L)) : (hostProj z).1 = hostProjVal z.1 := by
  rcases z with ⟨v | ⟨ℓ, u⟩, _⟩ <;> rfl

private lemma hostProj_fuseVertex {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    {ℓ : α} (hℓ : ℓ ∈ L ∩ V(G)) {u : α₀} {hz : fuseVertex h ℓ u ∈ V(hookStep G G₀ h L)} :
    hostProj (G := G) (G₀ := G₀) (h := h) (L := L) ⟨fuseVertex h ℓ u, hz⟩ = ⟨ℓ, hℓ.2⟩ := by
  apply Subtype.ext
  rw [hostProj_coe]
  by_cases huh : u = h <;> simp [hostProjVal, huh]

private noncomputable def copyProjVal {α α₀ : Type*} (h : α₀) (ℓ : α) : α ⊕ (α × α₀) → α₀
  | Sum.inl _ => h
  | Sum.inr (ℓ', u) => by classical exact if ℓ' = ℓ then u else h

private noncomputable def copyProj {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hh : h ∈ V(G₀)) (ℓ : α) (z : V(hookStep G G₀ h L)) : V(G₀) := by
  classical
  exact match z with
  | ⟨Sum.inl _, _⟩ => ⟨h, hh⟩
  | ⟨Sum.inr (ℓ', u), hz⟩ =>
      if ℓ' = ℓ then ⟨u, (mem_vertexSet_hookStep_inr.mp hz).2.1⟩ else ⟨h, hh⟩

private lemma copyProj_coe {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hh : h ∈ V(G₀)) (ℓ : α) (z : V(hookStep G G₀ h L)) :
    (copyProj hh ℓ z).1 = copyProjVal h ℓ z.1 := by
  classical
  rcases z with ⟨v | ⟨ℓ', u⟩, _⟩
  · rfl
  · dsimp [copyProj, copyProjVal]
    split_ifs <;> rfl

private lemma copyProj_fuseVertex_same {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hh : h ∈ V(G₀)) {ℓ : α} {u : α₀} (hu : u ∈ V(G₀))
    {hz : fuseVertex h ℓ u ∈ V(hookStep G G₀ h L)} :
    copyProj hh ℓ ⟨fuseVertex h ℓ u, hz⟩ = ⟨u, hu⟩ := by
  apply Subtype.ext
  rw [copyProj_coe]
  classical
  by_cases huh : u = h <;> simp [copyProjVal, huh]

private lemma copyProj_fuseVertex_ne {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hh : h ∈ V(G₀)) {ℓ' ℓ : α} {u : α₀} (hne : ℓ' ≠ ℓ)
    {hz : fuseVertex h ℓ' u ∈ V(hookStep G G₀ h L)} :
    copyProj hh ℓ ⟨fuseVertex h ℓ' u, hz⟩ = ⟨h, hh⟩ := by
  apply Subtype.ext
  rw [copyProj_coe]
  classical
  by_cases huh : u = h <;> simp [copyProjVal, huh, hne]

private lemma adj_hookStep_cases {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    {z₁ z₂ : V(hookStep G G₀ h L)}
    (hadj : (hookStep G G₀ h L).toSimpleGraph.Adj z₁ z₂) :
    (G.toSimpleGraph.Adj (hostProj z₁) (hostProj z₂) ∧
        ∀ (hh : h ∈ V(G₀)) (ℓ : α), copyProj hh ℓ z₁ = copyProj hh ℓ z₂) ∨
      ∃ ℓ ∈ L ∩ V(G),
        hostProj z₁ = hostProj z₂ ∧
        (∀ hh : h ∈ V(G₀), G₀.toSimpleGraph.Adj (copyProj hh ℓ z₁) (copyProj hh ℓ z₂)) ∧
        (∀ (hh : h ∈ V(G₀)) (ℓ' : α), ℓ ≠ ℓ' → copyProj hh ℓ' z₁ = copyProj hh ℓ' z₂) := by
  obtain ⟨hne, e' | ⟨ℓ, e₀⟩, hlink⟩ := hadj
  · obtain ⟨x, y, hxy, hx, hy⟩ := (isLink_hookStep_inl e' _ _).mp hlink
    have hz₁ : z₁ = ⟨Sum.inl x, mem_vertexSet_hookStep_inl.mpr hxy.left_mem⟩ := Subtype.ext hx
    have hz₂ : z₂ = ⟨Sum.inl y, mem_vertexSet_hookStep_inl.mpr hxy.right_mem⟩ := Subtype.ext hy
    subst hz₁ hz₂
    exact Or.inl ⟨⟨fun hEq ↦ hne (Subtype.ext (congrArg Sum.inl (Subtype.ext_iff.mp hEq))),
      e', hxy⟩, fun _ _ ↦ rfl⟩
  · obtain ⟨hℓ, u, v, huv, hx, hy⟩ := (isLink_hookStep_inr ℓ e₀ _ _).mp hlink
    have hz₁ : z₁ = ⟨fuseVertex h ℓ u, fuseVertex_mem_vertexSet_hookStep hℓ huv.left_mem⟩ :=
      Subtype.ext hx
    have hz₂ : z₂ = ⟨fuseVertex h ℓ v, fuseVertex_mem_vertexSet_hookStep hℓ huv.right_mem⟩ :=
      Subtype.ext hy
    subst hz₁ hz₂
    refine Or.inr ⟨ℓ, hℓ, ?_, ?_, ?_⟩
    · rw [hostProj_fuseVertex hℓ, hostProj_fuseVertex hℓ]
    · intro hh
      rw [copyProj_fuseVertex_same hh huv.left_mem, copyProj_fuseVertex_same hh huv.right_mem]
      exact ⟨fun hEq ↦ hne (Subtype.ext (congrArg (fuseVertex h ℓ) (Subtype.ext_iff.mp hEq))),
        e₀, huv⟩
    · intro hh ℓ' hne_ℓ
      rw [copyProj_fuseVertex_ne hh hne_ℓ, copyProj_fuseVertex_ne hh hne_ℓ]

private lemma dist_step_of_adj {V : Type*} {K : SimpleGraph V} (hK : K.Connected)
    {a b c : V} (hadj : K.Adj a b) : K.dist a c ≤ 1 + K.dist b c := by
  have h1 : K.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have htri : K.dist a c ≤ K.dist a b + K.dist b c := hK.dist_triangle
  omega

private lemma walk_cost_le_length {V : Type*} {H : SimpleGraph V}
    (cost : V → V → ℕ) (hself : ∀ x, cost x x = 0)
    (hstep : ∀ {x y z}, H.Adj x y → cost x z ≤ 1 + cost y z)
    {z₁ z₂ : V} (p : H.Walk z₁ z₂) : cost z₁ z₂ ≤ p.length := by
  induction p with
  | nil => simp [hself]
  | @cons x y z hadj _ ih =>
    have := hstep (z := z) hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Shortest-path distance in `hookStep G G₀ h L` between two host vertices `Sum.inl v` and
`Sum.inl u` equals their distance `nodeDepth G v u` in `G`. -/
theorem dist_hookStep_inl_inl {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hG : G.toSimpleGraph.Connected) {v u : α} (hv : v ∈ V(G)) (hu : u ∈ V(G)) :
    nodeDepth (hookStep G G₀ h L) (Sum.inl v) (Sum.inl u) = nodeDepth G v u := by
  have hv' : Sum.inl v ∈ V(hookStep G G₀ h L) := mem_vertexSet_hookStep_inl.mpr hv
  have hu' : Sum.inl u ∈ V(hookStep G G₀ h L) := mem_vertexSet_hookStep_inl.mpr hu
  rw [nodeDepth_of_mem hv' hu', nodeDepth_of_mem hv hu]
  apply le_antisymm
  · exact (inlHom G G₀ h L).dist_le (hG ⟨v, hv⟩ ⟨u, hu⟩)
  · obtain ⟨p₀⟩ := hG ⟨v, hv⟩ ⟨u, hu⟩
    have hr : (hookStep G G₀ h L).toSimpleGraph.Reachable ⟨Sum.inl v, hv'⟩ ⟨Sum.inl u, hu'⟩ :=
      ⟨p₀.map (inlHom G G₀ h L)⟩
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [← hp]
    refine walk_cost_le_length (fun x y ↦ G.toSimpleGraph.dist (hostProj x) (hostProj y))
      (fun _ ↦ SimpleGraph.dist_self) (fun {x y z} hadj ↦ ?_) p
    rcases adj_hookStep_cases hadj with ⟨hadjG, _⟩ | ⟨_, _, heqG, _, _⟩
    · exact dist_step_of_adj hG hadjG
    · rw [heqG]
      omega

/-- Shortest-path distance in `hookStep G G₀ h L` from a host vertex `Sum.inl v` to a vertex
`fuseVertex h ℓ u` in the copy of `G₀` attached at latch `ℓ ∈ L`. -/
theorem dist_hookStep_inl_inr {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G))
    {v ℓ : α} {u : α₀} (hv : v ∈ V(G)) (hℓ : ℓ ∈ L) (hu : u ∈ V(G₀)) :
    nodeDepth (hookStep G G₀ h L) (Sum.inl v) (fuseVertex h ℓ u) =
      nodeDepth G v ℓ + nodeDepth G₀ h u := by
  have hℓV : ℓ ∈ L ∩ V(G) := ⟨hℓ, hL hℓ⟩
  have hv' : Sum.inl v ∈ V(hookStep G G₀ h L) := mem_vertexSet_hookStep_inl.mpr hv
  have hℓ' : Sum.inl ℓ ∈ V(hookStep G G₀ h L) := mem_vertexSet_hookStep_inl.mpr hℓV.2
  have hu' : fuseVertex h ℓ u ∈ V(hookStep G G₀ h L) := fuseVertex_mem_vertexSet_hookStep hℓV hu
  have hconn := connected_toSimpleGraph_hookStep (L := L) hG hG₀ hh
  apply le_antisymm
  · have htri := nodeDepth_triangle hconn hv' hℓ' hu'
    have h1 := dist_hookStep_inl_inl (G₀ := G₀) (h := h) (L := L) hG hv hℓV.2
    have h2 :
        nodeDepth (hookStep G G₀ h L) (Sum.inl ℓ) (fuseVertex h ℓ u) ≤ nodeDepth G₀ h u := by
      rw [nodeDepth_of_mem hℓ' hu', nodeDepth_of_mem hh hu]
      have heq : (⟨Sum.inl ℓ, hℓ'⟩ : V(hookStep G G₀ h L)) = copyHom G G₀ h L hℓV ⟨h, hh⟩ :=
        Subtype.ext (fuseVertex_hook h ℓ).symm
      exact heq ▸ (copyHom G G₀ h L hℓV).dist_le (hG₀ ⟨h, hh⟩ ⟨u, hu⟩)
    omega
  · rw [nodeDepth_of_mem hv' hu', nodeDepth_of_mem hv hℓV.2, nodeDepth_of_mem hh hu]
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨Sum.inl v, hv'⟩ ⟨fuseVertex h ℓ u, hu'⟩
    rw [← hp]
    have hlow := walk_cost_le_length
      (fun x y ↦ G.toSimpleGraph.dist (hostProj x) (hostProj y) +
        G₀.toSimpleGraph.dist (copyProj hh ℓ x) (copyProj hh ℓ y))
      (fun _ ↦ by simp)
      (fun {x y z} hadj ↦ by
        rcases adj_hookStep_cases hadj with ⟨hadjG, heqC⟩ | ⟨ℓ', _, heqG, hadjC, heqC⟩
        · have := dist_step_of_adj hG hadjG (c := hostProj z)
          rw [heqC hh ℓ]; omega
        · rw [heqG]
          by_cases hℓ' : ℓ' = ℓ
          · subst hℓ'; have := dist_step_of_adj hG₀ (hadjC hh) (c := copyProj hh ℓ' z); omega
          · rw [heqC hh ℓ hℓ']; omega) p
    rwa [hostProj_fuseVertex hℓV, copyProj_fuseVertex_same hh hu] at hlow

/-- Shortest-path distance in `hookStep G G₀ h L` from a vertex `fuseVertex h ℓ v` in copy `ℓ ∈ L`
to a host vertex `Sum.inl u`. -/
theorem dist_hookStep_inr_inl {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G))
    {ℓ : α} {v : α₀} {u : α} (hℓ : ℓ ∈ L) (hv : v ∈ V(G₀)) (hu : u ∈ V(G)) :
    nodeDepth (hookStep G G₀ h L) (fuseVertex h ℓ v) (Sum.inl u) =
      nodeDepth G₀ v h + nodeDepth G ℓ u := by
  rw [nodeDepth_comm, dist_hookStep_inl_inr hG hG₀ hh hL hu hℓ hv,
    nodeDepth_comm G u ℓ, nodeDepth_comm G₀ h v, add_comm]

/-- Shortest-path distance in `hookStep G G₀ h L` between two vertices `fuseVertex h ℓ v` and
`fuseVertex h ℓ u` in the same attached copy `ℓ ∈ L` equals `nodeDepth G₀ v u`. -/
theorem dist_hookStep_inr_inr_same {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀)) (hL : L ⊆ V(G))
    {ℓ : α} {v u : α₀} (hℓ : ℓ ∈ L) (hv : v ∈ V(G₀)) (hu : u ∈ V(G₀)) :
    nodeDepth (hookStep G G₀ h L) (fuseVertex h ℓ v) (fuseVertex h ℓ u) =
      nodeDepth G₀ v u := by
  have hℓV : ℓ ∈ L ∩ V(G) := ⟨hℓ, hL hℓ⟩
  have hv' : fuseVertex h ℓ v ∈ V(hookStep G G₀ h L) := fuseVertex_mem_vertexSet_hookStep hℓV hv
  have hu' : fuseVertex h ℓ u ∈ V(hookStep G G₀ h L) := fuseVertex_mem_vertexSet_hookStep hℓV hu
  rw [nodeDepth_of_mem hv' hu', nodeDepth_of_mem hv hu]
  apply le_antisymm
  · exact (copyHom G G₀ h L hℓV).dist_le (hG₀ ⟨v, hv⟩ ⟨u, hu⟩)
  · obtain ⟨p₀⟩ := hG₀ ⟨v, hv⟩ ⟨u, hu⟩
    have hr : (hookStep G G₀ h L).toSimpleGraph.Reachable
        ⟨fuseVertex h ℓ v, hv'⟩ ⟨fuseVertex h ℓ u, hu'⟩ := ⟨p₀.map (copyHom G G₀ h L hℓV)⟩
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [← hp]
    have hlow := walk_cost_le_length
      (fun x y ↦ G₀.toSimpleGraph.dist (copyProj hh ℓ x) (copyProj hh ℓ y))
      (fun _ ↦ SimpleGraph.dist_self)
      (fun {x y z} hadj ↦ by
        rcases adj_hookStep_cases hadj with ⟨_, heqC⟩ | ⟨ℓ', _, _, hadjC, heqC⟩
        · rw [heqC hh ℓ]; omega
        · by_cases hℓ' : ℓ' = ℓ
          · subst hℓ'; exact dist_step_of_adj hG₀ (hadjC hh)
          · rw [heqC hh ℓ hℓ']; omega) p
    rwa [copyProj_fuseVertex_same hh hv, copyProj_fuseVertex_same hh hu] at hlow

/-- Shortest-path distance in `hookStep G G₀ h L` between vertices `fuseVertex h ℓ₁ v` and
`fuseVertex h ℓ₂ u` belonging to two distinct copies `ℓ₁ ≠ ℓ₂` in `L`. -/
theorem dist_hookStep_fuseVertex_ne {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G))
    {ℓ₁ ℓ₂ : α} {v u : α₀} (hℓ₁ : ℓ₁ ∈ L) (hℓ₂ : ℓ₂ ∈ L) (hne : ℓ₁ ≠ ℓ₂)
    (hv : v ∈ V(G₀)) (hu : u ∈ V(G₀)) :
    nodeDepth (hookStep G G₀ h L) (fuseVertex h ℓ₁ v) (fuseVertex h ℓ₂ u) =
      nodeDepth G₀ v h + nodeDepth G ℓ₁ ℓ₂ + nodeDepth G₀ h u := by
  have hℓ₁V : ℓ₁ ∈ L ∩ V(G) := ⟨hℓ₁, hL hℓ₁⟩
  have hℓ₂V : ℓ₂ ∈ L ∩ V(G) := ⟨hℓ₂, hL hℓ₂⟩
  have hv' : fuseVertex h ℓ₁ v ∈ V(hookStep G G₀ h L) := fuseVertex_mem_vertexSet_hookStep hℓ₁V hv
  have hu' : fuseVertex h ℓ₂ u ∈ V(hookStep G G₀ h L) := fuseVertex_mem_vertexSet_hookStep hℓ₂V hu
  have hℓ₁' : Sum.inl ℓ₁ ∈ V(hookStep G G₀ h L) := mem_vertexSet_hookStep_inl.mpr hℓ₁V.2
  have hconn := connected_toSimpleGraph_hookStep (L := L) hG hG₀ hh
  apply le_antisymm
  · have htri := nodeDepth_triangle hconn hv' hℓ₁' hu'
    have h1 :
        nodeDepth (hookStep G G₀ h L) (fuseVertex h ℓ₁ v) (Sum.inl ℓ₁) = nodeDepth G₀ v h := by
      rw [← fuseVertex_hook h ℓ₁]
      exact dist_hookStep_inr_inr_same hG₀ hh hL hℓ₁ hv hh
    have h2 := dist_hookStep_inl_inr hG hG₀ hh hL hℓ₁V.2 hℓ₂ hu
    omega
  · rw [nodeDepth_of_mem hv' hu', nodeDepth_of_mem hv hh, nodeDepth_of_mem hℓ₁V.2 hℓ₂V.2,
      nodeDepth_of_mem hh hu]
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist
      ⟨fuseVertex h ℓ₁ v, hv'⟩ ⟨fuseVertex h ℓ₂ u, hu'⟩
    rw [← hp]
    have hlow := walk_cost_le_length
      (fun x y ↦ G₀.toSimpleGraph.dist (copyProj hh ℓ₁ x) (copyProj hh ℓ₁ y) +
        G.toSimpleGraph.dist (hostProj x) (hostProj y) +
        G₀.toSimpleGraph.dist (copyProj hh ℓ₂ x) (copyProj hh ℓ₂ y))
      (fun _ ↦ by simp)
      (fun {x y z} hadj ↦ by
        rcases adj_hookStep_cases hadj with ⟨hadjG, heqC⟩ | ⟨ℓ', _, heqG, hadjC, heqC⟩
        · have := dist_step_of_adj hG hadjG (c := hostProj z)
          rw [heqC hh ℓ₁, heqC hh ℓ₂]; omega
        · rw [heqG]
          by_cases h1 : ℓ' = ℓ₁
          · subst h1
            have := dist_step_of_adj hG₀ (hadjC hh) (c := copyProj hh ℓ' z)
            rw [heqC hh ℓ₂ hne]; omega
          · rw [heqC hh ℓ₁ h1]
            by_cases h2 : ℓ' = ℓ₂
            · subst h2; have := dist_step_of_adj hG₀ (hadjC hh) (c := copyProj hh ℓ' z); omega
            · rw [heqC hh ℓ₂ h2]; omega) p
    rwa [copyProj_fuseVertex_same hh hv, copyProj_fuseVertex_ne hh hne.symm,
      hostProj_fuseVertex hℓ₁V, hostProj_fuseVertex hℓ₂V,
      copyProj_fuseVertex_ne hh hne, copyProj_fuseVertex_same hh hu] at hlow

/-- Shortest-path distance in `hookStep G G₀ h L` between non-hook vertices `Sum.inr (ℓ₁, v)` and
`Sum.inr (ℓ₂, u)` belonging to distinct copies `ℓ₁ ≠ ℓ₂` in `L`. -/
theorem dist_hookStep_inr_inr_ne {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G))
    {ℓ₁ ℓ₂ : α} {v u : α₀} (hℓ₁ : ℓ₁ ∈ L) (hℓ₂ : ℓ₂ ∈ L) (hne : ℓ₁ ≠ ℓ₂)
    (hv : v ∈ V(G₀) \ {h}) (hu : u ∈ V(G₀) \ {h}) :
    nodeDepth (hookStep G G₀ h L) (Sum.inr (ℓ₁, v)) (Sum.inr (ℓ₂, u)) =
      nodeDepth G₀ v h + nodeDepth G ℓ₁ ℓ₂ + nodeDepth G₀ h u := by
  rw [← fuseVertex_of_ne (Set.mem_singleton_iff.not.mp hv.2) ℓ₁,
    ← fuseVertex_of_ne (Set.mem_singleton_iff.not.mp hu.2) ℓ₂]
  exact dist_hookStep_fuseVertex_ne hG hG₀ hh hL hℓ₁ hℓ₂ hne hv.1 hu.1

/-! ### Deterministic single-step total path length recurrence -/

/-- Deterministic single-step total path length transition: attaching copies of `G₀` (with hook
`h`) at latches `L ⊆ V(G)` increases the total path length relative to `r ∈ V(G)` by
`|L| * T(G₀, h) + (|V(G₀)| - 1) * ∑_{ℓ ∈ L} d_G(r, ℓ)`. -/
theorem totalPathLength_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite)
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G)) {r : α} (hr : r ∈ V(G)) :
    totalPathLength (hookStep G G₀ h L) (finite_vertexSet_hookStep hV hV₀) (Sum.inl r) =
      totalPathLength G hV r + L.ncard * totalPathLength G₀ hV₀ h +
        (V(G₀).ncard - 1) * ∑ ℓ ∈ (hV.subset hL).toFinset, nodeDepth G r ℓ := by
  classical
  let hVH := finite_vertexSet_hookStep (L := L) (h := h) hV hV₀
  let hLF := hV.subset hL
  let Vfin := hV.toFinset
  let Lfin := hLF.toFinset
  let V₀fin := hV₀.toFinset
  let inlEmb : α ↪ α ⊕ (α × α₀) := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : α × α₀ ↪ α ⊕ (α × α₀) := ⟨Sum.inr, Sum.inr_injective⟩
  have hfin_eq : hVH.toFinset = Vfin.map inlEmb ∪ (Lfin ×ˢ (V₀fin.erase h)).map inrEmb := by
    ext (v | ⟨ℓ, u⟩)
    · simp [Vfin, inlEmb, inrEmb]
    · simp only [Set.Finite.mem_toFinset, mem_vertexSet_hookStep_inr, Finset.mem_union,
        Finset.mem_map, inlEmb, inrEmb, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, Sum.inr.injEq, exists_eq_right, false_or, Finset.mem_product,
        Finset.mem_erase, V₀fin, Lfin]
      rw [Set.inter_eq_left.mpr hL]
      tauto
  have hdisj : Disjoint (Vfin.map inlEmb) ((Lfin ×ˢ (V₀fin.erase h)).map inrEmb) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz₁
    obtain ⟨_, _, hc⟩ := Finset.mem_map.mp hz₂
    cases hc
  rw [totalPathLength_def, hfin_eq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map,
    Finset.sum_product]
  have hsum_host :
      ∑ v ∈ Vfin, nodeDepth (hookStep G G₀ h L) (Sum.inl r) (inlEmb v) =
        totalPathLength G hV r := by
    rw [totalPathLength_def]
    exact Finset.sum_congr rfl fun v hv ↦ dist_hookStep_inl_inl hG hr (hV.mem_toFinset.mp hv)
  have hh_mem : h ∈ V₀fin := hV₀.mem_toFinset.mpr hh
  have herase_card : (V₀fin.erase h).card = V(G₀).ncard - 1 := by
    rw [Finset.card_erase_of_mem hh_mem, ← Set.ncard_eq_toFinset_card _ hV₀]
  have hsum_seed : ∑ u ∈ V₀fin.erase h, nodeDepth G₀ h u = totalPathLength G₀ hV₀ h := by
    rw [totalPathLength_def,
      ← Finset.add_sum_erase hV₀.toFinset (fun u ↦ nodeDepth G₀ h u) hh_mem,
      nodeDepth_self, zero_add]
  have hinner : ∀ ℓ ∈ Lfin,
      ∑ u ∈ V₀fin.erase h, nodeDepth (hookStep G G₀ h L) (Sum.inl r) (inrEmb (ℓ, u)) =
        totalPathLength G₀ hV₀ h + (V(G₀).ncard - 1) * nodeDepth G r ℓ := by
    intro ℓ hℓ_mem
    have hℓ : ℓ ∈ L := hLF.mem_toFinset.mp hℓ_mem
    have hcongr : ∀ u ∈ V₀fin.erase h,
        nodeDepth (hookStep G G₀ h L) (Sum.inl r) (inrEmb (ℓ, u)) =
          nodeDepth G r ℓ + nodeDepth G₀ h u := by
      intro u hu_mem
      obtain ⟨huh, huV₀⟩ := Finset.mem_erase.mp hu_mem
      change nodeDepth (hookStep G G₀ h L) (Sum.inl r) (Sum.inr (ℓ, u)) = _
      rw [← fuseVertex_of_ne huh ℓ]
      exact dist_hookStep_inl_inr hG hG₀ hh hL hr hℓ (hV₀.mem_toFinset.mp huV₀)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      herase_card, hsum_seed, add_comm]
  rw [hsum_host, Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, ← Finset.mul_sum, ← Set.ncard_eq_toFinset_card L hLF, add_assoc]

/-! ### Stepwise vertex eccentricity transitions -/

/-- Maximum shortest-path distance $d_v^{\#} = \sup_{\ell \in L} d_G(v, \ell)$ from a vertex `v`
to the set of latches `L` in `G`. -/
noncomputable def maxDistToLatches {α β : Type*} (G : Graph α β) (L : Set α) (v : α) : ℕ :=
  sSup ((fun ℓ ↦ nodeDepth G v ℓ) '' L)

/-- Unfolded definition of `maxDistToLatches`. -/
theorem maxDistToLatches_def {α β : Type*} (G : Graph α β) (L : Set α) (v : α) :
    maxDistToLatches G L v = sSup ((fun ℓ ↦ nodeDepth G v ℓ) '' L) := by
  rfl

/-- On an empty latch set, `maxDistToLatches G ∅ v = 0`. -/
@[simp]
theorem maxDistToLatches_empty {α β : Type*} (G : Graph α β) (v : α) :
    maxDistToLatches G ∅ v = 0 := by
  simp [maxDistToLatches]

/-- For every latch `ℓ ∈ L` in a finite latch set `L`, `nodeDepth G v ℓ ≤ maxDistToLatches G L v`.
-/
theorem nodeDepth_le_maxDistToLatches {α β : Type*} {G : Graph α β} {L : Set α}
    (hL_fin : L.Finite) (v : α) {ℓ : α} (hℓ : ℓ ∈ L) :
    nodeDepth G v ℓ ≤ maxDistToLatches G L v := by
  exact le_csSup (hL_fin.image _).bddAbove ⟨ℓ, hℓ, rfl⟩

/-- When `L` is finite and nonempty, some latch `ℓ ∈ L` attains `maxDistToLatches G L v`. -/
theorem exists_mem_nodeDepth_eq_maxDistToLatches {α β : Type*} {G : Graph α β} {L : Set α}
    (hL_fin : L.Finite) (hL_ne : L.Nonempty) (v : α) :
    ∃ ℓ ∈ L, nodeDepth G v ℓ = maxDistToLatches G L v := by
  exact (hL_ne.image (fun ℓ ↦ nodeDepth G v ℓ)).csSup_mem (hL_fin.image _)

/-- Characterization of upper bounds on `maxDistToLatches G L v` for finite nonempty `L`. -/
theorem maxDistToLatches_le_iff {α β : Type*} {G : Graph α β} {L : Set α}
    (hL_fin : L.Finite) (hL_ne : L.Nonempty) (v : α) (k : ℕ) :
    maxDistToLatches G L v ≤ k ↔ ∀ ℓ ∈ L, nodeDepth G v ℓ ≤ k :=
  ⟨fun hle _ hℓ ↦ (nodeDepth_le_maxDistToLatches hL_fin v hℓ).trans hle, fun hall ↦ by
    obtain ⟨ℓ, hℓ, heq⟩ := exists_mem_nodeDepth_eq_maxDistToLatches hL_fin hL_ne v
    exact heq ▸ hall ℓ hℓ⟩

/-- Finset `sup'` representation of `maxDistToLatches` over a finite nonempty latch set. -/
theorem maxDistToLatches_eq_sup' {α β : Type*} (G : Graph α β) {L : Set α}
    (hL_fin : L.Finite) (hL_ne : L.Nonempty) (v : α) :
    maxDistToLatches G L v =
      hL_fin.toFinset.sup' (hL_fin.toFinset_nonempty.mpr hL_ne) (fun ℓ ↦ nodeDepth G v ℓ) := by
  rw [Finset.sup'_eq_csSup_image, hL_fin.coe_toFinset, maxDistToLatches_def]

/-- If `L` has cardinality `1` and `ℓ ∈ L`, then `maxDistToLatches G L ℓ = 0`. -/
theorem maxDistToLatches_of_ncard_eq_one {α β : Type*} (G : Graph α β) {L : Set α} {ℓ : α}
    (hℓ : ℓ ∈ L) (hcard : L.ncard = 1) :
    maxDistToLatches G L ℓ = 0 := by
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hcard
  obtain rfl : ℓ = a := Set.mem_singleton_iff.mp hℓ
  simp [maxDistToLatches]

/-- Step eccentricity formula for a host vertex `Sum.inl v` (`v ∈ V(G)`) after attaching copies of
`G₀` at a nonempty latch set `L ⊆ V(G)`:
`C(Sum.inl v) = max (C_G(v)) (d_v^# + C_{G₀}(h))`. -/
theorem natEccent_hookStep_inl {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite)
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G)) (hL_ne : L.Nonempty) {v : α} (hv : v ∈ V(G)) :
    natEccent (hookStep G G₀ h L) (Sum.inl v) =
      max (natEccent G v) (maxDistToLatches G L v + natEccent G₀ h) := by
  have hVH := finite_vertexSet_hookStep (L := L) (h := h) hV hV₀
  have hconn := connected_toSimpleGraph_hookStep (L := L) hG hG₀ hh
  have hv' : Sum.inl v ∈ V(hookStep G G₀ h L) := mem_vertexSet_hookStep_inl.mpr hv
  have hL_fin : L.Finite := hV.subset hL
  apply le_antisymm
  · rw [natEccent_le_iff hVH hconn hv']
    rintro (u | ⟨ℓ, u⟩) hz
    · have hu : u ∈ V(G) := mem_vertexSet_hookStep_inl.mp hz
      rw [dist_hookStep_inl_inl hG hv hu]
      exact (nodeDepth_le_natEccent hV hG hv hu).trans (le_max_left _ _)
    · obtain ⟨hℓ, hu, huh⟩ := mem_vertexSet_hookStep_inr.mp hz
      rw [← fuseVertex_of_ne huh ℓ, dist_hookStep_inl_inr hG hG₀ hh hL hv hℓ.1 hu]
      exact (Nat.add_le_add (nodeDepth_le_maxDistToLatches hL_fin v hℓ.1)
        (nodeDepth_le_natEccent hV₀ hG₀ hh hu)).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · obtain ⟨u, hu, heq⟩ := exists_nodeDepth_eq_natEccent hV hG hv
      rw [← heq, ← dist_hookStep_inl_inl (G₀ := G₀) (h := h) (L := L) hG hv hu]
      exact nodeDepth_le_natEccent hVH hconn hv' (mem_vertexSet_hookStep_inl.mpr hu)
    · obtain ⟨ℓ, hℓ, heq_ℓ⟩ := exists_mem_nodeDepth_eq_maxDistToLatches hL_fin hL_ne v
      obtain ⟨u, hu, heq_u⟩ := exists_nodeDepth_eq_natEccent hV₀ hG₀ hh
      rw [← heq_ℓ, ← heq_u, ← dist_hookStep_inl_inr hG hG₀ hh hL hv hℓ hu]
      exact nodeDepth_le_natEccent hVH hconn hv'
        (fuseVertex_mem_vertexSet_hookStep ⟨hℓ, hL hℓ⟩ hu)

/-- Step eccentricity formula for a newly attached copy vertex `Sum.inr (ℓ, v)` (`ℓ ∈ L`,
`v ∈ V(G₀)`, `v ≠ h`) in `hookStep G G₀ h L`. -/
theorem natEccent_hookStep_inr {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite)
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G))
    {ℓ : α} (hℓ : ℓ ∈ L) {v : α₀} (hv : v ∈ V(G₀)) (hvh : v ≠ h) :
    natEccent (hookStep G G₀ h L) (Sum.inr (ℓ, v)) =
      max (nodeDepth G₀ v h + natEccent G ℓ)
        (max (natEccent G₀ v)
          (if 1 < L.ncard then
            nodeDepth G₀ v h + maxDistToLatches G L ℓ + natEccent G₀ h
          else 0)) := by
  have hVH := finite_vertexSet_hookStep (L := L) (h := h) hV hV₀
  have hconn := connected_toSimpleGraph_hookStep (L := L) hG hG₀ hh
  have hℓV : ℓ ∈ L ∩ V(G) := ⟨hℓ, hL hℓ⟩
  have hv' : Sum.inr (ℓ, v) ∈ V(hookStep G G₀ h L) :=
    mem_vertexSet_hookStep_inr.mpr ⟨hℓV, hv, hvh⟩
  have hL_fin : L.Finite := hV.subset hL
  apply le_antisymm
  · rw [natEccent_le_iff hVH hconn hv']
    rintro (u | ⟨ℓ', u⟩) hz
    · have hu : u ∈ V(G) := mem_vertexSet_hookStep_inl.mp hz
      rw [← fuseVertex_of_ne hvh ℓ, dist_hookStep_inr_inl hG hG₀ hh hL hℓ hv hu]
      exact (Nat.add_le_add_left (nodeDepth_le_natEccent hV hG hℓV.2 hu) _).trans
        (le_max_left _ _)
    · obtain ⟨hℓ', hu, huh⟩ := mem_vertexSet_hookStep_inr.mp hz
      by_cases hsame : ℓ' = ℓ
      · subst hsame
        rw [← fuseVertex_of_ne hvh ℓ', ← fuseVertex_of_ne huh ℓ',
          dist_hookStep_inr_inr_same hG₀ hh hL hℓ hv hu]
        exact (nodeDepth_le_natEccent hV₀ hG₀ hv hu).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · have hgt : 1 < L.ncard :=
          (Set.one_lt_ncard_iff hL_fin).mpr ⟨ℓ, ℓ', hℓ, hℓ'.1, Ne.symm hsame⟩
        rw [dist_hookStep_inr_inr_ne hG hG₀ hh hL hℓ hℓ'.1 (Ne.symm hsame) ⟨hv, hvh⟩ ⟨hu, huh⟩]
        have h1 := nodeDepth_le_maxDistToLatches (G := G) hL_fin ℓ hℓ'.1
        have h2 := nodeDepth_le_natEccent hV₀ hG₀ hh hu
        refine (?_ : _ ≤ if 1 < L.ncard then _ else 0).trans
          ((le_max_right _ _).trans (le_max_right _ _))
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hgt hc]
        omega
  · refine max_le ?_ (max_le ?_ ?_)
    · obtain ⟨u, hu, heq⟩ := exists_nodeDepth_eq_natEccent hV hG hℓV.2
      rw [← heq, ← dist_hookStep_inr_inl hG hG₀ hh hL hℓ hv hu, fuseVertex_of_ne hvh ℓ]
      exact nodeDepth_le_natEccent hVH hconn hv' (mem_vertexSet_hookStep_inl.mpr hu)
    · obtain ⟨u, hu, heq⟩ := exists_nodeDepth_eq_natEccent hV₀ hG₀ hv
      rw [← heq, ← dist_hookStep_inr_inr_same (G := G) hG₀ hh hL hℓ hv hu, fuseVertex_of_ne hvh ℓ]
      exact nodeDepth_le_natEccent hVH hconn hv' (fuseVertex_mem_vertexSet_hookStep hℓV hu)
    · split_ifs with hgt
      · have : Finite L := hL_fin
        obtain ⟨ℓ', hℓ', heq_ℓ'⟩ :=
          exists_mem_nodeDepth_eq_maxDistToLatches (G := G) hL_fin ⟨ℓ, hℓ⟩ ℓ
        obtain ⟨w, hwL, hw_ne⟩ := (Set.one_lt_ncard_iff_nontrivial.mp hgt).exists_ne ℓ
        have hpos : 0 < nodeDepth G ℓ ℓ' := by
          have := nodeDepth_pos_of_ne hG hℓV.2 (hL hwL) hw_ne.symm
          have := nodeDepth_le_maxDistToLatches (G := G) hL_fin ℓ hwL
          omega
        have hne_ℓ' : ℓ ≠ ℓ' := fun hEq ↦ by subst hEq; simp at hpos
        obtain ⟨u, hu, heq_u⟩ := exists_nodeDepth_eq_natEccent hV₀ hG₀ hh
        rw [← heq_ℓ', ← heq_u, ← dist_hookStep_fuseVertex_ne hG hG₀ hh hL hℓ hℓ' hne_ℓ' hv hu,
          fuseVertex_of_ne hvh ℓ]
        exact nodeDepth_le_natEccent hVH hconn hv'
          (fuseVertex_mem_vertexSet_hookStep ⟨hℓ', hL hℓ'⟩ hu)
      · exact Nat.zero_le _

/-- Specialization of `natEccent_hookStep_inl` to a selected latch `ℓ ∈ L`:
`C(Sum.inl ℓ) = max (C_G(ℓ)) (d_ℓ^# + C_{G₀}(h))`. -/
theorem natEccent_hookStep_latch {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite)
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G)) {ℓ : α} (hℓ : ℓ ∈ L) :
    natEccent (hookStep G G₀ h L) (Sum.inl ℓ) =
      max (natEccent G ℓ) (maxDistToLatches G L ℓ + natEccent G₀ h) :=
  natEccent_hookStep_inl hV hV₀ hG hG₀ hh hL ⟨ℓ, hℓ⟩ (hL hℓ)

/-- Single-latch specialization (`L.ncard = 1`): when `ℓ ∈ L` is the sole latch, `d_ℓ^# = 0` and
`C(Sum.inl ℓ) = max (C_G(ℓ)) (C_{G₀}(h))`. -/
theorem natEccent_hookStep_latch_of_ncard_eq_one {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite)
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G)) {ℓ : α} (hℓ : ℓ ∈ L) (hcard : L.ncard = 1) :
    natEccent (hookStep G G₀ h L) (Sum.inl ℓ) = max (natEccent G ℓ) (natEccent G₀ h) := by
  rw [natEccent_hookStep_latch hV hV₀ hG hG₀ hh hL hℓ,
    maxDistToLatches_of_ncard_eq_one G hℓ hcard, zero_add]

/-! ### Stepwise diameter transitions and diametral latch trajectories -/

/-- Maximum pairwise distance $q = \sup_{(\ell_1, \ell_2) \in L \times L} d_G(\ell_1, \ell_2)$
between latches in `L`. -/
noncomputable def latchPairDiam {α β : Type*} (G : Graph α β) (L : Set α) : ℕ :=
  sSup ((fun p : α × α ↦ nodeDepth G p.1 p.2) '' (L ×ˢ L))

/-- Unfolded definition of `latchPairDiam`. -/
theorem latchPairDiam_def {α β : Type*} (G : Graph α β) (L : Set α) :
    latchPairDiam G L = sSup ((fun p : α × α ↦ nodeDepth G p.1 p.2) '' (L ×ˢ L)) := by
  rfl

/-- Maximum eccentricity $\alpha = \sup_{\ell \in L} C_G(\ell)$ among latches in `L`. -/
noncomputable def latchMaxEccent {α β : Type*} (G : Graph α β) (L : Set α) : ℕ :=
  sSup (natEccent G '' L)

/-- Unfolded definition of `latchMaxEccent`. -/
theorem latchMaxEccent_def {α β : Type*} (G : Graph α β) (L : Set α) :
    latchMaxEccent G L = sSup (natEccent G '' L) := by
  rfl

/-- For any finite latch set `L` and `ℓ₁, ℓ₂ ∈ L`, `nodeDepth G ℓ₁ ℓ₂ ≤ latchPairDiam G L`. -/
theorem nodeDepth_le_latchPairDiam {α β : Type*} {G : Graph α β} {L : Set α}
    (hL_fin : L.Finite) {ℓ₁ ℓ₂ : α} (hℓ₁ : ℓ₁ ∈ L) (hℓ₂ : ℓ₂ ∈ L) :
    nodeDepth G ℓ₁ ℓ₂ ≤ latchPairDiam G L := by
  exact le_csSup ((hL_fin.prod hL_fin).image _).bddAbove ⟨(ℓ₁, ℓ₂), ⟨hℓ₁, hℓ₂⟩, rfl⟩

/-- When `L` is finite and nonempty, some latch pair `(ℓ₁, ℓ₂) ∈ L ×ˢ L` attains
`latchPairDiam G L`. -/
theorem exists_mem_nodeDepth_eq_latchPairDiam {α β : Type*} {G : Graph α β} {L : Set α}
    (hL_fin : L.Finite) (hL_ne : L.Nonempty) :
    ∃ ℓ₁ ∈ L, ∃ ℓ₂ ∈ L, nodeDepth G ℓ₁ ℓ₂ = latchPairDiam G L := by
  obtain ⟨⟨ℓ₁, ℓ₂⟩, ⟨hℓ₁, hℓ₂⟩, heq⟩ :=
    ((hL_ne.prod hL_ne).image (fun p : α × α ↦ nodeDepth G p.1 p.2)).csSup_mem
      ((hL_fin.prod hL_fin).image _)
  exact ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, heq⟩

/-- For any finite latch set `L` and `ℓ ∈ L`, `natEccent G ℓ ≤ latchMaxEccent G L`. -/
theorem natEccent_le_latchMaxEccent {α β : Type*} {G : Graph α β} {L : Set α}
    (hL_fin : L.Finite) {ℓ : α} (hℓ : ℓ ∈ L) :
    natEccent G ℓ ≤ latchMaxEccent G L := by
  exact le_csSup (hL_fin.image _).bddAbove ⟨ℓ, hℓ, rfl⟩

/-- When `L` is finite and nonempty, some latch `ℓ ∈ L` attains `latchMaxEccent G L`. -/
theorem exists_mem_natEccent_eq_latchMaxEccent {α β : Type*} {G : Graph α β} {L : Set α}
    (hL_fin : L.Finite) (hL_ne : L.Nonempty) :
    ∃ ℓ ∈ L, natEccent G ℓ = latchMaxEccent G L := by
  exact (hL_ne.image (natEccent G)).csSup_mem (hL_fin.image _)

/-- For any finite latch set `L`, the inter-latch maximum distance `latchPairDiam G L` equals
`sSup (maxDistToLatches G L '' L)`. -/
theorem latchPairDiam_eq_maxDistToLatches {α β : Type*} (G : Graph α β) {L : Set α}
    (hL_fin : L.Finite) :
    latchPairDiam G L = sSup (maxDistToLatches G L '' L) := by
  rcases L.eq_empty_or_nonempty with rfl | hL_ne
  · simp [latchPairDiam]
  · apply le_antisymm
    · obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, heq⟩ := exists_mem_nodeDepth_eq_latchPairDiam hL_fin hL_ne
      exact heq ▸ (nodeDepth_le_maxDistToLatches hL_fin ℓ₁ hℓ₂).trans
        (le_csSup (hL_fin.image _).bddAbove ⟨ℓ₁, hℓ₁, rfl⟩)
    · obtain ⟨ℓ₁, hℓ₁, heq₁⟩ := (hL_ne.image (maxDistToLatches G L)).csSup_mem (hL_fin.image _)
      obtain ⟨ℓ₂, hℓ₂, heq₂⟩ := exists_mem_nodeDepth_eq_maxDistToLatches hL_fin hL_ne ℓ₁
      exact heq₁ ▸ heq₂ ▸ nodeDepth_le_latchPairDiam hL_fin hℓ₁ hℓ₂

/-- Exact diameter of `hookStep G G₀ h L` for arbitrary finite connected multigraphs `G` and `G₀`
with `h ∈ V(G₀)` and nonempty latch set `L ⊆ V(G)`. -/
theorem graphDiam_hookStep_general {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite)
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G)) (hL_ne : L.Nonempty) :
    graphDiam (hookStep G G₀ h L) =
      max (max (graphDiam G) (graphDiam G₀))
        (max (if 1 < L.ncard then 2 * natEccent G₀ h + latchPairDiam G L else 0)
          (natEccent G₀ h + latchMaxEccent G L)) := by
  have hVH := finite_vertexSet_hookStep (L := L) (h := h) hV hV₀
  have hconn := connected_toSimpleGraph_hookStep (L := L) hG hG₀ hh
  have hL_fin : L.Finite := hV.subset hL
  apply le_antisymm
  · rw [graphDiam_le_iff hVH hconn]
    rintro (u₁ | ⟨ℓ₁, u₁⟩) hz₁ (u₂ | ⟨ℓ₂, u₂⟩) hz₂
    · have hu₁ := mem_vertexSet_hookStep_inl.mp hz₁
      have hu₂ := mem_vertexSet_hookStep_inl.mp hz₂
      rw [dist_hookStep_inl_inl hG hu₁ hu₂]
      exact (nodeDepth_le_graphDiam hV hG hu₁ hu₂).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have hu₁ := mem_vertexSet_hookStep_inl.mp hz₁
      obtain ⟨hℓ₂, hu₂, huh₂⟩ := mem_vertexSet_hookStep_inr.mp hz₂
      rw [← fuseVertex_of_ne huh₂ ℓ₂, dist_hookStep_inl_inr hG hG₀ hh hL hu₁ hℓ₂.1 hu₂,
        nodeDepth_comm G u₁ ℓ₂]
      have h1 := (nodeDepth_le_natEccent hV hG hℓ₂.2 hu₁).trans
        (natEccent_le_latchMaxEccent hL_fin hℓ₂.1)
      have h2 := nodeDepth_le_natEccent hV₀ hG₀ hh hu₂
      exact (by omega : _ ≤ natEccent G₀ h + latchMaxEccent G L).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · obtain ⟨hℓ₁, hu₁, huh₁⟩ := mem_vertexSet_hookStep_inr.mp hz₁
      have hu₂ := mem_vertexSet_hookStep_inl.mp hz₂
      rw [← fuseVertex_of_ne huh₁ ℓ₁, dist_hookStep_inr_inl hG hG₀ hh hL hℓ₁.1 hu₁ hu₂,
        nodeDepth_comm G₀ u₁ h]
      exact (Nat.add_le_add (nodeDepth_le_natEccent hV₀ hG₀ hh hu₁)
        ((nodeDepth_le_natEccent hV hG hℓ₁.2 hu₂).trans
          (natEccent_le_latchMaxEccent hL_fin hℓ₁.1))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · obtain ⟨hℓ₁, hu₁, huh₁⟩ := mem_vertexSet_hookStep_inr.mp hz₁
      obtain ⟨hℓ₂, hu₂, huh₂⟩ := mem_vertexSet_hookStep_inr.mp hz₂
      by_cases hsame : ℓ₁ = ℓ₂
      · subst hsame
        rw [← fuseVertex_of_ne huh₁ ℓ₁, ← fuseVertex_of_ne huh₂ ℓ₁,
          dist_hookStep_inr_inr_same hG₀ hh hL hℓ₁.1 hu₁ hu₂]
        exact (nodeDepth_le_graphDiam hV₀ hG₀ hu₁ hu₂).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · have hgt : 1 < L.ncard := (Set.one_lt_ncard_iff hL_fin).mpr ⟨ℓ₁, ℓ₂, hℓ₁.1, hℓ₂.1, hsame⟩
        rw [dist_hookStep_inr_inr_ne hG hG₀ hh hL hℓ₁.1 hℓ₂.1 hsame ⟨hu₁, huh₁⟩ ⟨hu₂, huh₂⟩,
          nodeDepth_comm G₀ u₁ h]
        have h1 := nodeDepth_le_natEccent hV₀ hG₀ hh hu₁
        have h2 := nodeDepth_le_latchPairDiam (G := G) hL_fin hℓ₁.1 hℓ₂.1
        have h3 := nodeDepth_le_natEccent hV₀ hG₀ hh hu₂
        refine (?_ : _ ≤ if 1 < L.ncard then _ else 0).trans
          ((le_max_left _ _).trans (le_max_right _ _))
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hgt hc]
        omega
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · obtain ⟨u, hu, v, hv, huv⟩ := exists_nodeDepth_eq_graphDiam hG
      rw [← huv, ← dist_hookStep_inl_inl (G₀ := G₀) (h := h) (L := L) hG hu hv]
      exact nodeDepth_le_graphDiam hVH hconn (mem_vertexSet_hookStep_inl.mpr hu)
        (mem_vertexSet_hookStep_inl.mpr hv)
    · obtain ⟨ℓ, hℓ⟩ := hL_ne
      obtain ⟨u, hu, v, hv, huv⟩ := exists_nodeDepth_eq_graphDiam hG₀
      rw [← huv, ← dist_hookStep_inr_inr_same (G := G) hG₀ hh hL hℓ hu hv]
      exact nodeDepth_le_graphDiam hVH hconn
        (fuseVertex_mem_vertexSet_hookStep ⟨hℓ, hL hℓ⟩ hu)
        (fuseVertex_mem_vertexSet_hookStep ⟨hℓ, hL hℓ⟩ hv)
    · split_ifs with hgt
      · obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, heq_L⟩ :=
          exists_mem_nodeDepth_eq_latchPairDiam (G := G) hL_fin hL_ne
        obtain ⟨a, b, haL, hbL, hab⟩ := (Set.one_lt_ncard_iff hL_fin).mp hgt
        have hpos : 0 < nodeDepth G ℓ₁ ℓ₂ := by
          have := nodeDepth_pos_of_ne hG (hL haL) (hL hbL) hab
          have := nodeDepth_le_latchPairDiam (G := G) hL_fin haL hbL
          omega
        have hne_pair : ℓ₁ ≠ ℓ₂ := fun hEq ↦ by subst hEq; simp at hpos
        obtain ⟨v, hv, heq_v⟩ := exists_nodeDepth_eq_natEccent hV₀ hG₀ hh
        have hd := dist_hookStep_fuseVertex_ne hG hG₀ hh hL hℓ₁ hℓ₂ hne_pair hv hv
        rw [nodeDepth_comm G₀ v h, heq_v, heq_L] at hd
        have hle := nodeDepth_le_graphDiam hVH hconn
          (fuseVertex_mem_vertexSet_hookStep ⟨hℓ₁, hL hℓ₁⟩ hv)
          (fuseVertex_mem_vertexSet_hookStep ⟨hℓ₂, hL hℓ₂⟩ hv)
        omega
      · exact Nat.zero_le _
    · obtain ⟨ℓ, hℓ, heq_ℓ⟩ := exists_mem_natEccent_eq_latchMaxEccent hL_fin hL_ne
      obtain ⟨u, hu, heq_u⟩ := exists_nodeDepth_eq_natEccent hV hG (hL hℓ)
      obtain ⟨v, hv, heq_v⟩ := exists_nodeDepth_eq_natEccent hV₀ hG₀ hh
      have hd := dist_hookStep_inl_inr hG hG₀ hh hL hu hℓ hv
      rw [nodeDepth_comm G u ℓ, heq_u, heq_ℓ, heq_v] at hd
      have hle := nodeDepth_le_graphDiam hVH hconn (mem_vertexSet_hookStep_inl.mpr hu)
        (fuseVertex_mem_vertexSet_hookStep ⟨hℓ, hL hℓ⟩ hv)
      omega

/-- Conditional step diameter formula when `graphDiam G₀ ≤ graphDiam G` (which holds at every
stage of a multi-hooking family grown from seed `G₀`):
`D(hookStep G G₀ h L) = max D(G) (max ((2 C₀(h) + q) 𝕀_{|L| > 1}) (C₀(h) + α))`. -/
theorem graphDiam_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite)
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G)) (hL_ne : L.Nonempty)
    (hdiam : graphDiam G₀ ≤ graphDiam G) :
    graphDiam (hookStep G G₀ h L) =
      max (graphDiam G)
        (max (if 1 < L.ncard then 2 * natEccent G₀ h + latchPairDiam G L else 0)
          (natEccent G₀ h + latchMaxEccent G L)) := by
  rw [graphDiam_hookStep_general hV hV₀ hG hG₀ hh hL hL_ne, max_eq_left hdiam]

/-- Connectedness of `(hookingGraph G₀ h L_seq n).toSimpleGraph` at every step `n`. -/
theorem connected_toSimpleGraph_hookingGraph {α₀ β₀ : Type*}
    {G₀ : Graph α₀ β₀} (hG₀ : G₀.toSimpleGraph.Connected) {h : α₀} (hh : h ∈ V(G₀))
    (L_seq : ∀ n, Set (HookingVert α₀ n)) (n : ℕ) :
    (hookingGraph G₀ h L_seq n).toSimpleGraph.Connected := by
  induction n with
  | zero =>
    rw [hookingGraph_zero, toSimpleGraph_uliftEdgeGraph]
    exact hG₀
  | succ n ih =>
    rw [hookingGraph_succ]
    exact connected_toSimpleGraph_hookStep ih hG₀ hh

/-- Monotonicity lower bound `graphDiam G₀ ≤ graphDiam (hookingGraph G₀ h L_seq n)` along any
multi-hooking trajectory with nonempty valid latch sets. -/
theorem graphDiam_seed_le_hookingGraph {α₀ β₀ : Type*}
    {G₀ : Graph α₀ β₀} (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    {h : α₀} (hh : h ∈ V(G₀)) {L_seq : ∀ n, Set (HookingVert α₀ n)} {n : ℕ}
    (hL : ∀ m < n, L_seq m ⊆ V(hookingGraph G₀ h L_seq m))
    (hne : ∀ m < n, (L_seq m).Nonempty) :
    graphDiam G₀ ≤ graphDiam (hookingGraph G₀ h L_seq n) := by
  induction n with
  | zero => simp
  | succ n _ =>
    rw [hookingGraph_succ,
      graphDiam_hookStep_general (finite_vertexSet_hookingGraph h L_seq hV₀ n) hV₀
        (connected_toSimpleGraph_hookingGraph hG₀ hh L_seq n) hG₀ hh
        (hL n (Nat.lt_succ_self n)) (hne n (Nat.lt_succ_self n))]
    exact (le_max_right _ _).trans (le_max_left _ _)

/-- Exact conditional diameter transition along a multi-hooking trajectory `hookingGraph` at step
`n + 1` (requiring no external diameter comparison hypothesis since `G₀` embeds into step `n`). -/
theorem graphDiam_hookingGraph_succ {α₀ β₀ : Type*}
    {G₀ : Graph α₀ β₀} (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    {h : α₀} (hh : h ∈ V(G₀)) {L_seq : ∀ n, Set (HookingVert α₀ n)} (n : ℕ)
    (hL : ∀ m ≤ n, L_seq m ⊆ V(hookingGraph G₀ h L_seq m))
    (hne : ∀ m ≤ n, (L_seq m).Nonempty) :
    graphDiam (hookingGraph G₀ h L_seq (n + 1)) =
      max (graphDiam (hookingGraph G₀ h L_seq n))
        (max
          (if 1 < (L_seq n).ncard then
            2 * natEccent G₀ h + latchPairDiam (hookingGraph G₀ h L_seq n) (L_seq n)
          else 0)
          (natEccent G₀ h + latchMaxEccent (hookingGraph G₀ h L_seq n) (L_seq n))) := by
  rw [hookingGraph_succ]
  exact graphDiam_hookStep (finite_vertexSet_hookingGraph h L_seq hV₀ n) hV₀
    (connected_toSimpleGraph_hookingGraph hG₀ hh L_seq n) hG₀ hh (hL n le_rfl) (hne n le_rfl)
    (graphDiam_seed_le_hookingGraph hV₀ hG₀ hh
      (fun m hm ↦ hL m (Nat.le_of_lt hm)) (fun m hm ↦ hne m (Nat.le_of_lt hm)))

/-- Closed-form linear diameter trajectory under diametral latch selection: if at each stage
`m < n` we select `1 < (L_seq m).ncard` latches in `V(G_m)` containing a diametral pair
(`latchPairDiam G_m (L_seq m) = graphDiam G_m`), then
`graphDiam (hookingGraph G₀ h L_seq n) = 2 * n * natEccent G₀ h + graphDiam G₀`. -/
theorem graphDiam_hookingGraph_of_diametral_latches {α₀ β₀ : Type*}
    {G₀ : Graph α₀ β₀} (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    {h : α₀} (hh : h ∈ V(G₀)) {L_seq : ∀ n, Set (HookingVert α₀ n)} (n : ℕ)
    (hcard : ∀ m < n, 1 < (L_seq m).ncard)
    (hL : ∀ m < n, L_seq m ⊆ V(hookingGraph G₀ h L_seq m))
    (hdiam_pair : ∀ m < n,
      latchPairDiam (hookingGraph G₀ h L_seq m) (L_seq m) =
        graphDiam (hookingGraph G₀ h L_seq m)) :
    graphDiam (hookingGraph G₀ h L_seq n) = 2 * n * natEccent G₀ h + graphDiam G₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : ∀ m ≤ n, (L_seq m).Nonempty := fun m hm ↦ by
      have := hcard m (Nat.lt_succ_of_le hm)
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    have hstep := graphDiam_hookingGraph_succ hV₀ hG₀ hh n
      (fun m hm ↦ hL m (Nat.lt_succ_of_le hm)) hne
    have hgt_n := hcard n (Nat.lt_succ_self n)
    have hVn := finite_vertexSet_hookingGraph h L_seq hV₀ n
    have hGn := connected_toSimpleGraph_hookingGraph hG₀ hh L_seq n
    have hLn := hL n (Nat.lt_succ_self n)
    have hα_le :
        latchMaxEccent (hookingGraph G₀ h L_seq n) (L_seq n) ≤
          graphDiam (hookingGraph G₀ h L_seq n) := by
      obtain ⟨ℓ, hℓ, heq⟩ :=
        exists_mem_natEccent_eq_latchMaxEccent (hVn.subset hLn) (hne n le_rfl)
      exact heq ▸ natEccent_le_graphDiam hVn hGn (hLn hℓ)
    have ih_n := ih (fun m hm ↦ hcard m (Nat.lt_succ_of_lt hm))
      (fun m hm ↦ hL m (Nat.lt_succ_of_lt hm))
      (fun m hm ↦ hdiam_pair m (Nat.lt_succ_of_lt hm))
    rw [hstep, ite_eq_left_iff.mpr fun hc ↦ absurd hgt_n hc, hdiam_pair n (Nat.lt_succ_self n)]
    have hmax_eq :
        max (graphDiam (hookingGraph G₀ h L_seq n))
          (max (2 * natEccent G₀ h + graphDiam (hookingGraph G₀ h L_seq n))
            (natEccent G₀ h + latchMaxEccent (hookingGraph G₀ h L_seq n) (L_seq n))) =
          2 * natEccent G₀ h + graphDiam (hookingGraph G₀ h L_seq n) := by
      omega
    rw [hmax_eq, ih_n]
    ring

end Papers.arxiv_2205_01148
