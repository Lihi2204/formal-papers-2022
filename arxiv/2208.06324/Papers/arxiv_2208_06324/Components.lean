module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Etgar, Nati Linial, "On the
   connectivity and diameter of geodetic graphs", arXiv:2208.06324,
   https://arxiv.org/abs/2208.06324, DOI: https://doi.org/10.1016/j.ejc.2023.103886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06324.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Cut-Pair Components and the Two-Component Dichotomy

This module formalizes the cut-pair component setup and the first two structural lemmas of
Section 2 from Asaf Etgar and Nati Linial, *On the Connectivity and Diameter of Geodetic Graphs*
(`arXiv:2208.06324`), showing that in a `2`-vertex-connected geodetic graph any `2`-vertex cut
`{x, y}` splits `G \ {x, y}` into exactly two connected components whose internal geodesics stay
inside the component together with the `x, y`-geodesic.

## Main declarations

* `Papers.arxiv_2208_06324.componentSet`,
  `Papers.arxiv_2208_06324.connected_induce_componentSet`,
  `Papers.arxiv_2208_06324.mem_componentSet_getVert_geodesicWalk`,
  `Papers.arxiv_2208_06324.geodeticComponents`: the vertex set of a connected component of
  `G.induce ({x, y}ᶜ)` and the component-confinement lemma for geodesics between vertices of the
  same component.
* `Papers.arxiv_2208_06324.exists_two_components`, `Papers.arxiv_2208_06324.two_components`,
  `Papers.arxiv_2208_06324.two_components_encard`: every `2`-vertex cut `{x, y}` in a
  `2`-vertex-connected geodetic graph leaves exactly two connected components.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.06324`):
* Section 2, setup (`main.tex:102`): `componentSet`, `connected_induce_componentSet`,
  `mem_componentSet_getVert_geodesicWalk`.
* Section 2 (`main.tex:104-109`, ): `geodeticComponents`.
* Section 2 (`main.tex:111-121`, ): `exists_two_components`,
  `two_components`, `two_components_encard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06324

open SimpleGraph

/-! ### 1. Cut-Pair Components and Geodetic Component Confinement -/

section Components

/-- The set of vertices in `V` belonging to a connected component `C` of `G.induce ({x, y}ᶜ)`. -/
def componentSet {V : Type*} (G : SimpleGraph V) (x y : V)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) : Set V :=
  {v | ∃ hv : v ∉ ({x, y} : Set V),
    (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = C}

/-- Definitional expansion of `componentSet G x y C`. -/
theorem componentSet_def {V : Type*} (G : SimpleGraph V) (x y : V)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    componentSet G x y C = {v | ∃ hv : v ∉ ({x, y} : Set V),
      (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = C} := rfl

/-- Membership characterization for `componentSet G x y C`. -/
@[simp, grind =]
theorem mem_componentSet_iff {V : Type*} {G : SimpleGraph V} {x y : V}
    {C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} {v : V} :
    v ∈ componentSet G x y C ↔ ∃ hv : v ∉ ({x, y} : Set V),
      (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = C := Iff.rfl

/-- Every vertex in `componentSet G x y C` avoids `{x, y}`. -/
theorem componentSet_subset_compl {V : Type*} (G : SimpleGraph V) (x y : V)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    componentSet G x y C ⊆ ({x, y}ᶜ : Set V) := fun _ ⟨hv, _⟩ ↦ hv

/-- The cut vertex `x` does not belong to `componentSet G x y C`. -/
theorem notMem_componentSet_left {V : Type*} (G : SimpleGraph V) (x y : V)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    x ∉ componentSet G x y C := fun ⟨hx, _⟩ ↦ hx (by simp)

/-- The cut vertex `y` does not belong to `componentSet G x y C`. -/
theorem notMem_componentSet_right {V : Type*} (G : SimpleGraph V) (x y : V)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    y ∉ componentSet G x y C := fun ⟨hy, _⟩ ↦ hy (by simp)

/-- Every vertex outside `{x, y}` lies in the `componentSet` of its connected component. -/
theorem mem_componentSet_of_mem_compl {V : Type*} {G : SimpleGraph V} {x y v : V}
    (hv : v ∉ ({x, y} : Set V)) :
    v ∈ componentSet G x y ((G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩) :=
  ⟨hv, rfl⟩

/-- Every connected component of `G.induce ({x, y}ᶜ)` has a nonempty vertex set. -/
theorem componentSet_nonempty {V : Type*} (G : SimpleGraph V) (x y : V)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) : (componentSet G x y C).Nonempty := by
  obtain ⟨⟨v, hv⟩, hmk⟩ := C.exists_rep; exact ⟨v, hv, hmk⟩

/-- Distinct components of `G.induce ({x, y}ᶜ)` have disjoint `componentSet`s. -/
theorem componentSet_disjoint {V : Type*} {G : SimpleGraph V} {x y : V}
    {C₁ C₂ : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (componentSet G x y C₁) (componentSet G x y C₂) := by
  rw [Set.disjoint_left]; rintro v ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)

/-- The map `C ↦ componentSet G x y C` is injective. -/
theorem componentSet_injective {V : Type*} (G : SimpleGraph V) (x y : V) :
    Function.Injective (componentSet G x y) := fun C₁ _ h ↦ by
  obtain ⟨v, hv⟩ := componentSet_nonempty G x y C₁; exact hv.2.symm.trans (h ▸ hv).2

/-- A neighbor `v ∉ {x, y}` of a vertex `u ∈ componentSet G x y C` also lies in `componentSet`. -/
theorem mem_componentSet_of_adj {V : Type*} {G : SimpleGraph V} {x y u v : V}
    {C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    (hu : u ∈ componentSet G x y C) (hadj : G.Adj u v) (hvx : v ≠ x) (hvy : v ≠ y) :
    v ∈ componentSet G x y C := by
  obtain ⟨_, hmk⟩ := hu; refine ⟨by simp [hvx, hvy], ?_⟩
  rw [← hmk]; exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm

/-- Every neighbor of a vertex in `componentSet G x y C` either stays in `C` or equals `x` or
`y`. -/
theorem adj_mem_set_of_componentSet {V : Type*} {G : SimpleGraph V} {x y u v : V}
    {C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    (hu : u ∈ componentSet G x y C) (hadj : G.Adj u v) :
    v ∈ componentSet G x y C ∨ v = x ∨ v = y := by
  by_cases hvx : v = x; · exact .inr (.inl hvx)
  by_cases hvy : v = y; · exact .inr (.inr hvy)
  exact .inl (mem_componentSet_of_adj hu hadj hvx hvy)

/-- Canonical graph isomorphism between `G.induce ({x, y}ᶜ)` and `G.induce ({y, x}ᶜ)`. -/
def swapComponentIso {V : Type*} (G : SimpleGraph V) (x y : V) :
    (G.induce ({x, y}ᶜ : Set V)) ≃g (G.induce ({y, x}ᶜ : Set V)) where
  toFun v := ⟨v.1, fun h ↦ v.2 (by simpa [Set.pair_comm] using h)⟩
  invFun v := ⟨v.1, fun h ↦ v.2 (by simpa [Set.pair_comm] using h)⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Underlying vertex of `swapComponentIso G x y v`. -/
@[simp, grind =]
theorem coe_swapComponentIso_apply {V : Type*} (G : SimpleGraph V) (x y : V)
    (v : ({x, y}ᶜ : Set V)) : (swapComponentIso G x y v : V) = v.1 := rfl

/-- Underlying vertex of `(swapComponentIso G x y).symm v`. -/
@[simp, grind =]
theorem coe_swapComponentIso_symm_apply {V : Type*} (G : SimpleGraph V) (x y : V)
    (v : ({y, x}ᶜ : Set V)) : ((swapComponentIso G x y).symm v : V) = v.1 := rfl

/-- Symmetry of `componentSet` under swapping the cut vertices `x` and `y`. -/
theorem componentSet_swapComponentIso {V : Type*} (G : SimpleGraph V) (x y : V)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    componentSet G y x ((swapComponentIso G x y).connectedComponentEquiv C) =
      componentSet G x y C := by
  refine C.ind fun a ↦ ?_; ext v; simp only [mem_componentSet_iff]; constructor
  · rintro ⟨hv, hmk⟩
    rw [Iso.connectedComponentEquiv_apply, ConnectedComponent.map_mk, ConnectedComponent.eq] at hmk
    exact ⟨fun h ↦ hv (by simpa [Set.pair_comm] using h),
      ConnectedComponent.sound (hmk.map (swapComponentIso G x y).symm.toHom)⟩
  · rintro ⟨hv, hmk⟩; rw [ConnectedComponent.eq] at hmk
    refine ⟨fun h ↦ hv (by simpa [Set.pair_comm] using h), ?_⟩
    rw [Iso.connectedComponentEquiv_apply, ConnectedComponent.map_mk, ConnectedComponent.eq]
    exact hmk.map (swapComponentIso G x y).toHom

private lemma mem_support_map_induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : s} (p : (G.induce s).Walk u v) {u' v' : V}
    (hu : (Embedding.induce s).toHom u = u') (hv : (Embedding.induce s).toHom v = v')
    {z : V} (hz : z ∈ ((p.map (Embedding.induce s).toHom).copy hu hv).support) :
    ∃ w ∈ p.support, w.1 = z := by
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz; exact ⟨w, hw, rfl⟩

/-- Any two vertices in `componentSet G x y C` are joined by a walk in `G` whose support stays
entirely inside `componentSet G x y C`. -/
theorem exists_walk_in_componentSet {V : Type*} {G : SimpleGraph V} {x y u v : V}
    {C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    (hu : u ∈ componentSet G x y C) (hv : v ∈ componentSet G x y C) :
    ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ componentSet G x y C := by
  classical
  obtain ⟨hu', hmk_u⟩ := hu; obtain ⟨_, hmk_v⟩ := hv
  obtain ⟨p⟩ := ConnectedComponent.exact (hmk_u.trans hmk_v.symm)
  refine ⟨(p.map (Embedding.induce ({x, y}ᶜ : Set V)).toHom).copy rfl rfl, fun w hw ↦ ?_⟩
  obtain ⟨⟨z, hz⟩, hzp, rfl⟩ := mem_support_map_induce p rfl rfl hw
  exact ⟨hz, (ConnectedComponent.sound (⟨p.takeUntil ⟨z, hz⟩ hzp⟩ :
    (G.induce ({x, y}ᶜ : Set V)).Reachable ⟨u, hu'⟩ ⟨z, hz⟩)).symm.trans hmk_u⟩

/-- The induced subgraph `G.induce (componentSet G x y C)` is connected. -/
theorem connected_induce_componentSet {V : Type*} (G : SimpleGraph V) (x y : V)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    (G.induce (componentSet G x y C)).Connected := by
  rw [connected_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩ ⟨v, hv⟩; obtain ⟨p, hp⟩ := exists_walk_in_componentSet hu hv
    exact ⟨p.induce (componentSet G x y C) hp⟩
  · obtain ⟨v, hv⟩ := componentSet_nonempty G x y C; exact ⟨⟨v, hv⟩⟩

/-- Every strict internal vertex of `hgeo.connected.geodesicWalk x y` lies outside `{x, y}`. -/
theorem getVert_geodesicWalk_notMem_pair {V : Type*} {G : SimpleGraph V}
    (hgeo : G.IsGeodetic) {x y : V} {k : ℕ} (hk0 : 0 < k) (hkl : k < G.dist x y) :
    (hgeo.connected.geodesicWalk x y).getVert k ∉ ({x, y} : Set V) := by
  let p := hgeo.connected.geodesicWalk x y
  have hp_geo : p.IsGeodesic := hgeo.connected.isGeodesic_geodesicWalk x y
  have hlen : p.length = G.dist x y := hp_geo
  intro hkmem; rcases hkmem with hkx | hky
  · have := hp_geo.isPath.getVert_injOn (Nat.zero_le _) (show k ≤ p.length by omega)
      (p.getVert_zero.trans hkx.symm); omega
  · have := hp_geo.isPath.getVert_injOn (show k ≤ p.length by omega)
      (le_rfl : p.length ≤ p.length) (hky.trans p.getVert_length.symm); omega

/-- When `2 ≤ G.dist x y`, all strict internal vertices `x₁, ..., x_{ℓ-1}` of the unique
`x, y`-geodesic belong to the same connected component of `G.induce ({x, y}ᶜ)`. -/
theorem mem_componentSet_getVert_geodesicWalk {V : Type*} {G : SimpleGraph V}
    (hgeo : G.IsGeodetic) {x y : V} (hdist : 2 ≤ G.dist x y) {i : ℕ}
    (hi0 : 0 < i) (hil : i < G.dist x y) :
    (hgeo.connected.geodesicWalk x y).getVert i ∈ componentSet G x y
      ((G.induce ({x, y}ᶜ : Set V)).connectedComponentMk
        ⟨(hgeo.connected.geodesicWalk x y).getVert 1,
          getVert_geodesicWalk_notMem_pair hgeo Nat.zero_lt_one (by omega)⟩) := by
  let p := hgeo.connected.geodesicWalk x y
  have hlen : p.length = G.dist x y := hgeo.connected.geodesicWalk_length x y
  let C₁ := (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk
    ⟨p.getVert 1, getVert_geodesicWalk_notMem_pair hgeo Nat.zero_lt_one (by omega)⟩
  suffices ∀ k, 1 ≤ k → k ≤ i → p.getVert k ∈ componentSet G x y C₁ from this i hi0 le_rfl
  intro k hk1 hki
  induction k, hk1 using Nat.le_induction with
  | base => exact mem_componentSet_of_mem_compl _
  | succ m hm ih =>
    have hmnot := getVert_geodesicWalk_notMem_pair (x := x) (y := y) hgeo (k := m + 1)
      (by omega) (by omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmnot
    exact mem_componentSet_of_adj (ih (by omega))
      (p.adj_getVert_succ (by omega)) hmnot.1 hmnot.2

/-- **Geodetic component confinement**: in a geodetic graph, the unique geodesic between two
vertices of the same component `C` of `G \ {x, y}` stays inside `componentSet G x y C` together
with the unique `x, y`-geodesic. -/
theorem geodeticComponents {V : Type*} {G : SimpleGraph V} (hgeo : G.IsGeodetic)
    (x y : V) (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) {u v : V}
    (hu : u ∈ componentSet G x y C) (hv : v ∈ componentSet G x y C) :
    ∀ w ∈ (hgeo.connected.geodesicWalk u v).support,
      w ∈ componentSet G x y C ∨ w ∈ (hgeo.connected.geodesicWalk x y).support := by
  classical
  intro w hw
  by_cases hwC : w ∈ componentSet G x y C; · exact .inl hwC
  by_cases hwx : w = x; · subst hwx; exact .inr (Walk.start_mem_support _)
  by_cases hwy : w = y; · subst hwy; exact .inr (Walk.end_mem_support _)
  right
  let p := hgeo.connected.geodesicWalk u v
  have hp_geo : p.IsGeodesic := hgeo.connected.isGeodesic_geodesicWalk u v
  let p₁ : G.Walk u w := p.takeUntil w hw; let p₂ : G.Walk w v := p.dropUntil w hw
  have hspec : p₁.append p₂ = p := p.take_spec hw
  obtain ⟨d₁, hd₁_darts, hd₁_fst, hd₁_snd⟩ := p₁.exists_boundary_dart (componentSet G x y C) hu hwC
  obtain ⟨d₂, hd₂_darts, hd₂_fst, hd₂_snd⟩ :=
    p₂.reverse.exists_boundary_dart (componentSet G x y C) hv hwC
  have hs₁_in : d₁.snd = x ∨ d₁.snd = y :=
    (adj_mem_set_of_componentSet hd₁_fst d₁.adj).elim (fun h ↦ (hd₁_snd h).elim) id
  have hs₂_in : d₂.snd = x ∨ d₂.snd = y :=
    (adj_mem_set_of_componentSet hd₂_fst d₂.adj).elim (fun h ↦ (hd₂_snd h).elim) id
  have hs₁_p₁ : d₁.snd ∈ p₁.support := p₁.dart_snd_mem_support_of_mem_darts hd₁_darts
  have hs₂_p₂ : d₂.snd ∈ p₂.support := by
    simpa using p₂.reverse.dart_snd_mem_support_of_mem_darts hd₂_darts
  have hs₂_ne_w : d₂.snd ≠ w := fun heq ↦ by
    rw [heq] at hs₂_in; rcases hs₂_in with rfl | rfl <;> contradiction
  have hs₁_ne_s₂ : d₁.snd ≠ d₂.snd :=
    (hspec ▸ hp_geo.isPath).ne_of_mem_support_of_append hs₂_ne_w hs₁_p₁ hs₂_p₂
  let q : G.Walk d₁.snd d₂.snd :=
    (p₁.dropUntil d₁.snd hs₁_p₁).append (p₂.takeUntil d₂.snd hs₂_p₂)
  have hq_sub : q.IsSubwalk p := ⟨p₁.takeUntil d₁.snd hs₁_p₁, p₂.dropUntil d₂.snd hs₂_p₂, by
    conv_lhs => rw [← hspec, ← p₁.take_spec hs₁_p₁, ← p₂.take_spec hs₂_p₂]
    simp only [q, Walk.append_assoc]⟩
  have hq_geo : q.IsGeodesic := hp_geo.subwalk hq_sub
  have hw_q : w ∈ q.support := (Walk.mem_support_append_iff _ _).mpr (.inl (Walk.end_mem_support _))
  rcases hs₁_in with hs₁ | hs₁ <;> rcases hs₂_in with hs₂ | hs₂
  · exact (hs₁_ne_s₂ (hs₁.trans hs₂.symm)).elim
  · subst hs₁ hs₂; rw [← IsGeodetic.geodesicWalk_unique hgeo hq_geo]; exact hw_q
  · subst hs₁ hs₂; rw [← IsGeodetic.geodesicWalk_unique hgeo hq_geo.reverse,
      Walk.support_reverse, List.mem_reverse]; exact hw_q
  · exact (hs₁_ne_s₂ (hs₁.trans hs₂.symm)).elim

end Components

/-! ### 2. Exactly Two Components at Any Two-Cut -/

section TwoComponents

/-- In a `2`-vertex-connected graph, every component `C` of `G \ {x, y}` (`x ≠ y`) contains a
neighbor of `x`. -/
theorem exists_adj_left_componentSet {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    ∃ w ∈ componentSet G x y C, G.Adj x w := by
  classical
  obtain ⟨a, haC⟩ := componentSet_nonempty G x y C
  have hay : a ≠ y := fun h ↦ notMem_componentSet_right G x y C (h ▸ haC)
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable a x)
    (s := {y}) (by simp) (by simp [hay]) (by simp [hxy])
  obtain ⟨d, hd_darts, hd_fst, hd_snd⟩ :=
    p.exists_boundary_dart (componentSet G x y C) haC (notMem_componentSet_left G x y C)
  have hd_eq : d.snd = x := by
    rcases adj_mem_set_of_componentSet hd_fst d.adj with h | h | h
    · exact (hd_snd h).elim
    · exact h
    · exact (hp d.snd (p.dart_snd_mem_support_of_mem_darts hd_darts) (by simp [h])).elim
  exact ⟨d.fst, hd_fst, hd_eq ▸ d.adj.symm⟩

/-- In a `2`-vertex-connected graph, every component `C` of `G \ {x, y}` (`x ≠ y`) contains a
neighbor of `y`. -/
theorem exists_adj_right_componentSet {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    ∃ w ∈ componentSet G x y C, G.Adj w y := by
  obtain ⟨w, hw, h⟩ :=
    exists_adj_left_componentSet h2 hxy.symm ((swapComponentIso G x y).connectedComponentEquiv C)
  rw [componentSet_swapComponentIso] at hw; exact ⟨w, hw, h.symm⟩

private def IsComponentWalk {V : Type*} (G : SimpleGraph V) (x y : V)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (p : G.Walk x y) : Prop :=
  p.IsPath ∧ 2 ≤ p.length ∧ ∀ w ∈ p.support, w ≠ x → w ≠ y → w ∈ componentSet G x y C

private lemma isComponentWalk_reverse_iff {V : Type*} {G : SimpleGraph V} {x y : V}
    {C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} {p : G.Walk x y} :
    IsComponentWalk G y x ((swapComponentIso G x y).connectedComponentEquiv C) p.reverse ↔
      IsComponentWalk G x y C p := by
  simp only [IsComponentWalk, Walk.isPath_reverse_iff, Walk.length_reverse, Walk.support_reverse,
    List.mem_reverse, componentSet_swapComponentIso]
  constructor <;> rintro ⟨hp, hl, hsupp⟩ <;> exact ⟨hp, hl, fun w hw h1 h2 ↦ hsupp w hw h2 h1⟩

private lemma exists_min_isComponentWalk {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    ∃ π : G.Walk x y, IsComponentWalk G x y C π ∧
      ∀ p : G.Walk x y, IsComponentWalk G x y C p → π.length ≤ p.length := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ p : G.Walk x y, p.length = n ∧ IsComponentWalk G x y C p
  have hP : ∃ n, P n := by
    obtain ⟨ux, hux_C, hux_adj⟩ := exists_adj_left_componentSet h2 hxy C
    obtain ⟨uy, huy_C, huy_adj⟩ := exists_adj_right_componentSet h2 hxy C
    obtain ⟨q_ind, hq_path⟩ := (connected_induce_componentSet G x y C).exists_isPath
      ⟨ux, hux_C⟩ ⟨uy, huy_C⟩
    let q_raw := q_ind.map (Embedding.induce (componentSet G x y C)).toHom
    have hq_raw : q_raw.IsPath := hq_path.map Subtype.coe_injective
    let q : G.Walk ux uy := q_raw.copy rfl rfl
    have hq_Gpath : q.IsPath := by
      simp only [q, Walk.isPath_def]; exact hq_raw.support_nodup
    have hq_mem : ∀ z ∈ q.support, z ∈ componentSet G x y C := fun z hz ↦ by
      obtain ⟨⟨z', hz'⟩, _, rfl⟩ := mem_support_map_induce q_ind rfl rfl hz; exact hz'
    have hxq : x ∉ q.support := fun hx ↦ notMem_componentSet_left G x y C (hq_mem x hx)
    have hyq : y ∉ q.support := fun hy ↦ notMem_componentSet_right G x y C (hq_mem y hy)
    let p : G.Walk x y := (Walk.cons hux_adj q).concat huy_adj
    refine ⟨p.length, p, rfl, ?_, by simp [p, Walk.length_concat], fun w hw hwx hwy ↦ ?_⟩
    · rw [Walk.isPath_concat, Walk.cons_isPath_iff]
      exact ⟨⟨hq_Gpath, hxq⟩, by simp [Walk.support_cons, hxy.symm, hyq]⟩
    · dsimp only [p] at hw
      rw [Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_cons,
        List.mem_singleton] at hw
      rcases hw with (rfl | hwq) | rfl
      · exact (hwx rfl).elim
      · exact hq_mem w hwq
      · exact (hwy rfl).elim
  obtain ⟨π, hlen, hπ⟩ := Nat.find_spec hP
  exact ⟨π, hπ, fun p hp ↦ hlen ▸ Nat.find_min' hP ⟨p, rfl, hp⟩⟩

private lemma two_le_length_bypass {V : Type*} {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    [DecidableEq V] (w : G.Walk x y) (hno : s(x, y) ∉ w.edges) : 2 ≤ w.bypass.length := by
  by_contra hlt
  have hne0 : w.bypass.length ≠ 0 := fun h0 ↦ hxy (Walk.length_eq_zero_iff.mp h0).eq
  have h1 : w.bypass.length = 1 := by omega
  cases hw' : w.bypass with
  | nil => simp [hw'] at h1
  | @cons _ z _ hadj rest =>
    rw [hw', Walk.length_cons] at h1
    cases (Walk.length_eq_zero_iff.mp (by omega : rest.length = 0))
    exact hno (w.edges_bypass_subset_edges (by simp [hw']))

private lemma le_length_of_walk_to_left {V : Type*} {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    {C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} {π : G.Walk x y}
    (hπ : IsComponentWalk G x y C π)
    (hmin : ∀ p : G.Walk x y, IsComponentWalk G x y C p → π.length ≤ p.length)
    {i : ℕ} (hi0 : 0 < i) (hil : i < π.length) (r : G.Walk (π.getVert i) x)
    (hry : y ∉ r.support) (hrC : ∀ z ∈ r.support, z ≠ x → z ∈ componentSet G x y C) :
    i ≤ r.length := by
  classical
  let w : G.Walk x y := r.reverse.append (π.drop i)
  have hx_not_drop : x ∉ (π.drop i).support := fun hx ↦ by
    have hxi : x ≠ π.getVert i := fun heq ↦ by
      have := hπ.1.getVert_injOn (Nat.zero_le _) hil.le (π.getVert_zero.trans heq); omega
    exact (π.append_take_drop_eq i ▸ hπ.1).ne_of_mem_support_of_append
      hxi (Walk.start_mem_support _) hx rfl
  have hno_xy : s(x, y) ∉ w.edges := by
    intro he; rw [Walk.edges_append, List.mem_append] at he
    rcases he with her | hed
    · have hyr := r.reverse.snd_mem_support_of_mem_edges her
      rw [Walk.support_reverse, List.mem_reverse] at hyr; exact hry hyr
    · exact hx_not_drop ((π.drop i).fst_mem_support_of_mem_edges hed)
  have hw'_comp : IsComponentWalk G x y C w.bypass := by
    refine ⟨w.bypass_isPath, two_le_length_bypass hxy w hno_xy, fun z hz hzx hzy ↦ ?_⟩
    have hzw := w.support_bypass_subset_support hz
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzw
    exact hzw.elim (fun h ↦ hrC z h hzx)
      (fun h ↦ hπ.2.2 z ((π.isSubwalk_drop i).support_subset h) hzx hzy)
  have hle := (hmin w.bypass hw'_comp).trans w.length_bypass_le_length
  have hwlen : w.length = r.length + (π.length - i) := by simp [w]
  omega

private lemma sub_length_le_of_walk_to_right {V : Type*} {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) {C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} {π : G.Walk x y}
    (hπ : IsComponentWalk G x y C π)
    (hmin : ∀ p : G.Walk x y, IsComponentWalk G x y C p → π.length ≤ p.length)
    {i : ℕ} (hi0 : 0 < i) (hil : i < π.length) (r : G.Walk (π.getVert i) y)
    (hrx : x ∉ r.support) (hrC : ∀ z ∈ r.support, z ≠ y → z ∈ componentSet G x y C) :
    π.length - i ≤ r.length := by
  let C' := (swapComponentIso G x y).connectedComponentEquiv C
  have hπ' : IsComponentWalk G y x C' π.reverse := isComponentWalk_reverse_iff.mpr hπ
  have hmin' : ∀ p : G.Walk y x, IsComponentWalk G y x C' p → π.reverse.length ≤ p.length :=
    fun p hp ↦ by
      have hp' : IsComponentWalk G x y C p.reverse := by
        simpa using isComponentWalk_reverse_iff.mp (by simpa [C'] using hp)
      simpa using hmin p.reverse hp'
  have hget : π.reverse.getVert (π.length - i) = π.getVert i := by
    rw [Walk.getVert_reverse, show π.length - (π.length - i) = i by omega]
  have hr' := le_length_of_walk_to_left hxy.symm hπ' hmin' (i := π.length - i) (by omega)
    (by simp; omega) (r.copy hget.symm rfl) (by simpa using hrx) fun z hz hzy ↦ by
      rw [Walk.support_copy] at hz; rw [componentSet_swapComponentIso]; exact hrC z hz hzy
  simpa using hr'

private lemma walk_first_cut_bounds {V : Type*} {G : SimpleGraph V} {x y v₀ v₁ : V} (hxy : x ≠ y)
    {C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} {π : G.Walk x y}
    (hπ : IsComponentWalk G x y C π)
    (hmin : ∀ p : G.Walk x y, IsComponentWalk G x y C p → π.length ≤ p.length)
    {i₀ : ℕ} (hi0 : 0 < i₀) (hil : i₀ < π.length) (hv₀ : v₀ = π.getVert i₀)
    (hv₀_C : v₀ ∈ componentSet G x y C) (r : G.Walk v₀ v₁) (hv₁_not_C : v₁ ∉ componentSet G x y C) :
    ∃ k ≤ r.length, r.getVert k ∈ ({x, y} : Set V) ∧
      (∀ t < k, r.getVert t ∉ ({x, y} : Set V)) ∧
      (r.getVert k = x → i₀ ≤ k) ∧ (r.getVert k = y → π.length - i₀ ≤ k) := by
  classical
  have hex : ∃ k, k ≤ r.length ∧ r.getVert k ∈ ({x, y} : Set V) := by
    obtain ⟨d, hd_darts, hd_fst, hd_snd⟩ :=
      r.exists_boundary_dart (componentSet G x y C) hv₀_C hv₁_not_C
    have hsnd : d.snd ∈ ({x, y} : Set V) := by
      rcases adj_mem_set_of_componentSet hd_fst d.adj with h | rfl | rfl
      · exact (hd_snd h).elim
      · simp
      · simp
    obtain ⟨k, hk_eq, hk_le⟩ :=
      Walk.mem_support_iff_exists_getVert.mp (r.dart_snd_mem_support_of_mem_darts hd_darts)
    exact ⟨k, hk_le, hk_eq ▸ hsnd⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk_min : ∀ t < k, r.getVert t ∉ ({x, y} : Set V) := fun t ht hmem ↦
    Nat.find_min hex ht ⟨by omega, hmem⟩
  have hk_mem : ∀ t < k, r.getVert t ∈ componentSet G x y C := fun t ht ↦ by
    induction t with
    | zero => simpa using hv₀_C
    | succ m ih =>
      have hnot := hk_min (m + 1) ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact mem_componentSet_of_adj (ih (by omega)) (r.adj_getVert_succ (by omega)) hnot.1 hnot.2
  let p := r.take k
  have hp_len : p.length = k := by dsimp [p]; rw [Walk.take_length, Nat.min_eq_left hk_spec.1]
  have hp_supp : ∀ z ∈ p.support, z = r.getVert k ∨ z ∈ componentSet G x y C := fun z hz ↦ by
    obtain ⟨t, rfl, htl⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rw [hp_len] at htl; rw [Walk.take_getVert r k t, Nat.min_eq_right htl]
    exact htl.lt_or_eq.elim (fun h ↦ .inr (hk_mem t h)) (fun h ↦ .inl (congrArg r.getVert h))
  refine ⟨k, hk_spec.1, hk_spec.2, hk_min, fun hx ↦ ?_, fun hy ↦ ?_⟩
  · have hy_not : y ∉ (p.copy hv₀ hx).support := by
      rw [Walk.support_copy]; intro hy'
      exact (hp_supp y hy').elim (fun h ↦ hxy (h.trans hx).symm)
        (notMem_componentSet_right G x y C)
    rw [← hp_len, ← Walk.length_copy p hv₀ hx]
    refine le_length_of_walk_to_left hxy hπ hmin hi0 hil (p.copy hv₀ hx) hy_not fun z hz hzx ↦ ?_
    rw [Walk.support_copy] at hz; exact (hp_supp z hz).elim (fun h ↦ (hzx (h.trans hx)).elim) id
  · have hx_not : x ∉ (p.copy hv₀ hy).support := by
      rw [Walk.support_copy]; intro hx'
      exact (hp_supp x hx').elim (fun h ↦ hxy (h.trans hy)) (notMem_componentSet_left G x y C)
    rw [← hp_len, ← Walk.length_copy p hv₀ hy]
    refine sub_length_le_of_walk_to_right hxy hπ hmin hi0 hil (p.copy hv₀ hy) hx_not
      fun z hz hzy ↦ ?_
    rw [Walk.support_copy] at hz; exact (hp_supp z hz).elim (fun h ↦ (hzy (h.trans hy)).elim) id

private lemma two_components_contradiction_pair {V : Type*} {G : SimpleGraph V}
    (hgeo : G.IsGeodetic) {x y : V} (hxy : x ≠ y)
    {Cₐ C_b : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hCab : Cₐ ≠ C_b)
    {πₐ π_b : G.Walk x y} (hπₐ : IsComponentWalk G x y Cₐ πₐ)
    (hminₐ : ∀ p : G.Walk x y, IsComponentWalk G x y Cₐ p → πₐ.length ≤ p.length)
    (hπ_b : IsComponentWalk G x y C_b π_b)
    (hmin_b : ∀ p : G.Walk x y, IsComponentWalk G x y C_b p → π_b.length ≤ p.length)
    (hlen_le : πₐ.length ≤ π_b.length) (hpar : πₐ.length % 2 = π_b.length % 2) : False := by
  classical
  let ℓ := G.dist x y
  have hℓ_pos : 1 ≤ ℓ := hgeo.connected.pos_dist_of_ne hxy
  have hℓ_le_a : ℓ ≤ πₐ.length := G.dist_le πₐ
  let L₀ : ℕ := (πₐ.length + π_b.length) / 2; let i₀ : ℕ := πₐ.length / 2; let j₀ : ℕ := L₀ - i₀
  have ha2 : 2 ≤ πₐ.length := hπₐ.2.1
  have hb2 : 2 ≤ π_b.length := hπ_b.2.1
  have hi0 : 0 < i₀ := by omega
  have hia : i₀ < πₐ.length := by omega
  have hj0 : 0 < j₀ := by omega
  have hjb : j₀ < π_b.length := by omega
  have hsum_L₀ : i₀ + j₀ = L₀ := by omega
  have hsum_sub : (πₐ.length - i₀) + (π_b.length - j₀) = L₀ := by omega
  let v₀ := πₐ.getVert i₀
  let v₁ := π_b.getVert j₀
  have hv₀_ne : v₀ ≠ x ∧ v₀ ≠ y := ⟨fun h ↦ by
    have := hπₐ.1.getVert_injOn (Nat.zero_le _) hia.le (πₐ.getVert_zero.trans h.symm); omega,
    fun h ↦ by
      have := hπₐ.1.getVert_injOn hia.le (le_rfl : πₐ.length ≤ πₐ.length)
        (h.trans πₐ.getVert_length.symm); omega⟩
  have hv₁_ne : v₁ ≠ x ∧ v₁ ≠ y := ⟨fun h ↦ by
    have := hπ_b.1.getVert_injOn (Nat.zero_le _) hjb.le (π_b.getVert_zero.trans h.symm); omega,
    fun h ↦ by
      have := hπ_b.1.getVert_injOn hjb.le (le_rfl : π_b.length ≤ π_b.length)
        (h.trans π_b.getVert_length.symm); omega⟩
  have hv₀_Ca : v₀ ∈ componentSet G x y Cₐ :=
    hπₐ.2.2 v₀ (πₐ.getVert_mem_support i₀) hv₀_ne.1 hv₀_ne.2
  have hv₁_Cb : v₁ ∈ componentSet G x y C_b :=
    hπ_b.2.2 v₁ (π_b.getVert_mem_support j₀) hv₁_ne.1 hv₁_ne.2
  let r := hgeo.connected.geodesicWalk v₀ v₁
  have hr_len : r.length = G.dist v₀ v₁ := hgeo.connected.geodesicWalk_length v₀ v₁
  obtain ⟨k₁, _, hk₁_in, _, hk₁_x, hk₁_y⟩ := walk_first_cut_bounds hxy hπₐ hminₐ hi0 hia rfl hv₀_Ca
    r (Set.disjoint_right.mp (componentSet_disjoint hCab) hv₁_Cb)
  obtain ⟨m₁, _, hm₁_in, hm₁_min, hm₁_x, hm₁_y⟩ := walk_first_cut_bounds hxy hπ_b hmin_b hj0 hjb rfl
    hv₁_Cb r.reverse (Set.disjoint_left.mp (componentSet_disjoint hCab) hv₀_Ca)
  have hkm_le : k₁ + m₁ ≤ r.length := by
    by_contra hlt; refine hm₁_min (r.length - k₁) (by omega) ?_
    rw [Walk.getVert_reverse, show r.length - (r.length - k₁) = k₁ by omega]; exact hk₁_in
  have hL₀_le_dist : L₀ ≤ G.dist v₀ v₁ := by
    rw [← hr_len]
    let mid : G.Walk (r.getVert k₁) (r.reverse.getVert m₁) :=
      ((r.drop k₁).take (r.length - m₁ - k₁)).copy rfl (by
        rw [Walk.drop_getVert, show k₁ + (r.length - m₁ - k₁) = r.length - m₁ by omega,
          ← Walk.getVert_reverse])
    have hmid_len : mid.length = r.length - m₁ - k₁ := by
      simp only [mid, Walk.length_copy, Walk.take_length, Walk.drop_length]; omega
    have hdist_mid : G.dist (r.getVert k₁) (r.reverse.getVert m₁) ≤ r.length - m₁ - k₁ :=
      hmid_len ▸ G.dist_le mid
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk₁_in hm₁_in
    rcases hk₁_in with hk₁x | hk₁y <;> rcases hm₁_in with hm₁x | hm₁y
    · have h1 := hk₁_x hk₁x; have h2 := hm₁_x hm₁x; omega
    · have h1 := hk₁_x hk₁x; have h2 := hm₁_y hm₁y
      rw [hk₁x, hm₁y] at hdist_mid; change ℓ ≤ r.length - m₁ - k₁ at hdist_mid; omega
    · have h1 := hk₁_y hk₁y; have h2 := hm₁_x hm₁x
      rw [hk₁y, hm₁x, SimpleGraph.dist_comm (u := y) (v := x)] at hdist_mid
      change ℓ ≤ r.length - m₁ - k₁ at hdist_mid; omega
    · have h1 := hk₁_y hk₁y; have h2 := hm₁_y hm₁y; omega
  let w_x : G.Walk v₀ v₁ := (πₐ.take i₀).reverse.append (π_b.take j₀)
  let w_y : G.Walk v₀ v₁ := (πₐ.drop i₀).append (π_b.drop j₀).reverse
  have hwx_len : w_x.length = L₀ := by
    simp [w_x, Walk.take_length, Nat.min_eq_left hia.le, Nat.min_eq_left hjb.le, hsum_L₀]
  have hwy_len : w_y.length = L₀ := by simp [w_y, hsum_sub]
  have hwx_geo : w_x.IsGeodesic := by
    rw [Walk.isGeodesic_iff, hwx_len]; exact le_antisymm hL₀_le_dist (hwx_len ▸ G.dist_le w_x)
  have hwy_geo : w_y.IsGeodesic := by
    rw [Walk.isGeodesic_iff, hwy_len]; exact le_antisymm hL₀_le_dist (hwy_len ▸ G.dist_le w_y)
  have hy_in_wx : y ∈ w_x.support := (IsGeodetic.eq_of_isGeodesic hgeo hwx_geo hwy_geo) ▸
    (Walk.mem_support_append_iff _ _).mpr (.inl (Walk.end_mem_support _))
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy_in_wx
  rcases hy_in_wx with hy_a | hy_b
  · exact (πₐ.append_take_drop_eq i₀ ▸ hπₐ.1).ne_of_mem_support_of_append
      (Ne.symm hv₀_ne.2) hy_a (Walk.end_mem_support _) rfl
  · exact (π_b.append_take_drop_eq j₀ ▸ hπ_b.1).ne_of_mem_support_of_append
      (Ne.symm hv₁_ne.2) hy_b (Walk.end_mem_support _) rfl

private lemma not_three_components {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic) {x y : V} (hxy : x ≠ y)
    {C₁ C₂ C₃ : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃) : False := by
  obtain ⟨π₁, hπ₁, hmin₁⟩ := exists_min_isComponentWalk h2 hxy C₁
  obtain ⟨π₂, hπ₂, hmin₂⟩ := exists_min_isComponentWalk h2 hxy C₂
  obtain ⟨π₃, hπ₃, hmin₃⟩ := exists_min_isComponentWalk h2 hxy C₃
  have hcase {Ca Cb : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hCab : Ca ≠ Cb)
      {pa pb : G.Walk x y} (hpa : IsComponentWalk G x y Ca pa)
      (hmina : ∀ p : G.Walk x y, IsComponentWalk G x y Ca p → pa.length ≤ p.length)
      (hpb : IsComponentWalk G x y Cb pb)
      (hminb : ∀ p : G.Walk x y, IsComponentWalk G x y Cb p → pb.length ≤ p.length)
      (hpar : pa.length % 2 = pb.length % 2) : False :=
    (le_total pa.length pb.length).elim
      (fun h ↦ two_components_contradiction_pair hgeo hxy hCab hpa hmina hpb hminb h hpar)
      (fun h ↦ two_components_contradiction_pair hgeo hxy hCab.symm hpb hminb hpa hmina h hpar.symm)
  by_cases h12p : π₁.length % 2 = π₂.length % 2; · exact hcase h12 hπ₁ hmin₁ hπ₂ hmin₂ h12p
  by_cases h13p : π₁.length % 2 = π₃.length % 2; · exact hcase h13 hπ₁ hmin₁ hπ₃ hmin₃ h13p
  exact hcase h23 hπ₂ hmin₂ hπ₃ hmin₃ (by omega)

/-- At any 2-vertex-cut `{x, y}` (`x ≠ y`) of a 2-vertex-connected geodetic graph, the induced
graph `G.induce ({x, y}ᶜ)` has two distinct components `C₁ ≠ C₂` covering all components. -/
theorem exists_two_components {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic) {x y : V} (hxy : x ≠ y)
    (hcut : ¬ (G.induce ({x, y}ᶜ : Set V)).Preconnected) :
    ∃ C₁ C₂ : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent,
      C₁ ≠ C₂ ∧ ∀ C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent, C = C₁ ∨ C = C₂ := by
  classical
  have hnot : ¬ Subsingleton (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent := by
    rwa [subsingleton_connectedComponent_iff]
  rw [not_subsingleton_iff_nontrivial] at hnot
  obtain ⟨C₁, C₂, h12⟩ := hnot
  refine ⟨C₁, C₂, h12, fun C ↦ ?_⟩
  by_contra! hne; exact not_three_components h2 hgeo hxy h12 hne.1.symm hne.2.symm

private noncomputable def twoComponentEquivBool {V : Type*} {G : SimpleGraph V} {x y : V}
    {C₁ C₂ : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (h12 : C₁ ≠ C₂)
    (hall : ∀ C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent, C = C₁ ∨ C = C₂) :
    (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent ≃ Bool := by
  classical
  refine
    { toFun := fun C ↦ decide (C = C₁)
      invFun := fun b ↦ if b then C₁ else C₂
      left_inv := ?_
      right_inv := ?_ }
  · intro C; rcases hall C with rfl | rfl <;> simp [h12.symm]
  · intro b; cases b <;> simp [h12.symm]

/-- Any 2-vertex-cut `{x, y}` (`x ≠ y`) in a 2-vertex-connected geodetic graph leaves exactly two
connected components in `G.induce ({x, y}ᶜ)`. -/
theorem two_components {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic) {x y : V} (hxy : x ≠ y)
    (hcut : ¬ (G.induce ({x, y}ᶜ : Set V)).Preconnected) :
    Nat.card (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent = 2 := by
  obtain ⟨C₁, C₂, h12, hall⟩ := exists_two_components h2 hgeo hxy hcut
  rw [Nat.card_congr (twoComponentEquivBool h12 hall), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Extended-natural cardinality form of `two_components`. -/
theorem two_components_encard {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic) {x y : V} (hxy : x ≠ y)
    (hcut : ¬ (G.induce ({x, y}ᶜ : Set V)).Preconnected) :
    ENat.card (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent = 2 := by
  obtain ⟨C₁, C₂, h12, hall⟩ := exists_two_components h2 hgeo hxy hcut
  rw [ENat.card_congr (twoComponentEquivBool h12 hall), ENat.card_eq_coe_fintype_card,
    Fintype.card_bool]; norm_num

end TwoComponents

end Papers.arxiv_2208_06324

end
