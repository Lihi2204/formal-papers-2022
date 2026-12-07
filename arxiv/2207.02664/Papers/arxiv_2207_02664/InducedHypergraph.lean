module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v2),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_02664.HypergraphCyclomatic

import Mathlib.Tactic.Linarith

/-!
# Induced, Strict, and Edge-Restricted Signed Hypergraphs and Sharp Proposition 5.3(ii)

This module formalizes induced signed hypergraphs `induceSub` (Definition 2.3), strict
subhypergraphs `strictSub`, edge restrictions `restrictEdges`, their agreement on `2`-uniform
signed hypergraphs, and the sharp `2`-uniform repair `l(H \ {y}) = l(H[V \ Y]) = l(H)` of
Proposition 5.3(ii) of Zhang–Hou (`arXiv:2207.02664v2`).

## Main declarations

- `SignedHypergraph.induceSub`, `SignedHypergraph.strictSub`, `SignedHypergraph.restrictEdges`:
  induced, strict, and edge-restricted signed hypergraphs, with `2`-uniform agreement.
- `SignedHypergraph.twoUniform_deleteVertexEdges_cyclomaticNum_eq`,
  `SignedHypergraph.twoUniform_induceSub_erase_cyclomaticNum_eq`,
  `SignedHypergraph.isTreeLikeVertex_strictSub`,
  `SignedHypergraph.twoUniform_strictSub_sdiff_cyclomaticNum_eq`,
  `SignedHypergraph.twoUniform_induceSub_sdiff_cyclomaticNum_eq`: sharp `2`-uniform repair of
  Proposition 5.3(ii) and iterated tree-like preservation (Proposition 5.3(i)).

## Source correspondence

- `111.tex` (`arXiv:2207.02664v2`):
  - Definition 2.3: `SignedHypergraph.induceSub`.
  - Proposition 5.3:
    `SignedHypergraph.twoUniform_deleteVertexEdges_cyclomaticNum_eq`,
    `SignedHypergraph.twoUniform_induceSub_erase_cyclomaticNum_eq`,
    `SignedHypergraph.isTreeLikeVertex_strictSub`,
    `SignedHypergraph.twoUniform_strictSub_sdiff_cyclomaticNum_eq`,
    `SignedHypergraph.twoUniform_induceSub_sdiff_cyclomaticNum_eq`.

## Formalization Notes

Proposition 5.3(ii) claims `l(H') = l(H) + ∑_{y ∈ Y} d_y` when deleting tree-like vertices `Y`;
on `2`-uniform signed hypergraphs, deleting tree-like vertices preserves the cyclomatic number
(`l(H[V \ Y]) = l(H)`), matching the `P₃` counterexample `cyclomaticNum_induceCompl_counterexample`
in `HypergraphCyclomatic.lean`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset

namespace SignedHypergraph

/-! ### 1. Induced, Strict, and Edge-Restricted Signed Hypergraphs -/

section SubHelpers

private lemma image_val_subtype_eq {V : Type*} [DecidableEq V] {p : V → Prop}
    [DecidablePred p] {e : Finset V} (hp : ∀ x ∈ e, p x) :
    (e.subtype p).image Subtype.val = e := by
  ext z
  simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hp z hz, hz⟩⟩

private lemma subtype_image_val_eq {V : Type*} [DecidableEq V] {p : V → Prop}
    [DecidablePred p] (e' : Finset {v : V // p v}) :
    (e'.image Subtype.val).subtype p = e' := by
  ext ⟨x, hx⟩; simp [hx]

private lemma induceEdges_mem_subset {V : Type*} [DecidableEq V] {Γ : SignedHypergraph V}
    {A e : Finset V} (he : e ∈ Γ.induceEdges A) : e ⊆ A := by
  rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he
  obtain ⟨⟨_, -, rfl⟩, -⟩ := he; exact Finset.inter_subset_right

private lemma componentCount_eq_of_hypergraph_iso {V₁ V₂ : Type*}
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂) :
    H₁.componentCount = H₂.componentCount := by
  have hmap : ∀ u (hu : u ∈ H₁.vertexSet),
      φ.mapSet (H₁.componentOf u) = H₂.componentOf (φ.toEquiv ⟨u, hu⟩).1 := fun u hu ↦ by
    ext w; simp only [φ.mem_mapSet_iff, Hypergraph.mem_componentOf_iff]
    exact ⟨fun ⟨hw, hr⟩ ↦ by simpa using (φ.vertReachable_iff (u := ⟨u, hu⟩)
        (v := φ.toEquiv.symm ⟨w, hw⟩)).mpr hr,
      fun hr ↦ ⟨hr.2.1, (φ.vertReachable_iff (u := ⟨u, hu⟩)
        (v := φ.toEquiv.symm ⟨w, hr.2.1⟩)).mp (by simpa using hr)⟩⟩
  have himg : φ.mapSet '' H₁.components = H₂.components := by
    ext D; simp only [Set.mem_image, Hypergraph.mem_components_iff]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨_, (φ.toEquiv ⟨u, hu⟩).2, (hmap u hu).symm⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨H₁.componentOf (φ.toEquiv.symm ⟨w, hw⟩).1,
        ⟨_, (φ.toEquiv.symm ⟨w, hw⟩).2, rfl⟩, ?_⟩
      simpa using hmap _ (φ.toEquiv.symm ⟨w, hw⟩).2
  have hinj : Set.InjOn φ.mapSet H₁.components := fun _ hC₁ _ hC₂ h ↦ by
    rw [← φ.symm_mapSet_mapSet (H₁.subset_vertexSet_of_mem_components hC₁), h,
      φ.symm_mapSet_mapSet (H₁.subset_vertexSet_of_mem_components hC₂)]
  rw [Hypergraph.componentCount_def, Hypergraph.componentCount_def, ← himg, hinj.ncard_image]

private lemma vertReachable_iff_of_adj_ne {V : Type*} {H₁ H₂ : Hypergraph V}
    (hV : H₁.vertexSet = H₂.vertexSet)
    (hadj : ∀ {a b : V}, a ≠ b → (H₁.Adj a b ↔ H₂.Adj a b)) {u v : V} :
    H₁.VertReachable u v ↔ H₂.VertReachable u v := by
  have go : ∀ {G₁ G₂ : Hypergraph V}, G₁.vertexSet = G₂.vertexSet →
      (∀ {a b : V}, a ≠ b → G₁.Adj a b → G₂.Adj a b) →
      ∀ {a b : V}, G₁.VertReachable a b → G₂.VertReachable a b := by
    rintro G₁ G₂ hVG hAG a b ⟨ha, hb, hrel⟩
    refine ⟨hVG ▸ ha, hVG ▸ hb, ?_⟩
    clear hb
    induction hrel with
    | refl => exact .refl
    | @tail x y _ h ih =>
      exact (eq_or_ne x y).elim (fun hxy ↦ hxy ▸ ih) fun hxy ↦ ih.tail (hAG hxy h)
  exact ⟨go hV fun hxy h ↦ (hadj hxy).mp h, go hV.symm fun hxy h ↦ (hadj hxy).mpr h⟩

private lemma componentCount_eq_of_vertReachable_iff {V : Type*} {H₁ H₂ : Hypergraph V}
    (hV : H₁.vertexSet = H₂.vertexSet)
    (hreach : ∀ u v : V, H₁.VertReachable u v ↔ H₂.VertReachable u v) :
    H₁.componentCount = H₂.componentCount := by
  have hcomps : H₁.components = H₂.components := by
    ext C; simp only [Hypergraph.mem_components_iff, hV]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have hc : H₁.componentOf u = H₂.componentOf u := by
      ext w; simp only [Hypergraph.mem_componentOf_iff]; exact hreach u w
    rw [hc]
  rw [Hypergraph.componentCount_def, Hypergraph.componentCount_def, hcomps]

end SubHelpers

section InducedAndStrict

variable {V : Type*} [DecidableEq V]

/-- The induced signed hypergraph `Γ[A]` on `{v : V // v ∈ A}` (Definition 2.3), whose hyperedges
correspond bijectively to `Γ.induceEdges A`. -/
noncomputable def induceSub (Γ : SignedHypergraph V) (A : Finset V) :
    SignedHypergraph {v : V // v ∈ A} := by
  classical
  let E' : Finset (Finset {v : V // v ∈ A}) := (Γ.induceEdges A).image (Finset.subtype (· ∈ A))
  have hex : ∀ e' ∈ E', ∃ e₀ ∈ Γ.edges, e₀ ∩ A = e'.image Subtype.val := by
    intro e' he'; obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he'
    have hsub := induceEdges_mem_subset he₁
    rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he₁
    obtain ⟨⟨e₀, he₀, he₀A⟩, -⟩ := he₁
    exact ⟨e₀, he₀, he₀A.trans (image_val_subtype_eq hsub).symm⟩
  exact
    { edges := E'
      incidenceSign := fun x e' ↦ if h : e' ∈ E' ∧ x ∈ e' then
        if e'.image Subtype.val ∈ Γ.edges then Γ.incidenceSign x.1 (e'.image Subtype.val)
        else Γ.incidenceSign x.1 (hex e' h.1).choose else 0
      incidenceSign_mem := fun e' he' x hx ↦ by
        simp only [he', hx, and_self, ↓reduceDIte]
        split_ifs with he0
        · exact Γ.incidenceSign_mem he0 (Finset.mem_image_of_mem _ hx)
        · have him : x.1 ∈ e'.image Subtype.val := Finset.mem_image_of_mem _ hx
          rw [← (hex e' he').choose_spec.2] at him
          exact Γ.incidenceSign_mem (hex e' he').choose_spec.1 (Finset.mem_inter.mp him).1
      incidenceSign_eq_zero_of_notMem := fun _ _ h ↦ by simp only [h, ↓reduceDIte] }

lemma induceSub_edges_def (Γ : SignedHypergraph V) (A : Finset V) :
    (Γ.induceSub A).edges = (Γ.induceEdges A).image (Finset.subtype (· ∈ A)) := by rfl

@[simp]
theorem mem_induceSub_edges_iff (Γ : SignedHypergraph V) (A : Finset V)
    {e' : Finset {v : V // v ∈ A}} :
    e' ∈ (Γ.induceSub A).edges ↔ e'.image Subtype.val ∈ Γ.induceEdges A := by
  rw [induceSub_edges_def, Finset.mem_image]
  exact ⟨fun ⟨_, he, h⟩ ↦ by rwa [← h, image_val_subtype_eq (induceEdges_mem_subset he)],
    fun him ↦ ⟨e'.image Subtype.val, him, subtype_image_val_eq e'⟩⟩

theorem induceSub_edges_image_val (Γ : SignedHypergraph V) (A : Finset V) :
    (Γ.induceSub A).edges.image (Finset.image Subtype.val) = Γ.induceEdges A := by
  ext e; simp only [Finset.mem_image, mem_induceSub_edges_iff]
  exact ⟨fun ⟨_, he', h⟩ ↦ h ▸ he', fun he ↦ ⟨e.subtype (· ∈ A),
    by rwa [image_val_subtype_eq (induceEdges_mem_subset he)],
    image_val_subtype_eq (induceEdges_mem_subset he)⟩⟩

theorem induceSub_incidenceSign_of_mem_edges (Γ : SignedHypergraph V) (A : Finset V)
    {e' : Finset {v : V // v ∈ A}} (he' : e' ∈ (Γ.induceSub A).edges)
    (he0 : e'.image Subtype.val ∈ Γ.edges) {x : {v : V // v ∈ A}} (hx : x ∈ e') :
    (Γ.induceSub A).incidenceSign x e' = Γ.incidenceSign x.1 (e'.image Subtype.val) := by
  change (if _ : e' ∈ (Γ.induceSub A).edges ∧ x ∈ e' then
    if e'.image Subtype.val ∈ Γ.edges then Γ.incidenceSign x.1 (e'.image Subtype.val)
    else _ else 0) = _
  simp only [he', hx, and_self, ↓reduceDIte, he0, ↓reduceIte]

theorem induceSub_edgeSign_of_mem_edges (Γ : SignedHypergraph V) (A : Finset V)
    {e' : Finset {v : V // v ∈ A}} (he' : e' ∈ (Γ.induceSub A).edges)
    (he0 : e'.image Subtype.val ∈ Γ.edges) :
    (Γ.induceSub A).edgeSign e' = Γ.edgeSign (e'.image Subtype.val) := by
  classical
  rw [edgeSign_def, edgeSign_def, ite_eq_left_iff.mpr (fun h ↦ (h he').elim),
    ite_eq_left_iff.mpr (fun h ↦ (h he0).elim),
    Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  congr 1; exact Finset.prod_congr rfl fun x hx ↦
    congrArg Int.cast (Γ.induceSub_incidenceSign_of_mem_edges A he' he0 hx)

/-- Hypergraph isomorphism between `(Γ.induceSub A).toHypergraph` and `Γ.induceHypergraph A`. -/
noncomputable def induceSubIsoInduceHypergraph (Γ : SignedHypergraph V) (A : Finset V) :
    (Γ.induceSub A).toHypergraph.Iso (Γ.induceHypergraph A) :=
  Hypergraph.Iso.ofBijectiveEdges
    { toFun := fun v ↦ ⟨v.1.1, v.1.2⟩, invFun := fun v ↦ ⟨⟨v.1, v.2⟩, Set.mem_univ _⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    (fun _ h ↦ by
      obtain ⟨e', he', rfl⟩ := h
      refine ⟨e'.image Subtype.val, (mem_induceSub_edges_iff Γ A).mp he', ?_⟩
      ext w
      rw [Finset.mem_coe, Finset.mem_image, Hypergraph.mem_mapSet_iff]
      constructor
      · rintro ⟨a, hae, rfl⟩
        exact ⟨⟨a, by simp [toHypergraph_vertexSet]⟩, hae, rfl⟩
      · rintro ⟨⟨a, _⟩, hae, h⟩
        exact ⟨a, Finset.mem_coe.mp hae, h⟩)
    (fun _ h ↦ by
      obtain ⟨e, he, rfl⟩ := h
      refine ⟨e.subtype (· ∈ A), (mem_induceSub_edges_iff Γ A).mpr
        (by rwa [image_val_subtype_eq (induceEdges_mem_subset he)]), ?_⟩
      ext w
      rw [Finset.mem_coe, Finset.mem_subtype, Hypergraph.mem_mapSet_iff]
      constructor
      · intro hw
        exact ⟨⟨w.1, induceEdges_mem_subset he hw⟩, hw, rfl⟩
      · rintro ⟨⟨a, _⟩, hae, h⟩
        rw [Finset.mem_coe] at hae
        exact (congrArg Subtype.val h) ▸ hae)

theorem induceSub_vertReachable_iff (Γ : SignedHypergraph V) (A : Finset V)
    {u v : {v : V // v ∈ A}} :
    (Γ.induceSub A).toHypergraph.VertReachable u v ↔
      (Γ.induceHypergraph A).VertReachable u.1 v.1 := by
  let φ := Γ.induceSubIsoInduceHypergraph A
  exact (φ.vertReachable_iff (u := ⟨u, by simp [toHypergraph_vertexSet]⟩)
    (v := ⟨v, by simp [toHypergraph_vertexSet]⟩)).symm

theorem induceSub_componentCount_eq (Γ : SignedHypergraph V) (A : Finset V) :
    (Γ.induceSub A).componentCount = (Γ.induceHypergraph A).componentCount :=
  componentCount_eq_of_hypergraph_iso (Γ.induceSubIsoInduceHypergraph A)

/-- Strict induced subhypergraph keeping only hyperedges `e ∈ Γ.edges` contained in `A`. -/
noncomputable def strictSub (Γ : SignedHypergraph V) (A : Finset V) :
    SignedHypergraph {v : V // v ∈ A} := by
  classical
  let E' : Finset (Finset {v : V // v ∈ A}) :=
    (Γ.edges.filter (· ⊆ A)).image (Finset.subtype (· ∈ A))
  exact
    { edges := E'
      incidenceSign := fun x e' ↦
        if e' ∈ E' ∧ x ∈ e' then Γ.incidenceSign x.1 (e'.image Subtype.val) else 0
      incidenceSign_mem := fun e' he' x hx ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨he', hx⟩).elim)]
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he'
        rw [Finset.mem_filter] at he₀; rw [image_val_subtype_eq he₀.2]
        exact Γ.incidenceSign_mem he₀.1 (by simpa [Finset.mem_subtype] using hx)
      incidenceSign_eq_zero_of_notMem := fun _ _ h ↦
        ite_eq_right_iff.mpr (fun h' ↦ (h h').elim) }

lemma strictSub_edges_def (Γ : SignedHypergraph V) (A : Finset V) :
    (Γ.strictSub A).edges = (Γ.edges.filter (· ⊆ A)).image (Finset.subtype (· ∈ A)) := by rfl

@[simp]
theorem mem_strictSub_edges_iff (Γ : SignedHypergraph V) (A : Finset V)
    {e' : Finset {v : V // v ∈ A}} :
    e' ∈ (Γ.strictSub A).edges ↔ e'.image Subtype.val ∈ Γ.edges := by
  rw [strictSub_edges_def, Finset.mem_image]
  exact ⟨fun ⟨_, he, h⟩ ↦ by
      rw [Finset.mem_filter] at he; rw [← h, image_val_subtype_eq he.2]; exact he.1,
    fun him ↦ ⟨e'.image Subtype.val, Finset.mem_filter.mpr ⟨him, fun z hz ↦ by
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hz; exact w.2⟩, subtype_image_val_eq e'⟩⟩

theorem strictSub_incidenceSign_of_mem (Γ : SignedHypergraph V) (A : Finset V)
    {e' : Finset {v : V // v ∈ A}} (he' : e' ∈ (Γ.strictSub A).edges)
    {x : {v : V // v ∈ A}} (hx : x ∈ e') :
    (Γ.strictSub A).incidenceSign x e' = Γ.incidenceSign x.1 (e'.image Subtype.val) := by
  change (if e' ∈ (Γ.strictSub A).edges ∧ x ∈ e' then
    Γ.incidenceSign x.1 (e'.image Subtype.val) else 0) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨he', hx⟩).elim)]

theorem strictSub_edgeSign (Γ : SignedHypergraph V) (A : Finset V)
    (e' : Finset {v : V // v ∈ A}) :
    (Γ.strictSub A).edgeSign e' =
      if e' ∈ (Γ.strictSub A).edges then Γ.edgeSign (e'.image Subtype.val) else 0 := by
  classical
  by_cases he' : e' ∈ (Γ.strictSub A).edges
  · have he0 : e'.image Subtype.val ∈ Γ.edges := (mem_strictSub_edges_iff Γ A).mp he'
    rw [ite_eq_left_iff.mpr (fun h ↦ (h he').elim), edgeSign_def, edgeSign_def,
      ite_eq_left_iff.mpr (fun h ↦ (h he').elim), ite_eq_left_iff.mpr (fun h ↦ (h he0).elim),
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    congr 1; exact Finset.prod_congr rfl fun x hx ↦
      congrArg Int.cast (Γ.strictSub_incidenceSign_of_mem A he' hx)
  · rw [ite_eq_right_iff.mpr (fun h ↦ (he' h).elim), edgeSign_of_notMem _ he']

/-- Spanning edge-restricted signed hypergraph `(V, Γ.edges ∩ E')` inheriting `Γ`'s incidence
signs on `Γ.edges ∩ E'`. -/
noncomputable def restrictEdges (Γ : SignedHypergraph V) (E' : Finset (Finset V)) :
    SignedHypergraph V where
  edges := Γ.edges ∩ E'
  incidenceSign v e := if e ∈ Γ.edges ∩ E' then Γ.incidenceSign v e else 0
  incidenceSign_mem := fun _ he _ hv ↦ by
    rw [ite_eq_left_iff.mpr (fun h ↦ (h he).elim)]
    exact Γ.incidenceSign_mem (Finset.mem_inter.mp he).1 hv
  incidenceSign_eq_zero_of_notMem := fun e _ h ↦ by
    by_cases he : e ∈ Γ.edges ∩ E'
    · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' he).elim)]
      exact Γ.incidenceSign_eq_zero_of_notMem fun h' ↦ h ⟨he, h'.2⟩
    · exact ite_eq_right_iff.mpr (fun h' ↦ (he h').elim)

lemma restrictEdges_edges_def (Γ : SignedHypergraph V) (E' : Finset (Finset V)) :
    (Γ.restrictEdges E').edges = Γ.edges ∩ E' := by rfl

@[simp]
theorem mem_restrictEdges_edges_iff (Γ : SignedHypergraph V) (E' : Finset (Finset V))
    {e : Finset V} : e ∈ (Γ.restrictEdges E').edges ↔ e ∈ Γ.edges ∧ e ∈ E' := by
  rw [restrictEdges_edges_def, Finset.mem_inter]

theorem restrictEdges_incidenceSign_of_mem (Γ : SignedHypergraph V) (E' : Finset (Finset V))
    {e : Finset V} (he : e ∈ (Γ.restrictEdges E').edges) (v : V) :
    (Γ.restrictEdges E').incidenceSign v e = Γ.incidenceSign v e := by
  have he' : e ∈ Γ.edges ∩ E' := Finset.mem_inter.mpr ((mem_restrictEdges_edges_iff Γ E').mp he)
  change (if e ∈ Γ.edges ∩ E' then Γ.incidenceSign v e else 0) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ (h he').elim)]

theorem restrictEdges_edgeSign_of_mem (Γ : SignedHypergraph V) (E' : Finset (Finset V))
    {e : Finset V} (he : e ∈ (Γ.restrictEdges E').edges) :
    (Γ.restrictEdges E').edgeSign e = Γ.edgeSign e := by
  classical
  have heΓ : e ∈ Γ.edges := ((mem_restrictEdges_edges_iff Γ E').mp he).1
  rw [edgeSign_def, edgeSign_def, ite_eq_left_iff.mpr (fun h ↦ (h he).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h heΓ).elim)]
  congr 1; exact Finset.prod_congr rfl fun v _ ↦
    congrArg Int.cast (Γ.restrictEdges_incidenceSign_of_mem E' he v)

theorem twoUniform_induceSub_edges_mem_strictSub_iff (Γ : SignedHypergraph V)
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) (A : Finset V) {e' : Finset {v : V // v ∈ A}} :
    (e' ∈ (Γ.induceSub A).edges ∧ e'.card = 2) ↔ e' ∈ (Γ.strictSub A).edges := by
  rw [mem_induceSub_edges_iff, mem_strictSub_edges_iff]
  constructor
  · rintro ⟨he, hc⟩
    rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he
    obtain ⟨⟨f, hf, hfe⟩, -⟩ := he
    have hc_img : (e'.image Subtype.val).card = 2 := by
      rwa [Finset.card_image_of_injective _ Subtype.val_injective]
    have hsub : f ∩ A = f :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hfe, hc_img, h2 f hf])
    rwa [← hfe, hsub]
  · intro he
    have hc : e'.card = 2 := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]; exact h2 _ he
    refine ⟨?_, hc⟩
    rw [induceEdges_def, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨e'.image Subtype.val, he, ?_⟩, ?_⟩
    · ext z; simp only [Finset.mem_inter, Finset.mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.1⟩⟩
    · rw [← Finset.card_pos, Finset.card_image_of_injective _ Subtype.val_injective, hc]; decide

theorem twoUniform_induceSub_sum_card_sub_one (Γ : SignedHypergraph V)
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) (A : Finset V) :
    ∑ e' ∈ (Γ.induceSub A).edges, ((e'.card : ℤ) - 1) =
      ∑ e' ∈ (Γ.strictSub A).edges, ((e'.card : ℤ) - 1) := by
  classical
  have hsub : (Γ.strictSub A).edges ⊆ (Γ.induceSub A).edges := fun e' he' ↦
    ((Γ.twoUniform_induceSub_edges_mem_strictSub_iff h2 A).mpr he').1
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∑ e' ∈ (Γ.induceSub A).edges \ (Γ.strictSub A).edges, ((e'.card : ℤ) - 1) = 0 := by
    refine Finset.sum_eq_zero fun e' he' ↦ ?_
    rw [Finset.mem_sdiff] at he'
    have him := (Γ.mem_induceSub_edges_iff A).mp he'.1
    rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at him
    obtain ⟨⟨f, hf, hfe⟩, hne⟩ := him
    have hge1 : 1 ≤ e'.card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]; exact hne.card_pos
    have hle2 : e'.card ≤ 2 := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, ← hfe, ← h2 f hf]
      exact Finset.card_le_card Finset.inter_subset_left
    have hne2 : e'.card ≠ 2 := fun h ↦
      he'.2 ((Γ.twoUniform_induceSub_edges_mem_strictSub_iff h2 A).mp ⟨he'.1, h⟩)
    have h1 : e'.card = 1 := by omega
    simp [h1]
  rw [hzero, zero_add]

theorem twoUniform_strictSub_sum_card_sub_one (Γ : SignedHypergraph V) (A : Finset V) :
    ∑ e' ∈ (Γ.strictSub A).edges, ((e'.card : ℤ) - 1) =
      ∑ e ∈ Γ.edges.filter (· ⊆ A), ((e.card : ℤ) - 1) := by
  rw [strictSub_edges_def, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← Finset.card_image_of_injective _ Subtype.val_injective,
      image_val_subtype_eq (Finset.mem_filter.mp he).2]
  · intro e₁ he₁ e₂ he₂ heq
    rw [← image_val_subtype_eq (Finset.mem_filter.mp he₁).2,
      ← image_val_subtype_eq (Finset.mem_filter.mp he₂).2, heq]

theorem twoUniform_induceSub_componentCount_eq_strictSub (Γ : SignedHypergraph V)
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) (A : Finset V) :
    (Γ.induceSub A).componentCount = (Γ.strictSub A).componentCount := by
  have hadj : ∀ {a b : {v : V // v ∈ A}}, a ≠ b →
      ((Γ.induceSub A).toHypergraph.Adj a b ↔ (Γ.strictSub A).toHypergraph.Adj a b) := by
    intro a b hab; rw [toHypergraph_adj_iff, toHypergraph_adj_iff]
    constructor
    · rintro ⟨e', he', ha, hb⟩
      have hge2 : 2 ≤ e'.card := by
        rw [← Finset.card_pair hab]
        exact Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
      have hle2 : e'.card ≤ 2 := by
        have him := (Γ.mem_induceSub_edges_iff A).mp he'
        rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at him
        obtain ⟨⟨f, hf, hfe⟩, -⟩ := him
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, ← hfe, ← h2 f hf]
        exact Finset.card_le_card Finset.inter_subset_left
      exact ⟨e', (Γ.twoUniform_induceSub_edges_mem_strictSub_iff h2 A).mp ⟨he', by omega⟩, ha, hb⟩
    · rintro ⟨e', he', ha, hb⟩
      exact ⟨e', ((Γ.twoUniform_induceSub_edges_mem_strictSub_iff h2 A).mpr he').1, ha, hb⟩
  rw [componentCount_def, componentCount_def]
  exact componentCount_eq_of_vertReachable_iff (by simp [toHypergraph_vertexSet])
    fun u v ↦ vertReachable_iff_of_adj_ne (by simp [toHypergraph_vertexSet]) hadj

theorem twoUniform_induceSub_cyclomaticNum_eq_strictSub (Γ : SignedHypergraph V)
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) (A : Finset V) :
    (Γ.induceSub A).cyclomaticNum = (Γ.strictSub A).cyclomaticNum := by
  rw [cyclomaticNum_def, cyclomaticNum_def, Γ.twoUniform_induceSub_sum_card_sub_one h2 A,
    Γ.twoUniform_induceSub_componentCount_eq_strictSub h2 A]

end InducedAndStrict

/-! ### 2. Sharp Repair of Proposition 5.3(ii) on `2`-Uniform Signed Hypergraphs -/

section Prop53Sharp

private noncomputable def toHypergraph_iso_of_edgeEquiv {V₁ V₂ : Type*} [DecidableEq V₂]
    {Γ₁ : SignedHypergraph V₁} {Γ₂ : SignedHypergraph V₂} (φ : V₁ ≃ V₂)
    (hE : Γ₂.edges = Γ₁.edges.image (Finset.image φ)) :
    Γ₁.toHypergraph.Iso Γ₂.toHypergraph := by
  classical
  exact Hypergraph.Iso.ofBijectiveEdges
    { toFun := fun v ↦ ⟨φ v.1, by simp [toHypergraph_vertexSet]⟩
      invFun := fun v ↦ ⟨φ.symm v.1, by simp [toHypergraph_vertexSet]⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
    (fun _ h ↦ by
      obtain ⟨e, he, rfl⟩ := h
      refine ⟨e.image φ, hE ▸ Finset.mem_image_of_mem _ he, ?_⟩
      ext w; rw [Finset.mem_coe, Finset.mem_image, Hypergraph.mem_mapSet_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, by simp [toHypergraph_vertexSet]⟩, ha, rfl⟩
      · rintro ⟨⟨a, _⟩, ha, h⟩
        exact ⟨a, Finset.mem_coe.mp ha, h⟩)
    (fun _ h ↦ by
      obtain ⟨f, hf, rfl⟩ := h; rw [hE, Finset.mem_image] at hf; obtain ⟨e, he, rfl⟩ := hf
      refine ⟨e, he, ?_⟩
      ext w; rw [Finset.mem_coe, Hypergraph.mem_mapSet_iff]
      constructor
      · intro hw
        exact ⟨⟨φ w, by simp [toHypergraph_vertexSet]⟩,
          Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hw), φ.symm_apply_apply w⟩
      · rintro ⟨⟨a, _⟩, ha, h⟩
        rw [Finset.mem_coe, Finset.mem_image] at ha
        obtain ⟨b, hb, hab⟩ := ha
        have hbw : b = w := (φ.symm_apply_apply b).symm.trans (by rw [hab]; exact h)
        exact hbw ▸ hb)

private lemma cyclomaticNum_eq_of_edgeEquiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] {Γ₁ : SignedHypergraph V₁} {Γ₂ : SignedHypergraph V₂}
    (φ : V₁ ≃ V₂) (hE : Γ₂.edges = Γ₁.edges.image (Finset.image φ)) :
    Γ₁.cyclomaticNum = Γ₂.cyclomaticNum := by
  classical
  have hsum : ∑ e ∈ Γ₂.edges, ((e.card : ℤ) - 1) = ∑ e ∈ Γ₁.edges, ((e.card : ℤ) - 1) := by
    rw [hE, Finset.sum_image]
    · exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.card_image_of_injective _ φ.injective]
    · intro e₁ _ e₂ _ heq
      ext x; have hx := Finset.ext_iff.mp heq (φ x); simpa using hx
  have hcc : Γ₁.componentCount = Γ₂.componentCount := by
    rw [componentCount_def, componentCount_def]
    exact componentCount_eq_of_hypergraph_iso (toHypergraph_iso_of_edgeEquiv φ hE)
  rw [cyclomaticNum_def, cyclomaticNum_def, hsum, Fintype.card_congr φ, hcc]

private lemma degree_eq_card_filter {V : Type*} [DecidableEq V] (Γ : SignedHypergraph V) (v : V) :
    Γ.degree v = (Γ.edges.filter (v ∈ ·)).card := by
  rw [degree_def]
  convert rfl

private lemma isTreeLikeVertex_congr_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {Γ₁ : SignedHypergraph V₁} {Γ₂ : SignedHypergraph V₂}
    (φ : V₁ ≃ V₂) (hE : Γ₂.edges = Γ₁.edges.image (Finset.image φ)) (x : V₁) :
    Γ₁.IsTreeLikeVertex x ↔ Γ₂.IsTreeLikeVertex (φ x) := by
  have hcc : Γ₁.componentCount = Γ₂.componentCount := by
    rw [componentCount_def, componentCount_def]
    exact componentCount_eq_of_hypergraph_iso (toHypergraph_iso_of_edgeEquiv φ hE)
  have hdeg : Γ₁.degree x = Γ₂.degree (φ x) := by
    rw [degree_eq_card_filter, degree_eq_card_filter, hE]
    refine Finset.card_bij (fun e _ ↦ e.image φ)
      (fun e he ↦ by
        rw [Finset.mem_filter] at he ⊢
        exact ⟨Finset.mem_image_of_mem _ he.1, Finset.mem_image_of_mem _ he.2⟩)
      (fun _ _ _ _ heq ↦ by
        ext z; have := Finset.ext_iff.mp heq (φ z); simpa using this)
      (fun e' he' ↦ by
        rw [Finset.mem_filter, Finset.mem_image] at he'
        obtain ⟨⟨e, he, rfl⟩, hfx⟩ := he'
        rw [Finset.mem_image] at hfx
        obtain ⟨w, hw, hwx⟩ := hfx
        exact ⟨e, Finset.mem_filter.mpr ⟨he, φ.injective hwx ▸ hw⟩, rfl⟩)
  let A₁ := Finset.univ.erase x
  let A₂ := Finset.univ.erase (φ x)
  have hv₁ : ∀ v : (Γ₁.induceHypergraph A₁).vertexSet, v.1 ∈ A₁ := fun v ↦ by
    simpa [induceHypergraph_def] using v.2
  have hv₂ : ∀ v : (Γ₂.induceHypergraph A₂).vertexSet, v.1 ∈ A₂ := fun v ↦ by
    simpa [induceHypergraph_def] using v.2
  have him_inter : ∀ f : Finset V₁, (f.image φ) ∩ A₂ = (f ∩ A₁).image φ := fun f ↦ by
    ext z; simp only [Finset.mem_inter, Finset.mem_image, A₁, A₂, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun ⟨⟨a, ha, h⟩, hz⟩ ↦ ⟨a, ⟨ha, fun hax ↦ hz (h ▸ congrArg φ hax)⟩, h⟩,
      fun ⟨a, ⟨ha, hax⟩, h⟩ ↦ ⟨⟨a, ha, h⟩, fun hz ↦ hax (φ.injective (h.trans hz))⟩⟩
  let φ_iso : (Γ₁.induceHypergraph A₁).Iso (Γ₂.induceHypergraph A₂) :=
    Hypergraph.Iso.ofBijectiveEdges
      { toFun := fun v ↦ ⟨φ v.1, by
          have hv := hv₁ v
          simp only [A₁, Finset.mem_erase, Finset.mem_univ, and_true] at hv
          simp only [induceHypergraph_def, A₂, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ,
            and_true, φ.injective.ne_iff]
          exact hv⟩
        invFun := fun v ↦ ⟨φ.symm v.1, by
          have hv := hv₂ v
          simp only [A₂, Finset.mem_erase, Finset.mem_univ, and_true] at hv
          simp only [induceHypergraph_def, A₁, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ,
            and_true]
          exact fun h ↦ hv ((Equiv.apply_symm_apply φ v.1).symm.trans (congrArg φ h))⟩
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
      (fun _ h ↦ by
        obtain ⟨e', he', rfl⟩ := h
        rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he'
        obtain ⟨⟨f, hf, rfl⟩, a, ha⟩ := he'
        refine ⟨f.image φ ∩ A₂, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨f.image φ, hE ▸ Finset.mem_image_of_mem _ hf, rfl⟩,
            ⟨φ a, by rw [him_inter]; exact Finset.mem_image_of_mem _ ha⟩⟩, ?_⟩
        ext w; rw [Finset.mem_coe, him_inter, Finset.mem_image, Hypergraph.mem_mapSet_iff]
        constructor
        · rintro ⟨u, hu', rfl⟩
          exact ⟨⟨u, by simpa [induceHypergraph_def] using (Finset.mem_inter.mp hu').2⟩,
            hu', rfl⟩
        · rintro ⟨⟨u, _⟩, hu', h⟩
          exact ⟨u, Finset.mem_coe.mp hu', h⟩)
      (fun _ h ↦ by
        obtain ⟨e', he', rfl⟩ := h
        rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he'
        obtain ⟨⟨g, hg, rfl⟩, a, ha⟩ := he'
        rw [hE, Finset.mem_image] at hg; obtain ⟨f, hf, rfl⟩ := hg
        rw [him_inter] at ha ⊢
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        refine ⟨f ∩ A₁, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨f, hf, rfl⟩, ⟨b, hb⟩⟩, ?_⟩
        ext w; rw [Finset.mem_coe, Hypergraph.mem_mapSet_iff]
        constructor
        · intro hw
          exact ⟨⟨φ w, by
            simpa [induceHypergraph_def, A₁, A₂, φ.injective.eq_iff] using
              (Finset.mem_inter.mp hw).2⟩,
            Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hw), by simp⟩
        · rintro ⟨⟨u, _⟩, hu', h⟩
          rw [Finset.mem_coe, Finset.mem_image] at hu'
          obtain ⟨c, hc, rfl⟩ := hu'
          simpa [← h] using hc)
  have hcc_ind := componentCount_eq_of_hypergraph_iso φ_iso
  rw [isTreeLikeVertex_def, isTreeLikeVertex_def, hcc, hdeg, hcc_ind]

private noncomputable def eraseEquivNe {V : Type*} [Fintype V] [DecidableEq V] (y : V) :
    {v : V // v ≠ y} ≃ {v : V // v ∈ Finset.univ.erase y} where
  toFun v := ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩
  invFun v := ⟨v.1, (Finset.mem_erase.mp v.2).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma deleteVertexEdges_strictSub_erase_edgeEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedHypergraph V) (y : V) :
    (Γ.strictSub (Finset.univ.erase y)).edges =
      (Γ.deleteVertexEdges y).edges.image (Finset.image (eraseEquivNe y)) := by
  ext e'
  simp only [mem_strictSub_edges_iff, Finset.mem_image, mem_deleteVertexEdges_edges_iff]
  constructor
  · intro he
    have hy_not : y ∉ e'.image Subtype.val := fun hm ↦ by
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hm; exact (Finset.mem_erase.mp w.2).1 hw
    refine ⟨e'.image (eraseEquivNe y).symm, ⟨e'.image Subtype.val, he, hy_not, ?_⟩, ?_⟩
    · ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, huw⟩
        have hwy : u.1 ∈ Finset.univ.erase y :=
          Finset.mem_erase.mpr ⟨huw ▸ w.2, Finset.mem_univ _⟩
        exact ⟨⟨u.1, hwy⟩, hu, Subtype.ext huw⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
    · ext v; rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Finset.mem_image] at hu
        obtain ⟨a, ha, rfl⟩ := hu
        simpa using ha
      · intro hv
        exact ⟨(eraseEquivNe y).symm v, Finset.mem_image_of_mem _ hv, by simp⟩
  · rintro ⟨f, ⟨e₀, he₀, hy₀, hf⟩, rfl⟩
    have him : (f.image (eraseEquivNe y)).image Subtype.val = e₀ := by
      ext z; rw [Finset.mem_image]
      constructor
      · rintro ⟨_, hm, rfl⟩
        obtain ⟨w, hwf, rfl⟩ := Finset.mem_image.mp hm
        rw [← hf, Finset.mem_filter] at hwf
        exact hwf.2
      · intro hz
        have hzy : z ≠ y := fun h ↦ hy₀ (h ▸ hz)
        have hmem : (⟨z, hzy⟩ : {v : V // v ≠ y}) ∈ f := by
          rw [← hf, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hz⟩
        exact ⟨eraseEquivNe y ⟨z, hzy⟩, Finset.mem_image_of_mem _ hmem, rfl⟩
    rwa [him]

/-- **Proposition 5.3(ii) (sharp single-vertex repair, `H \ {y}`)**: if `y` is a tree-like vertex
in a `2`-uniform finite signed hypergraph `Γ`, then `l(Γ \ {y}) = l(Γ)`. -/
theorem twoUniform_deleteVertexEdges_cyclomaticNum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedHypergraph V) (h2 : ∀ e ∈ Γ.edges, e.card = 2) {y : V}
    (hy : Γ.IsTreeLikeVertex y) :
    (Γ.deleteVertexEdges y).cyclomaticNum = Γ.cyclomaticNum := by
  have hcyc_eq := cyclomaticNum_eq_of_edgeEquiv (eraseEquivNe y)
    (deleteVertexEdges_strictSub_erase_edgeEquiv Γ y)
  rw [hcyc_eq, ← Γ.twoUniform_induceSub_cyclomaticNum_eq_strictSub h2 (Finset.univ.erase y),
    cyclomaticNum_def, cyclomaticNum_def, Γ.induceSub_componentCount_eq]
  have hsum_ind : ∑ e' ∈ (Γ.induceSub (Finset.univ.erase y)).edges, ((e'.card : ℤ) - 1) =
      (∑ e ∈ Γ.edges, ((e.card : ℤ) - 1)) - (Γ.degree y : ℤ) := by
    rw [Γ.twoUniform_induceSub_sum_card_sub_one h2, Γ.twoUniform_strictSub_sum_card_sub_one]
    have hpart : ∑ e ∈ Γ.edges.filter (· ⊆ Finset.univ.erase y), ((e.card : ℤ) - 1) =
        ∑ e ∈ Γ.edges.filter (y ∉ ·), ((e.card : ℤ) - 1) :=
      Finset.sum_congr (by ext e; simp [Finset.subset_erase]) fun _ _ ↦ rfl
    have hsplit : ∑ e ∈ Γ.edges, ((e.card : ℤ) - 1) =
        (∑ e ∈ Γ.edges.filter (y ∈ ·), ((e.card : ℤ) - 1)) +
        ∑ e ∈ Γ.edges.filter (y ∉ ·), ((e.card : ℤ) - 1) :=
      (Finset.sum_filter_add_sum_filter_not Γ.edges (y ∈ ·) _).symm
    have hinc : ∑ e ∈ Γ.edges.filter (y ∈ ·), ((e.card : ℤ) - 1) = (Γ.degree y : ℤ) := by
      rw [degree_eq_card_filter]
      have hc : ∀ e ∈ Γ.edges.filter (y ∈ ·), ((e.card : ℤ) - 1) = 1 := fun e he ↦ by
        rw [h2 e (Finset.mem_filter.mp he).1]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hpart]; omega
  have hVcard : (Nat.card {v : V // v ∈ Finset.univ.erase y} : ℤ) =
      (Nat.card V : ℤ) - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  rw [isTreeLikeVertex_def] at hy
  simp only [Fintype.card_eq_nat_card]
  rw [hsum_ind, hVcard]
  omega

/-- **Proposition 5.3(ii) (sharp single-vertex repair, `H[V \ {y}]`)**: deleting a tree-like
vertex `y` in the sense of Definition 2.3 preserves the cyclomatic number in `2`-uniform `Γ`. -/
theorem twoUniform_induceSub_erase_cyclomaticNum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedHypergraph V) (h2 : ∀ e ∈ Γ.edges, e.card = 2) {y : V}
    (hy : Γ.IsTreeLikeVertex y) :
    (Γ.induceSub (Finset.univ.erase y)).cyclomaticNum = Γ.cyclomaticNum := by
  rw [Γ.twoUniform_induceSub_cyclomaticNum_eq_strictSub h2 (Finset.univ.erase y),
    ← cyclomaticNum_eq_of_edgeEquiv (eraseEquivNe y)
      (deleteVertexEdges_strictSub_erase_edgeEquiv Γ y),
    Γ.twoUniform_deleteVertexEdges_cyclomaticNum_eq h2 hy]

private lemma strictSub_sdiff_ind_aux :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (Γ : SignedHypergraph V) (Y : Finset V),
      Y.card = k →
      (∀ x : V, (hx : x ∉ Y) → Γ.IsTreeLikeVertex x →
        (Γ.strictSub (Finset.univ \ Y)).IsTreeLikeVertex
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩) ∧
      ((∀ e ∈ Γ.edges, e.card = 2) → (∀ y ∈ Y, Γ.IsTreeLikeVertex y) →
        (Γ.strictSub (Finset.univ \ Y)).cyclomaticNum = Γ.cyclomaticNum) := by
  intro k; induction k with
  | zero =>
    intro V _ _ Γ Y hcard; have hY : Y = ∅ := Finset.card_eq_zero.mp hcard; subst hY
    let φ : V ≃ {v : V // v ∈ Finset.univ \ (∅ : Finset V)} :=
      ⟨fun v ↦ ⟨v, by simp⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hE : (Γ.strictSub (Finset.univ \ (∅ : Finset V))).edges =
        Γ.edges.image (Finset.image φ) := by
      ext e'; simp only [mem_strictSub_edges_iff, Finset.mem_image]
      refine ⟨fun he ↦ ⟨e'.image Subtype.val, he, by ext ⟨z, _⟩; simp [φ]⟩, fun ⟨e, he, h⟩ ↦ ?_⟩
      have him : (e.image φ).image Subtype.val = e := by ext z; simp [φ]
      rwa [← h, him]
    exact ⟨fun x _ hx ↦ (isTreeLikeVertex_congr_equiv φ hE x).mp hx,
      fun _ _ ↦ (cyclomaticNum_eq_of_edgeEquiv φ hE).symm⟩
  | succ k ih =>
    intro V _ _ Γ Y hcard
    obtain ⟨y, hyY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    let Γ₁ : SignedHypergraph {v : V // v ≠ y} := Γ.deleteVertexEdges y
    let Y' : Finset {v : V // v ≠ y} := (Y.erase y).subtype (· ≠ y)
    have hY'_card : Y'.card = k := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective,
        image_val_subtype_eq (fun z hz ↦ (Finset.mem_erase.mp hz).1),
        Finset.card_erase_of_mem hyY]; omega
    obtain ⟨ih_tree, ih_cyc⟩ := ih Γ₁ Y' hY'_card
    let φ : {z : {v : V // v ≠ y} // z ∈ Finset.univ \ Y'} ≃ {v : V // v ∈ Finset.univ \ Y} :=
      { toFun := fun z ↦ ⟨z.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzY ↦
          (Finset.mem_sdiff.mp z.2).2 (Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨z.1.2, hzY⟩))⟩⟩
        invFun := fun v ↦ ⟨⟨v.1, fun h ↦ (Finset.mem_sdiff.mp v.2).2 (h ▸ hyY)⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzY' ↦
            (Finset.mem_sdiff.mp v.2).2 (Finset.mem_erase.mp (Finset.mem_subtype.mp hzY')).2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hE : (Γ.strictSub (Finset.univ \ Y)).edges =
        (Γ₁.strictSub (Finset.univ \ Y')).edges.image (Finset.image φ) := by
      ext e'
      simp only [mem_strictSub_edges_iff, Finset.mem_image, Γ₁, mem_deleteVertexEdges_edges_iff]
      constructor
      · intro he
        have hy_not : y ∉ e'.image Subtype.val := fun hm ↦ by
          obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hm; exact (Finset.mem_sdiff.mp w.2).2 (hw ▸ hyY)
        refine ⟨e'.image φ.symm, ⟨e'.image Subtype.val, he, hy_not, ?_⟩, ?_⟩
        · ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨u, hu, huw⟩
            exact ⟨φ.symm u, ⟨u, hu, rfl⟩, Subtype.ext huw⟩
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            exact ⟨u, hu, rfl⟩
        · ext v; rw [Finset.mem_image]
          constructor
          · rintro ⟨u, hu, rfl⟩
            rw [Finset.mem_image] at hu
            obtain ⟨a, ha, rfl⟩ := hu
            simpa using ha
          · intro hv
            exact ⟨φ.symm v, Finset.mem_image_of_mem _ hv, by simp⟩
      · rintro ⟨f, ⟨e₀, he₀, hy₀, hf⟩, rfl⟩
        have him : (f.image φ).image Subtype.val = e₀ := by
          ext z; rw [Finset.mem_image]
          constructor
          · rintro ⟨_, hm, rfl⟩
            obtain ⟨w, hwf, rfl⟩ := Finset.mem_image.mp hm
            have hw1 : w.1 ∈ f.image Subtype.val := Finset.mem_image_of_mem _ hwf
            rw [← hf, Finset.mem_filter] at hw1
            exact hw1.2
          · intro hz
            have hzy : z ≠ y := fun h ↦ hy₀ (h ▸ hz)
            have hmem : (⟨z, hzy⟩ : {v : V // v ≠ y}) ∈ f.image Subtype.val := by
              rw [← hf, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hz⟩
            obtain ⟨w, hwf, hwz⟩ := Finset.mem_image.mp hmem
            exact ⟨φ w, Finset.mem_image_of_mem φ hwf, congrArg Subtype.val hwz⟩
        rwa [him]
    refine ⟨fun x hxY hx ↦ ?_, fun h2 hY_tree ↦ ?_⟩
    · have hxy : x ≠ y := fun h ↦ hxY (h ▸ hyY)
      have hx' : (⟨x, hxy⟩ : {v : V // v ≠ y}) ∉ Y' := fun hm ↦
        hxY (Finset.mem_erase.mp (Finset.mem_subtype.mp hm)).2
      exact (isTreeLikeVertex_congr_equiv φ hE ⟨⟨x, hxy⟩, _⟩).mp
        (ih_tree ⟨x, hxy⟩ hx' (Γ.isTreeLikeVertex_deleteVertexEdges hxy hx))
    · have h2' : ∀ e ∈ Γ₁.edges, e.card = 2 := fun e he ↦ by
        obtain ⟨e₀, he₀, hy₀, rfl⟩ := (Γ.mem_deleteVertexEdges_edges_iff y).mp he
        have him : (Finset.univ.filter (fun z : {v : V // v ≠ y} ↦ z.1 ∈ e₀)).image
            Subtype.val = e₀ := by
          ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Subtype.exists]
          exact ⟨fun ⟨_, _, h, rfl⟩ ↦ h, fun h ↦ ⟨z, fun hyz ↦ hy₀ (hyz ▸ h), h, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, him]; exact h2 e₀ he₀
      have hY'_tree : ∀ z ∈ Y', Γ₁.IsTreeLikeVertex z := fun z hz ↦
        Γ.isTreeLikeVertex_deleteVertexEdges z.2
          (hY_tree z.1 (Finset.mem_erase.mp (Finset.mem_subtype.mp hz)).2)
      have h1 := ih_cyc h2' hY'_tree
      have h2_eq := Γ.twoUniform_deleteVertexEdges_cyclomaticNum_eq h2 (hY_tree y hyY)
      have h3 := cyclomaticNum_eq_of_edgeEquiv φ hE
      exact h3.symm.trans (h1.trans h2_eq)

private lemma strictSub_sdiff_compl_edgeEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedHypergraph V) (A : Finset V) :
    let φ : {v : V // v ∈ Finset.univ \ (Finset.univ \ A)} ≃ {v : V // v ∈ A} :=
      ⟨fun v ↦ ⟨v.1, by simpa using v.2⟩, fun v ↦ ⟨v.1, by simp [v.2]⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    (Γ.strictSub A).edges =
      (Γ.strictSub (Finset.univ \ (Finset.univ \ A))).edges.image (Finset.image φ) := by
  intro φ; ext e'; simp only [mem_strictSub_edges_iff, Finset.mem_image]
  constructor
  · intro he
    have him : (e'.image φ.symm).image Subtype.val = e'.image Subtype.val := by ext z; simp [φ]
    exact ⟨e'.image φ.symm, by rwa [him], by ext z; simp [φ]⟩
  · rintro ⟨f, hf, rfl⟩
    have him : (f.image φ).image Subtype.val = f.image Subtype.val := by ext z; simp [φ]
    rwa [him]

/-- Iterated vertex deletion preserves tree-like vertices in `strictSub` (Proposition 5.3(i)). -/
theorem isTreeLikeVertex_strictSub {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedHypergraph V) (A : Finset V) {x : V} (hxA : x ∈ A) (hx : Γ.IsTreeLikeVertex x) :
    (Γ.strictSub A).IsTreeLikeVertex ⟨x, hxA⟩ := by
  have ht := (strictSub_sdiff_ind_aux (Finset.univ \ A).card Γ (Finset.univ \ A) rfl).1 x
    (fun h ↦ (Finset.mem_sdiff.mp h).2 hxA) hx
  let φ : {v : V // v ∈ Finset.univ \ (Finset.univ \ A)} ≃ {v : V // v ∈ A} :=
    ⟨fun v ↦ ⟨v.1, by simpa using v.2⟩, fun v ↦ ⟨v.1, by simp [v.2]⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  exact (isTreeLikeVertex_congr_equiv φ (strictSub_sdiff_compl_edgeEquiv Γ A) ⟨x, _⟩).mp ht

/-- **Proposition 5.3(ii) (finite-set repair, strict deletion)**: deleting any finite set `Y` of
tree-like vertices and their incident edges in a `2`-uniform signed hypergraph preserves the
cyclomatic number. -/
theorem twoUniform_strictSub_sdiff_cyclomaticNum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedHypergraph V) (h2 : ∀ e ∈ Γ.edges, e.card = 2) (Y : Finset V)
    (hY : ∀ y ∈ Y, Γ.IsTreeLikeVertex y) :
    (Γ.strictSub (Finset.univ \ Y)).cyclomaticNum = Γ.cyclomaticNum :=
  (strictSub_sdiff_ind_aux Y.card Γ Y rfl).2 h2 hY

/-- **Proposition 5.3(ii) (finite-set repair, induced subhypergraph)**: for any finite set `Y` of
tree-like vertices in a `2`-uniform signed hypergraph `Γ`, `l(Γ[V \ Y]) = l(Γ)`. -/
theorem twoUniform_induceSub_sdiff_cyclomaticNum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedHypergraph V) (h2 : ∀ e ∈ Γ.edges, e.card = 2) (Y : Finset V)
    (hY : ∀ y ∈ Y, Γ.IsTreeLikeVertex y) :
    (Γ.induceSub (Finset.univ \ Y)).cyclomaticNum = Γ.cyclomaticNum := by
  rw [Γ.twoUniform_induceSub_cyclomaticNum_eq_strictSub h2,
    Γ.twoUniform_strictSub_sdiff_cyclomaticNum_eq h2 Y hY]

theorem twoUniform_induceSub_cyclomaticNum_eq_of_isTreeLikeVertex_compl {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SignedHypergraph V) (h2 : ∀ e ∈ Γ.edges, e.card = 2) (A : Finset V)
    (hcompl : ∀ y : V, y ∉ A → Γ.IsTreeLikeVertex y) :
    (Γ.induceSub A).cyclomaticNum = Γ.cyclomaticNum := by
  let φ : {v : V // v ∈ Finset.univ \ (Finset.univ \ A)} ≃ {v : V // v ∈ A} :=
    ⟨fun v ↦ ⟨v.1, by simpa using v.2⟩, fun v ↦ ⟨v.1, by simp [v.2]⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Γ.twoUniform_induceSub_cyclomaticNum_eq_strictSub h2 A,
    ← cyclomaticNum_eq_of_edgeEquiv φ (strictSub_sdiff_compl_edgeEquiv Γ A)]
  exact Γ.twoUniform_strictSub_sdiff_cyclomaticNum_eq h2 (Finset.univ \ A)
    fun y hy ↦ hcompl y (Finset.mem_sdiff.mp hy).2

end Prop53Sharp

end SignedHypergraph

end Papers.arxiv_2207_02664
