module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean English, Alexandr Kostochka, Dara
   Zirlin, "Saturation for the 3-uniform loose 3-cycle", arXiv:2202.07149,
   https://arxiv.org/abs/2202.07149, DOI: https://doi.org/10.1016/j.disc.2023.113504. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07149.Defs

/-!
# Preliminary Pair-Codegree and Saturation Claims

Formalizes Claims 4.3, 4.4, and 4.5 of Section 4 together with reusable `C_3^{(3)}`-saturation
edge-forcing, non-edge link-avoidance, codegree-incidence, and third-vertex unpacking lemmas used
throughout Sections 4–7:

1. **Link accessors, codegree, incident-edge enumeration, and `2`-intersection saturation bridges**:
   `IsLink` projections, `codegree_comm`, `codegree_pair_eq_card_filter_incEdges`,
   `codegree_pair_le_degree_left`, `codegree_pair_le_degree_right`, `mem_of_codegree_eq_degree`,
   `two_le_codegree_of_two_edges`, `exists_third_of_mem_edges`, `incEdges_eq_of_subset_card`,
   `exists_isLink_avoiding_of_two_inter_incident`, `mem_edges_of_two_inter_incident`, and
   `six_le_card_of_isSaturated_degree_two`.
2. **Claim 4.3**:
   `degree_ge_add_two_of_codegree_eq_degree` and `eq_of_degree_two_codegree_two`.
3. **Claim 4.4**:
   `not_two_degree_two_neighbors_in_edge`.
4. **Claim 4.5**:
   `codegree_ge_two_of_edge_isGoodPair_of_not_embeds`, `codegree_ge_two_of_edge_isGoodPair`, and
   `isBadPair_of_edge_codegree_le_one`.

## Main declarations

- `Papers.arxiv_2202_07149.exists_isLink_avoiding_of_two_inter_incident`,
  `mem_edges_of_two_inter_incident`, `six_le_card_of_isSaturated_degree_two`
- `Papers.arxiv_2202_07149.degree_ge_add_two_of_codegree_eq_degree`,
  `eq_of_degree_two_codegree_two`
- `Papers.arxiv_2202_07149.not_two_degree_two_neighbors_in_edge`
- `Papers.arxiv_2202_07149.codegree_ge_two_of_edge_isGoodPair`,
  `isBadPair_of_edge_codegree_le_one`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

-  (lines 403–423): `degree_ge_add_two_of_codegree_eq_degree`,
  `eq_of_degree_two_codegree_two`.
-  (lines 425–432): `not_two_degree_two_neighbors_in_edge`.
-  (lines 434–440):
  `codegree_ge_two_of_edge_isGoodPair_of_not_embeds`, `codegree_ge_two_of_edge_isGoodPair`,
  `isBadPair_of_edge_codegree_le_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Link Projections, Codegree, Incident-Edge Unpacking, and Saturation Bridges -/

section SaturationHelpers

variable {V : Type*}

/-- Endpoint distinctness from `IsLink G u v e₁ e₂ c`. -/
lemma IsLink.ne [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V} {e₁ e₂ : Finset V} {c : V}
    (h : IsLink G u v e₁ e₂ c) : u ≠ v := (isLink_iff.mp h).1

/-- First-edge membership in `G.edges` from `IsLink G u v e₁ e₂ c`. -/
lemma IsLink.mem_edges_left [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    {e₁ e₂ : Finset V} {c : V} (h : IsLink G u v e₁ e₂ c) : e₁ ∈ G.edges := (isLink_iff.mp h).2.1

/-- Second-edge membership in `G.edges` from `IsLink G u v e₁ e₂ c`. -/
lemma IsLink.mem_edges_right [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    {e₁ e₂ : Finset V} {c : V} (h : IsLink G u v e₁ e₂ c) : e₂ ∈ G.edges :=
  (isLink_iff.mp h).2.2.1

/-- Left endpoint lies in `e₁`. -/
lemma IsLink.mem_left [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    {e₁ e₂ : Finset V} {c : V} (h : IsLink G u v e₁ e₂ c) : u ∈ e₁ :=
  (isLink_iff.mp h).2.2.2.1

/-- Left endpoint avoids `e₂`. -/
lemma IsLink.notMem_right [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    {e₁ e₂ : Finset V} {c : V} (h : IsLink G u v e₁ e₂ c) : u ∉ e₂ :=
  (isLink_iff.mp h).2.2.2.2.1

/-- Right endpoint lies in `e₂`. -/
lemma IsLink.mem_right [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    {e₁ e₂ : Finset V} {c : V} (h : IsLink G u v e₁ e₂ c) : v ∈ e₂ :=
  (isLink_iff.mp h).2.2.2.2.2.1

/-- Right endpoint avoids `e₁`. -/
lemma IsLink.notMem_left [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    {e₁ e₂ : Finset V} {c : V} (h : IsLink G u v e₁ e₂ c) : v ∉ e₁ :=
  (isLink_iff.mp h).2.2.2.2.2.2.1

/-- Exact singleton intersection `e₁ ∩ e₂ = {c}` of a link. -/
lemma IsLink.inter_eq [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    {e₁ e₂ : Finset V} {c : V} (h : IsLink G u v e₁ e₂ c) : e₁ ∩ e₂ = {c} :=
  (isLink_iff.mp h).2.2.2.2.2.2.2

/-- Symmetry of pair codegree `G.codegree {u, v} = G.codegree {v, u}`. -/
lemma codegree_comm [DecidableEq V] (G : UniformHypergraph 3 V) (u v : V) :
    G.codegree {u, v} = G.codegree {v, u} := by
  rw [pair_comm]

/-- Pair codegree equals the number of edges in `G.incEdges v` containing `u`. -/
lemma codegree_pair_eq_card_filter_incEdges [DecidableEq V] (G : UniformHypergraph 3 V)
    (u v : V) : G.codegree {u, v} = #((G.incEdges v).filter (u ∈ ·)) := by
  rw [codegree_def, incEdges_def, filter_filter]
  refine congrArg card (filter_congr fun e _ ↦ ?_)
  simp [insert_subset_iff, and_comm]

/-- Pair codegree is at most the degree of the second vertex. -/
lemma codegree_pair_le_degree_right [DecidableEq V] (G : UniformHypergraph 3 V) (u v : V) :
    G.codegree {u, v} ≤ G.degree v := by
  rw [codegree_pair_eq_card_filter_incEdges, degree_def]
  exact card_filter_le _ _

/-- Pair codegree is at most the degree of the first vertex. -/
lemma codegree_pair_le_degree_left [DecidableEq V] (G : UniformHypergraph 3 V) (u v : V) :
    G.codegree {u, v} ≤ G.degree u := by
  rw [codegree_comm]
  exact codegree_pair_le_degree_right G v u

/-- If `G.codegree {u, v} = G.degree v`, then every hyperedge of `G` containing `v` also contains
`u`. -/
lemma mem_of_codegree_eq_degree [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    (h : G.codegree {u, v} = G.degree v) {e : Finset V} (he : e ∈ G.edges) (hv : v ∈ e) :
    u ∈ e := by
  have hsub : (G.incEdges v).filter (u ∈ ·) ⊆ G.incEdges v := filter_subset _ _
  have hcard : #(G.incEdges v) ≤ #((G.incEdges v).filter (u ∈ ·)) := by
    rw [← codegree_pair_eq_card_filter_incEdges, h, degree_def]
  have heq := eq_of_subset_of_card_le hsub hcard
  have hmem : e ∈ (G.incEdges v).filter (u ∈ ·) := by
    rw [heq]; exact mem_incEdges_iff.mpr ⟨he, hv⟩
  exact (mem_filter.mp hmem).2

/-- Two distinct edges of `G` both containing `u` and `v` witness `2 ≤ G.codegree {u, v}`. -/
lemma two_le_codegree_of_two_edges [DecidableEq V] {G : UniformHypergraph 3 V} {u v : V}
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (hne : e₁ ≠ e₂)
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) :
    2 ≤ G.codegree {u, v} := by
  rw [codegree_def]
  have h1 : e₁ ∈ G.edges.filter ({u, v} ⊆ ·) :=
    mem_filter.mpr ⟨he₁, insert_subset_iff.mpr ⟨hu₁, singleton_subset_iff.mpr hv₁⟩⟩
  have h2 : e₂ ∈ G.edges.filter ({u, v} ⊆ ·) :=
    mem_filter.mpr ⟨he₂, insert_subset_iff.mpr ⟨hu₂, singleton_subset_iff.mpr hv₂⟩⟩
  exact one_lt_card.mpr ⟨e₁, h1, e₂, h2, hne⟩

/-- Unpack the third vertex of a `3`-edge `e ∈ G.edges` containing two distinct vertices `u ≠ v`. -/
lemma exists_third_of_mem_edges [DecidableEq V] {G : UniformHypergraph 3 V} {e : Finset V}
    {u v : V} (he : e ∈ G.edges) (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) :
    ∃ w : V, w ≠ u ∧ w ≠ v ∧ e = {u, v, w} := by
  have hcard : #((e.erase u).erase v) = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, G.edge_card e he]
  rcases card_eq_one.mp hcard with ⟨w, hw⟩
  have hwmem : w ∈ (e.erase u).erase v := hw ▸ mem_singleton_self w
  rcases mem_erase.mp hwmem with ⟨hwv, hw'⟩
  rcases mem_erase.mp hw' with ⟨hwu, hwe⟩
  refine ⟨w, hwu, hwv, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxu : x = u
    · simp [hxu]
    · by_cases hxv : x = v
      · simp [hxv]
      · have hxw : x ∈ (e.erase u).erase v := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hx⟩⟩
        rw [hw, mem_singleton] at hxw
        simp [hxw]
  · simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl) <;> assumption

/-- If `S ⊆ G.incEdges u` has `#S = G.degree u`, then `G.incEdges u = S`. -/
lemma incEdges_eq_of_subset_card [DecidableEq V] {G : UniformHypergraph 3 V} {u : V}
    {S : Finset (Finset V)} (hsub : S ⊆ G.incEdges u) (hcard : #S = G.degree u) :
    G.incEdges u = S :=
  (eq_of_subset_of_card_le hsub (by rw [← degree_def, hcard])).symm

private lemma not_endpoint_of_two_inter [DecidableEq V] {G : UniformHypergraph 3 V}
    {a b c₀ : V} {f₁ f₂ : Finset V} {q : V}
    (hc₀ : ∀ e ∈ G.edges, c₀ ∈ e → 2 ≤ #(e ∩ {a, b, c₀}))
    (hlink : IsLink G c₀ a f₁ f₂ q) (ha_not : a ∉ f₁) (hb_not : b ∉ f₁) : False := by
  have hge := hc₀ f₁ hlink.mem_edges_left hlink.mem_left
  have hsub : f₁ ∩ {a, b, c₀} ⊆ {c₀} := by
    intro x hx
    rcases mem_inter.mp hx with ⟨hxf, hxt⟩
    simp only [mem_insert, mem_singleton] at hxt
    rcases hxt with rfl | rfl | hx_eq
    · exact absurd hxf ha_not
    · exact absurd hxf hb_not
    · exact mem_singleton.mpr hx_eq
  have hle : #(f₁ ∩ {a, b, c₀}) ≤ 1 := (card_le_card hsub).trans (by simp)
  omega

/-- If `{a, b, c} ∉ G.edges` (`a, b, c` pairwise distinct) and every edge incident to `c` meets
`{a, b, c}` in at least two vertices, then `G` contains an `a, b`-link avoiding `c`. -/
theorem exists_isLink_avoiding_of_two_inter_incident [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hnot : ({a, b, c} : Finset V) ∉ G.edges)
    (hc : ∀ e ∈ G.edges, c ∈ e → 2 ≤ #(e ∩ {a, b, c})) :
    ∃ f₁ f₂ q, IsLink G a b f₁ f₂ q ∧ c ∉ f₁ ∧ c ∉ f₂ := by
  rcases exists_isLink_of_notMem hsat hab hac hbc hnot with
    ⟨f₁, f₂, q, hl, hc1, hc2⟩ | ⟨f₁, f₂, q, hl, hb1, hb2⟩ | ⟨f₁, f₂, q, hl, ha1, ha2⟩
  · exact ⟨f₁, f₂, q, hl, hc1, hc2⟩
  · exfalso
    refine not_endpoint_of_two_inter (a := a) (b := b) (c₀ := c) ?_ hl.symm hl.notMem_right hb2
    intro e he hce; exact hc e he hce
  · exfalso
    have hcomm : ({a, b, c} : Finset V) = {b, a, c} := by ext x; simp [or_left_comm]
    refine not_endpoint_of_two_inter (a := b) (b := a) (c₀ := c) ?_ hl.symm hl.notMem_right ha2
    intro e he hce; rw [← hcomm]; exact hc e he hce

/-- If every edge incident to `a` or `b` meets `{a, b, c}` (`a, b, c` pairwise distinct) in at
least two vertices, then `{a, b, c} ∈ G.edges`. -/
theorem mem_edges_of_two_inter_incident [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ∀ e ∈ G.edges, a ∈ e → 2 ≤ #(e ∩ {a, b, c}))
    (hb : ∀ e ∈ G.edges, b ∈ e → 2 ≤ #(e ∩ {a, b, c})) :
    ({a, b, c} : Finset V) ∈ G.edges := by
  by_contra hnot
  have hrot : ({b, c, a} : Finset V) = {a, b, c} := by ext x; simp [or_comm, or_left_comm]
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hbc hab.symm hac.symm
      (hrot ▸ hnot) (fun e he hae ↦ by rw [hrot]; exact ha e he hae) with
    ⟨f₁, f₂, q, hl, ha1, _⟩
  refine not_endpoint_of_two_inter (a := c) (b := a) (c₀ := b) ?_ hl hl.notMem_left ha1
  intro e he hbe
  have hperm : ({c, a, b} : Finset V) = {a, b, c} := by ext x; simp [or_comm, or_left_comm]
  rw [hperm]
  exact hb e he hbe

/-- Any `C_3^{(3)}`-saturated `3`-uniform hypergraph containing a vertex of degree `2` has at least
`6` vertices. -/
theorem six_le_card_of_isSaturated_degree_two [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hsat : G.IsSaturated (looseCycle 3 3)) {u : V}
    (hdu : G.degree u = 2) : 6 ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  have hno : ∀ H' : UniformHypergraph 3 V, ¬ (looseCycle 3 3).Embeds H' := by
    intro H' hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hle := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
    simp only [Nat.reduceSub, Nat.reduceMul, Fintype.card_fin] at hle
    omega
  have hcomp : G = complete 3 V :=
    (isSaturated_iff_eq_complete_of_forall_not_embeds hno).mp hsat
  subst hcomp
  have hdeg : (complete 3 V).degree u = (Fintype.card V - 1).choose 2 := by
    rw [← codegree_singleton, codegree_complete (by decide) (card_singleton u)]
  have hcases : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 ∨
      Fintype.card V = 3 ∨ Fintype.card V = 4 ∨ Fintype.card V = 5 := by omega
  rcases hcases with hc | hc | hc | hc | hc | hc <;>
    { rw [hdeg, hc] at hdu; exact absurd hdu (by decide) }

end SaturationHelpers

/-! ### 2. Claims 4.3, 4.4, and 4.5 -/

section PairClaims

variable {V : Type*}

/-- In a `C_3^{(3)}`-free `3`-uniform hypergraph, if `{a, b, c} ∈ G.edges` and `(a, b)` is a good
pair, then `c` is a double neighbor of `a` or `b`. -/
theorem codegree_ge_two_of_edge_isGoodPair_of_not_embeds [DecidableEq V]
    {G : UniformHypergraph 3 V} (hfree : ¬ (looseCycle 3 3).Embeds G) {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) (hgood : IsGoodPair G a b) :
    2 ≤ G.codegree {a, c} ∨ 2 ≤ G.codegree {b, c} := by
  rcases isGoodPair_iff.mp hgood with ⟨f₁, f₂, q, hlink⟩
  have hmem := hlink.mem_union_of_not_embeds hfree he
  rcases mem_union.mp hmem with hc1 | hc2
  · left
    refine two_le_codegree_of_two_edges he hlink.mem_edges_left ?_ (by simp) (by simp)
      hlink.mem_left hc1
    intro hEq
    exact hlink.notMem_left (hEq ▸ by simp)
  · right
    refine two_le_codegree_of_two_edges he hlink.mem_edges_right ?_ (by simp) (by simp)
      hlink.mem_right hc2
    intro hEq
    exact hlink.notMem_right (hEq ▸ by simp)

/-- If `G` is `C_3^{(3)}`-saturated, `{a, b, c} ∈ G.edges`, and `(a, b)` is a good pair, then
`2 ≤ d(ac)` or `2 ≤ d(bc)`. -/
theorem codegree_ge_two_of_edge_isGoodPair [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) (hgood : IsGoodPair G a b) :
    2 ≤ G.codegree {a, c} ∨ 2 ≤ G.codegree {b, c} :=
  codegree_ge_two_of_edge_isGoodPair_of_not_embeds hsat.not_embeds he hgood

/-- Contrapositive form of the good-pair codegree lemma: if `{a, b, c} ∈ G.edges` (`a ≠ b`) and
`d(ac) ≤ 1`, `d(bc) ≤ 1`, then `(a, b)` is a bad pair. -/
theorem isBadPair_of_edge_codegree_le_one [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {a b c : V}
    (hab : a ≠ b) (he : ({a, b, c} : Finset V) ∈ G.edges)
    (hac1 : G.codegree {a, c} ≤ 1) (hbc1 : G.codegree {b, c} ≤ 1) :
    IsBadPair G a b := by
  refine isBadPair_iff.mpr ⟨hab, fun hg ↦ ?_⟩
  rcases codegree_ge_two_of_edge_isGoodPair hsat he hg with h | h <;> omega

/-- For distinct vertices `u ≠ v` in a `C_3^{(3)}`-saturated `3`-uniform hypergraph, if
`G.codegree {u, v} = G.degree v` and `G.degree v + 3 ≤ Fintype.card V`, then
`G.degree v + 2 ≤ G.degree u`. -/
theorem degree_ge_add_two_of_codegree_eq_degree [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hsat : G.IsSaturated (looseCycle 3 3)) {u v : V}
    (huv : u ≠ v) (hcod : G.codegree {u, v} = G.degree v)
    (hcard : G.degree v + 3 ≤ Fintype.card V) :
    G.degree v + 2 ≤ G.degree u := by
  have hevery : ∀ e ∈ G.edges, v ∈ e → u ∈ e := fun e he hv ↦
    mem_of_codegree_eq_degree hcod he hv
  have hle : G.degree v ≤ G.degree u := hcod ▸ codegree_pair_le_degree_left G u v
  by_contra hlt
  have hcases : G.degree u = G.degree v ∨ G.degree u = G.degree v + 1 := by omega
  rcases hcases with heq | hsucc
  · -- Case `d(u) = d(v)`: `G.incEdges u = G.incEdges v`.
    have hsub : G.incEdges v ⊆ G.incEdges u := fun e he ↦
      mem_incEdges_iff.mpr ⟨(mem_incEdges_iff.mp he).1, hevery e (mem_incEdges_iff.mp he).1
        (mem_incEdges_iff.mp he).2⟩
    have hincEq : G.incEdges u = G.incEdges v :=
      incEdges_eq_of_subset_card hsub (by rw [← degree_def, heq])
    have hevery_u : ∀ e ∈ G.edges, u ∈ e → v ∈ e := fun e he hu ↦
      (mem_incEdges_iff.mp (hincEq ▸ mem_incEdges_iff.mpr ⟨he, hu⟩)).2
    let S : Finset V := insert u (insert v ((G.incEdges v).biUnion fun e ↦ e \ {u, v}))
    have hScard : #S < Fintype.card V := by
      have hbi : #((G.incEdges v).biUnion fun e ↦ e \ {u, v}) ≤ G.degree v := by
        calc #((G.incEdges v).biUnion fun e ↦ e \ {u, v})
            ≤ ∑ e ∈ G.incEdges v, #(e \ {u, v}) := card_biUnion_le
          _ ≤ ∑ _e ∈ G.incEdges v, 1 := sum_le_sum fun e he ↦ by
              rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
              have hue := hevery e heG hve
              rcases exists_third_of_mem_edges heG hue hve huv with ⟨w, hwu, hwv, rfl⟩
              have hsub1 : ({u, v, w} : Finset V) \ {u, v} ⊆ {w} := by
                intro x hx; simp only [mem_sdiff, mem_insert, mem_singleton] at hx ⊢; tauto
              exact (card_le_card hsub1).trans (by simp)
          _ = G.degree v := by rw [sum_const, smul_eq_mul, mul_one, degree_def]
      have h1 := card_insert_le u (insert v ((G.incEdges v).biUnion fun e ↦ e \ {u, v}))
      have h2 := card_insert_le v ((G.incEdges v).biUnion fun e ↦ e \ {u, v})
      dsimp only [S]
      omega
    rcases exists_mem_notMem_of_card_lt_card (by simpa using hScard : #S < #univ) with ⟨w, _, hwS⟩
    have hwu : w ≠ u := fun h ↦ hwS (by simp [S, h])
    have hwv : w ≠ v := fun h ↦ hwS (by simp [S, h])
    have he_mem : ({u, v, w} : Finset V) ∈ G.edges := by
      refine mem_edges_of_two_inter_incident hsat huv hwu.symm hwv.symm ?_ ?_
      · intro e he hue
        have hve := hevery_u e he hue
        exact one_lt_card.mpr ⟨u, mem_inter.mpr ⟨hue, by simp⟩,
          v, mem_inter.mpr ⟨hve, by simp⟩, huv⟩
      · intro e he hve
        have hue := hevery e he hve
        exact one_lt_card.mpr ⟨u, mem_inter.mpr ⟨hue, by simp⟩,
          v, mem_inter.mpr ⟨hve, by simp⟩, huv⟩
    have hwB : w ∈ (G.incEdges v).biUnion fun e ↦ e \ {u, v} :=
      mem_biUnion.mpr ⟨{u, v, w}, mem_incEdges_iff.mpr ⟨he_mem, by simp⟩,
        mem_sdiff.mpr ⟨by simp, by simp [hwu, hwv]⟩⟩
    exact hwS (by simp [S, hwB])
  · -- Case `d(u) = d(v) + 1`: unique edge `e₀ = {u, b₁, b₂}` containing `u` and avoiding `v`.
    have hsub : G.incEdges v ⊆ G.incEdges u := fun e he ↦
      mem_incEdges_iff.mpr ⟨(mem_incEdges_iff.mp he).1, hevery e (mem_incEdges_iff.mp he).1
        (mem_incEdges_iff.mp he).2⟩
    have hdiff : #(G.incEdges u \ G.incEdges v) = 1 := by
      rw [card_sdiff_of_subset hsub, ← degree_def, ← degree_def, hsucc]; omega
    rcases card_eq_one.mp hdiff with ⟨e₀, he₀Eq⟩
    have he₀mem : e₀ ∈ G.incEdges u \ G.incEdges v := he₀Eq ▸ mem_singleton_self e₀
    rcases mem_sdiff.mp he₀mem with ⟨he₀u, he₀nv⟩
    rcases mem_incEdges_iff.mp he₀u with ⟨he₀G, hue₀⟩
    have hve₀ : v ∉ e₀ := fun hv ↦ he₀nv (mem_incEdges_iff.mpr ⟨he₀G, hv⟩)
    have honly_e₀ : ∀ e ∈ G.edges, u ∈ e → v ∉ e → e = e₀ := fun e he hue hve ↦ by
      have hm : e ∈ G.incEdges u \ G.incEdges v :=
        mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨he, hue⟩, fun hv ↦ hve (mem_incEdges_iff.mp hv).2⟩
      exact mem_singleton.mp (he₀Eq ▸ hm)
    have hcard_er : #(e₀.erase u) = 2 := by
      rw [card_erase_of_mem hue₀, G.edge_card e₀ he₀G]
    rcases card_eq_two.mp hcard_er with ⟨b₁, b₂, hb12, hbEq⟩
    have hb1m : b₁ ∈ e₀.erase u := hbEq ▸ by simp
    have hb2m : b₂ ∈ e₀.erase u := hbEq ▸ by simp
    rcases mem_erase.mp hb1m with ⟨hb1u, hb1e₀⟩
    rcases mem_erase.mp hb2m with ⟨hb2u, hb2e₀⟩
    have he₀_eq : e₀ = {u, b₁, b₂} := by
      ext x; constructor
      · intro hx
        by_cases hxu : x = u
        · simp [hxu]
        · have hxer : x ∈ e₀.erase u := mem_erase.mpr ⟨hxu, hx⟩
          rw [hbEq] at hxer; simp only [mem_insert, mem_singleton] at hxer ⊢; tauto
      · simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
    have hb1v : b₁ ≠ v := fun h ↦ hve₀ (h ▸ hb1e₀)
    have hb2v : b₂ ≠ v := fun h ↦ hve₀ (h ▸ hb2e₀)
    have hvb_not : ({v, b₁, b₂} : Finset V) ∉ G.edges := fun hmem ↦ by
      have hu_in := hevery _ hmem (by simp)
      simp only [mem_insert, mem_singleton] at hu_in
      rcases hu_in with rfl | rfl | rfl
      · exact huv rfl
      · exact hb1u.symm rfl
      · exact hb2u.symm rfl
    have hlink_case : ∀ b b' : V, b ≠ b' → b ≠ u → b' ≠ u → b ≠ v → b' ≠ v →
        ({u, b, b'} : Finset V) ∈ G.edges →
        ∀ f₁ f₂ q, IsLink G v b f₁ f₂ q → b' ∉ f₁ → b' ∉ f₂ → False := by
      intro b b' _ hbu _ hbv hb'v hubb' f₁ f₂ q hl hb'1 hb'2
      have huf₁ : u ∈ f₁ := hevery f₁ hl.mem_edges_left hl.mem_left
      have huf₂ : u ∉ f₂ := fun hu2 ↦ by
        have hf2eq := honly_e₀ f₂ hl.mem_edges_right hu2 hl.notMem_right
        have hEq2 : ({u, b, b'} : Finset V) = e₀ := by
          apply honly_e₀ _ hubb' (by simp)
          simp [huv.symm, hbv.symm, hb'v.symm]
        exact hb'2 (hf2eq ▸ hEq2 ▸ by simp)
      have hlink_ub : IsLink G u b f₁ f₂ q :=
        isLink_iff.mpr ⟨hbu.symm, hl.mem_edges_left, hl.mem_edges_right, huf₁, huf₂,
          hl.mem_right, hl.notMem_left, hl.inter_eq⟩
      exact hsat.not_embeds (hlink_ub.embeds_looseCycle_of_edge hubb'
        (by simp [mem_union, hb'1, hb'2]))
    rcases exists_isLink_of_notMem hsat hb1v.symm hb2v.symm hb12 hvb_not with
      ⟨f₁, f₂, q, hl, hb21, hb22⟩ | ⟨f₁, f₂, q, hl, hb11, hb12'⟩ | ⟨f₁, f₂, q, hl, hv1, hv2⟩
    · exact hlink_case b₁ b₂ hb12 hb1u hb2u hb1v hb2v (he₀_eq ▸ he₀G) f₁ f₂ q hl hb21 hb22
    · have hub21 : ({u, b₂, b₁} : Finset V) ∈ G.edges := by
        convert he₀_eq ▸ he₀G using 1; ext x; simp; tauto
      exact hlink_case b₂ b₁ hb12.symm hb2u hb1u hb2v hb1v hub21 f₁ f₂ q hl hb11 hb12'
    · have hu1 : u ∉ f₁ := fun hu ↦ by
        have hf1 := honly_e₀ f₁ hl.mem_edges_left hu hv1
        exact hl.notMem_left (hf1 ▸ hb2e₀)
      have hu2 : u ∉ f₂ := fun hu ↦ by
        have hf2 := honly_e₀ f₂ hl.mem_edges_right hu hv2
        exact hl.notMem_right (hf2 ▸ hb1e₀)
      have he₀' : ({b₁, b₂, u} : Finset V) ∈ G.edges := by
        convert he₀_eq ▸ he₀G using 1; ext x; simp; tauto
      exact hsat.not_embeds (hl.embeds_looseCycle_of_edge he₀' (by simp [mem_union, hu1, hu2]))

/-- A vertex `u` in a `C_3^{(3)}`-saturated `3`-uniform hypergraph can have at most one
degree-`2` double neighbor (`d(uv) = d(v) = 2`). -/
theorem eq_of_degree_two_codegree_two [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w)
    (hdv : G.degree v = 2) (hcv : G.codegree {u, v} = 2)
    (hdw : G.degree w = 2) (hcw : G.codegree {u, w} = 2) :
    v = w := by
  by_contra hvw_not
  have hvw : v ≠ w := hvw_not
  have hev : ∀ e ∈ G.edges, v ∈ e → u ∈ e := fun e he hv ↦
    mem_of_codegree_eq_degree (hcv.trans hdv.symm) he hv
  have hew : ∀ e ∈ G.edges, w ∈ e → u ∈ e := fun e he hw ↦
    mem_of_codegree_eq_degree (hcw.trans hdw.symm) he hw
  have huvw : ({u, v, w} : Finset V) ∈ G.edges := by
    have hperm : ({v, w, u} : Finset V) = {u, v, w} := by
      ext x; simp; tauto
    rw [← hperm]
    refine mem_edges_of_two_inter_incident hsat hvw huv.symm huw.symm ?_ ?_
    · intro e he hv
      exact one_lt_card.mpr ⟨u, mem_inter.mpr ⟨hev e he hv, by simp⟩,
        v, mem_inter.mpr ⟨hv, by simp⟩, huv⟩
    · intro e he hw
      exact one_lt_card.mpr ⟨u, mem_inter.mpr ⟨hew e he hw, by simp⟩,
        w, mem_inter.mpr ⟨hw, by simp⟩, huw⟩
  have hex_other : ∀ x y : V, u ≠ x → x ≠ y → G.degree x = 2 →
      (∀ e ∈ G.edges, x ∈ e → u ∈ e) → ({u, x, y} : Finset V) ∈ G.edges →
      ∃ x' : V, x' ≠ u ∧ x' ≠ x ∧ x' ≠ y ∧ ({u, x, x'} : Finset V) ∈ G.edges ∧
        ∀ e ∈ G.edges, x ∈ e → e = {u, x, y} ∨ e = {u, x, x'} := by
    intro x y hux hxy hdx hex huxy
    have hcard : #(G.incEdges x \ {{u, x, y}}) = 1 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_incEdges_iff.mpr ⟨huxy, by simp⟩)),
        ← degree_def, hdx, card_singleton]
    rcases card_eq_one.mp hcard with ⟨e₂, he₂Eq⟩
    have he₂m : e₂ ∈ G.incEdges x \ {{u, x, y}} := he₂Eq ▸ mem_singleton_self e₂
    rcases mem_sdiff.mp he₂m with ⟨he₂inc, he₂ne⟩
    rcases mem_incEdges_iff.mp he₂inc with ⟨he₂G, hxe₂⟩
    have hue₂ := hex e₂ he₂G hxe₂
    rcases exists_third_of_mem_edges he₂G hue₂ hxe₂ hux with ⟨x', hx'u, hx'x, rfl⟩
    have hx'y : x' ≠ y := fun h ↦ he₂ne (by simp [h])
    refine ⟨x', hx'u, hx'x, hx'y, he₂G, fun e he hxe ↦ ?_⟩
    by_cases hEq : e = {u, x, y}
    · exact Or.inl hEq
    · have hm : e ∈ G.incEdges x \ {{u, x, y}} :=
        mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨he, hxe⟩, by simp [hEq]⟩
      exact Or.inr (mem_singleton.mp (he₂Eq ▸ hm))
  rcases hex_other v w huv hvw hdv hev huvw with ⟨v', hv'u, hv'v, hv'w, huvv', hvEdges⟩
  have huwv : ({u, w, v} : Finset V) ∈ G.edges := by
    convert huvw using 1; ext x; simp; tauto
  rcases hex_other w v huw hvw.symm hdw hew huwv with ⟨w', hw'u, hw'w, hw'v, huww', hwEdges⟩
  have hv'w' : v' ≠ w' := by
    intro hEq
    subst hEq
    have hnot : ({v, w, v'} : Finset V) ∉ G.edges := fun hm ↦
      absurd (hev _ hm (by simp)) (by simp [huv, huw, hv'u.symm])
    have hmem := mem_edges_of_two_inter_incident hsat hvw hv'v.symm hv'w.symm
      (fun e he hv ↦ by
        rcases hvEdges e he hv with rfl | rfl
        · exact one_lt_card.mpr ⟨v, mem_inter.mpr ⟨by simp, by simp⟩,
            w, mem_inter.mpr ⟨by simp, by simp⟩, hvw⟩
        · exact one_lt_card.mpr ⟨v, mem_inter.mpr ⟨by simp, by simp⟩,
            v', mem_inter.mpr ⟨by simp, by simp⟩, hv'v.symm⟩)
      (fun e he hw ↦ by
        rcases hwEdges e he hw with rfl | rfl
        · exact one_lt_card.mpr ⟨v, mem_inter.mpr ⟨by simp, by simp⟩,
            w, mem_inter.mpr ⟨by simp, by simp⟩, hvw⟩
        · exact one_lt_card.mpr ⟨w, mem_inter.mpr ⟨by simp, by simp⟩,
            v', mem_inter.mpr ⟨by simp, by simp⟩, hv'w.symm⟩)
    exact hnot hmem
  have huw'v_not : ({u, w', v} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases hvEdges _ hm (by simp) with hEq | hEq
    · have hw_in : w' ∈ ({u, v, w} : Finset V) := hEq ▸ by simp
      simp [hw'u, hw'v, hw'w] at hw_in
    · have hw_in : w' ∈ ({u, v, v'} : Finset V) := hEq ▸ by simp
      simp [hw'u, hw'v, hv'w'.symm] at hw_in
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hw'u.symm huv hw'v huw'v_not
      (fun e he hv ↦ by
        rcases hvEdges e he hv with rfl | rfl <;>
          exact one_lt_card.mpr ⟨u, mem_inter.mpr ⟨by simp, by simp⟩,
            v, mem_inter.mpr ⟨by simp, by simp⟩, huv⟩) with
    ⟨f₁, f₂, q, hl, hv1, hv2⟩
  have hwuww' : ({u, w', w} : Finset V) ∈ G.edges := by
    convert huww' using 1; ext x; simp; tauto
  have hwmem := hl.mem_union_of_not_embeds hsat.not_embeds hwuww'
  rcases mem_union.mp hwmem with hw1 | hw2
  · rcases hwEdges f₁ hl.mem_edges_left hw1 with hEq | hEq
    · exact hv1 (hEq ▸ by simp)
    · exact hl.notMem_left (hEq ▸ by simp)
  · rcases hwEdges f₂ hl.mem_edges_right hw2 with hEq | hEq
    · exact hv2 (hEq ▸ by simp)
    · exact hl.notMem_right (hEq ▸ by simp)

/-- For any `v ∈ V` in a `C_3^{(3)}`-saturated `3`-uniform hypergraph, no hyperedge `e ∈ G.edges`
avoiding `v` can contain two distinct degree-`2` neighbors of `v`. -/
theorem not_two_degree_two_neighbors_in_edge [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hsat : G.IsSaturated (looseCycle 3 3))
    {v u₁ u₂ : V} {e : Finset V} (he : e ∈ G.edges) (hve : v ∉ e)
    (hu₁ : u₁ ∈ e) (hu₂ : u₂ ∈ e) (hne : u₁ ≠ u₂)
    (hn₁ : u₁ ∈ openNhbd G {v}) (hn₂ : u₂ ∈ openNhbd G {v})
    (hd₁ : G.degree u₁ = 2) (hd₂ : G.degree u₂ = 2) : False := by
  have hcard6 := six_le_card_of_isSaturated_degree_two hsat hd₁
  rcases mem_openNhbd_singleton_iff.mp hn₁ with ⟨hu1v, f₁, hf₁, hu1f₁, hvf₁⟩
  rcases mem_openNhbd_singleton_iff.mp hn₂ with ⟨hu2v, f₂, hf₂, hu2f₂, hvf₂⟩
  have hef₁ : e ≠ f₁ := fun hEq ↦ hve (hEq ▸ hvf₁)
  have hef₂ : e ≠ f₂ := fun hEq ↦ hve (hEq ▸ hvf₂)
  have hu2_not_f₁ : u₂ ∉ f₁ := fun h2f₁ ↦ by
    have hcod2 : 2 ≤ G.codegree {u₂, u₁} :=
      two_le_codegree_of_two_edges he hf₁ hef₁ hu₂ hu₁ h2f₁ hu1f₁
    have hcod_le := codegree_pair_le_degree_right G u₂ u₁
    have hcod_eq : G.codegree {u₂, u₁} = G.degree u₁ := by omega
    have hdeg4 := degree_ge_add_two_of_codegree_eq_degree hsat hne.symm hcod_eq (by omega)
    omega
  have hu1_edges : ∀ g ∈ G.edges, u₁ ∈ g → g = e ∨ g = f₁ := by
    have hsub : ({e, f₁} : Finset (Finset V)) ⊆ G.incEdges u₁ := by
      intro g hg
      simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact mem_incEdges_iff.mpr ⟨he, hu₁⟩
      · exact mem_incEdges_iff.mpr ⟨hf₁, hu1f₁⟩
    have hEq := incEdges_eq_of_subset_card hsub (by rw [card_pair hef₁, hd₁])
    intro g hg hu1g
    have hm : g ∈ ({e, f₁} : Finset (Finset V)) := hEq ▸ mem_incEdges_iff.mpr ⟨hg, hu1g⟩
    simpa using hm
  have hu2_edges : ∀ g ∈ G.edges, u₂ ∈ g → g = e ∨ g = f₂ := by
    have hsub : ({e, f₂} : Finset (Finset V)) ⊆ G.incEdges u₂ := by
      intro g hg
      simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact mem_incEdges_iff.mpr ⟨he, hu₂⟩
      · exact mem_incEdges_iff.mpr ⟨hf₂, hu2f₂⟩
    have hEq := incEdges_eq_of_subset_card hsub (by rw [card_pair hef₂, hd₂])
    intro g hg hu2g
    have hm : g ∈ ({e, f₂} : Finset (Finset V)) := hEq ▸ mem_incEdges_iff.mpr ⟨hg, hu2g⟩
    simpa using hm
  have hg_not : ({u₁, u₂, v} : Finset V) ∉ G.edges := fun hgm ↦ by
    rcases hu1_edges _ hgm (by simp) with hEq | hEq
    · exact hve (hEq ▸ by simp)
    · exact hu2_not_f₁ (hEq ▸ by simp)
  have hg_mem := mem_edges_of_two_inter_incident hsat hne hu1v hu2v
    (fun g hg hu1g ↦ by
      rcases hu1_edges g hg hu1g with rfl | rfl
      · exact one_lt_card.mpr ⟨u₁, mem_inter.mpr ⟨hu₁, by simp⟩,
          u₂, mem_inter.mpr ⟨hu₂, by simp⟩, hne⟩
      · exact one_lt_card.mpr ⟨u₁, mem_inter.mpr ⟨hu1f₁, by simp⟩,
          v, mem_inter.mpr ⟨hvf₁, by simp⟩, hu1v⟩)
    (fun g hg hu2g ↦ by
      rcases hu2_edges g hg hu2g with rfl | rfl
      · exact one_lt_card.mpr ⟨u₁, mem_inter.mpr ⟨hu₁, by simp⟩,
          u₂, mem_inter.mpr ⟨hu₂, by simp⟩, hne⟩
      · exact one_lt_card.mpr ⟨u₂, mem_inter.mpr ⟨hu2f₂, by simp⟩,
          v, mem_inter.mpr ⟨hvf₂, by simp⟩, hu2v⟩)
  exact hg_not hg_mem

end PairClaims

end Papers.arxiv_2202_07149
