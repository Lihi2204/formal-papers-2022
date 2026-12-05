module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Mulry, Mia DeStefano, Mason Nakamura,
Rodrigo Rios, and Nathan Shank, "Graph Coloring as a Measure of Network Vulnerability",
arXiv:2212.01284 (v1), https://arxiv.org/abs/2212.01284. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Set.Card

import Mathlib.Order.Lattice.Nat

/-!
# Chromatic Number Edge and Vertex Removal Parameters

Core definitions and general API for chromatic number edge removal (§2.1) and chromatic number
vertex removal (§2.2), following Grace Mulry, Mia DeStefano, Mason Nakamura, Rodrigo Rios, and
Nathan Shank, *Graph Coloring as a Measure of Network Vulnerability*, `arXiv:2212.01284v1`
(`GraphColorV1.tex`).

All theorems are proved in Lean under standard Lean axioms.

## Main declarations

- **Graph isomorphism and cardinality helpers**: `induceComplIsoOfIso`, `deleteEdgesIsoOfIso`,
  `induceComplSdiffSingletonIso`, `induceComplInsertIso`, `sInf_image_ncard_iso_set`.
- **Chromatic number edge removal (§2.1)**:
  `IsChromaticEdgeRemovalSet`, `chromaticEdgeRemoval`, `IsMinChromaticEdgeRemovalSet`,
  `chromaticEdgeRemoval_eq_zero_iff`, `chromaticEdgeRemoval_one`,
  `chromaticEdgeRemoval_one_eq_card_edgeFinset`, `chromaticEdgeRemoval_le_sdiff_of_le`,
  `exists_le_chromaticEdgeRemoval_eq_sdiff`, `chromaticEdgeRemoval_congr`.
- **Chromatic number vertex removal (§2.2)**:
  `IsChromaticVertexRemovalSet`, `chromaticVertexRemoval`, `IsMinChromaticVertexRemovalSet`,
  `chromaticVertexRemoval_eq_zero_iff`, `chromaticVertexRemoval_eq_one_add_of_induce_iso`,
  `chromaticVertexRemoval_le_ncard_compl_colorSet`, `chromaticVertexRemoval_congr`.

## Source correspondence

Anchored to `GraphColorV1.tex`:

- §2.1 (`\label{ChromNumberEdgeRemoval}`, `\label{cne(k=1)}`): `IsChromaticEdgeRemovalSet`,
  `chromaticEdgeRemoval`, `IsMinChromaticEdgeRemovalSet`, `chromaticEdgeRemoval_eq_zero_iff`,
  `chromaticEdgeRemoval_one`.
- §2.2 (`\label{ChromNumberVertexRemoval}`) and §4 (`\label{Conclusion}`, line 731):
  `IsChromaticVertexRemovalSet`, `chromaticVertexRemoval`, `IsMinChromaticVertexRemovalSet`,
  `chromaticVertexRemoval_eq_zero_iff`, `chromaticVertexRemoval_le_ncard_compl_colorSet`.

-/

public section

namespace Papers.arxiv_2212_01284

open SimpleGraph

variable {V W : Type*}

/-! ### Graph Isomorphism and Cardinality Helpers -/

section Helpers

private lemma deleteEdges_chromaticNumber_one_le {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (h : (G.deleteEdges E').chromaticNumber ≤ 1) : G.edgeSet ⊆ E' := by
  have hcol : (G.deleteEdges E').Colorable 1 := by
    rw [← Nat.cast_one] at h; exact chromaticNumber_le_iff_colorable.mp h
  rwa [colorable_one_iff, deleteEdges_eq_bot] at hcol

private lemma deleteEdges_bot_chromaticNumber_le_one {G : SimpleGraph V} :
    (G.deleteEdges G.edgeSet).chromaticNumber ≤ 1 := by
  rw [← Nat.cast_one, chromaticNumber_le_iff_colorable, colorable_one_iff, deleteEdges_eq_bot]

/-- A graph isomorphism `G ≃g G'` restricts to an isomorphism between induced subgraphs on the
complements of `S` and `e '' S`. -/
def induceComplIsoOfIso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (S : Set V) : G.induce Sᶜ ≃g G'.induce (e '' S)ᶜ :=
  e.induce
    ⟨fun _ hx ⟨_, ha, hea⟩ ↦ hx (e.injective hea ▸ ha),
     fun _ _ _ _ hxy ↦ e.injective hxy,
     fun y hy ↦ ⟨e.symm y, fun hsym ↦ hy ⟨e.symm y, hsym, e.apply_symm_apply y⟩,
       e.apply_symm_apply y⟩⟩

/-- A graph isomorphism `G ≃g G'` induces an isomorphism between `G.deleteEdges E'` and
`G'.deleteEdges (Sym2.map e '' E')`. -/
def deleteEdgesIsoOfIso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (E' : Set (Sym2 V)) :
    G.deleteEdges E' ≃g G'.deleteEdges (Sym2.map e '' E') where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, e.map_adj_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    constructor
    · rintro ⟨x, hx, hxab⟩
      have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
      have hsym : Sym2.map e s(a, b) = Sym2.map e x := by simpa [Sym2.map_mk] using hxab.symm
      rw [hinj hsym]; exact hx
    · exact fun hmem ↦ ⟨s(a, b), hmem, rfl⟩

@[simp]
theorem coe_deleteEdgesIsoOfIso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (E' : Set (Sym2 V)) :
    ⇑(deleteEdgesIsoOfIso e E') = e := by
  rfl

/-- Deleting `S` inside `G.induce ({v}ᶜ)` is isomorphic to deleting `insert v ((↑) '' S)` in `G`. -/
def induceComplSdiffSingletonIso {G : SimpleGraph V}
    {v : V} {S : Set ({x : V // x ∈ ({v}ᶜ : Set V)})} :
    (G.induce ({v}ᶜ : Set V)).induce Sᶜ ≃g G.induce (insert v ((↑) '' S))ᶜ where
  toFun x := ⟨x.1.1, by
    intro hx
    rcases Set.mem_insert_iff.mp hx with hxv | ⟨u, hu, hu_eq⟩
    · exact x.1.2 hxv
    · exact x.2 (Subtype.ext hu_eq ▸ hu)⟩
  invFun y := ⟨⟨y.1, fun hy ↦ y.2 (Set.mem_insert_iff.mpr (Or.inl hy))⟩,
    fun hy ↦ y.2 (Set.mem_insert_of_mem v ⟨_, hy, rfl⟩)⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := Iff.rfl

/-- When `v ∈ T`, deleting `(↑) ⁻¹' T` from `G.induce ({v}ᶜ)` is isomorphic to `G.induce Tᶜ`. -/
def induceComplInsertIso {G : SimpleGraph V} {v : V} {T : Set V} (hv : v ∈ T) :
    (G.induce ({v}ᶜ : Set V)).induce (((↑) ⁻¹' T : Set ({x : V // x ∈ ({v}ᶜ : Set V)}))ᶜ) ≃g
      G.induce Tᶜ where
  toFun x := ⟨x.1.1, fun hx ↦ x.2 (by simpa using hx)⟩
  invFun y := ⟨⟨y.1, fun hy ↦ y.2 (by change y.1 = v at hy; rwa [hy])⟩, fun hy ↦ y.2 hy⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := Iff.rfl

/-- Minimum `Set.ncard` over predicates `P` and `Q` is preserved by an equivalence on elements
mapping `P` to `Q`. -/
theorem sInf_image_ncard_iso_set {α β : Type*} {P : Set α → Prop} {Q : Set β → Prop}
    (f : α → β) (g : β → α) (hfg : ∀ b, f (g b) = b) (hf : Function.Injective f)
    (hg : Function.Injective g) (hPQ : ∀ S : Set α, Q (f '' S) ↔ P S) :
    sInf (Set.ncard '' {S : Set α | P S}) = sInf (Set.ncard '' {T : Set β | Q T}) := by
  have himg : Set.ncard '' {S : Set α | P S} = Set.ncard '' {T : Set β | Q T} := by
    ext m
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨f '' S, (hPQ S).mpr hS, Set.ncard_image_of_injective S hf⟩
    · rintro ⟨T, hT, rfl⟩
      have hpre : f '' (g '' T) = T := by
        ext y; simp only [Set.mem_image]
        refine ⟨?_, fun hy ↦ ⟨g y, ⟨y, hy, rfl⟩, hfg y⟩⟩
        rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [hfg z]
      have hS : P (g '' T) := by rw [← hPQ (g '' T), hpre]; exact hT
      exact ⟨g '' T, hS, Set.ncard_image_of_injective T hg⟩
  rw [himg]

private lemma image_coe_preimage_eq_sdiff {v : V} (T : Set V) :
    ((↑) '' ((↑) ⁻¹' T : Set ({x : V // x ∈ ({v}ᶜ : Set V)})) : Set V) = T \ {v} := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_compl_iff,
    Set.mem_singleton_iff, exists_and_right, exists_eq_right, Set.mem_sdiff]
  tauto

private lemma chromaticNumber_compl_empty_eq {G : SimpleGraph V} :
    (G.induce (∅ : Set V)ᶜ).chromaticNumber = G.chromaticNumber := by
  rw [Set.compl_empty]; exact chromaticNumber_congr (induceUnivIso G)

private lemma not_mem_image_compl_singleton {v₀ : V}
    (S₀ : Set ({x : V // x ∈ ({v₀}ᶜ : Set V)})) :
    v₀ ∉ ((↑) '' S₀ : Set V) := by
  rintro ⟨⟨x, hx⟩, _, hxeq⟩; exact hx (hxeq ▸ rfl)

end Helpers

/-! ### §2.1 Chromatic Number with Edge Removal -/

section ChromaticEdgeRemoval

/-- A set of edges `E'` is a `k`-chromatic number edge removal set for `G` if `E' ⊆ G.edgeSet`
and deleting `E'` leaves a graph with chromatic number at most `k`. -/
def IsChromaticEdgeRemovalSet (G : SimpleGraph V) (k : ℕ) (E' : Set (Sym2 V)) : Prop :=
  E' ⊆ G.edgeSet ∧ (G.deleteEdges E').chromaticNumber ≤ k

/-- Definitional expansion of `IsChromaticEdgeRemovalSet`. -/
lemma isChromaticEdgeRemovalSet_def (G : SimpleGraph V) (k : ℕ) (E' : Set (Sym2 V)) :
    IsChromaticEdgeRemovalSet G k E' ↔
      E' ⊆ G.edgeSet ∧ (G.deleteEdges E').chromaticNumber ≤ k := Iff.rfl

@[simp, grind =]
theorem isChromaticEdgeRemovalSet_iff {G : SimpleGraph V} {k : ℕ} {E' : Set (Sym2 V)} :
    IsChromaticEdgeRemovalSet G k E' ↔
      E' ⊆ G.edgeSet ∧ (G.deleteEdges E').chromaticNumber ≤ k := Iff.rfl

/-- The `k`-chromatic number edge removal parameter of a simple graph `G`: the minimum number of
edges whose removal from `G` yields chromatic number at most `k`. -/
noncomputable def chromaticEdgeRemoval (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf (Set.ncard '' {E' : Set (Sym2 V) | IsChromaticEdgeRemovalSet G k E' ∧ E'.Finite})

/-- Definitional expansion of `chromaticEdgeRemoval`. -/
lemma chromaticEdgeRemoval_def (G : SimpleGraph V) (k : ℕ) :
    chromaticEdgeRemoval G k =
      sInf (Set.ncard '' {E' : Set (Sym2 V) | IsChromaticEdgeRemovalSet G k E' ∧ E'.Finite}) := by
  rfl

/-- A set `E'` is a minimum `k`-chromatic number edge removal set for `G` if it is a
`k`-chromatic number edge removal set of cardinality `chromaticEdgeRemoval G k`. -/
def IsMinChromaticEdgeRemovalSet (G : SimpleGraph V) (k : ℕ) (E' : Set (Sym2 V)) : Prop :=
  IsChromaticEdgeRemovalSet G k E' ∧ E'.ncard = chromaticEdgeRemoval G k

/-- Definitional expansion of `IsMinChromaticEdgeRemovalSet`. -/
lemma isMinChromaticEdgeRemovalSet_def (G : SimpleGraph V) (k : ℕ) (E' : Set (Sym2 V)) :
    IsMinChromaticEdgeRemovalSet G k E' ↔
      IsChromaticEdgeRemovalSet G k E' ∧ E'.ncard = chromaticEdgeRemoval G k := Iff.rfl

@[simp, grind =]
theorem isMinChromaticEdgeRemovalSet_iff {G : SimpleGraph V} {k : ℕ} {E' : Set (Sym2 V)} :
    IsMinChromaticEdgeRemovalSet G k E' ↔
      IsChromaticEdgeRemovalSet G k E' ∧ E'.ncard = chromaticEdgeRemoval G k := Iff.rfl

/-- When `1 ≤ k`, the full edge set `G.edgeSet` is a `k`-chromatic number edge removal set. -/
lemma isChromaticEdgeRemovalSet_edgeSet {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    IsChromaticEdgeRemovalSet G k G.edgeSet :=
  ⟨Set.Subset.rfl, deleteEdges_bot_chromaticNumber_le_one.trans (by exact_mod_cast hk)⟩

private lemma chromaticEdgeRemoval_nonempty [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    (Set.ncard '' {E' : Set (Sym2 V) | IsChromaticEdgeRemovalSet G k E' ∧ E'.Finite}).Nonempty :=
  ⟨G.edgeSet.ncard, G.edgeSet, ⟨isChromaticEdgeRemovalSet_edgeSet hk, Set.toFinite _⟩, rfl⟩

/-- Existence of a minimum `k`-chromatic number edge removal set when `1 ≤ k`. -/
theorem exists_isMinChromaticEdgeRemovalSet [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : ∃ E' : Set (Sym2 V), IsMinChromaticEdgeRemovalSet G k E' := by
  obtain ⟨E', hE', hcard⟩ := Nat.sInf_mem (chromaticEdgeRemoval_nonempty (G := G) hk)
  exact ⟨E', hE'.1, hcard⟩

/-- Cardinality of any `k`-chromatic number edge removal set bounds the parameter above. -/
theorem chromaticEdgeRemoval_le_ncard [Finite V] {G : SimpleGraph V} {k : ℕ}
    {E' : Set (Sym2 V)} (hE' : IsChromaticEdgeRemovalSet G k E') :
    chromaticEdgeRemoval G k ≤ E'.ncard :=
  Nat.sInf_le ⟨E', ⟨hE', Set.toFinite E'⟩, rfl⟩

/-- Lower bound on `chromaticEdgeRemoval` from all `k`-chromatic number edge sets. -/
theorem le_chromaticEdgeRemoval_of_forall [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (hk : 1 ≤ k) (h : ∀ E' : Set (Sym2 V), IsChromaticEdgeRemovalSet G k E' → m ≤ E'.ncard) :
    m ≤ chromaticEdgeRemoval G k := by
  obtain ⟨E', hE', hcard⟩ := exists_isMinChromaticEdgeRemovalSet G hk
  exact hcard ▸ h E' hE'

/-- Exact characterization of `chromaticEdgeRemoval G k = m` via witness and lower bound. -/
theorem chromaticEdgeRemoval_eq_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} (hk : 1 ≤ k) :
    chromaticEdgeRemoval G k = m ↔
      (∃ E' : Set (Sym2 V), IsChromaticEdgeRemovalSet G k E' ∧ E'.ncard = m) ∧
        (∀ E' : Set (Sym2 V), IsChromaticEdgeRemovalSet G k E' → m ≤ E'.ncard) := by
  constructor
  · rintro rfl
    obtain ⟨E', hE', hcard⟩ := exists_isMinChromaticEdgeRemovalSet G hk
    exact ⟨⟨E', hE', hcard⟩, fun _ hF ↦ chromaticEdgeRemoval_le_ncard hF⟩
  · rintro ⟨⟨E', hE', rfl⟩, hmin⟩
    exact le_antisymm (chromaticEdgeRemoval_le_ncard hE')
      (le_chromaticEdgeRemoval_of_forall hk hmin)

/-- If `G` is already `k`-colorable, then `chromaticEdgeRemoval G k = 0`. -/
theorem chromaticEdgeRemoval_eq_zero_of_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.chromaticNumber ≤ k) : chromaticEdgeRemoval G k = 0 := by
  have hmem : IsChromaticEdgeRemovalSet G k ∅ := ⟨Set.empty_subset _, by simpa [deleteEdges_empty]⟩
  exact Nat.eq_zero_of_le_zero ((chromaticEdgeRemoval_le_ncard hmem).trans_eq (Set.ncard_empty _))

/-- Failure-state characterization for `chromaticEdgeRemoval`: when `1 ≤ k`,
`chromaticEdgeRemoval G k = 0` if and only if `G.chromaticNumber ≤ k`. -/
theorem chromaticEdgeRemoval_eq_zero_iff [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    chromaticEdgeRemoval G k = 0 ↔ G.chromaticNumber ≤ k := by
  refine ⟨fun h0 ↦ ?_, chromaticEdgeRemoval_eq_zero_of_le⟩
  obtain ⟨E', hE', hcard⟩ := exists_isMinChromaticEdgeRemovalSet G hk
  rw [h0, Set.ncard_eq_zero (Set.toFinite E')] at hcard
  subst hcard; simpa [deleteEdges_empty] using hE'.2

/-- For any finite simple graph `G`, `chromaticEdgeRemoval G 1 = G.edgeSet.ncard`. -/
theorem chromaticEdgeRemoval_one [Finite V] (G : SimpleGraph V) :
    chromaticEdgeRemoval G 1 = G.edgeSet.ncard := by
  refine le_antisymm (chromaticEdgeRemoval_le_ncard (isChromaticEdgeRemovalSet_edgeSet le_rfl)) ?_
  refine le_chromaticEdgeRemoval_of_forall le_rfl fun E' hE' ↦ ?_
  exact Set.ncard_le_ncard (deleteEdges_chromaticNumber_one_le hE'.2) (Set.toFinite E')

/-- Finite-type `edgeFinset` version of `chromaticEdgeRemoval_one`. -/
theorem chromaticEdgeRemoval_one_eq_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : chromaticEdgeRemoval G 1 = G.edgeFinset.card := by
  classical
  rw [chromaticEdgeRemoval_one, ← coe_edgeFinset, Set.ncard_coe_finset]

/-- Spanning-subgraph characterization of `chromaticEdgeRemoval`. -/
theorem chromaticEdgeRemoval_le_sdiff_of_le [Finite V] {G H : SimpleGraph V} {k : ℕ}
    (hHG : H ≤ G) (hH : H.chromaticNumber ≤ k) :
    chromaticEdgeRemoval G k ≤ G.edgeSet.ncard - H.edgeSet.ncard := by
  rw [← Set.ncard_sdiff (edgeSet_mono hHG)]
  exact chromaticEdgeRemoval_le_ncard ⟨Set.sdiff_subset, by rwa [deleteEdges_sdiff_eq_of_le hHG]⟩

/-- Existence of an optimal `k`-colorable spanning subgraph achieving `chromaticEdgeRemoval`. -/
theorem exists_le_chromaticEdgeRemoval_eq_sdiff [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.chromaticNumber ≤ k ∧
      chromaticEdgeRemoval G k = G.edgeSet.ncard - H.edgeSet.ncard := by
  obtain ⟨E', hE', hcard⟩ := exists_isMinChromaticEdgeRemovalSet G hk
  refine ⟨G.deleteEdges E', deleteEdges_le E', hE'.2, ?_⟩
  rw [← hcard, edgeSet_deleteEdges, Set.ncard_sdiff hE'.1 (Set.toFinite _)]
  have hle : E'.ncard ≤ G.edgeSet.ncard := Set.ncard_le_ncard hE'.1 (Set.toFinite _)
  omega

/-- Lower bound on `chromaticEdgeRemoval` over all `k`-colorable spanning subgraphs `H ≤ G`. -/
theorem le_chromaticEdgeRemoval_of_forall_le [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (hk : 1 ≤ k)
    (h : ∀ H : SimpleGraph V, H ≤ G → H.chromaticNumber ≤ k →
      m ≤ G.edgeSet.ncard - H.edgeSet.ncard) :
    m ≤ chromaticEdgeRemoval G k := by
  obtain ⟨H, hHG, hH, hcard⟩ := exists_le_chromaticEdgeRemoval_eq_sdiff G hk
  exact hcard ▸ h H hHG hH

/-- Finite-type `edgeFinset` lower bound on `chromaticEdgeRemoval` via spanning subgraphs. -/
theorem le_chromaticEdgeRemoval_of_forall_le_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k m : ℕ} (hk : 1 ≤ k)
    (h : ∀ H : SimpleGraph V, [DecidableRel H.Adj] → H ≤ G → H.chromaticNumber ≤ k →
      m ≤ G.edgeFinset.card - H.edgeFinset.card) :
    m ≤ chromaticEdgeRemoval G k := by
  classical
  refine le_chromaticEdgeRemoval_of_forall_le hk fun H hHG hH ↦ ?_
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset]
  exact h H hHG hH

/-- Finite-type `edgeFinset` upper bound on `chromaticEdgeRemoval` via a spanning subgraph. -/
theorem chromaticEdgeRemoval_le_card_edgeFinset_sub [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    (hHG : H ≤ G) (hH : H.chromaticNumber ≤ k) :
    chromaticEdgeRemoval G k ≤ G.edgeFinset.card - H.edgeFinset.card := by
  classical
  have hG : G.edgeSet.ncard = G.edgeFinset.card := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have hHc : H.edgeSet.ncard = H.edgeFinset.card := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [← hG, ← hHc]
  exact chromaticEdgeRemoval_le_sdiff_of_le hHG hH

/-- Graph isomorphisms preserve `k`-chromatic number edge removal sets. -/
theorem isChromaticEdgeRemovalSet_map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {k : ℕ} {E' : Set (Sym2 V)} :
    IsChromaticEdgeRemovalSet G' k (Sym2.map e '' E') ↔ IsChromaticEdgeRemovalSet G k E' := by
  constructor
  · rintro ⟨hsub, hchr⟩
    refine ⟨fun x hx ↦ (e.map_mem_edgeSet_iff).mp (hsub ⟨x, hx, rfl⟩), ?_⟩
    rwa [chromaticNumber_congr (deleteEdgesIsoOfIso e E')]
  · rintro ⟨hsub, hchr⟩
    refine ⟨?_, ?_⟩
    · rintro y ⟨x, hx, rfl⟩; exact (e.map_mem_edgeSet_iff).mpr (hsub hx)
    · rwa [← chromaticNumber_congr (deleteEdgesIsoOfIso e E')]

/-- Graph isomorphism invariance of `chromaticEdgeRemoval`. -/
theorem chromaticEdgeRemoval_congr {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    chromaticEdgeRemoval G k = chromaticEdgeRemoval G' k := by
  rw [chromaticEdgeRemoval_def, chromaticEdgeRemoval_def]
  refine sInf_image_ncard_iso_set (Sym2.map e) (Sym2.map e.symm)
    (fun y ↦ by induction y with | h a b => simp)
    (Sym2.map.injective e.injective) (Sym2.map.injective e.symm.injective) fun _ ↦ ?_
  rw [Set.finite_image_iff (Sym2.map.injective e.injective).injOn]
  exact and_congr_left fun _ ↦ isChromaticEdgeRemovalSet_map_iso e

end ChromaticEdgeRemoval

/-! ### §2.2 Chromatic Number with Vertex Removal -/

section ChromaticVertexRemoval

/-- A set of vertices `V'` is a `k`-chromatic number vertex removal set for `G` if deleting `V'`
leaves an induced subgraph with chromatic number at most `k`. -/
def IsChromaticVertexRemovalSet (G : SimpleGraph V) (k : ℕ) (V' : Set V) : Prop :=
  (G.induce V'ᶜ).chromaticNumber ≤ k

/-- Definitional expansion of `IsChromaticVertexRemovalSet`. -/
lemma isChromaticVertexRemovalSet_def (G : SimpleGraph V) (k : ℕ) (V' : Set V) :
    IsChromaticVertexRemovalSet G k V' ↔ (G.induce V'ᶜ).chromaticNumber ≤ k := Iff.rfl

@[simp, grind =]
theorem isChromaticVertexRemovalSet_iff {G : SimpleGraph V} {k : ℕ} {V' : Set V} :
    IsChromaticVertexRemovalSet G k V' ↔ (G.induce V'ᶜ).chromaticNumber ≤ k := Iff.rfl

/-- The `k`-chromatic number vertex removal parameter of a simple graph `G`: the minimum number
of vertices whose deletion leaves a graph with chromatic number at most `k`. -/
noncomputable def chromaticVertexRemoval (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf (Set.ncard '' {V' : Set V | IsChromaticVertexRemovalSet G k V' ∧ V'.Finite})

/-- Definitional expansion of `chromaticVertexRemoval`. -/
lemma chromaticVertexRemoval_def (G : SimpleGraph V) (k : ℕ) :
    chromaticVertexRemoval G k =
      sInf (Set.ncard '' {V' : Set V | IsChromaticVertexRemovalSet G k V' ∧ V'.Finite}) := by
  rfl

/-- A vertex set `V'` is a minimum `k`-chromatic number vertex removal set for `G` if it is a
`k`-chromatic number vertex removal set of cardinality `chromaticVertexRemoval G k`. -/
def IsMinChromaticVertexRemovalSet (G : SimpleGraph V) (k : ℕ) (V' : Set V) : Prop :=
  IsChromaticVertexRemovalSet G k V' ∧ V'.ncard = chromaticVertexRemoval G k

/-- Definitional expansion of `IsMinChromaticVertexRemovalSet`. -/
lemma isMinChromaticVertexRemovalSet_def (G : SimpleGraph V) (k : ℕ) (V' : Set V) :
    IsMinChromaticVertexRemovalSet G k V' ↔
      IsChromaticVertexRemovalSet G k V' ∧ V'.ncard = chromaticVertexRemoval G k := Iff.rfl

@[simp, grind =]
theorem isMinChromaticVertexRemovalSet_iff {G : SimpleGraph V} {k : ℕ} {V' : Set V} :
    IsMinChromaticVertexRemovalSet G k V' ↔
      IsChromaticVertexRemovalSet G k V' ∧ V'.ncard = chromaticVertexRemoval G k := Iff.rfl

/-- The full vertex set `Set.univ` is always a `k`-chromatic number vertex removal set. -/
lemma isChromaticVertexRemovalSet_univ (G : SimpleGraph V) (k : ℕ) :
    IsChromaticVertexRemovalSet G k Set.univ := by
  have hEmpty : IsEmpty ↑(Set.univᶜ : Set V) := by rw [Set.compl_univ]; infer_instance
  simp [IsChromaticVertexRemovalSet]

private lemma chromaticVertexRemoval_nonempty [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (Set.ncard '' {V' : Set V | IsChromaticVertexRemovalSet G k V' ∧ V'.Finite}).Nonempty :=
  ⟨Nat.card V, Set.univ, ⟨isChromaticVertexRemovalSet_univ G k, Set.toFinite _⟩, Set.ncard_univ V⟩

/-- Existence of a minimum `k`-chromatic number vertex removal set for every `k`. -/
theorem exists_isMinChromaticVertexRemovalSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ V' : Set V, IsMinChromaticVertexRemovalSet G k V' := by
  obtain ⟨V', hV', hcard⟩ := Nat.sInf_mem (chromaticVertexRemoval_nonempty G k)
  exact ⟨V', hV'.1, hcard⟩

/-- Cardinality of any `k`-chromatic number vertex removal set bounds the parameter above. -/
theorem chromaticVertexRemoval_le_ncard [Finite V] {G : SimpleGraph V} {k : ℕ} {V' : Set V}
    (hV' : IsChromaticVertexRemovalSet G k V') :
    chromaticVertexRemoval G k ≤ V'.ncard :=
  Nat.sInf_le ⟨V', ⟨hV', Set.toFinite V'⟩, rfl⟩

/-- Lower bound on `chromaticVertexRemoval` from all `k`-chromatic number vertex sets. -/
theorem le_chromaticVertexRemoval_of_forall [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (h : ∀ V' : Set V, IsChromaticVertexRemovalSet G k V' → m ≤ V'.ncard) :
    m ≤ chromaticVertexRemoval G k := by
  obtain ⟨V', hV', hcard⟩ := exists_isMinChromaticVertexRemovalSet G k
  exact hcard ▸ h V' hV'

/-- Exact characterization of `chromaticVertexRemoval G k = m` via witness and lower bound. -/
theorem chromaticVertexRemoval_eq_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} :
    chromaticVertexRemoval G k = m ↔
      (∃ V' : Set V, IsChromaticVertexRemovalSet G k V' ∧ V'.ncard = m) ∧
        (∀ V' : Set V, IsChromaticVertexRemovalSet G k V' → m ≤ V'.ncard) := by
  constructor
  · rintro rfl
    obtain ⟨V', hV', hcard⟩ := exists_isMinChromaticVertexRemovalSet G k
    exact ⟨⟨V', hV', hcard⟩, fun _ hW ↦ chromaticVertexRemoval_le_ncard hW⟩
  · rintro ⟨⟨V', hV', rfl⟩, hmin⟩
    exact le_antisymm (chromaticVertexRemoval_le_ncard hV')
      (le_chromaticVertexRemoval_of_forall hmin)

/-- Trivial upper bound: `chromaticVertexRemoval G k ≤ Nat.card V` for every `k`. -/
theorem chromaticVertexRemoval_le_card [Finite V] (G : SimpleGraph V) (k : ℕ) :
    chromaticVertexRemoval G k ≤ Nat.card V :=
  (chromaticVertexRemoval_le_ncard (isChromaticVertexRemovalSet_univ G k)).trans_eq
    (Set.ncard_univ V)

/-- Failure-state characterization for `chromaticVertexRemoval`: `chromaticVertexRemoval G k = 0`
if and only if `G.chromaticNumber ≤ k`. -/
theorem chromaticVertexRemoval_eq_zero_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    chromaticVertexRemoval G k = 0 ↔ G.chromaticNumber ≤ k := by
  constructor
  · intro h0
    obtain ⟨V', hV', hcard⟩ := exists_isMinChromaticVertexRemovalSet G k
    rw [h0, Set.ncard_eq_zero (Set.toFinite V')] at hcard
    subst hcard; rwa [← chromaticNumber_compl_empty_eq]
  · intro hle
    have hmem : IsChromaticVertexRemovalSet G k ∅ := by
      rw [isChromaticVertexRemovalSet_iff, chromaticNumber_compl_empty_eq]; exact hle
    exact Nat.eq_zero_of_le_zero
      ((chromaticVertexRemoval_le_ncard hmem).trans_eq (Set.ncard_empty _))

/-- Graph isomorphisms preserve `k`-chromatic number vertex removal sets. -/
theorem isChromaticVertexRemovalSet_image_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {k : ℕ} {V' : Set V} :
    IsChromaticVertexRemovalSet G' k (e '' V') ↔ IsChromaticVertexRemovalSet G k V' := by
  simp only [isChromaticVertexRemovalSet_iff]
  rw [chromaticNumber_congr (induceComplIsoOfIso e V')]

/-- Graph isomorphism invariance of `chromaticVertexRemoval`. -/
theorem chromaticVertexRemoval_congr {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    chromaticVertexRemoval G k = chromaticVertexRemoval G' k := by
  rw [chromaticVertexRemoval_def, chromaticVertexRemoval_def]
  refine sInf_image_ncard_iso_set e e.symm e.apply_symm_apply e.injective e.symm.injective
    fun _ ↦ ?_
  rw [Set.finite_image_iff e.injective.injOn]
  exact and_congr_left fun _ ↦ isChromaticVertexRemovalSet_image_iso e

/-- Single-vertex deletion reduction for `chromaticVertexRemoval` on homogeneous graphs. -/
theorem chromaticVertexRemoval_eq_one_add_of_induce_iso [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hfail : ¬ G.chromaticNumber ≤ k)
    (hiso : ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H)) :
    chromaticVertexRemoval G k = 1 + chromaticVertexRemoval H k := by
  classical
  have hneV : Nonempty V := by
    by_contra h; rw [not_nonempty_iff] at h; exact hfail (by simp)
  apply le_antisymm
  · obtain ⟨v₀⟩ := hneV; obtain ⟨e⟩ := hiso v₀
    obtain ⟨S, hS, hScard⟩ := exists_isMinChromaticVertexRemovalSet (G.induce ({v₀}ᶜ : Set V)) k
    have heq : S.ncard = chromaticVertexRemoval H k := by
      rw [hScard, chromaticVertexRemoval_congr e k]
    have hV' : IsChromaticVertexRemovalSet G k (insert v₀ ((↑) '' S)) := by
      rw [isChromaticVertexRemovalSet_iff, ← chromaticNumber_congr induceComplSdiffSingletonIso]
      exact hS
    have hle := chromaticVertexRemoval_le_ncard hV'
    rw [Set.ncard_insert_of_notMem (not_mem_image_compl_singleton S),
      Set.ncard_image_of_injective S Subtype.coe_injective, heq] at hle
    omega
  · obtain ⟨T, hT, hTcard⟩ := exists_isMinChromaticVertexRemovalSet G k
    have hTne : T.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; rintro rfl; apply hfail
      rw [← chromaticVertexRemoval_eq_zero_iff, ← hTcard, Set.ncard_empty]
    obtain ⟨v, hv⟩ := hTne; obtain ⟨e⟩ := hiso v
    let S : Set ({x : V // x ∈ ({v}ᶜ : Set V)}) := (↑) ⁻¹' T
    have hS : IsChromaticVertexRemovalSet (G.induce ({v}ᶜ : Set V)) k S := by
      rw [isChromaticVertexRemovalSet_iff, chromaticNumber_congr (induceComplInsertIso hv)]
      exact hT
    have hS_card : S.ncard = T.ncard - 1 := by
      rw [← Set.ncard_image_of_injective S Subtype.coe_injective,
        image_coe_preimage_eq_sdiff T, Set.ncard_sdiff_singleton_of_mem hv]
    have hpos : 1 ≤ T.ncard := Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hv)
    have hH_le : chromaticVertexRemoval H k ≤ S.ncard := by
      rw [← chromaticVertexRemoval_congr e k]; exact chromaticVertexRemoval_le_ncard hS
    omega

/-- Upper bound on `chromaticVertexRemoval` from deleting colors outside `S`. -/
theorem chromaticVertexRemoval_le_ncard_compl_colorSet [Finite V] {G : SimpleGraph V} {α : Type*}
    {k : ℕ} (c : G.Coloring α) (S : Set α) (hSfin : S.Finite) (hSk : S.ncard ≤ k) :
    chromaticVertexRemoval G k ≤ (c ⁻¹' Sᶜ).ncard := by
  refine chromaticVertexRemoval_le_ncard ?_
  rw [isChromaticVertexRemovalSet_iff]
  have hfin : Fintype S := hSfin.fintype
  have hcol : (G.induce (c ⁻¹' Sᶜ)ᶜ).Coloring S :=
    { toFun := fun v ↦ ⟨c v.1, by simpa using v.2⟩
      map_rel' := fun {_ _} huv heq ↦ c.valid huv (congrArg Subtype.val heq) }
  have hle : (G.induce (c ⁻¹' Sᶜ)ᶜ).chromaticNumber ≤ Fintype.card S :=
    hcol.colorable.chromaticNumber_le
  have hcard : Fintype.card S ≤ k := by simpa [Set.fintypeCard_eq_ncard] using hSk
  exact hle.trans (by exact_mod_cast hcard)

end ChromaticVertexRemoval

end Papers.arxiv_2212_01284
