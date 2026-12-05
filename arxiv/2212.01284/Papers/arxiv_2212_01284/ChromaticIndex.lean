module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Mulry, Mia DeStefano, Mason Nakamura,
Rodrigo Rios, and Nathan Shank, "Graph Coloring as a Measure of Network Vulnerability",
arXiv:2212.01284 (v1), https://arxiv.org/abs/2212.01284. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Papers.arxiv_2212_01284.ChromaticNumber

import Mathlib.Order.Lattice.Nat

/-!
# Chromatic Index Edge and Vertex Removal Parameters

Core definitions and general API for chromatic index edge removal (§3.1) and chromatic index
vertex removal (§3.2), modeling the chromatic index of `G` via `G.lineGraph.chromaticNumber`,
following Grace Mulry, Mia DeStefano, Mason Nakamura, Rodrigo Rios, and Nathan Shank,
*Graph Coloring as a Measure of Network Vulnerability*, `arXiv:2212.01284v1`
(`GraphColorV1.tex`).

All theorems are proved in Lean under standard Lean axioms.

## Main declarations

- **Chromatic index edge removal (§3.1)**:
  `IsChromaticIndexEdgeRemovalSet`, `chromaticIndexEdgeRemoval`,
  `IsMinChromaticIndexEdgeRemovalSet`, `chromaticIndexEdgeRemoval_eq_zero_iff`,
  `chromaticIndexEdgeRemoval_le_sdiff_of_le`, `exists_le_chromaticIndexEdgeRemoval_eq_sdiff`,
  `chromaticIndexEdgeRemoval_le_ncard_compl_colorSet`, `chromaticIndexEdgeRemoval_congr`.
- **Chromatic index vertex removal (§3.2)**:
  `IsChromaticIndexVertexRemovalSet`, `chromaticIndexVertexRemoval`,
  `IsMinChromaticIndexVertexRemovalSet`, `chromaticIndexVertexRemoval_eq_zero_iff`,
  `chromaticIndexVertexRemoval_eq_one_add_of_induce_iso`, `chromaticIndexVertexRemoval_congr`.

## Source correspondence

Anchored to `GraphColorV1.tex`:

- §3.1 (`\label{ChromIndexEdgeRemoval}`): `IsChromaticIndexEdgeRemovalSet`,
  `chromaticIndexEdgeRemoval`, `IsMinChromaticIndexEdgeRemovalSet`, and
  `chromaticIndexEdgeRemoval_le_ncard_compl_colorSet`.
- §3.2 (`\label{ChromIndexVertexRemoval}`): `IsChromaticIndexVertexRemovalSet`,
  `chromaticIndexVertexRemoval`, `IsMinChromaticIndexVertexRemovalSet`, and homogeneous
  single-vertex deletion reduction.

-/

public section

namespace Papers.arxiv_2212_01284

open SimpleGraph

variable {V W : Type*}

section Helpers

private lemma image_coe_preimage_eq_sdiff_ci {v : V} (T : Set V) :
    ((↑) '' ((↑) ⁻¹' T : Set ({x : V // x ∈ ({v}ᶜ : Set V)})) : Set V) = T \ {v} := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_compl_iff,
    Set.mem_singleton_iff, exists_and_right, exists_eq_right, Set.mem_sdiff]
  tauto

private lemma chromaticNumber_lineGraph_compl_empty_eq {G : SimpleGraph V} :
    (G.induce (∅ : Set V)ᶜ).lineGraph.chromaticNumber = G.lineGraph.chromaticNumber := by
  rw [Set.compl_empty]; exact chromaticNumber_congr (induceUnivIso G).lineGraph

private lemma not_mem_image_compl_singleton_ci {v₀ : V}
    (S₀ : Set ({x : V // x ∈ ({v₀}ᶜ : Set V)})) :
    v₀ ∉ ((↑) '' S₀ : Set V) := by
  rintro ⟨⟨x, hx⟩, _, hxeq⟩; exact hx (hxeq ▸ rfl)

end Helpers

/-! ### §3.1 Chromatic Index with Edge Removal -/

section ChromaticIndexEdgeRemoval

/-- A set of edges `E'` is a `k`-chromatic index edge removal set for `G` if `E' ⊆ G.edgeSet`
and deleting `E'` leaves a graph with chromatic index (line-graph chromatic number) at most `k`. -/
def IsChromaticIndexEdgeRemovalSet (G : SimpleGraph V) (k : ℕ) (E' : Set (Sym2 V)) : Prop :=
  E' ⊆ G.edgeSet ∧ (G.deleteEdges E').lineGraph.chromaticNumber ≤ k

/-- Definitional expansion of `IsChromaticIndexEdgeRemovalSet`. -/
lemma isChromaticIndexEdgeRemovalSet_def (G : SimpleGraph V) (k : ℕ) (E' : Set (Sym2 V)) :
    IsChromaticIndexEdgeRemovalSet G k E' ↔
      E' ⊆ G.edgeSet ∧ (G.deleteEdges E').lineGraph.chromaticNumber ≤ k := Iff.rfl

@[simp, grind =]
theorem isChromaticIndexEdgeRemovalSet_iff {G : SimpleGraph V} {k : ℕ} {E' : Set (Sym2 V)} :
    IsChromaticIndexEdgeRemovalSet G k E' ↔
      E' ⊆ G.edgeSet ∧ (G.deleteEdges E').lineGraph.chromaticNumber ≤ k := Iff.rfl

/-- The `k`-chromatic index edge removal parameter of a simple graph `G`: the minimum number of
edges whose removal yields chromatic index at most `k`. -/
noncomputable def chromaticIndexEdgeRemoval (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf (Set.ncard '' {E' : Set (Sym2 V) | IsChromaticIndexEdgeRemovalSet G k E' ∧ E'.Finite})

/-- Definitional expansion of `chromaticIndexEdgeRemoval`. -/
lemma chromaticIndexEdgeRemoval_def (G : SimpleGraph V) (k : ℕ) :
    chromaticIndexEdgeRemoval G k =
      sInf (Set.ncard ''
        {E' : Set (Sym2 V) | IsChromaticIndexEdgeRemovalSet G k E' ∧ E'.Finite}) := by
  rfl

/-- A set `E'` is a minimum `k`-chromatic index edge removal set for `G` if it is a
`k`-chromatic index edge removal set of cardinality `chromaticIndexEdgeRemoval G k`. -/
def IsMinChromaticIndexEdgeRemovalSet (G : SimpleGraph V) (k : ℕ) (E' : Set (Sym2 V)) : Prop :=
  IsChromaticIndexEdgeRemovalSet G k E' ∧ E'.ncard = chromaticIndexEdgeRemoval G k

/-- Definitional expansion of `IsMinChromaticIndexEdgeRemovalSet`. -/
lemma isMinChromaticIndexEdgeRemovalSet_def (G : SimpleGraph V) (k : ℕ) (E' : Set (Sym2 V)) :
    IsMinChromaticIndexEdgeRemovalSet G k E' ↔
      IsChromaticIndexEdgeRemovalSet G k E' ∧ E'.ncard = chromaticIndexEdgeRemoval G k := Iff.rfl

@[simp, grind =]
theorem isMinChromaticIndexEdgeRemovalSet_iff {G : SimpleGraph V} {k : ℕ} {E' : Set (Sym2 V)} :
    IsMinChromaticIndexEdgeRemovalSet G k E' ↔
      IsChromaticIndexEdgeRemovalSet G k E' ∧ E'.ncard = chromaticIndexEdgeRemoval G k := Iff.rfl

/-- The full edge set `G.edgeSet` is always a `k`-chromatic index edge removal set. -/
lemma isChromaticIndexEdgeRemovalSet_edgeSet (G : SimpleGraph V) (k : ℕ) :
    IsChromaticIndexEdgeRemovalSet G k G.edgeSet := by
  refine ⟨Set.Subset.rfl, ?_⟩
  rw [deleteEdges_eq_bot.mpr Set.Subset.rfl]
  have hEmpty : IsEmpty (⊥ : SimpleGraph V).edgeSet := by simp [Set.isEmpty_coe_sort]
  simp

private lemma chromaticIndexEdgeRemoval_nonempty [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (Set.ncard '' {E' : Set (Sym2 V) |
      IsChromaticIndexEdgeRemovalSet G k E' ∧ E'.Finite}).Nonempty :=
  ⟨G.edgeSet.ncard, G.edgeSet, ⟨isChromaticIndexEdgeRemovalSet_edgeSet G k, Set.toFinite _⟩, rfl⟩

/-- Existence of a minimum `k`-chromatic index edge removal set for every `k`. -/
theorem exists_isMinChromaticIndexEdgeRemovalSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ E' : Set (Sym2 V), IsMinChromaticIndexEdgeRemovalSet G k E' := by
  obtain ⟨E', hE', hcard⟩ := Nat.sInf_mem (chromaticIndexEdgeRemoval_nonempty G k)
  exact ⟨E', hE'.1, hcard⟩

/-- Cardinality of any `k`-chromatic index edge removal set bounds the parameter above. -/
theorem chromaticIndexEdgeRemoval_le_ncard [Finite V] {G : SimpleGraph V} {k : ℕ}
    {E' : Set (Sym2 V)} (hE' : IsChromaticIndexEdgeRemovalSet G k E') :
    chromaticIndexEdgeRemoval G k ≤ E'.ncard :=
  Nat.sInf_le ⟨E', ⟨hE', Set.toFinite E'⟩, rfl⟩

/-- Lower bound on `chromaticIndexEdgeRemoval` from all `k`-chromatic index edge sets. -/
theorem le_chromaticIndexEdgeRemoval_of_forall [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (h : ∀ E' : Set (Sym2 V), IsChromaticIndexEdgeRemovalSet G k E' → m ≤ E'.ncard) :
    m ≤ chromaticIndexEdgeRemoval G k := by
  obtain ⟨E', hE', hcard⟩ := exists_isMinChromaticIndexEdgeRemovalSet G k
  exact hcard ▸ h E' hE'

/-- Exact characterization of `chromaticIndexEdgeRemoval G k = m` via witness and lower bound. -/
theorem chromaticIndexEdgeRemoval_eq_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} :
    chromaticIndexEdgeRemoval G k = m ↔
      (∃ E' : Set (Sym2 V), IsChromaticIndexEdgeRemovalSet G k E' ∧ E'.ncard = m) ∧
        (∀ E' : Set (Sym2 V), IsChromaticIndexEdgeRemovalSet G k E' → m ≤ E'.ncard) := by
  constructor
  · rintro rfl
    obtain ⟨E', hE', hcard⟩ := exists_isMinChromaticIndexEdgeRemovalSet G k
    exact ⟨⟨E', hE', hcard⟩, fun _ hF ↦ chromaticIndexEdgeRemoval_le_ncard hF⟩
  · rintro ⟨⟨E', hE', rfl⟩, hmin⟩
    exact le_antisymm (chromaticIndexEdgeRemoval_le_ncard hE')
      (le_chromaticIndexEdgeRemoval_of_forall hmin)

/-- If `G` already has chromatic index at most `k`, then `chromaticIndexEdgeRemoval G k = 0`. -/
theorem chromaticIndexEdgeRemoval_eq_zero_of_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.lineGraph.chromaticNumber ≤ k) : chromaticIndexEdgeRemoval G k = 0 := by
  have hmem : IsChromaticIndexEdgeRemovalSet G k ∅ :=
    ⟨Set.empty_subset _, by rwa [deleteEdges_empty]⟩
  exact Nat.eq_zero_of_le_zero
    ((chromaticIndexEdgeRemoval_le_ncard hmem).trans_eq (Set.ncard_empty _))

/-- Failure-state characterization for `chromaticIndexEdgeRemoval`:
`chromaticIndexEdgeRemoval G k = 0 ↔ G.lineGraph.chromaticNumber ≤ k`. -/
theorem chromaticIndexEdgeRemoval_eq_zero_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    chromaticIndexEdgeRemoval G k = 0 ↔ G.lineGraph.chromaticNumber ≤ k := by
  refine ⟨fun h0 ↦ ?_, chromaticIndexEdgeRemoval_eq_zero_of_le⟩
  obtain ⟨E', hE', hcard⟩ := exists_isMinChromaticIndexEdgeRemovalSet G k
  rw [h0, Set.ncard_eq_zero (Set.toFinite E')] at hcard
  subst hcard; have hres := hE'.2; rwa [deleteEdges_empty] at hres

/-- Spanning-subgraph upper bound for `chromaticIndexEdgeRemoval`. -/
theorem chromaticIndexEdgeRemoval_le_sdiff_of_le [Finite V] {G H : SimpleGraph V} {k : ℕ}
    (hHG : H ≤ G) (hH : H.lineGraph.chromaticNumber ≤ k) :
    chromaticIndexEdgeRemoval G k ≤ G.edgeSet.ncard - H.edgeSet.ncard := by
  rw [← Set.ncard_sdiff (edgeSet_mono hHG)]
  exact chromaticIndexEdgeRemoval_le_ncard
    ⟨Set.sdiff_subset, by rwa [deleteEdges_sdiff_eq_of_le hHG]⟩

/-- Existence of an optimal `k`-edge-colorable spanning subgraph achieving
`chromaticIndexEdgeRemoval`. -/
theorem exists_le_chromaticIndexEdgeRemoval_eq_sdiff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.lineGraph.chromaticNumber ≤ k ∧
      chromaticIndexEdgeRemoval G k = G.edgeSet.ncard - H.edgeSet.ncard := by
  obtain ⟨E', hE', hcard⟩ := exists_isMinChromaticIndexEdgeRemovalSet G k
  refine ⟨G.deleteEdges E', deleteEdges_le E', hE'.2, ?_⟩
  rw [← hcard, edgeSet_deleteEdges, Set.ncard_sdiff hE'.1 (Set.toFinite _)]
  have hle : E'.ncard ≤ G.edgeSet.ncard := Set.ncard_le_ncard hE'.1 (Set.toFinite _)
  omega

/-- Lower bound on `chromaticIndexEdgeRemoval` over all spanning subgraphs `H ≤ G`. -/
theorem le_chromaticIndexEdgeRemoval_of_forall_le [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (h : ∀ H : SimpleGraph V, H ≤ G → H.lineGraph.chromaticNumber ≤ k →
      m ≤ G.edgeSet.ncard - H.edgeSet.ncard) :
    m ≤ chromaticIndexEdgeRemoval G k := by
  obtain ⟨H, hHG, hH, hcard⟩ := exists_le_chromaticIndexEdgeRemoval_eq_sdiff G k
  exact hcard ▸ h H hHG hH

/-- Finite-type `edgeFinset` lower bound on `chromaticIndexEdgeRemoval` via spanning subgraphs. -/
theorem le_chromaticIndexEdgeRemoval_of_forall_le_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k m : ℕ}
    (h : ∀ H : SimpleGraph V, [DecidableRel H.Adj] → H ≤ G → H.lineGraph.chromaticNumber ≤ k →
      m ≤ G.edgeFinset.card - H.edgeFinset.card) :
    m ≤ chromaticIndexEdgeRemoval G k := by
  classical
  refine le_chromaticIndexEdgeRemoval_of_forall_le fun H hHG hH ↦ ?_
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset]
  exact h H hHG hH

/-- Finite-type `edgeFinset` upper bound on `chromaticIndexEdgeRemoval` via a spanning subgraph. -/
theorem chromaticIndexEdgeRemoval_le_card_edgeFinset_sub [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    (hHG : H ≤ G) (hH : H.lineGraph.chromaticNumber ≤ k) :
    chromaticIndexEdgeRemoval G k ≤ G.edgeFinset.card - H.edgeFinset.card := by
  classical
  have hG : G.edgeSet.ncard = G.edgeFinset.card := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have hHc : H.edgeSet.ncard = H.edgeFinset.card := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [← hG, ← hHc]
  exact chromaticIndexEdgeRemoval_le_sdiff_of_le hHG hH

/-- Upper bound on `chromaticIndexEdgeRemoval` from deleting colors outside `S`. -/
theorem chromaticIndexEdgeRemoval_le_ncard_compl_colorSet [Finite V] {G : SimpleGraph V}
    {α : Type*} {k : ℕ} (c : G.lineGraph.Coloring α) (S : Set α) (hSfin : S.Finite)
    (hSk : S.ncard ≤ k) :
    chromaticIndexEdgeRemoval G k ≤ (Subtype.val '' (c ⁻¹' Sᶜ)).ncard := by
  let E' : Set (Sym2 V) := Subtype.val '' (c ⁻¹' Sᶜ)
  refine chromaticIndexEdgeRemoval_le_ncard ⟨fun _ ⟨e, _, heq⟩ ↦ heq ▸ e.2, ?_⟩
  have hfin : Fintype S := hSfin.fintype
  have hmem : ∀ {e : Sym2 V}, e ∈ (G.deleteEdges E').edgeSet → e ∈ G.edgeSet ∧ e ∉ E' := by
    intro e he; simpa [edgeSet_deleteEdges] using he
  have hcol : (G.deleteEdges E').lineGraph.Coloring S :=
    { toFun := fun e ↦
        ⟨c ⟨e.1, (hmem e.2).1⟩, by
          by_contra hc; exact (hmem e.2).2 ⟨⟨e.1, (hmem e.2).1⟩, hc, rfl⟩⟩
      map_rel' := by
        rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ⟨hne, hinter⟩ hcol
        have hadj : G.lineGraph.Adj ⟨e₁, (hmem he₁).1⟩ ⟨e₂, (hmem he₂).1⟩ :=
          ⟨fun hsub ↦ hne (Subtype.ext (congrArg Subtype.val hsub : e₁ = e₂)), hinter⟩
        exact c.valid hadj (congrArg Subtype.val hcol) }
  have hle : (G.deleteEdges E').lineGraph.chromaticNumber ≤ Fintype.card S :=
    hcol.colorable.chromaticNumber_le
  have hcard : Fintype.card S ≤ k := by simpa [Set.fintypeCard_eq_ncard] using hSk
  exact hle.trans (by exact_mod_cast hcard)

/-- Graph isomorphisms preserve `k`-chromatic index edge removal sets. -/
theorem isChromaticIndexEdgeRemovalSet_map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {k : ℕ} {E' : Set (Sym2 V)} :
    IsChromaticIndexEdgeRemovalSet G' k (Sym2.map e '' E') ↔
      IsChromaticIndexEdgeRemovalSet G k E' := by
  have iso := (deleteEdgesIsoOfIso e E').lineGraph
  constructor
  · rintro ⟨hsub, hchr⟩
    refine ⟨fun x hx ↦ (e.map_mem_edgeSet_iff).mp (hsub ⟨x, hx, rfl⟩), ?_⟩
    rwa [chromaticNumber_congr iso]
  · rintro ⟨hsub, hchr⟩
    refine ⟨?_, ?_⟩
    · rintro y ⟨x, hx, rfl⟩; exact (e.map_mem_edgeSet_iff).mpr (hsub hx)
    · rwa [← chromaticNumber_congr iso]

/-- Graph isomorphism invariance of `chromaticIndexEdgeRemoval`. -/
theorem chromaticIndexEdgeRemoval_congr {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    chromaticIndexEdgeRemoval G k = chromaticIndexEdgeRemoval G' k := by
  rw [chromaticIndexEdgeRemoval_def, chromaticIndexEdgeRemoval_def]
  refine sInf_image_ncard_iso_set (Sym2.map e) (Sym2.map e.symm)
    (fun y ↦ by induction y with | h a b => simp)
    (Sym2.map.injective e.injective) (Sym2.map.injective e.symm.injective) fun _ ↦ ?_
  rw [Set.finite_image_iff (Sym2.map.injective e.injective).injOn]
  exact and_congr_left fun _ ↦ isChromaticIndexEdgeRemovalSet_map_iso e

end ChromaticIndexEdgeRemoval

/-! ### §3.2 Chromatic Index with Vertex Removal -/

section ChromaticIndexVertexRemoval

/-- A set of vertices `V'` is a `k`-chromatic index vertex removal set for `G` if deleting `V'`
leaves an induced subgraph with chromatic index at most `k`. -/
def IsChromaticIndexVertexRemovalSet (G : SimpleGraph V) (k : ℕ) (V' : Set V) : Prop :=
  (G.induce V'ᶜ).lineGraph.chromaticNumber ≤ k

/-- Definitional expansion of `IsChromaticIndexVertexRemovalSet`. -/
lemma isChromaticIndexVertexRemovalSet_def (G : SimpleGraph V) (k : ℕ) (V' : Set V) :
    IsChromaticIndexVertexRemovalSet G k V' ↔ (G.induce V'ᶜ).lineGraph.chromaticNumber ≤ k :=
  Iff.rfl

@[simp, grind =]
theorem isChromaticIndexVertexRemovalSet_iff {G : SimpleGraph V} {k : ℕ} {V' : Set V} :
    IsChromaticIndexVertexRemovalSet G k V' ↔ (G.induce V'ᶜ).lineGraph.chromaticNumber ≤ k :=
  Iff.rfl

/-- The `k`-chromatic index vertex removal parameter of a simple graph `G`: the minimum number
of vertices whose deletion leaves a graph with chromatic index at most `k`. -/
noncomputable def chromaticIndexVertexRemoval (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf (Set.ncard '' {V' : Set V | IsChromaticIndexVertexRemovalSet G k V' ∧ V'.Finite})

/-- Definitional expansion of `chromaticIndexVertexRemoval`. -/
lemma chromaticIndexVertexRemoval_def (G : SimpleGraph V) (k : ℕ) :
    chromaticIndexVertexRemoval G k =
      sInf (Set.ncard '' {V' : Set V | IsChromaticIndexVertexRemovalSet G k V' ∧ V'.Finite}) := by
  rfl

/-- A vertex set `V'` is a minimum `k`-chromatic index vertex removal set for `G` if it is a
`k`-chromatic index vertex removal set of cardinality `chromaticIndexVertexRemoval G k`. -/
def IsMinChromaticIndexVertexRemovalSet (G : SimpleGraph V) (k : ℕ) (V' : Set V) : Prop :=
  IsChromaticIndexVertexRemovalSet G k V' ∧ V'.ncard = chromaticIndexVertexRemoval G k

/-- Definitional expansion of `IsMinChromaticIndexVertexRemovalSet`. -/
lemma isMinChromaticIndexVertexRemovalSet_def (G : SimpleGraph V) (k : ℕ) (V' : Set V) :
    IsMinChromaticIndexVertexRemovalSet G k V' ↔
      IsChromaticIndexVertexRemovalSet G k V' ∧ V'.ncard = chromaticIndexVertexRemoval G k :=
  Iff.rfl

@[simp, grind =]
theorem isMinChromaticIndexVertexRemovalSet_iff {G : SimpleGraph V} {k : ℕ} {V' : Set V} :
    IsMinChromaticIndexVertexRemovalSet G k V' ↔
      IsChromaticIndexVertexRemovalSet G k V' ∧ V'.ncard = chromaticIndexVertexRemoval G k :=
  Iff.rfl

/-- The full vertex set `Set.univ` is always a `k`-chromatic index vertex removal set. -/
lemma isChromaticIndexVertexRemovalSet_univ (G : SimpleGraph V) (k : ℕ) :
    IsChromaticIndexVertexRemovalSet G k Set.univ := by
  have hEmptyV : IsEmpty ↑(Set.univᶜ : Set V) := by rw [Set.compl_univ]; infer_instance
  have hEmptyE : IsEmpty (G.induce (Set.univᶜ : Set V)).edgeSet := by
    rw [Set.isEmpty_coe_sort]; ext e; induction e with | h a b => exact isEmptyElim a
  simp [IsChromaticIndexVertexRemovalSet]

private lemma chromaticIndexVertexRemoval_nonempty [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (Set.ncard '' {V' : Set V | IsChromaticIndexVertexRemovalSet G k V' ∧ V'.Finite}).Nonempty :=
  ⟨Nat.card V, Set.univ, ⟨isChromaticIndexVertexRemovalSet_univ G k, Set.toFinite _⟩,
    Set.ncard_univ V⟩

/-- Existence of a minimum `k`-chromatic index vertex removal set for every `k`. -/
theorem exists_isMinChromaticIndexVertexRemovalSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ V' : Set V, IsMinChromaticIndexVertexRemovalSet G k V' := by
  obtain ⟨V', hV', hcard⟩ := Nat.sInf_mem (chromaticIndexVertexRemoval_nonempty G k)
  exact ⟨V', hV'.1, hcard⟩

/-- Cardinality of any `k`-chromatic index vertex removal set bounds the parameter above. -/
theorem chromaticIndexVertexRemoval_le_ncard [Finite V] {G : SimpleGraph V} {k : ℕ} {V' : Set V}
    (hV' : IsChromaticIndexVertexRemovalSet G k V') :
    chromaticIndexVertexRemoval G k ≤ V'.ncard :=
  Nat.sInf_le ⟨V', ⟨hV', Set.toFinite V'⟩, rfl⟩

/-- Lower bound on `chromaticIndexVertexRemoval` from all `k`-chromatic index vertex sets. -/
theorem le_chromaticIndexVertexRemoval_of_forall [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (h : ∀ V' : Set V, IsChromaticIndexVertexRemovalSet G k V' → m ≤ V'.ncard) :
    m ≤ chromaticIndexVertexRemoval G k := by
  obtain ⟨V', hV', hcard⟩ := exists_isMinChromaticIndexVertexRemovalSet G k
  exact hcard ▸ h V' hV'

/-- Exact characterization of `chromaticIndexVertexRemoval G k = m` via witness and lower
bound. -/
theorem chromaticIndexVertexRemoval_eq_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} :
    chromaticIndexVertexRemoval G k = m ↔
      (∃ V' : Set V, IsChromaticIndexVertexRemovalSet G k V' ∧ V'.ncard = m) ∧
        (∀ V' : Set V, IsChromaticIndexVertexRemovalSet G k V' → m ≤ V'.ncard) := by
  constructor
  · rintro rfl
    obtain ⟨V', hV', hcard⟩ := exists_isMinChromaticIndexVertexRemovalSet G k
    exact ⟨⟨V', hV', hcard⟩, fun _ hW ↦ chromaticIndexVertexRemoval_le_ncard hW⟩
  · rintro ⟨⟨V', hV', rfl⟩, hmin⟩
    exact le_antisymm (chromaticIndexVertexRemoval_le_ncard hV')
      (le_chromaticIndexVertexRemoval_of_forall hmin)

/-- Trivial upper bound: `chromaticIndexVertexRemoval G k ≤ Nat.card V` for every `k`. -/
theorem chromaticIndexVertexRemoval_le_card [Finite V] (G : SimpleGraph V) (k : ℕ) :
    chromaticIndexVertexRemoval G k ≤ Nat.card V :=
  (chromaticIndexVertexRemoval_le_ncard (isChromaticIndexVertexRemovalSet_univ G k)).trans_eq
    (Set.ncard_univ V)

/-- Failure-state characterization for `chromaticIndexVertexRemoval`:
`chromaticIndexVertexRemoval G k = 0 ↔ G.lineGraph.chromaticNumber ≤ k`. -/
theorem chromaticIndexVertexRemoval_eq_zero_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    chromaticIndexVertexRemoval G k = 0 ↔ G.lineGraph.chromaticNumber ≤ k := by
  constructor
  · intro h0
    obtain ⟨V', hV', hcard⟩ := exists_isMinChromaticIndexVertexRemovalSet G k
    rw [h0, Set.ncard_eq_zero (Set.toFinite V')] at hcard
    subst hcard; rwa [← chromaticNumber_lineGraph_compl_empty_eq]
  · intro hle
    have hmem : IsChromaticIndexVertexRemovalSet G k ∅ := by
      rw [isChromaticIndexVertexRemovalSet_iff, chromaticNumber_lineGraph_compl_empty_eq]; exact hle
    exact Nat.eq_zero_of_le_zero
      ((chromaticIndexVertexRemoval_le_ncard hmem).trans_eq (Set.ncard_empty _))

/-- Graph isomorphisms preserve `k`-chromatic index vertex removal sets. -/
theorem isChromaticIndexVertexRemovalSet_image_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {k : ℕ} {V' : Set V} :
    IsChromaticIndexVertexRemovalSet G' k (e '' V') ↔ IsChromaticIndexVertexRemovalSet G k V' := by
  simp only [isChromaticIndexVertexRemovalSet_iff]
  rw [chromaticNumber_congr (induceComplIsoOfIso e V').lineGraph]

/-- Graph isomorphism invariance of `chromaticIndexVertexRemoval`. -/
theorem chromaticIndexVertexRemoval_congr {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    chromaticIndexVertexRemoval G k = chromaticIndexVertexRemoval G' k := by
  rw [chromaticIndexVertexRemoval_def, chromaticIndexVertexRemoval_def]
  refine sInf_image_ncard_iso_set e e.symm e.apply_symm_apply e.injective e.symm.injective
    fun _ ↦ ?_
  rw [Set.finite_image_iff e.injective.injOn]
  exact and_congr_left fun _ ↦ isChromaticIndexVertexRemovalSet_image_iso e

/-- Single-vertex deletion reduction for `chromaticIndexVertexRemoval` on homogeneous graphs. -/
theorem chromaticIndexVertexRemoval_eq_one_add_of_induce_iso [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hfail : ¬ G.lineGraph.chromaticNumber ≤ k)
    (hiso : ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H)) :
    chromaticIndexVertexRemoval G k = 1 + chromaticIndexVertexRemoval H k := by
  classical
  have hneV : Nonempty V := by
    by_contra h; rw [not_nonempty_iff] at h
    have hEmptyE : IsEmpty G.edgeSet := by
      rw [Set.isEmpty_coe_sort]; ext e; induction e with | h a b => exact isEmptyElim a
    exact hfail (by simp)
  apply le_antisymm
  · obtain ⟨v₀⟩ := hneV; obtain ⟨e⟩ := hiso v₀
    obtain ⟨S, hS, hScard⟩ :=
      exists_isMinChromaticIndexVertexRemovalSet (G.induce ({v₀}ᶜ : Set V)) k
    have heq : S.ncard = chromaticIndexVertexRemoval H k := by
      rw [hScard, chromaticIndexVertexRemoval_congr e k]
    have hV' : IsChromaticIndexVertexRemovalSet G k (insert v₀ ((↑) '' S)) := by
      rw [isChromaticIndexVertexRemovalSet_iff,
        ← chromaticNumber_congr induceComplSdiffSingletonIso.lineGraph]
      exact hS
    have hle := chromaticIndexVertexRemoval_le_ncard hV'
    rw [Set.ncard_insert_of_notMem (not_mem_image_compl_singleton_ci S),
      Set.ncard_image_of_injective S Subtype.coe_injective, heq] at hle
    omega
  · obtain ⟨T, hT, hTcard⟩ := exists_isMinChromaticIndexVertexRemovalSet G k
    have hTne : T.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; rintro rfl; apply hfail
      rw [← chromaticIndexVertexRemoval_eq_zero_iff, ← hTcard, Set.ncard_empty]
    obtain ⟨v, hv⟩ := hTne; obtain ⟨e⟩ := hiso v
    let S : Set ({x : V // x ∈ ({v}ᶜ : Set V)}) := (↑) ⁻¹' T
    have hS : IsChromaticIndexVertexRemovalSet (G.induce ({v}ᶜ : Set V)) k S := by
      rw [isChromaticIndexVertexRemovalSet_iff,
        chromaticNumber_congr (induceComplInsertIso hv).lineGraph]
      exact hT
    have hS_card : S.ncard = T.ncard - 1 := by
      rw [← Set.ncard_image_of_injective S Subtype.coe_injective,
        image_coe_preimage_eq_sdiff_ci T, Set.ncard_sdiff_singleton_of_mem hv]
    have hpos : 1 ≤ T.ncard := Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hv)
    have hH_le : chromaticIndexVertexRemoval H k ≤ S.ncard := by
      rw [← chromaticIndexVertexRemoval_congr e k]; exact chromaticIndexVertexRemoval_le_ncard hS
    omega

end ChromaticIndexVertexRemoval

end Papers.arxiv_2212_01284
