module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Mulry, Mia DeStefano, Mason Nakamura,
Rodrigo Rios, and Nathan Shank, "Graph Coloring as a Measure of Network Vulnerability",
arXiv:2212.01284 (v1), https://arxiv.org/abs/2212.01284. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2212_01284.ChromaticIndex

/-!
# Chromatic Index Mixed Removal Parameter

Definitions and general API for the chromatic index mixed removal parameter (§3.3), following
Grace Mulry, Mia DeStefano, Mason Nakamura, Rodrigo Rios, and Nathan Shank,
*Graph Coloring as a Measure of Network Vulnerability*, `arXiv:2212.01284v1`
(`GraphColorV1.tex`).

All theorems are proved in Lean under standard Lean axioms.

## Main declarations

- `IsChromaticIndexMixedRemovalSet`, `chromaticIndexMixedRemoval`,
  `IsMinChromaticIndexMixedRemovalSet`.
- `exists_isMinChromaticIndexMixedRemovalSet`, `chromaticIndexMixedRemoval_le_ncard`,
  `le_chromaticIndexMixedRemoval_of_forall`, `chromaticIndexMixedRemoval_eq_iff`.
- `chromaticIndexMixedRemoval_le_chromaticIndexEdgeRemoval_induce`,
  `le_chromaticIndexMixedRemoval_of_forall_induce`, `chromaticIndexMixedRemoval_zero`,
  `chromaticIndexMixedRemoval_eq_zero_of_chromaticIndexVertexRemoval_le`,
  `chromaticIndexMixedRemoval_congr`, `chromaticIndexMixedRemoval_eq_of_induce_iso`.

## Source correspondence

Anchored to `GraphColorV1.tex`:

- §3.3 (`\label{ChromIndexMixedRemoval}`): definitions, `j = 0` reduction to edge removal,
  mixed-to-vertex vanishing bound (`j ≥ chromaticIndexVertexRemoval G k`), and homogeneous
  single-vertex deletion reduction.

-/

public section

namespace Papers.arxiv_2212_01284

open SimpleGraph

variable {V W : Type*}

section Helpers

private lemma induce_deleteEdges_comm_ci {G : SimpleGraph V} (E' : Set (Sym2 V)) (S : Set V) :
    (G.deleteEdges E').induce S = (G.induce S).deleteEdges (Sym2.map (↑) ⁻¹' E') := by
  ext ⟨a, ha⟩ ⟨b, hb⟩; simp [deleteEdges_adj]

private lemma image_coe_preimage_eq_sdiff_cim {v : V} (T : Set V) :
    ((↑) '' ((↑) ⁻¹' T : Set ({x : V // x ∈ ({v}ᶜ : Set V)})) : Set V) = T \ {v} := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_compl_iff,
    Set.mem_singleton_iff, exists_and_right, exists_eq_right, Set.mem_sdiff]
  tauto

private lemma chromaticNumber_lineGraph_compl_empty_eq_cim {G : SimpleGraph V} :
    (G.induce (∅ : Set V)ᶜ).lineGraph.chromaticNumber = G.lineGraph.chromaticNumber := by
  rw [Set.compl_empty]; exact chromaticNumber_congr (induceUnivIso G).lineGraph

private lemma card_compl_singleton_cim (v : V) :
    Nat.card ({x : V // x ∈ ({v}ᶜ : Set V)}) = Nat.card V - 1 := by
  rw [Nat.card_coe_set_eq, Set.ncard_compl ({v} : Set V) (Set.finite_singleton v),
    Set.ncard_singleton]

private lemma sym2_not_mem_insert_val_cim {v₀ : V}
    (S₀ : Set ({x : V // x ∈ ({v₀}ᶜ : Set V)})) :
    v₀ ∉ ((↑) '' S₀ : Set V) := by
  rintro ⟨⟨x, hx⟩, _, hxeq⟩; exact hx (hxeq ▸ rfl)

private lemma sym2_map_preimage_image_val_cim {S : Set V} (F' : Set (Sym2 ↑S)) :
    Sym2.map (↑) ⁻¹' (Sym2.map ((↑) : ↑S → V) '' F') = F' := by
  ext e; simp [(Sym2.map.injective Subtype.coe_injective).eq_iff]

private lemma ncard_preimage_sym2_val_le_cim {S : Set V} [Finite V] (E' : Set (Sym2 V)) :
    (Sym2.map ((↑) : ↑S → V) ⁻¹' E').ncard ≤ E'.ncard := by
  have hinj : Function.Injective (Sym2.map ((↑) : ↑S → V)) :=
    Sym2.map.injective Subtype.coe_injective
  rw [← Set.ncard_image_of_injective (Sym2.map (↑) ⁻¹' E') hinj]
  exact Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite _)

end Helpers

/-! ### §3.3 Chromatic Index with Mixed Removal -/

section ChromaticIndexMixedRemoval

/-- A set of edges `E'` is a `k`-chromatic index `j`-mixed edge removal set for `G` if
`E' ⊆ G.edgeSet` and there exists a vertex set `V'` with `V'.ncard = j` such that deleting `V'`
and `E'` leaves a graph with chromatic index at most `k`. -/
def IsChromaticIndexMixedRemovalSet (G : SimpleGraph V) (k j : ℕ) (E' : Set (Sym2 V)) : Prop :=
  E' ⊆ G.edgeSet ∧
    ∃ V' : Set V, V'.Finite ∧ V'.ncard = j ∧
      ((G.deleteEdges E').induce V'ᶜ).lineGraph.chromaticNumber ≤ k

/-- Definitional expansion of `IsChromaticIndexMixedRemovalSet`. -/
lemma isChromaticIndexMixedRemovalSet_def (G : SimpleGraph V) (k j : ℕ) (E' : Set (Sym2 V)) :
    IsChromaticIndexMixedRemovalSet G k j E' ↔
      E' ⊆ G.edgeSet ∧
        ∃ V' : Set V, V'.Finite ∧ V'.ncard = j ∧
          ((G.deleteEdges E').induce V'ᶜ).lineGraph.chromaticNumber ≤ k := Iff.rfl

@[simp, grind =]
theorem isChromaticIndexMixedRemovalSet_iff {G : SimpleGraph V} {k j : ℕ}
    {E' : Set (Sym2 V)} :
    IsChromaticIndexMixedRemovalSet G k j E' ↔
      E' ⊆ G.edgeSet ∧
        ∃ V' : Set V, V'.Finite ∧ V'.ncard = j ∧
          ((G.deleteEdges E').induce V'ᶜ).lineGraph.chromaticNumber ≤ k := Iff.rfl

/-- The `k`-chromatic index `j`-mixed edge removal parameter of a simple graph `G`: the minimum
number of edges that must be removed after removing `j` vertices to achieve chromatic index at
most `k`. -/
noncomputable def chromaticIndexMixedRemoval (G : SimpleGraph V) (k j : ℕ) : ℕ :=
  sInf (Set.ncard '' {E' : Set (Sym2 V) | IsChromaticIndexMixedRemovalSet G k j E' ∧ E'.Finite})

/-- Definitional expansion of `chromaticIndexMixedRemoval`. -/
lemma chromaticIndexMixedRemoval_def (G : SimpleGraph V) (k j : ℕ) :
    chromaticIndexMixedRemoval G k j =
      sInf (Set.ncard ''
        {E' : Set (Sym2 V) | IsChromaticIndexMixedRemovalSet G k j E' ∧ E'.Finite}) := by
  rfl

/-- An edge set `E'` is a minimum `k`-chromatic index `j`-mixed edge removal set for `G` if it is
a `k`-chromatic index `j`-mixed edge removal set of cardinality
`chromaticIndexMixedRemoval G k j`. -/
def IsMinChromaticIndexMixedRemovalSet (G : SimpleGraph V) (k j : ℕ)
    (E' : Set (Sym2 V)) : Prop :=
  IsChromaticIndexMixedRemovalSet G k j E' ∧ E'.ncard = chromaticIndexMixedRemoval G k j

/-- Definitional expansion of `IsMinChromaticIndexMixedRemovalSet`. -/
lemma isMinChromaticIndexMixedRemovalSet_def (G : SimpleGraph V) (k j : ℕ) (E' : Set (Sym2 V)) :
    IsMinChromaticIndexMixedRemovalSet G k j E' ↔
      IsChromaticIndexMixedRemovalSet G k j E' ∧ E'.ncard = chromaticIndexMixedRemoval G k j :=
  Iff.rfl

@[simp, grind =]
theorem isMinChromaticIndexMixedRemovalSet_iff {G : SimpleGraph V} {k j : ℕ}
    {E' : Set (Sym2 V)} :
    IsMinChromaticIndexMixedRemovalSet G k j E' ↔
      IsChromaticIndexMixedRemovalSet G k j E' ∧ E'.ncard = chromaticIndexMixedRemoval G k j :=
  Iff.rfl

/-- Whenever `j ≤ Nat.card V`, `G.edgeSet` is a `k`-chromatic index `j`-mixed edge removal
set. -/
lemma isChromaticIndexMixedRemovalSet_edgeSet [Finite V] {G : SimpleGraph V} {k j : ℕ}
    (hj : j ≤ Nat.card V) :
    IsChromaticIndexMixedRemovalSet G k j G.edgeSet := by
  have hj' : j ≤ (Set.univ : Set V).ncard := by simpa using hj
  obtain ⟨V', _, hV'card⟩ := Set.exists_subset_card_eq hj'
  refine ⟨Set.Subset.rfl, V', Set.toFinite V', hV'card, ?_⟩
  have hbot : (G.deleteEdges G.edgeSet).induce V'ᶜ = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩; simp [deleteEdges_eq_bot.mpr Set.Subset.rfl]
  rw [hbot]
  have hEmptyE : IsEmpty (⊥ : SimpleGraph ↑V'ᶜ).edgeSet := by simp [Set.isEmpty_coe_sort]
  simp

private lemma chromaticIndexMixedRemoval_nonempty [Finite V] {G : SimpleGraph V} {k j : ℕ}
    (hj : j ≤ Nat.card V) :
    (Set.ncard '' {E' : Set (Sym2 V) |
      IsChromaticIndexMixedRemovalSet G k j E' ∧ E'.Finite}).Nonempty :=
  ⟨G.edgeSet.ncard, G.edgeSet, ⟨isChromaticIndexMixedRemovalSet_edgeSet hj, Set.toFinite _⟩, rfl⟩

/-- Existence of a minimum `k`-chromatic index `j`-mixed edge removal set when `j ≤ Nat.card V`. -/
theorem exists_isMinChromaticIndexMixedRemovalSet [Finite V] (G : SimpleGraph V) {k j : ℕ}
    (hj : j ≤ Nat.card V) :
    ∃ E' : Set (Sym2 V), IsMinChromaticIndexMixedRemovalSet G k j E' := by
  obtain ⟨E', hE', hcard⟩ := Nat.sInf_mem (chromaticIndexMixedRemoval_nonempty (G := G) hj)
  exact ⟨E', hE'.1, hcard⟩

/-- Cardinality of any `k`-chromatic index `j`-mixed edge removal set bounds the parameter. -/
theorem chromaticIndexMixedRemoval_le_ncard [Finite V] {G : SimpleGraph V} {k j : ℕ}
    {E' : Set (Sym2 V)} (hE' : IsChromaticIndexMixedRemovalSet G k j E') :
    chromaticIndexMixedRemoval G k j ≤ E'.ncard :=
  Nat.sInf_le ⟨E', ⟨hE', Set.toFinite E'⟩, rfl⟩

/-- Lower bound on `chromaticIndexMixedRemoval` from all `k`-chromatic index `j`-mixed sets. -/
theorem le_chromaticIndexMixedRemoval_of_forall [Finite V] {G : SimpleGraph V} {k j m : ℕ}
    (hj : j ≤ Nat.card V)
    (h : ∀ E' : Set (Sym2 V), IsChromaticIndexMixedRemovalSet G k j E' → m ≤ E'.ncard) :
    m ≤ chromaticIndexMixedRemoval G k j := by
  obtain ⟨E', hE', hcard⟩ := exists_isMinChromaticIndexMixedRemovalSet G hj
  exact hcard ▸ h E' hE'

/-- Exact characterization of `chromaticIndexMixedRemoval G k j = m` via witness and lower
bound. -/
theorem chromaticIndexMixedRemoval_eq_iff [Finite V] {G : SimpleGraph V} {k j m : ℕ}
    (hj : j ≤ Nat.card V) :
    chromaticIndexMixedRemoval G k j = m ↔
      (∃ E' : Set (Sym2 V), IsChromaticIndexMixedRemovalSet G k j E' ∧ E'.ncard = m) ∧
        (∀ E' : Set (Sym2 V), IsChromaticIndexMixedRemovalSet G k j E' → m ≤ E'.ncard) := by
  constructor
  · rintro rfl
    obtain ⟨E', hE', hcard⟩ := exists_isMinChromaticIndexMixedRemovalSet G hj
    exact ⟨⟨E', hE', hcard⟩, fun _ hF ↦ chromaticIndexMixedRemoval_le_ncard hF⟩
  · rintro ⟨⟨E', hE', rfl⟩, hmin⟩
    exact le_antisymm (chromaticIndexMixedRemoval_le_ncard hE')
      (le_chromaticIndexMixedRemoval_of_forall hj hmin)

/-- Upper bound: `chromaticIndexMixedRemoval G k j ≤ chromaticIndexEdgeRemoval (G.induce V'ᶜ) k`
for any `V'` with `V'.ncard = j`. -/
theorem chromaticIndexMixedRemoval_le_chromaticIndexEdgeRemoval_induce [Finite V]
    {G : SimpleGraph V} {k j : ℕ} {V' : Set V} (hV' : V'.ncard = j) :
    chromaticIndexMixedRemoval G k j ≤ chromaticIndexEdgeRemoval (G.induce V'ᶜ) k := by
  obtain ⟨F', hF'⟩ := exists_isMinChromaticIndexEdgeRemovalSet (G.induce V'ᶜ) k
  rw [isMinChromaticIndexEdgeRemovalSet_iff, isChromaticIndexEdgeRemovalSet_iff] at hF'
  let E' : Set (Sym2 V) := Sym2.map (↑) '' F'
  have hE' : IsChromaticIndexMixedRemovalSet G k j E' := by
    refine ⟨?_, V', Set.toFinite V', hV', ?_⟩
    · rintro y ⟨e, he, rfl⟩
      have he' : e ∈ (G.induce V'ᶜ).edgeSet := hF'.1.1 he
      induction e with | h a b => exact he'
    · rw [induce_deleteEdges_comm_ci, sym2_map_preimage_image_val_cim F']; exact hF'.1.2
  have hcard_le : E'.ncard ≤ F'.ncard :=
    (Set.ncard_image_of_injective F' (Sym2.map.injective Subtype.coe_injective)).le
  exact (chromaticIndexMixedRemoval_le_ncard hE').trans (hcard_le.trans_eq hF'.2)

/-- Mixed-to-induced-edge lower bound for chromatic index: if every `V'` of size `j` satisfies
`m ≤ chromaticIndexEdgeRemoval (G.induce V'ᶜ) k`, then `m ≤ chromaticIndexMixedRemoval G k j`
(when `j ≤ Nat.card V`). -/
theorem le_chromaticIndexMixedRemoval_of_forall_induce [Finite V] {G : SimpleGraph V}
    {k j m : ℕ} (hj : j ≤ Nat.card V)
    (h : ∀ V' : Set V, V'.ncard = j → m ≤ chromaticIndexEdgeRemoval (G.induce V'ᶜ) k) :
    m ≤ chromaticIndexMixedRemoval G k j := by
  refine le_chromaticIndexMixedRemoval_of_forall hj fun E' hE' ↦ ?_
  obtain ⟨hE'sub, V', _, hV'card, hchr⟩ := hE'
  have hF' : IsChromaticIndexEdgeRemovalSet (G.induce V'ᶜ) k (Sym2.map (↑) ⁻¹' E') := by
    rw [isChromaticIndexEdgeRemovalSet_iff]
    exact ⟨fun e he ↦ by induction e with | h a b => exact hE'sub he,
      by rwa [← induce_deleteEdges_comm_ci]⟩
  exact (h V' hV'card).trans
    ((chromaticIndexEdgeRemoval_le_ncard hF').trans (ncard_preimage_sym2_val_le_cim E'))

/-- Chromatic index mixed removal with `j = 0` vertices equals edge removal. -/
@[simp]
theorem chromaticIndexMixedRemoval_zero [Finite V] (G : SimpleGraph V) (k : ℕ) :
    chromaticIndexMixedRemoval G k 0 = chromaticIndexEdgeRemoval G k := by
  have himg : Set.ncard '' {E' : Set (Sym2 V) |
        IsChromaticIndexMixedRemovalSet G k 0 E' ∧ E'.Finite} =
      Set.ncard '' {E' : Set (Sym2 V) | IsChromaticIndexEdgeRemovalSet G k E' ∧ E'.Finite} := by
    ext m
    constructor
    · rintro ⟨E', ⟨⟨hsub, V', _, hV', hchr⟩, hE'fin⟩, rfl⟩
      rw [Set.ncard_eq_zero (Set.toFinite V')] at hV'; subst hV'
      refine ⟨E', ⟨?_, hE'fin⟩, rfl⟩
      rw [isChromaticIndexEdgeRemovalSet_iff]
      exact ⟨hsub, by rwa [chromaticNumber_lineGraph_compl_empty_eq_cim] at hchr⟩
    · rintro ⟨E', ⟨hE', hE'fin⟩, rfl⟩
      rw [isChromaticIndexEdgeRemovalSet_iff] at hE'
      exact ⟨E', ⟨⟨hE'.1, ∅, Set.finite_empty, Set.ncard_empty _,
        by rw [chromaticNumber_lineGraph_compl_empty_eq_cim]; exact hE'.2⟩, hE'fin⟩, rfl⟩
  rw [chromaticIndexMixedRemoval_def, chromaticIndexEdgeRemoval_def, himg]

/-- If `chromaticIndexVertexRemoval G k ≤ j` and `j ≤ Nat.card V`, then
`chromaticIndexMixedRemoval G k j = 0`. -/
theorem chromaticIndexMixedRemoval_eq_zero_of_chromaticIndexVertexRemoval_le [Finite V]
    {G : SimpleGraph V} {k j : ℕ} (h : chromaticIndexVertexRemoval G k ≤ j)
    (hj : j ≤ Nat.card V) :
    chromaticIndexMixedRemoval G k j = 0 := by
  obtain ⟨V₀, hV₀⟩ := exists_isMinChromaticIndexVertexRemovalSet G k
  rw [isMinChromaticIndexVertexRemovalSet_iff, isChromaticIndexVertexRemovalSet_iff] at hV₀
  have hV₀_le : V₀.ncard ≤ j := hV₀.2.symm ▸ h
  have hjuniv : j ≤ (Set.univ : Set V).ncard := by simpa using hj
  obtain ⟨V', hV₀V', _, hV'card⟩ :=
    Set.exists_subsuperset_card_eq (Set.subset_univ V₀) hV₀_le hjuniv
  have hmem : IsChromaticIndexMixedRemovalSet G k j ∅ := by
    refine ⟨Set.empty_subset _, V', Set.toFinite V', hV'card, ?_⟩
    rw [deleteEdges_empty]
    have hle : (G.induce V'ᶜ).lineGraph.chromaticNumber ≤
        (G.induce V₀ᶜ).lineGraph.chromaticNumber := by
      let emb : G.induce V'ᶜ ↪g G.induce V₀ᶜ :=
        G.induceHomOfLE (Set.compl_subset_compl.mpr hV₀V')
      exact chromaticNumber_mono_of_hom emb.toCopy.toLineGraphEmbedding.toHom
    exact hle.trans hV₀.1
  exact Nat.eq_zero_of_le_zero
    ((chromaticIndexMixedRemoval_le_ncard hmem).trans_eq (Set.ncard_empty _))

/-- Graph isomorphisms preserve `k`-chromatic index `j`-mixed edge removal sets. -/
theorem isChromaticIndexMixedRemovalSet_map_iso {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') {k j : ℕ} {E' : Set (Sym2 V)} :
    IsChromaticIndexMixedRemovalSet G' k j (Sym2.map e '' E') ↔
      IsChromaticIndexMixedRemovalSet G k j E' := by
  have hiso : ∀ (E₀ : Set (Sym2 V)) (S₀ : Set V),
      ((G.deleteEdges E₀).induce S₀ᶜ).lineGraph.chromaticNumber =
        ((G'.deleteEdges (Sym2.map e '' E₀)).induce (e '' S₀)ᶜ).lineGraph.chromaticNumber := by
    intro E₀ S₀
    have hiso' := induceComplIsoOfIso (deleteEdgesIsoOfIso e E₀) S₀
    rw [coe_deleteEdgesIsoOfIso] at hiso'
    exact chromaticNumber_congr hiso'.lineGraph
  constructor
  · rintro ⟨hsub, W', hW'fin, hW', hchr⟩
    refine ⟨fun x hx ↦ (e.map_mem_edgeSet_iff).mp (hsub ⟨x, hx, rfl⟩), e.symm '' W',
      hW'fin.image _, ?_, ?_⟩
    · rw [Set.ncard_image_of_injective W' e.symm.injective, hW']
    · have himgW : (e '' (e.symm '' W') : Set W) = W' := by ext y; simp
      have hchr' := hiso E' (e.symm '' W')
      rw [himgW] at hchr'; rwa [hchr']
  · rintro ⟨hsub, V', hV'fin, hV', hchr⟩
    refine ⟨?_, e '' V', hV'fin.image _, ?_, ?_⟩
    · rintro y ⟨x, hx, rfl⟩; exact (e.map_mem_edgeSet_iff).mpr (hsub hx)
    · rw [Set.ncard_image_of_injective V' e.injective, hV']
    · rwa [← hiso E' V']

/-- Graph isomorphism invariance of `chromaticIndexMixedRemoval`. -/
theorem chromaticIndexMixedRemoval_congr {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') (k j : ℕ) :
    chromaticIndexMixedRemoval G k j = chromaticIndexMixedRemoval G' k j := by
  rw [chromaticIndexMixedRemoval_def, chromaticIndexMixedRemoval_def]
  refine sInf_image_ncard_iso_set (Sym2.map e) (Sym2.map e.symm)
    (fun y ↦ by induction y with | h a b => simp)
    (Sym2.map.injective e.injective) (Sym2.map.injective e.symm.injective) fun _ ↦ ?_
  rw [Set.finite_image_iff (Sym2.map.injective e.injective).injOn]
  exact and_congr_left fun _ ↦ isChromaticIndexMixedRemovalSet_map_iso e

/-- Single-vertex deletion reduction for `chromaticIndexMixedRemoval` on homogeneous graphs. -/
theorem chromaticIndexMixedRemoval_eq_of_induce_iso [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} {k j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ Nat.card V)
    (hiso : ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H)) :
    chromaticIndexMixedRemoval G k j = chromaticIndexMixedRemoval H k (j - 1) := by
  have hneV : Nonempty V := by
    by_contra h; rw [not_nonempty_iff] at h
    have hcard0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (Or.inl h); omega
  apply le_antisymm
  · obtain ⟨v₀⟩ := hneV; obtain ⟨e⟩ := hiso v₀
    have hj_sub : j - 1 ≤ Nat.card ({x : V // x ∈ ({v₀}ᶜ : Set V)}) := by
      rw [card_compl_singleton_cim]; omega
    obtain ⟨F', hF', hF'card⟩ :=
      exists_isMinChromaticIndexMixedRemovalSet (G.induce ({v₀}ᶜ : Set V)) (k := k) hj_sub
    have heq : F'.ncard = chromaticIndexMixedRemoval H k (j - 1) := by
      rw [hF'card, chromaticIndexMixedRemoval_congr e k (j - 1)]
    obtain ⟨hF'sub, S₀, _, hS₀card, hF'chr⟩ := hF'
    let E' : Set (Sym2 V) := Sym2.map (↑) '' F'
    let V' : Set V := insert v₀ ((↑) '' S₀)
    have hV'card : V'.ncard = j := by
      rw [Set.ncard_insert_of_notMem (sym2_not_mem_insert_val_cim S₀),
        Set.ncard_image_of_injective S₀ Subtype.coe_injective, hS₀card]; omega
    have hE' : IsChromaticIndexMixedRemovalSet G k j E' := by
      refine ⟨?_, V', Set.toFinite V', hV'card, ?_⟩
      · rintro y ⟨a, ha, rfl⟩
        have ha' : a ∈ (G.induce ({v₀}ᶜ : Set V)).edgeSet := hF'sub ha
        induction a with | h x y => exact ha'
      · rw [← chromaticNumber_congr induceComplSdiffSingletonIso.lineGraph,
          induce_deleteEdges_comm_ci, sym2_map_preimage_image_val_cim F']
        exact hF'chr
    have hE'card : E'.ncard ≤ F'.ncard :=
      (Set.ncard_image_of_injective F' (Sym2.map.injective Subtype.coe_injective)).le
    exact (chromaticIndexMixedRemoval_le_ncard hE').trans (hE'card.trans_eq heq)
  · refine le_chromaticIndexMixedRemoval_of_forall hj2 fun E' hE' ↦ ?_
    obtain ⟨hE'sub, V', _, hV'card, hchr⟩ := hE'
    have hV'ne : V'.Nonempty := by rw [← Set.ncard_pos (Set.toFinite V'), hV'card]; omega
    obtain ⟨v, hv⟩ := hV'ne; obtain ⟨e⟩ := hiso v
    rw [← chromaticIndexMixedRemoval_congr e k (j - 1)]
    let S : Set ({x : V // x ∈ ({v}ᶜ : Set V)}) := (↑) ⁻¹' V'
    have hS_card : S.ncard = j - 1 := by
      rw [← Set.ncard_image_of_injective S Subtype.coe_injective,
        image_coe_preimage_eq_sdiff_cim V', Set.ncard_sdiff_singleton_of_mem hv, hV'card]
    have hF' : IsChromaticIndexMixedRemovalSet (G.induce ({v}ᶜ : Set V)) k (j - 1)
        (Sym2.map (↑) ⁻¹' E') := by
      refine ⟨fun a ha ↦ ?_, S, Set.toFinite S, hS_card, ?_⟩
      · induction a with | h x y => exact hE'sub ha
      · rw [← induce_deleteEdges_comm_ci]
        rwa [chromaticNumber_congr (induceComplInsertIso hv).lineGraph]
    exact (chromaticIndexMixedRemoval_le_ncard hF').trans (ncard_preimage_sym2_val_le_cim E')

end ChromaticIndexMixedRemoval

end Papers.arxiv_2212_01284
