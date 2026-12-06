module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BaireToast
public import PaperLib.SetTheory.Descriptive.ContinuousGraph
public import Mathlib.Computability.RE
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Multiset.Replicate

/-!
# Core Definitions for Computable vs Descriptive Combinatorics of Local Problems on Trees

This module defines the half-edge model of `Δ`-regular graphs, locally checkable labeling problems
(LCLs), the four complexity/descriptive classes `BAIRE`, `CONTINUOUS`, `COMPUTABLE`, and `HCOMP`,
fullness, computable toasts, greediness, and graph-homomorphism LCLs from Felix Weilacher,
*Computable vs Descriptive Combinatorics of Local Problems on Trees* (`arXiv:2208.06689`).
-/

public section

namespace Papers.arxiv_2208_06689

open Set

/-! ### Section 1: Half-Edge `Δ`-Regular Graphs (Definition 1, `def:graph`) -/

/-- A `Δ`-regular graph in the half-edge model (Definition 1, `def:graph`), given by a subset
`halfEdges ⊆ X × E` of half-edges such that each vertex is incident to exactly `Δ` edges, each
edge has `1` (virtual) or `2` (true) endpoints, and distinct vertices share at most one incident
edge. -/
structure RegGraph (Δ : ℕ) (X E : Type*) where
  /-- Set of half-edges `G ⊆ X × E` defining the incidence relation. -/
  halfEdges : Set (X × E)
  incidentEdges_finite : ∀ x : X, {e : E | (x, e) ∈ halfEdges}.Finite
  incidentEdges_ncard : ∀ x : X, {e : E | (x, e) ∈ halfEdges}.ncard = Δ
  endpoints_finite : ∀ e : E, {x : X | (x, e) ∈ halfEdges}.Finite
  endpoints_ncard : ∀ e : E,
    {x : X | (x, e) ∈ halfEdges}.ncard = 1 ∨ {x : X | (x, e) ∈ halfEdges}.ncard = 2
  unique_edge : ∀ ⦃x y : X⦄, x ≠ y →
    {e : E | (x, e) ∈ halfEdges ∧ (y, e) ∈ halfEdges}.Subsingleton

namespace RegGraph

variable {Δ : ℕ} {X E : Type*}

/-- Vertex `x` is incident to edge `e` in `G`, i.e., `(x, e) ∈ G.halfEdges`. -/
abbrev inc (G : RegGraph Δ X E) (x : X) (e : E) : Prop :=
  (x, e) ∈ G.halfEdges

@[simp] lemma inc_def (G : RegGraph Δ X E) (x : X) (e : E) :
    G.inc x e ↔ (x, e) ∈ G.halfEdges := by rfl

/-- A half-edge of `G` is a pair `(x, e) ∈ X × E` with `G.inc x e`. -/
abbrev HalfEdge (G : RegGraph Δ X E) := {p : X × E // G.inc p.1 p.2}

/-- The finite set of edges incident to a vertex `x`. -/
noncomputable def incidentEdges (G : RegGraph Δ X E) (x : X) : Finset E :=
  (G.incidentEdges_finite x).toFinset

lemma incidentEdges_def (G : RegGraph Δ X E) (x : X) :
    G.incidentEdges x = (G.incidentEdges_finite x).toFinset := by rfl

@[simp] lemma mem_incidentEdges (G : RegGraph Δ X E) {x : X} {e : E} :
    e ∈ G.incidentEdges x ↔ G.inc x e := by
  show e ∈ G.incidentEdges x ↔ G.inc x e
  exact Set.Finite.mem_toFinset _

@[simp] lemma card_incidentEdges (G : RegGraph Δ X E) (x : X) :
    (G.incidentEdges x).card = Δ := by
  rw [incidentEdges, ← Set.ncard_eq_toFinset_card _ (G.incidentEdges_finite x),
    G.incidentEdges_ncard x]

/-- The finite set of endpoints of an edge `e`. -/
noncomputable def endpoints (G : RegGraph Δ X E) (e : E) : Finset X :=
  (G.endpoints_finite e).toFinset

lemma endpoints_def (G : RegGraph Δ X E) (e : E) :
    G.endpoints e = (G.endpoints_finite e).toFinset := by rfl

@[simp] lemma mem_endpoints (G : RegGraph Δ X E) {e : E} {x : X} :
    x ∈ G.endpoints e ↔ G.inc x e := by
  show x ∈ G.endpoints e ↔ G.inc x e
  exact Set.Finite.mem_toFinset _

lemma card_endpoints (G : RegGraph Δ X E) (e : E) :
    (G.endpoints e).card = 1 ∨ (G.endpoints e).card = 2 := by
  rw [endpoints, ← Set.ncard_eq_toFinset_card _ (G.endpoints_finite e)]
  exact G.endpoints_ncard e

/-- An edge is true if it has two distinct endpoints. -/
def IsTrueEdge (G : RegGraph Δ X E) (e : E) : Prop :=
  (G.endpoints e).card = 2

lemma isTrueEdge_iff (G : RegGraph Δ X E) {e : E} :
    G.IsTrueEdge e ↔ (G.endpoints e).card = 2 := by rfl

lemma isTrueEdge_iff_exists_ne (G : RegGraph Δ X E) {e : E} :
    G.IsTrueEdge e ↔ ∃ x y : X, x ≠ y ∧ G.inc x e ∧ G.inc y e := by
  classical
  rw [isTrueEdge_iff]
  constructor
  · intro h
    rw [Finset.card_eq_two] at h
    obtain ⟨x, y, hxy, heq⟩ := h
    refine ⟨x, y, hxy, ?_, ?_⟩
    · exact (G.mem_endpoints).mp (heq ▸ Finset.mem_insert_self x {y})
    · exact (G.mem_endpoints).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hge : 2 ≤ (G.endpoints e).card := by
      have hsub : ({x, y} : Finset X) ⊆ G.endpoints e := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact (G.mem_endpoints).mpr ‹_›
      calc 2 = ({x, y} : Finset X).card := (Finset.card_pair hxy).symm
        _ ≤ (G.endpoints e).card := Finset.card_le_card hsub
    rcases G.card_endpoints e with h1 | h2
    · omega
    · exact h2

/-- An edge is virtual if it has a unique endpoint. -/
def IsVirtualEdge (G : RegGraph Δ X E) (e : E) : Prop :=
  (G.endpoints e).card = 1

lemma isVirtualEdge_iff (G : RegGraph Δ X E) {e : E} :
    G.IsVirtualEdge e ↔ (G.endpoints e).card = 1 := by rfl

lemma isVirtualEdge_iff_not_isTrueEdge (G : RegGraph Δ X E) {e : E} :
    G.IsVirtualEdge e ↔ ¬ G.IsTrueEdge e := by
  rw [isVirtualEdge_iff, isTrueEdge_iff]
  rcases G.card_endpoints e with h | h <;> simp [h]

lemma isTrueEdge_or_isVirtualEdge (G : RegGraph Δ X E) (e : E) :
    G.IsTrueEdge e ∨ G.IsVirtualEdge e := by
  rw [isTrueEdge_iff, isVirtualEdge_iff]
  exact (G.card_endpoints e).symm

/-- The underlying traditional simple graph `Ḡ` on `X` given by true-edge adjacency. -/
def toSimpleGraph (G : RegGraph Δ X E) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ e : E, G.inc x e ∧ G.inc y e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hx, hy⟩ ↦ ⟨hy, hx⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] lemma toSimpleGraph_adj (G : RegGraph Δ X E) {x y : X} :
    G.toSimpleGraph.Adj x y ↔ x ≠ y ∧ ∃ e : E, G.inc x e ∧ G.inc y e := by rfl

/-- The unique true edge joining two adjacent vertices in `G.toSimpleGraph`. -/
noncomputable def edgeOfAdj (G : RegGraph Δ X E) {x y : X} (h : G.toSimpleGraph.Adj x y) : E :=
  Classical.choose h.2

lemma edgeOfAdj_inc_left (G : RegGraph Δ X E) {x y : X} (h : G.toSimpleGraph.Adj x y) :
    G.inc x (G.edgeOfAdj h) := by
  show G.inc x (G.edgeOfAdj h)
  exact (Classical.choose_spec h.2).1

lemma edgeOfAdj_inc_right (G : RegGraph Δ X E) {x y : X} (h : G.toSimpleGraph.Adj x y) :
    G.inc y (G.edgeOfAdj h) := by
  show G.inc y (G.edgeOfAdj h)
  exact (Classical.choose_spec h.2).2

lemma edgeOfAdj_unique (G : RegGraph Δ X E) {x y : X} (h : G.toSimpleGraph.Adj x y)
    {e : E} (hx : G.inc x e) (hy : G.inc y e) : e = G.edgeOfAdj h :=
  G.unique_edge h.1 ⟨hx, hy⟩ ⟨G.edgeOfAdj_inc_left h, G.edgeOfAdj_inc_right h⟩

lemma edgeOfAdj_symm (G : RegGraph Δ X E) {x y : X} (h : G.toSimpleGraph.Adj x y) :
    G.edgeOfAdj h.symm = G.edgeOfAdj h :=
  G.edgeOfAdj_unique h (G.edgeOfAdj_inc_right h.symm) (G.edgeOfAdj_inc_left h.symm)

lemma endpoints_eq_pair_of_inc_ne [DecidableEq X] (G : RegGraph Δ X E) {e : E} {x y : X}
    (hxy : x ≠ y) (hx : G.inc x e) (hy : G.inc y e) :
    G.endpoints e = {x, y} := by
  have hsub : ({x, y} : Finset X) ⊆ G.endpoints e := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact (G.mem_endpoints).mpr ‹_›
  have hcard : (G.endpoints e).card = ({x, y} : Finset X).card := by
    rw [Finset.card_pair hxy]
    exact (G.isTrueEdge_iff_exists_ne).mpr ⟨x, y, hxy, hx, hy⟩
  exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

lemma eq_or_eq_of_inc_of_ne (G : RegGraph Δ X E) {e : E} {x y z : X}
    (hxy : x ≠ y) (hx : G.inc x e) (hy : G.inc y e) (hz : G.inc z e) :
    z = x ∨ z = y := by
  classical
  have hmem : z ∈ ({x, y} : Finset X) := by
    rw [← G.endpoints_eq_pair_of_inc_ne hxy hx hy]
    exact (G.mem_endpoints).mpr hz
  simpa using hmem

lemma finite_neighborSet (G : RegGraph Δ X E) (x : X) :
    (G.toSimpleGraph.neighborSet x).Finite := by
  have hsub : G.toSimpleGraph.neighborSet x ⊆
      ⋃ e ∈ G.incidentEdges x, (G.endpoints e : Set X) := by
    intro y hy
    rw [SimpleGraph.mem_neighborSet, toSimpleGraph_adj] at hy
    obtain ⟨_, e, hxe, hye⟩ := hy
    exact Set.mem_biUnion ((G.mem_incidentEdges).mpr hxe) ((G.mem_endpoints).mpr hye)
  exact ((G.incidentEdges x).finite_toSet.biUnion fun e _ ↦ (G.endpoints e).finite_toSet).subset
    hsub

/-- The degree `deg(x)` of a vertex `x` is the number of its true-edge neighbors. -/
noncomputable def deg (G : RegGraph Δ X E) (x : X) : ℕ :=
  (G.toSimpleGraph.neighborSet x).ncard

lemma deg_def (G : RegGraph Δ X E) (x : X) :
    G.deg x = (G.toSimpleGraph.neighborSet x).ncard := by rfl

lemma deg_le (G : RegGraph Δ X E) (x : X) : G.deg x ≤ Δ := by
  classical
  by_cases hne : (G.incidentEdges x).Nonempty
  · obtain ⟨e₀, _⟩ := hne
    have hcard : (G.finite_neighborSet x).toFinset.card ≤ (G.incidentEdges x).card := by
      refine Finset.card_le_card_of_injOn
        (fun y ↦ if h : G.toSimpleGraph.Adj x y then G.edgeOfAdj h else e₀) ?_ ?_
      · intro y hy
        have hadj : G.toSimpleGraph.Adj x y := (Set.Finite.mem_toFinset _).mp hy
        change (if h : G.toSimpleGraph.Adj x y then G.edgeOfAdj h else e₀) ∈ G.incidentEdges x
        rw [dite_eq_left hadj]
        exact (G.mem_incidentEdges).mpr (G.edgeOfAdj_inc_left hadj)
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : G.toSimpleGraph.Adj x y₁ := (Set.Finite.mem_toFinset _).mp hy₁
        have h2 : G.toSimpleGraph.Adj x y₂ := (Set.Finite.mem_toFinset _).mp hy₂
        dsimp only at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        rcases G.eq_or_eq_of_inc_of_ne h1.1 (G.edgeOfAdj_inc_left h1)
            (G.edgeOfAdj_inc_right h1) (heq ▸ G.edgeOfAdj_inc_right h2) with h | h
        · exact False.elim (h2.1 h.symm)
        · exact h.symm
    rw [deg, Set.ncard_eq_toFinset_card _ (G.finite_neighborSet x)]
    exact hcard.trans (G.card_incidentEdges x).le
  · have hemp : G.toSimpleGraph.neighborSet x = ∅ := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, toSimpleGraph_adj, mem_empty_iff_false, iff_false]
      rintro ⟨_, e, hxe, _⟩
      exact hne ⟨e, (G.mem_incidentEdges).mpr hxe⟩
    rw [deg, hemp, Set.ncard_empty]
    exact Nat.zero_le Δ

/-- `G` is truly `Δ`-regular if every vertex has `Δ` neighbors (equivalently, no virtual edges). -/
def IsTrulyRegular (G : RegGraph Δ X E) : Prop :=
  ∀ x : X, G.deg x = Δ

lemma isTrulyRegular_iff (G : RegGraph Δ X E) :
    G.IsTrulyRegular ↔ ∀ x : X, G.deg x = Δ := by rfl

lemma isTrulyRegular_iff_no_virtual (G : RegGraph Δ X E) :
    G.IsTrulyRegular ↔ ∀ e : E, G.IsTrueEdge e := by
  classical
  constructor
  · intro hreg e
    by_contra hnt
    have hv : G.IsVirtualEdge e := (G.isVirtualEdge_iff_not_isTrueEdge).mpr hnt
    obtain ⟨x, hx⟩ : (G.endpoints e).Nonempty := Finset.card_pos.mp (by rw [hv]; omega)
    have hxe : G.inc x e := (G.mem_endpoints).mp hx
    have hmem : e ∈ G.incidentEdges x := (G.mem_incidentEdges).mpr hxe
    have hcard : (G.finite_neighborSet x).toFinset.card ≤ ((G.incidentEdges x).erase e).card := by
      refine Finset.card_le_card_of_injOn
        (fun y ↦ if h : G.toSimpleGraph.Adj x y then G.edgeOfAdj h else e) ?_ ?_
      · intro y hy
        have hadj : G.toSimpleGraph.Adj x y := (Set.Finite.mem_toFinset _).mp hy
        change (if h : G.toSimpleGraph.Adj x y then G.edgeOfAdj h else e) ∈
          (G.incidentEdges x).erase e
        rw [dite_eq_left hadj, Finset.mem_erase, mem_incidentEdges]
        refine ⟨fun heq ↦ hnt ?_, G.edgeOfAdj_inc_left hadj⟩
        exact (G.isTrueEdge_iff_exists_ne).mpr
          ⟨x, y, hadj.1, heq ▸ G.edgeOfAdj_inc_left hadj, heq ▸ G.edgeOfAdj_inc_right hadj⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : G.toSimpleGraph.Adj x y₁ := (Set.Finite.mem_toFinset _).mp hy₁
        have h2 : G.toSimpleGraph.Adj x y₂ := (Set.Finite.mem_toFinset _).mp hy₂
        dsimp only at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        rcases G.eq_or_eq_of_inc_of_ne h1.1 (G.edgeOfAdj_inc_left h1)
            (G.edgeOfAdj_inc_right h1) (heq ▸ G.edgeOfAdj_inc_right h2) with h | h
        · exact False.elim (h2.1 h.symm)
        · exact h.symm
    have hdeg := hreg x
    rw [deg, Set.ncard_eq_toFinset_card _ (G.finite_neighborSet x)] at hdeg
    rw [Finset.card_erase_of_mem hmem, G.card_incidentEdges x] at hcard
    have hpos : 0 < Δ := by
      have : 0 < (G.incidentEdges x).card := Finset.card_pos.mpr ⟨e, hmem⟩
      rwa [G.card_incidentEdges x] at this
    omega
  · intro hall x
    have hbij : (G.finite_neighborSet x).toFinset.card = (G.incidentEdges x).card := by
      refine Finset.card_bij
        (fun y hy ↦ G.edgeOfAdj ((Set.Finite.mem_toFinset _).mp hy)) ?_ ?_ ?_
      · intro y hy
        exact (G.mem_incidentEdges).mpr (G.edgeOfAdj_inc_left ((Set.Finite.mem_toFinset _).mp hy))
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : G.toSimpleGraph.Adj x y₁ := (Set.Finite.mem_toFinset _).mp hy₁
        have h2 : G.toSimpleGraph.Adj x y₂ := (Set.Finite.mem_toFinset _).mp hy₂
        rcases G.eq_or_eq_of_inc_of_ne h1.1 (G.edgeOfAdj_inc_left h1)
            (G.edgeOfAdj_inc_right h1) (heq ▸ G.edgeOfAdj_inc_right h2) with h | h
        · exact False.elim (h2.1 h.symm)
        · exact h.symm
      · intro e he
        have hxe : G.inc x e := (G.mem_incidentEdges).mp he
        obtain ⟨u, v, huv, hu, hv⟩ := (G.isTrueEdge_iff_exists_ne).mp (hall e)
        rcases G.eq_or_eq_of_inc_of_ne huv hu hv hxe with hxu | hxv
        · subst hxu
          have hadj : G.toSimpleGraph.Adj x v := ⟨huv, e, hu, hv⟩
          exact ⟨v, (Set.Finite.mem_toFinset _).mpr hadj, (G.edgeOfAdj_unique hadj hu hv).symm⟩
        · subst hxv
          have hadj : G.toSimpleGraph.Adj x u := ⟨huv.symm, e, hv, hu⟩
          exact ⟨u, (Set.Finite.mem_toFinset _).mpr hadj, (G.edgeOfAdj_unique hadj hv hu).symm⟩
    rw [deg, Set.ncard_eq_toFinset_card _ (G.finite_neighborSet x), hbij, G.card_incidentEdges x]

/-- Acyclicity (forest) of a `Δ`-regular graph. -/
def IsAcyclic (G : RegGraph Δ X E) : Prop :=
  G.toSimpleGraph.IsAcyclic

lemma isAcyclic_iff (G : RegGraph Δ X E) : G.IsAcyclic ↔ G.toSimpleGraph.IsAcyclic := by rfl

/-- Connectivity of a `Δ`-regular graph. -/
def IsConnected (G : RegGraph Δ X E) : Prop :=
  G.toSimpleGraph.Connected

lemma isConnected_iff (G : RegGraph Δ X E) : G.IsConnected ↔ G.toSimpleGraph.Connected := by rfl

/-- Directed edges (ordered adjacent pairs) of a simple graph. -/
abbrev DirectedEdge (G : SimpleGraph X) := {p : X × X // G.Adj p.1 p.2}

/-- A simple graph `G` is truly `Δ`-regular if every vertex has finite degree `Δ`. -/
def IsTrulyRegularSimpleGraph (Δ : ℕ) (G : SimpleGraph X) : Prop :=
  ∀ x : X, (G.neighborSet x).Finite ∧ (G.neighborSet x).ncard = Δ

lemma isTrulyRegularSimpleGraph_iff (Δ : ℕ) (G : SimpleGraph X) :
    IsTrulyRegularSimpleGraph Δ G ↔
      ∀ x : X, (G.neighborSet x).Finite ∧ (G.neighborSet x).ncard = Δ := by rfl

lemma isTrulyRegularSimpleGraph_of_isTrulyRegular {G : RegGraph Δ X E} (h : G.IsTrulyRegular) :
    IsTrulyRegularSimpleGraph Δ G.toSimpleGraph :=
  fun x ↦ ⟨G.finite_neighborSet x, h x⟩

lemma IsTrulyRegularSimpleGraph.hasBoundedDegree {G : SimpleGraph X}
    (h : IsTrulyRegularSimpleGraph Δ G) : G.HasBoundedDegree Δ := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le]
  intro x; exact ⟨(h x).1, (h x).2.le⟩

lemma IsTrulyRegularSimpleGraph.hasContinuousDegree [TopologicalSpace X] {G : SimpleGraph X}
    (h : IsTrulyRegularSimpleGraph Δ G) : G.HasContinuousDegree :=
  SimpleGraph.hasContinuousDegree_of_ncard_eq h

lemma IsTrulyRegularSimpleGraph.induce_of_isInvariantSet {G : SimpleGraph X}
    (h : IsTrulyRegularSimpleGraph Δ G) {S : Set X} (hS : G.IsInvariantSet S) :
    IsTrulyRegularSimpleGraph Δ (G.induce S) := by
  intro ⟨x, hx⟩
  have heq : (G.induce S).neighborSet ⟨x, hx⟩ = (Subtype.val ⁻¹' G.neighborSet x) := by
    ext ⟨y, hy⟩; simp
  have himg : Subtype.val '' ((G.induce S).neighborSet ⟨x, hx⟩) = G.neighborSet x := by
    ext y
    constructor
    · rintro ⟨⟨z, hz⟩, hzm, rfl⟩; exact hzm
    · intro hy; exact ⟨⟨y, (hS hy).mp hx⟩, hy, rfl⟩
  have hfin : ((G.induce S).neighborSet ⟨x, hx⟩).Finite :=
    (h x).1.preimage Subtype.val_injective.injOn
  refine ⟨hfin, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, (h x).2]

/-- For a truly `Δ`-regular `RegGraph`, half-edges are in bijection with directed edges of
`G.toSimpleGraph` (comment after Definition 1). -/
noncomputable def halfEdgeEquivDirectedEdge (G : RegGraph Δ X E) (hreg : G.IsTrulyRegular) :
    G.HalfEdge ≃ DirectedEdge G.toSimpleGraph where
  toFun he := by
    classical
    have htrue : G.IsTrueEdge he.1.2 := (G.isTrulyRegular_iff_no_virtual).mp hreg he.1.2
    let h := (G.isTrueEdge_iff_exists_ne).mp htrue
    let u := Classical.choose h
    let v := Classical.choose (Classical.choose_spec h)
    let huv := Classical.choose_spec (Classical.choose_spec h)
    exact if hxu : he.1.1 = u then
      ⟨(he.1.1, v), ⟨hxu ▸ huv.1, he.1.2, he.2, huv.2.2⟩⟩
    else
      ⟨(he.1.1, u), ⟨fun h' ↦ hxu h', he.1.2, he.2, huv.2.1⟩⟩
  invFun de := ⟨(de.1.1, G.edgeOfAdj de.2), G.edgeOfAdj_inc_left de.2⟩
  left_inv he := by
    classical
    apply Subtype.ext
    dsimp only
    split_ifs with hxu
    · refine Prod.ext rfl ?_
      symm
      have huv := Classical.choose_spec (Classical.choose_spec
        ((G.isTrueEdge_iff_exists_ne).mp ((G.isTrulyRegular_iff_no_virtual).mp hreg he.1.2)))
      exact G.edgeOfAdj_unique (h := ⟨by rw [hxu]; exact huv.1, he.1.2, he.2, huv.2.2⟩)
        he.2 huv.2.2
    · refine Prod.ext rfl ?_
      symm
      exact G.edgeOfAdj_unique (h := ⟨fun h' ↦ hxu h', he.1.2, he.2,
        (Classical.choose_spec (Classical.choose_spec
        ((G.isTrueEdge_iff_exists_ne).mp ((G.isTrulyRegular_iff_no_virtual).mp hreg he.1.2)))).2.1⟩)
        he.2 (Classical.choose_spec (Classical.choose_spec
        ((G.isTrueEdge_iff_exists_ne).mp ((G.isTrulyRegular_iff_no_virtual).mp hreg he.1.2)))).2.1
  right_inv de := by
    classical
    apply Subtype.ext
    dsimp only
    set e := G.edgeOfAdj de.2
    set htrue := (G.isTrulyRegular_iff_no_virtual).mp hreg e
    set h := (G.isTrueEdge_iff_exists_ne).mp htrue
    set u := Classical.choose h
    set v := Classical.choose (Classical.choose_spec h)
    have huv := Classical.choose_spec (Classical.choose_spec h)
    have hx := G.edgeOfAdj_inc_left de.2
    have hy := G.edgeOfAdj_inc_right de.2
    split_ifs with hxu
    · refine Prod.ext rfl ?_
      rcases G.eq_or_eq_of_inc_of_ne huv.1 huv.2.1 huv.2.2 hy with h1 | h1
      · exact False.elim (de.2.1 (hxu.trans h1.symm))
      · exact h1.symm
    · refine Prod.ext rfl ?_
      have hxv : de.1.1 = v := by
        rcases G.eq_or_eq_of_inc_of_ne huv.1 huv.2.1 huv.2.2 hx with h1 | h1
        · exact False.elim (hxu h1)
        · exact h1
      rcases G.eq_or_eq_of_inc_of_ne huv.1 huv.2.1 huv.2.2 hy with h1 | h1
      · exact h1.symm
      · exact False.elim (de.2.1 (hxv.trans h1.symm))

lemma halfEdgeEquivDirectedEdge_symm_apply (G : RegGraph Δ X E) (hreg : G.IsTrulyRegular)
    (de : DirectedEdge G.toSimpleGraph) :
    (G.halfEdgeEquivDirectedEdge hreg).symm de =
      ⟨(de.1.1, G.edgeOfAdj de.2), G.edgeOfAdj_inc_left de.2⟩ := by rfl

lemma halfEdgeEquivDirectedEdge_fst (G : RegGraph Δ X E) (hreg : G.IsTrulyRegular)
    (he : G.HalfEdge) : ((G.halfEdgeEquivDirectedEdge hreg) he).1.1 = he.1.1 := by
  classical
  show ((G.halfEdgeEquivDirectedEdge hreg) he).1.1 = he.1.1
  dsimp only [halfEdgeEquivDirectedEdge, Equiv.coe_fn_mk]
  split_ifs <;> rfl

lemma halfEdgeEquivDirectedEdge_inc_snd (G : RegGraph Δ X E) (hreg : G.IsTrulyRegular)
    (he : G.HalfEdge) : G.inc ((G.halfEdgeEquivDirectedEdge hreg) he).1.2 he.1.2 := by
  classical
  dsimp only [halfEdgeEquivDirectedEdge, Equiv.coe_fn_mk]
  split_ifs
  · exact (Classical.choose_spec (Classical.choose_spec
      ((G.isTrueEdge_iff_exists_ne).mp ((G.isTrulyRegular_iff_no_virtual).mp hreg he.1.2)))).2.2
  · exact (Classical.choose_spec (Classical.choose_spec
      ((G.isTrueEdge_iff_exists_ne).mp ((G.isTrulyRegular_iff_no_virtual).mp hreg he.1.2)))).2.1

lemma IsTrulyRegularSimpleGraph.finite_neighborSet {G : SimpleGraph X}
    (h : IsTrulyRegularSimpleGraph Δ G) (x : X) : (G.neighborSet x).Finite :=
  ((isTrulyRegularSimpleGraph_iff Δ G).mp h x).1

lemma IsTrulyRegularSimpleGraph.ncard_neighborSet {G : SimpleGraph X}
    (h : IsTrulyRegularSimpleGraph Δ G) (x : X) : (G.neighborSet x).ncard = Δ :=
  ((isTrulyRegularSimpleGraph_iff Δ G).mp h x).2

end RegGraph

/-! ### Section 2: LCLs on `Δ`-Regular Graphs (Definition 2, `def:lcl`) -/

/-- An LCL on `Δ`-regular graphs (Definition 2, `def:lcl`): a finite label alphabet `Λ` together
with sets `V` of size-`Δ` multisets and `E` of size-`2` multisets of labels from `Λ`. -/
structure LCL (Δ : ℕ) (Λ : Type*) where
  /-- Allowed vertex color multisets (each of cardinality `Δ`). -/
  V : Set (Multiset Λ)
  /-- Allowed true-edge color multisets (each of cardinality `2`). -/
  E : Set (Multiset Λ)
  V_card : ∀ m ∈ V, m.card = Δ
  E_card : ∀ m ∈ E, m.card = 2

namespace LCL

variable {Δ : ℕ} {X E Λ : Type*}

/-- The size-`Δ` multiset of colors given by `c` to the half-edges incident to vertex `x`. -/
noncomputable def vertexColors (G : RegGraph Δ X E) (c : G.HalfEdge → Λ) (x : X) : Multiset Λ :=
  (G.incidentEdges x).attach.val.map fun ⟨e, he⟩ ↦ c ⟨(x, e), (G.mem_incidentEdges).mp he⟩

lemma vertexColors_def (G : RegGraph Δ X E) (c : G.HalfEdge → Λ) (x : X) :
    vertexColors G c x =
      (G.incidentEdges x).attach.val.map fun ⟨e, he⟩ ↦ c ⟨(x, e), (G.mem_incidentEdges).mp he⟩ :=
  by rfl

lemma mem_vertexColors (G : RegGraph Δ X E) (c : G.HalfEdge → Λ) (x : X) {σ : Λ} :
    σ ∈ vertexColors G c x ↔ ∃ (e : E) (h : G.inc x e), c ⟨(x, e), h⟩ = σ := by
  simp only [vertexColors, Multiset.mem_map, Finset.mem_val, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨e, he, hσ⟩; exact ⟨e, (G.mem_incidentEdges).mp he, hσ⟩
  · rintro ⟨e, he, hσ⟩; exact ⟨e, (G.mem_incidentEdges).mpr he, hσ⟩

lemma vertexColors_congr (G : RegGraph Δ X E) {c₁ c₂ : G.HalfEdge → Λ} {x : X}
    (h : ∀ (e : E) (he : G.inc x e), c₁ ⟨(x, e), he⟩ = c₂ ⟨(x, e), he⟩) :
    vertexColors G c₁ x = vertexColors G c₂ x := by
  simp only [vertexColors]
  refine Multiset.map_congr rfl fun ⟨e, he⟩ _ ↦ h e ((G.mem_incidentEdges).mp he)

lemma vertexColors_eq_map_of_bij (G : RegGraph Δ X E) (c : G.HalfEdge → Λ) (x : X)
    {ι : Type*} [Fintype ι] (f : ι → E) (hf_inc : ∀ i, G.inc x (f i))
    (hf_inj : Function.Injective f) (hcard : Fintype.card ι = Δ) :
    vertexColors G c x = (Finset.univ : Finset ι).val.map fun i ↦ c ⟨(x, f i), hf_inc i⟩ := by
  classical
  have himg : Finset.univ.image f = G.incidentEdges x := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact (G.mem_incidentEdges).mpr (hf_inc i)
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcard, G.card_incidentEdges x]
  have hval : (G.incidentEdges x).attach.val =
      (Finset.univ : Finset ι).val.map
        fun i ↦ (⟨f i, (G.mem_incidentEdges).mpr (hf_inc i)⟩ : {e // e ∈ G.incidentEdges x}) := by
    apply Multiset.ext.mpr
    intro ⟨e, he⟩
    have hnodup₁ : (G.incidentEdges x).attach.val.Nodup := (G.incidentEdges x).attach.nodup
    have hnodup₂ : ((Finset.univ : Finset ι).val.map
        fun i ↦ (⟨f i, (G.mem_incidentEdges).mpr (hf_inc i)⟩ :
          {e // e ∈ G.incidentEdges x})).Nodup :=
      (Finset.univ : Finset ι).nodup.map fun i₁ i₂ h ↦ hf_inj (congrArg Subtype.val h)
    rw [Multiset.nodup_iff_count_le_one] at hnodup₁ hnodup₂
    have hmem₁ : (⟨e, he⟩ : {e // e ∈ G.incidentEdges x}) ∈ (G.incidentEdges x).attach.val :=
      Finset.mem_attach _ _
    have hmem₂ : (⟨e, he⟩ : {e // e ∈ G.incidentEdges x}) ∈
        ((Finset.univ : Finset ι).val.map fun i ↦
          (⟨f i, (G.mem_incidentEdges).mpr (hf_inc i)⟩ : {e // e ∈ G.incidentEdges x})) := by
      have he' : e ∈ Finset.univ.image f := himg ▸ he
      rcases Finset.mem_image.mp he' with ⟨i, _, rfl⟩
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hc₁ := Multiset.count_pos.mpr hmem₁
    have hc₂ := Multiset.count_pos.mpr hmem₂
    have hl₁ := hnodup₁ ⟨e, he⟩
    have hl₂ := hnodup₂ ⟨e, he⟩
    omega
  rw [vertexColors, hval, Multiset.map_map]
  rfl

lemma card_vertexColors (G : RegGraph Δ X E) (c : G.HalfEdge → Λ) (x : X) :
    (vertexColors G c x).card = Δ := by
  simp only [vertexColors, Multiset.card_map, Finset.card_val, Finset.card_attach,
    G.card_incidentEdges x]

/-- A half-edge coloring `c : G.HalfEdge → Λ` is a `P`-coloring of `G` (Definition 2). -/
def IsColoring (P : LCL Δ Λ) (G : RegGraph Δ X E) (c : G.HalfEdge → Λ) : Prop :=
  (∀ x : X, vertexColors G c x ∈ P.V) ∧
  (∀ (e : E) (x y : X) (hx : G.inc x e) (hy : G.inc y e), x ≠ y →
    ({c ⟨(x, e), hx⟩, c ⟨(y, e), hy⟩} : Multiset Λ) ∈ P.E)

lemma isColoring_iff (P : LCL Δ Λ) (G : RegGraph Δ X E) (c : G.HalfEdge → Λ) :
    P.IsColoring G c ↔
      (∀ x : X, vertexColors G c x ∈ P.V) ∧
      (∀ (e : E) (x y : X) (hx : G.inc x e) (hy : G.inc y e), x ≠ y →
        ({c ⟨(x, e), hx⟩, c ⟨(y, e), hy⟩} : Multiset Λ) ∈ P.E) := by rfl

/-- The size-`Δ` multiset of colors on outgoing directed edges at `x` in a truly `Δ`-regular
simple graph `G`. -/
noncomputable def sgVertexColors (G : SimpleGraph X) (hfin : ∀ x : X, (G.neighborSet x).Finite)
    (c : RegGraph.DirectedEdge G → Λ) (x : X) : Multiset Λ :=
  (hfin x).toFinset.attach.val.map fun ⟨y, hy⟩ ↦ c ⟨(x, y), (Set.Finite.mem_toFinset _).mp hy⟩

lemma sgVertexColors_def (G : SimpleGraph X) (hfin : ∀ x : X, (G.neighborSet x).Finite)
    (c : RegGraph.DirectedEdge G → Λ) (x : X) :
    sgVertexColors G hfin c x =
      (hfin x).toFinset.attach.val.map
        fun ⟨y, hy⟩ ↦ c ⟨(x, y), (Set.Finite.mem_toFinset _).mp hy⟩ := by rfl

lemma mem_sgVertexColors (G : SimpleGraph X) (hfin : ∀ x : X, (G.neighborSet x).Finite)
    (c : RegGraph.DirectedEdge G → Λ) (x : X) {σ : Λ} :
    σ ∈ sgVertexColors G hfin c x ↔ ∃ (y : X) (h : G.Adj x y), c ⟨(x, y), h⟩ = σ := by
  simp only [sgVertexColors, Multiset.mem_map, Finset.mem_val, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨y, hy, hσ⟩; exact ⟨y, (Set.Finite.mem_toFinset _).mp hy, hσ⟩
  · rintro ⟨y, hy, hσ⟩; exact ⟨y, (Set.Finite.mem_toFinset _).mpr hy, hσ⟩

lemma sgVertexColors_congr (G : SimpleGraph X) (hfin : ∀ x : X, (G.neighborSet x).Finite)
    {c₁ c₂ : RegGraph.DirectedEdge G → Λ} {x : X}
    (h : ∀ (y : X) (hy : G.Adj x y), c₁ ⟨(x, y), hy⟩ = c₂ ⟨(x, y), hy⟩) :
    sgVertexColors G hfin c₁ x = sgVertexColors G hfin c₂ x := by
  simp only [sgVertexColors]
  refine Multiset.map_congr rfl fun ⟨y, hy⟩ _ ↦ h y ((Set.Finite.mem_toFinset _).mp hy)

lemma sgVertexColors_eq_map_of_bij (G : SimpleGraph X)
    (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ G)
    (c : RegGraph.DirectedEdge G → Λ) (x : X)
    {ι : Type*} [Fintype ι] (f : ι → X) (hf_adj : ∀ i, G.Adj x (f i))
    (hf_inj : Function.Injective f) (hcard : Fintype.card ι = Δ) :
    sgVertexColors G hreg.finite_neighborSet c x =
      (Finset.univ : Finset ι).val.map fun i ↦ c ⟨(x, f i), hf_adj i⟩ := by
  classical
  have himg : Finset.univ.image f = (hreg.finite_neighborSet x).toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact (Set.Finite.mem_toFinset _).mpr (hf_adj i)
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcard,
        ← Set.ncard_eq_toFinset_card _ (hreg.finite_neighborSet x), hreg.ncard_neighborSet x]
  have hval : (hreg.finite_neighborSet x).toFinset.attach.val =
      (Finset.univ : Finset ι).val.map
        fun i ↦ (⟨f i, (Set.Finite.mem_toFinset _).mpr (hf_adj i)⟩ :
          {y // y ∈ (hreg.finite_neighborSet x).toFinset}) := by
    apply Multiset.ext.mpr
    intro ⟨y, hy⟩
    have hnodup₁ := (hreg.finite_neighborSet x).toFinset.attach.nodup
    have hnodup₂ : ((Finset.univ : Finset ι).val.map
        fun i ↦ (⟨f i, (Set.Finite.mem_toFinset _).mpr (hf_adj i)⟩ :
          {y // y ∈ (hreg.finite_neighborSet x).toFinset})).Nodup :=
      (Finset.univ : Finset ι).nodup.map fun i₁ i₂ h ↦ hf_inj (congrArg Subtype.val h)
    rw [Multiset.nodup_iff_count_le_one] at hnodup₁ hnodup₂
    have hmem₁ : (⟨y, hy⟩ : {y // y ∈ (hreg.finite_neighborSet x).toFinset}) ∈
        (hreg.finite_neighborSet x).toFinset.attach.val := Finset.mem_attach _ _
    have hmem₂ : (⟨y, hy⟩ : {y // y ∈ (hreg.finite_neighborSet x).toFinset}) ∈
        ((Finset.univ : Finset ι).val.map fun i ↦
          (⟨f i, (Set.Finite.mem_toFinset _).mpr (hf_adj i)⟩ :
            {y // y ∈ (hreg.finite_neighborSet x).toFinset})) := by
      have hy' : y ∈ Finset.univ.image f := himg ▸ hy
      rcases Finset.mem_image.mp hy' with ⟨i, _, rfl⟩
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hc₁ := Multiset.count_pos.mpr hmem₁
    have hc₂ := Multiset.count_pos.mpr hmem₂
    have hl₁ := hnodup₁ ⟨y, hy⟩
    have hl₂ := hnodup₂ ⟨y, hy⟩
    omega
  rw [sgVertexColors, hval, Multiset.map_map]
  rfl

lemma card_sgVertexColors (G : SimpleGraph X) (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ G)
    (c : RegGraph.DirectedEdge G → Λ) (x : X) :
    (sgVertexColors G hreg.finite_neighborSet c x).card = Δ := by
  show (sgVertexColors G hreg.finite_neighborSet c x).card = Δ
  simp only [sgVertexColors, Multiset.card_map, Finset.card_val, Finset.card_attach]
  rw [← Set.ncard_eq_toFinset_card _ (hreg.finite_neighborSet x), hreg.ncard_neighborSet x]

/-- A directed-edge coloring `c : DirectedEdge G → Λ` is a `P`-coloring of a truly `Δ`-regular
simple graph `G`. -/
def IsSimpleGraphColoring (P : LCL Δ Λ) (G : SimpleGraph X)
    (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ G) (c : RegGraph.DirectedEdge G → Λ) : Prop :=
  (∀ x : X, sgVertexColors G hreg.finite_neighborSet c x ∈ P.V) ∧
  (∀ (x y : X) (h : G.Adj x y), ({c ⟨(x, y), h⟩, c ⟨(y, x), h.symm⟩} : Multiset Λ) ∈ P.E)

lemma isSimpleGraphColoring_iff (P : LCL Δ Λ) (G : SimpleGraph X)
    (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ G) (c : RegGraph.DirectedEdge G → Λ) :
    P.IsSimpleGraphColoring G hreg c ↔
      (∀ x : X, sgVertexColors G hreg.finite_neighborSet c x ∈ P.V) ∧
      (∀ (x y : X) (h : G.Adj x y),
        ({c ⟨(x, y), h⟩, c ⟨(y, x), h.symm⟩} : Multiset Λ) ∈ P.E) := by rfl

end LCL

/-! ### Section 3: Descriptive and Computable Classes (Definition 3) -/

/-- A directed-edge coloring `c` on a Borel simple graph `G` is Borel if each color fiber is Borel
in `X × X`. -/
def IsBorelColoring {X Λ : Type*} [MeasurableSpace X] (G : SimpleGraph X)
    (c : RegGraph.DirectedEdge G → Λ) : Prop :=
  ∀ σ : Λ, MeasurableSet {p : X × X | ∃ h : G.Adj p.1 p.2, c ⟨p, h⟩ = σ}

lemma isBorelColoring_iff {X Λ : Type*} [MeasurableSpace X] (G : SimpleGraph X)
    (c : RegGraph.DirectedEdge G → Λ) :
    IsBorelColoring G c ↔
      ∀ σ : Λ, MeasurableSet {p : X × X | ∃ h : G.Adj p.1 p.2, c ⟨p, h⟩ = σ} := by rfl

/-- A directed-edge coloring `c` on a topological simple graph `G` is continuous (for discrete `Λ`)
if every color fiber is open in the subspace topology on `DirectedEdge G`. -/
def IsContinuousColoring {X Λ : Type*} [TopologicalSpace X] (G : SimpleGraph X)
    (c : RegGraph.DirectedEdge G → Λ) : Prop :=
  ∀ σ : Λ, IsOpen (c ⁻¹' {σ})

lemma isContinuousColoring_iff {X Λ : Type*} [TopologicalSpace X] (G : SimpleGraph X)
    (c : RegGraph.DirectedEdge G → Λ) :
    IsContinuousColoring G c ↔ ∀ σ : Λ, IsOpen (c ⁻¹' {σ}) := by rfl

/-- `P ∈ BAIRE` (Definition 3(1)): every acyclic Borel truly `Δ`-regular graph on a Polish space
admits a Borel `P`-coloring off a `G`-invariant meager Borel subset of vertices. -/
def InBAIRE {Δ : ℕ} {Λ : Type*} (P : LCL Δ Λ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (G : SimpleGraph X),
    G.IsAcyclic → RegGraph.IsTrulyRegularSimpleGraph Δ G → G.IsBorelGraph →
    ∃ (M : Set X), MeasurableSet M ∧ IsMeagre M ∧ G.IsInvariantSet M ∧
      ∃ (hregM : RegGraph.IsTrulyRegularSimpleGraph Δ (G.induce Mᶜ))
        (c : RegGraph.DirectedEdge (G.induce Mᶜ) → Λ),
        IsBorelColoring (G.induce Mᶜ) c ∧ P.IsSimpleGraphColoring (G.induce Mᶜ) hregM c

lemma inBAIRE_iff {Δ : ℕ} {Λ : Type*} (P : LCL Δ Λ) :
    InBAIRE P ↔
      ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
        (G : SimpleGraph X),
        G.IsAcyclic → RegGraph.IsTrulyRegularSimpleGraph Δ G → G.IsBorelGraph →
        ∃ (M : Set X), MeasurableSet M ∧ IsMeagre M ∧ G.IsInvariantSet M ∧
          ∃ (hregM : RegGraph.IsTrulyRegularSimpleGraph Δ (G.induce Mᶜ))
            (c : RegGraph.DirectedEdge (G.induce Mᶜ) → Λ),
            IsBorelColoring (G.induce Mᶜ) c ∧ P.IsSimpleGraphColoring (G.induce Mᶜ) hregM c :=
  by rfl

/-- `P ∈ CONTINUOUS` (Definition 3(2)): every acyclic continuous truly `Δ`-regular graph on a
zero-dimensional Polish space admits a continuous `P`-coloring. -/
def InCONTINUOUS {Δ : ℕ} {Λ : Type*} (P : LCL Δ Λ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X]
    (G : SimpleGraph X) (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ G),
    G.IsAcyclic → G.IsContinuousGraph →
    ∃ c : RegGraph.DirectedEdge G → Λ,
      IsContinuousColoring G c ∧ P.IsSimpleGraphColoring G hreg c

lemma inCONTINUOUS_iff {Δ : ℕ} {Λ : Type*} (P : LCL Δ Λ) :
    InCONTINUOUS P ↔
      ∀ (X : Type) [TopologicalSpace X] [PolishSpace X]
        (G : SimpleGraph X) (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ G),
        G.IsAcyclic → G.IsContinuousGraph →
        ∃ c : RegGraph.DirectedEdge G → Λ,
          IsContinuousColoring G c ∧ P.IsSimpleGraphColoring G hreg c := by rfl

/-- A computable `Δ`-regular graph (Definition 3(3)), represented on computable subsets `V, E ⊆ ℕ`
(canonically identified with `HF` via Ackermann coding) with computable incidence relation. -/
structure ComputableRegGraph (Δ : ℕ) where
  /-- Computable subset of `ℕ` representing the vertex set. -/
  V : Set ℕ
  /-- Computable subset of `ℕ` representing the edge set. -/
  E : Set ℕ
  /-- Underlying `Δ`-regular half-edge graph structure on `V` and `E`. -/
  graph : RegGraph Δ {x : ℕ // x ∈ V} {e : ℕ // e ∈ E}
  V_computable : ComputablePred (· ∈ V)
  E_computable : ComputablePred (· ∈ E)
  inc_computable : ComputablePred (fun p : ℕ × ℕ ↦
    ∃ (hx : p.1 ∈ V) (he : p.2 ∈ E), graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩)

/-- A half-edge coloring `c` of a computable `Δ`-regular graph `G` into a finite set `Λ` is
computable (Definition 3(3)) if each color fiber is a computable subset of `ℕ × ℕ`. -/
def IsComputableColoring {Δ : ℕ} {Λ : Type*} (G : ComputableRegGraph Δ)
    (c : G.graph.HalfEdge → Λ) : Prop :=
  ∀ σ : Λ, ComputablePred (fun p : ℕ × ℕ ↦
    ∃ (hx : p.1 ∈ G.V) (he : p.2 ∈ G.E) (h : G.graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩),
      c ⟨(⟨p.1, hx⟩, ⟨p.2, he⟩), h⟩ = σ)

lemma isComputableColoring_iff {Δ : ℕ} {Λ : Type*} (G : ComputableRegGraph Δ)
    (c : G.graph.HalfEdge → Λ) :
    IsComputableColoring G c ↔
      ∀ σ : Λ, ComputablePred (fun p : ℕ × ℕ ↦
        ∃ (hx : p.1 ∈ G.V) (he : p.2 ∈ G.E) (h : G.graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩),
          c ⟨(⟨p.1, hx⟩, ⟨p.2, he⟩), h⟩ = σ) := by rfl

/-- The degree function of a computable `Δ`-regular graph extended by `0` outside `G.V`. -/
noncomputable def ComputableRegGraph.degNat {Δ : ℕ} (G : ComputableRegGraph Δ) (x : ℕ) : ℕ := by
  classical
  exact if hx : x ∈ G.V then G.graph.deg ⟨x, hx⟩ else 0

lemma ComputableRegGraph.degNat_of_mem {Δ : ℕ} (G : ComputableRegGraph Δ) {x : ℕ} (hx : x ∈ G.V) :
    G.degNat x = G.graph.deg ⟨x, hx⟩ := by
  classical
  show G.degNat x = G.graph.deg ⟨x, hx⟩
  simp only [degNat, dite_eq_left hx]

lemma ComputableRegGraph.degNat_of_notMem {Δ : ℕ} (G : ComputableRegGraph Δ) {x : ℕ}
    (hx : x ∉ G.V) : G.degNat x = 0 := by
  classical
  show G.degNat x = 0
  simp only [degNat, dite_eq_right hx]

/-- A computable `Δ`-regular graph is highly computable (Definition 3(4)) if its degree function
is computable. -/
def ComputableRegGraph.IsHighlyComputable {Δ : ℕ} (G : ComputableRegGraph Δ) : Prop :=
  Computable G.degNat

lemma ComputableRegGraph.isHighlyComputable_iff {Δ : ℕ} (G : ComputableRegGraph Δ) :
    G.IsHighlyComputable ↔ Computable G.degNat := by rfl

lemma ComputableRegGraph.isHighlyComputable_of_isTrulyRegular {Δ : ℕ} (G : ComputableRegGraph Δ)
    (hreg : G.graph.IsTrulyRegular) : G.IsHighlyComputable := by
  classical
  have hdec : Computable (fun x : ℕ ↦ decide (x ∈ G.V)) :=
    (computablePred_iff_computable_decide (p := (· ∈ G.V))).mp G.V_computable
  have hfn : G.degNat = fun x : ℕ ↦ cond (decide (x ∈ G.V)) Δ 0 := by
    ext x
    simp only [degNat]
    by_cases hx : x ∈ G.V
    · simp [hx, hreg ⟨x, hx⟩]
    · simp [hx]
  rw [isHighlyComputable_iff, hfn]
  exact Computable.cond hdec (Computable.const Δ) (Computable.const 0)

/-- `P ∈ COMPUTABLE` (Definition 3(3)): every computable acyclic `Δ`-regular graph admits a
computable `P`-coloring. -/
def InCOMPUTABLE {Δ : ℕ} {Λ : Type*} (P : LCL Δ Λ) : Prop :=
  ∀ G : ComputableRegGraph Δ, G.graph.IsAcyclic →
    ∃ c : G.graph.HalfEdge → Λ, IsComputableColoring G c ∧ P.IsColoring G.graph c

lemma inCOMPUTABLE_iff {Δ : ℕ} {Λ : Type*} (P : LCL Δ Λ) :
    InCOMPUTABLE P ↔
      ∀ G : ComputableRegGraph Δ, G.graph.IsAcyclic →
        ∃ c : G.graph.HalfEdge → Λ, IsComputableColoring G c ∧ P.IsColoring G.graph c := by rfl

/-- `P ∈ HCOMP` (Definition 3(4)): every highly computable acyclic `Δ`-regular graph admits a
computable `P`-coloring. -/
def InHCOMP {Δ : ℕ} {Λ : Type*} (P : LCL Δ Λ) : Prop :=
  ∀ G : ComputableRegGraph Δ, G.IsHighlyComputable → G.graph.IsAcyclic →
    ∃ c : G.graph.HalfEdge → Λ, IsComputableColoring G c ∧ P.IsColoring G.graph c

lemma inHCOMP_iff {Δ : ℕ} {Λ : Type*} (P : LCL Δ Λ) :
    InHCOMP P ↔
      ∀ G : ComputableRegGraph Δ, G.IsHighlyComputable → G.graph.IsAcyclic →
        ∃ c : G.graph.HalfEdge → Λ, IsComputableColoring G c ∧ P.IsColoring G.graph c := by rfl

/-! ### Section 4: `Δ`-Regular Paths and Fullness (Definition 6, `def:full`) -/

/-- Edge type of a `Δ`-regular path of length `l`: `l` true edges `Fin l` plus virtual edges at
each port `(i, k)` not occupied by a true edge. -/
abbrev RegPathEdge (Δ l : ℕ) :=
  Fin l ⊕ {p : Fin (l + 1) × Fin Δ // (0 < p.1.val → p.2.val ≠ 0) ∧ (p.1.val < l → p.2.val ≠ 1)}

/-- The port-to-edge map at vertex `i` of a `Δ`-regular path of length `l`. -/
def regPathPortEdge {Δ l : ℕ} (i : Fin (l + 1)) (k : Fin Δ) : RegPathEdge Δ l :=
  if h0 : 0 < i.val ∧ k.val = 0 then
    Sum.inl ⟨i.val - 1, by omega⟩
  else if h1 : i.val < l ∧ k.val = 1 then
    Sum.inl ⟨i.val, h1.1⟩
  else
    Sum.inr ⟨(i, k), ⟨fun hi hk ↦ h0 ⟨hi, hk⟩, fun hi hk ↦ h1 ⟨hi, hk⟩⟩⟩

lemma regPathPortEdge_def {Δ l : ℕ} (i : Fin (l + 1)) (k : Fin Δ) :
    regPathPortEdge i k =
      if h0 : 0 < i.val ∧ k.val = 0 then
        Sum.inl ⟨i.val - 1, by omega⟩
      else if h1 : i.val < l ∧ k.val = 1 then
        Sum.inl ⟨i.val, h1.1⟩
      else
        Sum.inr ⟨(i, k), ⟨fun hi hk ↦ h0 ⟨hi, hk⟩, fun hi hk ↦ h1 ⟨hi, hk⟩⟩⟩ := by rfl

lemma regPathPortEdge_injective {Δ l : ℕ} (i : Fin (l + 1)) :
    Function.Injective (regPathPortEdge (Δ := Δ) (l := l) i) := by
  intro k₁ k₂ h
  simp only [regPathPortEdge] at h
  by_cases h0₁ : 0 < i.val ∧ k₁.val = 0 <;> by_cases h0₂ : 0 < i.val ∧ k₂.val = 0
  · exact Fin.ext (h0₁.2.trans h0₂.2.symm)
  · simp only [dite_eq_left h0₁, dite_eq_right h0₂] at h
    by_cases h1₂ : i.val < l ∧ k₂.val = 1
    · simp only [dite_eq_left h1₂] at h
      have := congrArg (Fin.val : Fin l → ℕ) (Sum.inl.inj h); dsimp only at this; omega
    · simp only [dite_eq_right h1₂] at h; cases h
  · simp only [dite_eq_right h0₁, dite_eq_left h0₂] at h
    by_cases h1₁ : i.val < l ∧ k₁.val = 1
    · simp only [dite_eq_left h1₁] at h
      have := congrArg (Fin.val : Fin l → ℕ) (Sum.inl.inj h); dsimp only at this; omega
    · simp only [dite_eq_right h1₁] at h; cases h
  · simp only [dite_eq_right h0₁, dite_eq_right h0₂] at h
    by_cases h1₁ : i.val < l ∧ k₁.val = 1 <;> by_cases h1₂ : i.val < l ∧ k₂.val = 1
    · exact Fin.ext (h1₁.2.trans h1₂.2.symm)
    · simp only [dite_eq_left h1₁, dite_eq_right h1₂] at h; cases h
    · simp only [dite_eq_right h1₁, dite_eq_left h1₂] at h; cases h
    · simp only [dite_eq_right h1₁, dite_eq_right h1₂] at h
      exact (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj h))).2

/-- The `Δ`-regular path of length `l` (Definition 6, `def:full`, item 1), for `Δ ≥ 2`. -/
def regPath {Δ : ℕ} (hΔ : 2 ≤ Δ) (l : ℕ) : RegGraph Δ (Fin (l + 1)) (RegPathEdge Δ l) where
  halfEdges := {p | ∃ k : Fin Δ, regPathPortEdge p.1 k = p.2}
  incidentEdges_finite _ := Set.toFinite _
  incidentEdges_ncard i := by
    have hset : {e : RegPathEdge Δ l | ∃ k : Fin Δ, regPathPortEdge i k = e} =
        Set.range (regPathPortEdge i) := rfl
    simp only [mem_ofPred_eq]
    rw [hset, Set.ncard_range_of_injective (regPathPortEdge_injective i)]
    simp
  endpoints_finite _ := Set.toFinite _
  endpoints_ncard e := by
    cases e with
    | inl j =>
      right
      have hset : {i : Fin (l + 1) | ∃ k : Fin Δ, regPathPortEdge i k = Sum.inl j} =
          {j.castSucc, j.succ} := by
        ext i
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨k, hk⟩
          simp only [regPathPortEdge] at hk
          by_cases h0 : 0 < i.val ∧ k.val = 0
          · simp only [dite_eq_left h0] at hk
            right
            have hv := congrArg (Fin.val : Fin l → ℕ) (Sum.inl.inj hk)
            dsimp only at hv
            exact Fin.ext (by simp [Fin.val_succ]; omega)
          · simp only [dite_eq_right h0] at hk
            by_cases h1 : i.val < l ∧ k.val = 1
            · simp only [dite_eq_left h1] at hk
              left
              have hv := congrArg (Fin.val : Fin l → ℕ) (Sum.inl.inj hk)
              dsimp only at hv
              exact Fin.ext (by simp [Fin.val_castSucc]; omega)
            · simp only [dite_eq_right h1] at hk; cases hk
        · rintro (rfl | rfl)
          · refine ⟨⟨1, by omega⟩, ?_⟩
            simp [regPathPortEdge, j.isLt]
          · refine ⟨⟨0, by omega⟩, ?_⟩
            simp [regPathPortEdge]
      simp only [mem_ofPred_eq]
      rw [hset, Set.ncard_pair (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := j)))]
    | inr p =>
      left
      have hset : {i : Fin (l + 1) | ∃ k : Fin Δ, regPathPortEdge i k = Sum.inr p} = {p.1.1} := by
        ext i
        simp only [mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨k, hk⟩
          simp only [regPathPortEdge] at hk
          by_cases h0 : 0 < i.val ∧ k.val = 0
          · simp only [dite_eq_left h0] at hk; cases hk
          · simp only [dite_eq_right h0] at hk
            by_cases h1 : i.val < l ∧ k.val = 1
            · simp only [dite_eq_left h1] at hk; cases hk
            · simp only [dite_eq_right h1] at hk
              exact (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj hk))).1
        · rintro rfl
          refine ⟨p.1.2, ?_⟩
          have h0 : ¬ (0 < p.1.1.val ∧ p.1.2.val = 0) := fun h ↦ p.2.1 h.1 h.2
          have h1 : ¬ (p.1.1.val < l ∧ p.1.2.val = 1) := fun h ↦ p.2.2 h.1 h.2
          simp only [regPathPortEdge, dite_eq_right h0, dite_eq_right h1]
      simp only [mem_ofPred_eq]
      rw [hset, Set.ncard_singleton]
  unique_edge x y hxy := by
    have hmem_inl : ∀ {i : Fin (l + 1)} {j : Fin l},
        (∃ k : Fin Δ, regPathPortEdge i k = Sum.inl j) → i = j.castSucc ∨ i = j.succ := by
      rintro i j ⟨k, hk⟩
      simp only [regPathPortEdge] at hk
      by_cases h0 : 0 < i.val ∧ k.val = 0
      · simp only [dite_eq_left h0] at hk
        right; have hv := congrArg (Fin.val : Fin l → ℕ) (Sum.inl.inj hk); dsimp only at hv
        exact Fin.ext (by simp [Fin.val_succ]; omega)
      · simp only [dite_eq_right h0] at hk
        by_cases h1 : i.val < l ∧ k.val = 1
        · simp only [dite_eq_left h1] at hk
          left; have hv := congrArg (Fin.val : Fin l → ℕ) (Sum.inl.inj hk); dsimp only at hv
          exact Fin.ext (by simp [Fin.val_castSucc]; omega)
        · simp only [dite_eq_right h1] at hk; cases hk
    have hmem_inr : ∀ {i : Fin (l + 1)} {p},
        (∃ k : Fin Δ, regPathPortEdge i k = Sum.inr p) → i = p.1.1 := by
      rintro i p ⟨k, hk⟩
      simp only [regPathPortEdge] at hk
      by_cases h0 : 0 < i.val ∧ k.val = 0
      · simp only [dite_eq_left h0] at hk; cases hk
      · simp only [dite_eq_right h0] at hk
        by_cases h1 : i.val < l ∧ k.val = 1
        · simp only [dite_eq_left h1] at hk; cases hk
        · simp only [dite_eq_right h1] at hk
          exact (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj hk))).1
    rintro e₁ ⟨hx₁, hy₁⟩ e₂ ⟨hx₂, hy₂⟩
    cases e₁ with
    | inr p => exact False.elim (hxy ((hmem_inr hx₁).trans (hmem_inr hy₁).symm))
    | inl j₁ =>
      cases e₂ with
      | inr p => exact False.elim (hxy ((hmem_inr hx₂).trans (hmem_inr hy₂).symm))
      | inl j₂ =>
        congr 1
        rcases hmem_inl hx₁ with rfl | rfl <;> rcases hmem_inl hy₁ with hy₁ | hy₁
        · exact False.elim (hxy hy₁.symm)
        · rcases hmem_inl hx₂ with hx₂ | hx₂ <;> rcases hmem_inl hy₂ with hy₂ | hy₂
          · exact Fin.ext (by
              have := congrArg Fin.val hx₂; simp only [Fin.val_castSucc] at this; exact this)
          · exact Fin.ext (by
              have := congrArg Fin.val hx₂; simp only [Fin.val_castSucc] at this; exact this)
          · have h1 := congrArg Fin.val hx₂
            have h2 := congrArg Fin.val (hy₁.symm.trans hy₂)
            simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
          · exact False.elim (hxy (hx₂.trans hy₂.symm))
        · rcases hmem_inl hx₂ with hx₂ | hx₂ <;> rcases hmem_inl hy₂ with hy₂ | hy₂
          · exact False.elim (hxy (hx₂.trans hy₂.symm))
          · have h1 := congrArg Fin.val hx₂
            have h2 := congrArg Fin.val (hy₁.symm.trans hy₂)
            simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
          · exact Fin.ext (by
              have := congrArg Fin.val hx₂; simp only [Fin.val_succ] at this; omega)
          · exact Fin.ext (by
              have := congrArg Fin.val hx₂; simp only [Fin.val_succ] at this; omega)
        · exact False.elim (hxy hy₁.symm)

lemma regPath_inc {Δ : ℕ} (hΔ : 2 ≤ Δ) (l : ℕ) (i : Fin (l + 1)) (e : RegPathEdge Δ l) :
    (regPath hΔ l).inc i e ↔ ∃ k : Fin Δ, regPathPortEdge i k = e := by rfl

lemma regPath_inc_port {Δ : ℕ} (hΔ : 2 ≤ Δ) (l : ℕ) (i : Fin (l + 1)) (k : Fin Δ) :
    (regPath hΔ l).inc i (regPathPortEdge i k) := ⟨k, rfl⟩

lemma regPath_inc_inl {Δ : ℕ} (hΔ : 2 ≤ Δ) (l : ℕ) (i : Fin (l + 1)) (j : Fin l) :
    (regPath hΔ l).inc i (Sum.inl j) ↔ i = j.castSucc ∨ i = j.succ := by
  constructor
  · rintro ⟨k, hk⟩
    simp only [regPathPortEdge] at hk
    by_cases h0 : 0 < i.val ∧ k.val = 0
    · simp only [dite_eq_left h0] at hk
      right
      have hv := congrArg (Fin.val : Fin l → ℕ) (Sum.inl.inj hk)
      dsimp only at hv
      exact Fin.ext (by simp [Fin.val_succ]; omega)
    · simp only [dite_eq_right h0] at hk
      by_cases h1 : i.val < l ∧ k.val = 1
      · simp only [dite_eq_left h1] at hk
        left
        have hv := congrArg (Fin.val : Fin l → ℕ) (Sum.inl.inj hk)
        dsimp only at hv
        exact Fin.ext (by simp [Fin.val_castSucc]; omega)
      · simp only [dite_eq_right h1] at hk; cases hk
  · rintro (rfl | rfl)
    · exact ⟨⟨1, by omega⟩, by simp [regPathPortEdge, j.isLt]⟩
    · exact ⟨⟨0, by omega⟩, by simp [regPathPortEdge]⟩

lemma regPath_inc_inr {Δ : ℕ} (hΔ : 2 ≤ Δ) (l : ℕ) (i : Fin (l + 1))
    (p : {p : Fin (l + 1) × Fin Δ // (0 < p.1.val → p.2.val ≠ 0) ∧ (p.1.val < l → p.2.val ≠ 1)}) :
    (regPath hΔ l).inc i (Sum.inr p) ↔ i = p.1.1 := by
  constructor
  · rintro ⟨k, hk⟩
    simp only [regPathPortEdge] at hk
    by_cases h0 : 0 < i.val ∧ k.val = 0
    · simp only [dite_eq_left h0] at hk; cases hk
    · simp only [dite_eq_right h0] at hk
      by_cases h1 : i.val < l ∧ k.val = 1
      · simp only [dite_eq_left h1] at hk; cases hk
      · simp only [dite_eq_right h1] at hk
        exact (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj hk))).1
  · rintro rfl
    refine ⟨p.1.2, ?_⟩
    have h0 : ¬ (0 < p.1.1.val ∧ p.1.2.val = 0) := fun h ↦ p.2.1 h.1 h.2
    have h1 : ¬ (p.1.1.val < l ∧ p.1.2.val = 1) := fun h ↦ p.2.2 h.1 h.2
    simp only [regPathPortEdge, dite_eq_right h0, dite_eq_right h1]

lemma vertexColors_regPath {Δ : ℕ} (hΔ : 2 ≤ Δ) (l : ℕ) {Λ : Type*}
    (c : (regPath hΔ l).HalfEdge → Λ) (i : Fin (l + 1)) :
    LCL.vertexColors (regPath hΔ l) c i =
      (Finset.univ : Finset (Fin Δ)).val.map
        fun k ↦ c ⟨(i, regPathPortEdge i k), regPath_inc_port hΔ l i k⟩ :=
  LCL.vertexColors_eq_map_of_bij (regPath hΔ l) c i (regPathPortEdge i)
    (regPath_inc_port hΔ l i) (regPathPortEdge_injective i) (Fintype.card_fin Δ)

/-- A subset `V' ⊆ P.V` is `l`-full (Definition 6, `def:full`, item 2). -/
def IsLFullSet {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} (P : LCL Δ Λ) (l : ℕ)
    (V' : Set (Multiset Λ)) : Prop :=
  1 ≤ l ∧ V' ⊆ P.V ∧
  ∀ (m : ℕ), l ≤ m → ∀ (c₀ : (regPath hΔ m).HalfEdge → Λ),
    LCL.vertexColors (regPath hΔ m) c₀ 0 ∈ V' →
    LCL.vertexColors (regPath hΔ m) c₀ (Fin.last m) ∈ V' →
    ∃ c : (regPath hΔ m).HalfEdge → Λ,
      (∀ h : (regPath hΔ m).HalfEdge, h.1.1 = 0 ∨ h.1.1 = Fin.last m → c h = c₀ h) ∧
      P.IsColoring (regPath hΔ m) c ∧
      ∀ z : Fin (m + 1), LCL.vertexColors (regPath hΔ m) c z ∈ V'

lemma isLFullSet_iff {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} (P : LCL Δ Λ) (l : ℕ)
    (V' : Set (Multiset Λ)) :
    IsLFullSet hΔ P l V' ↔
      1 ≤ l ∧ V' ⊆ P.V ∧
      ∀ (m : ℕ), l ≤ m → ∀ (c₀ : (regPath hΔ m).HalfEdge → Λ),
        LCL.vertexColors (regPath hΔ m) c₀ 0 ∈ V' →
        LCL.vertexColors (regPath hΔ m) c₀ (Fin.last m) ∈ V' →
        ∃ c : (regPath hΔ m).HalfEdge → Λ,
          (∀ h : (regPath hΔ m).HalfEdge, h.1.1 = 0 ∨ h.1.1 = Fin.last m → c h = c₀ h) ∧
          P.IsColoring (regPath hΔ m) c ∧
          ∀ z : Fin (m + 1), LCL.vertexColors (regPath hΔ m) c z ∈ V' := by rfl

/-- `P` is `l`-full if it admits a nonempty `l`-full subset `V' ⊆ P.V`. -/
def IsLFull {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} (P : LCL Δ Λ) (l : ℕ) : Prop :=
  ∃ V' : Set (Multiset Λ), V'.Nonempty ∧ IsLFullSet hΔ P l V'

lemma isLFull_iff {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} (P : LCL Δ Λ) (l : ℕ) :
    IsLFull hΔ P l ↔ ∃ V' : Set (Multiset Λ), V'.Nonempty ∧ IsLFullSet hΔ P l V' := by rfl

/-- `P` is full if it is `l`-full for some `l`. -/
def IsFull {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} (P : LCL Δ Λ) : Prop :=
  ∃ l : ℕ, IsLFull hΔ P l

lemma isFull_iff {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} (P : LCL Δ Λ) :
    IsFull hΔ P ↔ ∃ l : ℕ, ∃ V' : Set (Multiset Λ), V'.Nonempty ∧ IsLFullSet hΔ P l V' := by rfl

/-! ### Section 5: Computable Toasts (Definition 8, `def:toast`) -/

/-- A computable `l`-toast for a computable `Δ`-regular graph `G` (Definition 8, `def:toast`). -/
def IsComputableToast {Δ : ℕ} (G : ComputableRegGraph Δ) (l : ℕ)
    (𝒞 : Set (Finset {x : ℕ // x ∈ G.V})) : Prop :=
  G.graph.toSimpleGraph.IsToast l 𝒞 ∧
  ComputablePred (fun L : List ℕ ↦
    ∃ (hs : ∀ x ∈ L.toFinset, x ∈ G.V),
      L.toFinset.attach.map
        ⟨fun (p : {x : ℕ // x ∈ L.toFinset}) ↦ (⟨p.1, hs p.1 p.2⟩ : {x : ℕ // x ∈ G.V}),
         fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x : ℕ // x ∈ G.V} → ℕ) h)⟩ ∈ 𝒞)

lemma isComputableToast_iff {Δ : ℕ} (G : ComputableRegGraph Δ) (l : ℕ)
    (𝒞 : Set (Finset {x : ℕ // x ∈ G.V})) :
    IsComputableToast G l 𝒞 ↔
      G.graph.toSimpleGraph.IsToast l 𝒞 ∧
      ComputablePred (fun L : List ℕ ↦
        ∃ (hs : ∀ x ∈ L.toFinset, x ∈ G.V),
          L.toFinset.attach.map
            ⟨fun (p : {x : ℕ // x ∈ L.toFinset}) ↦ (⟨p.1, hs p.1 p.2⟩ : {x : ℕ // x ∈ G.V}),
             fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x : ℕ // x ∈ G.V} → ℕ) h)⟩ ∈ 𝒞) :=
  by rfl

/-! ### Section 6: Greedy LCLs (Definition 13, `def:greedy`) -/

/-- Edge type of the `Δ`-regular star `H` with center `none` and `k` true neighbors `some i`. -/
abbrev RegStarEdge (Δ k : ℕ) :=
  Fin k ⊕ ({j : Fin Δ // k ≤ j.val} ⊕ (Fin k × Fin (Δ - 1)))

/-- Port-to-edge map for `regStar`. -/
def regStarPortEdge {Δ k : ℕ} (v : Option (Fin k)) (p : Fin Δ) : RegStarEdge Δ k :=
  match v with
  | none =>
    if hp : p.val < k then Sum.inl ⟨p.val, hp⟩
    else Sum.inr (Sum.inl ⟨p, Nat.le_of_not_lt hp⟩)
  | some i =>
    if hp : p.val = 0 then Sum.inl i
    else Sum.inr (Sum.inr (i, ⟨p.val - 1, by omega⟩))

lemma regStarPortEdge_def {Δ k : ℕ} (v : Option (Fin k)) (p : Fin Δ) :
    regStarPortEdge v p =
      match v with
      | none =>
        if hp : p.val < k then Sum.inl ⟨p.val, hp⟩
        else Sum.inr (Sum.inl ⟨p, Nat.le_of_not_lt hp⟩)
      | some i =>
        if hp : p.val = 0 then Sum.inl i
        else Sum.inr (Sum.inr (i, ⟨p.val - 1, by omega⟩)) := by rfl

lemma regStarPortEdge_injective {Δ k : ℕ} (v : Option (Fin k)) :
    Function.Injective (regStarPortEdge (Δ := Δ) (k := k) v) := by
  intro p₁ p₂ h
  cases v with
  | none =>
    simp only [regStarPortEdge] at h
    by_cases h1 : p₁.val < k <;> by_cases h2 : p₂.val < k
    · simp only [dite_eq_left h1, dite_eq_left h2] at h
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (Sum.inl.inj h))
    · simp only [dite_eq_left h1, dite_eq_right h2] at h; cases h
    · simp only [dite_eq_right h1, dite_eq_left h2] at h; cases h
    · simp only [dite_eq_right h1, dite_eq_right h2] at h
      exact Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj h))
  | some i =>
    simp only [regStarPortEdge] at h
    by_cases h1 : p₁.val = 0 <;> by_cases h2 : p₂.val = 0
    · exact Fin.ext (h1.trans h2.symm)
    · simp only [dite_eq_left h1, dite_eq_right h2] at h; cases h
    · simp only [dite_eq_right h1, dite_eq_left h2] at h; cases h
    · simp only [dite_eq_right h1, dite_eq_right h2] at h
      have hv := congrArg (Fin.val : Fin (Δ - 1) → ℕ)
        (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
      dsimp only at hv
      exact Fin.ext (by omega)

/-- The `Δ`-regular star tree `H` of Definition 13 (`def:greedy`) with center `none` and `k`
neighbors `some i` (`i < k`). -/
def regStar {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) (hk : k ≤ Δ) :
    RegGraph Δ (Option (Fin k)) (RegStarEdge Δ k) where
  halfEdges := {q | ∃ p : Fin Δ, regStarPortEdge q.1 p = q.2}
  incidentEdges_finite _ := Set.toFinite _
  incidentEdges_ncard v := by
    have hset : {e : RegStarEdge Δ k | ∃ p : Fin Δ, regStarPortEdge v p = e} =
        Set.range (regStarPortEdge v) := rfl
    simp only [mem_ofPred_eq]
    rw [hset, Set.ncard_range_of_injective (regStarPortEdge_injective v)]
    simp
  endpoints_finite _ := Set.toFinite _
  endpoints_ncard e := by
    rcases e with i | (j | ⟨i, q⟩)
    · right
      have hset : {v : Option (Fin k) | ∃ p : Fin Δ, regStarPortEdge v p = Sum.inl i} =
          {none, some i} := by
        ext v
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
        cases v with
        | none =>
          simp only [true_or, iff_true]
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          simp [regStarPortEdge, i.isLt]
        | some i' =>
          simp only [Option.some.injEq, false_or, reduceCtorEq]
          constructor
          · rintro ⟨p, hp⟩
            simp only [regStarPortEdge] at hp
            by_cases h0 : p.val = 0
            · simp only [dite_eq_left h0] at hp; exact Sum.inl.inj hp
            · simp only [dite_eq_right h0] at hp; cases hp
          · rintro rfl
            exact ⟨⟨0, by omega⟩, by simp [regStarPortEdge]⟩
      simp only [mem_ofPred_eq]
      rw [hset, Set.ncard_pair (by simp)]
    · left
      have hset : {v : Option (Fin k) |
          ∃ p : Fin Δ, regStarPortEdge v p = Sum.inr (Sum.inl j)} = {none} := by
        ext v
        simp only [mem_ofPred_eq, mem_singleton_iff]
        cases v with
        | none =>
          simp only [iff_true]
          refine ⟨j.1, ?_⟩
          have hnot : ¬ j.1.val < k := Nat.not_lt.mpr j.2
          simp [regStarPortEdge, hnot]
        | some i' =>
          simp only [reduceCtorEq, iff_false, not_exists]
          intro p hp
          simp only [regStarPortEdge] at hp
          by_cases h0 : p.val = 0
          · simp only [dite_eq_left h0] at hp; cases hp
          · simp only [dite_eq_right h0] at hp; cases hp
      simp only [mem_ofPred_eq]
      rw [hset, Set.ncard_singleton]
    · left
      have hset : {v : Option (Fin k) |
          ∃ p : Fin Δ, regStarPortEdge v p = Sum.inr (Sum.inr (i, q))} = {some i} := by
        ext v
        simp only [mem_ofPred_eq, mem_singleton_iff]
        cases v with
        | none =>
          simp only [reduceCtorEq, iff_false, not_exists]
          intro p hp
          simp only [regStarPortEdge] at hp
          by_cases h0 : p.val < k
          · simp only [dite_eq_left h0] at hp; cases hp
          · simp only [dite_eq_right h0] at hp; cases hp
        | some i' =>
          simp only [Option.some.injEq]
          constructor
          · rintro ⟨p, hp⟩
            simp only [regStarPortEdge] at hp
            by_cases h0 : p.val = 0
            · simp only [dite_eq_left h0] at hp; cases hp
            · simp only [dite_eq_right h0] at hp
              exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hp))).1
          · rintro rfl
            refine ⟨⟨q.val + 1, by omega⟩, ?_⟩
            simp [regStarPortEdge]
      simp only [mem_ofPred_eq]
      rw [hset, Set.ncard_singleton]
  unique_edge x y hxy := by
    have hnone_some : ∀ {i : Fin k} {e : RegStarEdge Δ k},
        (∃ p : Fin Δ, regStarPortEdge none p = e) →
        (∃ p : Fin Δ, regStarPortEdge (some i) p = e) → e = Sum.inl i := by
      rintro i e ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      simp only [regStarPortEdge] at hp₁ hp₂
      by_cases h1 : p₁.val < k <;> by_cases h2 : p₂.val = 0
      · simp only [dite_eq_left h2] at hp₂; exact hp₂.symm
      · simp only [dite_eq_left h1] at hp₁; simp only [dite_eq_right h2] at hp₂
        rw [← hp₁] at hp₂; cases hp₂
      · simp only [dite_eq_right h1] at hp₁; simp only [dite_eq_left h2] at hp₂
        rw [← hp₁] at hp₂; cases hp₂
      · simp only [dite_eq_right h1] at hp₁; simp only [dite_eq_right h2] at hp₂
        rw [← hp₁] at hp₂; cases hp₂
    rintro e₁ ⟨hx₁, hy₁⟩ e₂ ⟨hx₂, hy₂⟩
    cases x with
    | none =>
      cases y with
      | none => exact False.elim (hxy rfl)
      | some i => exact (hnone_some hx₁ hy₁).trans (hnone_some hx₂ hy₂).symm
    | some i =>
      cases y with
      | none => exact (hnone_some hy₁ hx₁).trans (hnone_some hy₂ hx₂).symm
      | some j =>
        obtain ⟨p₁, hp₁⟩ := hx₁
        obtain ⟨p₂, hp₂⟩ := hy₁
        simp only [regStarPortEdge] at hp₁ hp₂
        by_cases h1 : p₁.val = 0 <;> by_cases h2 : p₂.val = 0
        · simp only [dite_eq_left h1] at hp₁; simp only [dite_eq_left h2] at hp₂
          rw [← hp₁] at hp₂
          exact False.elim (hxy (congrArg some (Sum.inl.inj hp₂).symm))
        · simp only [dite_eq_left h1] at hp₁; simp only [dite_eq_right h2] at hp₂
          rw [← hp₁] at hp₂; cases hp₂
        · simp only [dite_eq_right h1] at hp₁; simp only [dite_eq_left h2] at hp₂
          rw [← hp₁] at hp₂; cases hp₂
        · simp only [dite_eq_right h1] at hp₁; simp only [dite_eq_right h2] at hp₂
          rw [← hp₁] at hp₂
          exact False.elim (hxy (congrArg some
            (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hp₂))).1.symm))

lemma regStar_inc {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) (hk : k ≤ Δ)
    (v : Option (Fin k)) (e : RegStarEdge Δ k) :
    (regStar hΔ k hk).inc v e ↔ ∃ p : Fin Δ, regStarPortEdge v p = e := by rfl

lemma regStar_inc_port {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) (hk : k ≤ Δ)
    (v : Option (Fin k)) (p : Fin Δ) :
    (regStar hΔ k hk).inc v (regStarPortEdge v p) := ⟨p, rfl⟩

lemma regStar_inc_inl {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) (hk : k ≤ Δ)
    (v : Option (Fin k)) (i : Fin k) :
    (regStar hΔ k hk).inc v (Sum.inl i) ↔ v = none ∨ v = some i := by
  cases v with
  | none =>
    simp only [true_or, iff_true]
    exact ⟨⟨i.val, by omega⟩, by simp [regStarPortEdge, i.isLt]⟩
  | some i' =>
    simp only [Option.some.injEq, false_or, reduceCtorEq]
    constructor
    · rintro ⟨p, hp⟩
      simp only [regStarPortEdge] at hp
      by_cases h0 : p.val = 0
      · simp only [dite_eq_left h0] at hp; exact Sum.inl.inj hp
      · simp only [dite_eq_right h0] at hp; cases hp
    · rintro rfl
      exact ⟨⟨0, by omega⟩, by simp [regStarPortEdge]⟩

lemma regStar_isTrueEdge_iff {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) (hk : k ≤ Δ) (e : RegStarEdge Δ k) :
    (regStar hΔ k hk).IsTrueEdge e ↔ ∃ i : Fin k, e = Sum.inl i := by
  rcases e with i | (j | ⟨i, q⟩)
  · simp only [Sum.inl.injEq, exists_eq', iff_true]
    rw [RegGraph.isTrueEdge_iff_exists_ne]
    exact ⟨none, some i, by simp, (regStar_inc_inl hΔ k hk none i).mpr (Or.inl rfl),
      (regStar_inc_inl hΔ k hk (some i) i).mpr (Or.inr rfl)⟩
  · simp only [reduceCtorEq, exists_false, iff_false]
    rw [← RegGraph.isVirtualEdge_iff_not_isTrueEdge, RegGraph.isVirtualEdge_iff]
    have hset : ((regStar hΔ k hk).endpoints (Sum.inr (Sum.inl j)) : Set (Option (Fin k))) =
        {none} := by
      ext v
      simp only [Finset.mem_coe, RegGraph.mem_endpoints, mem_singleton_iff]
      cases v with
      | none =>
        simp only [iff_true]
        refine ⟨j.1, ?_⟩
        have hnot : ¬ j.1.val < k := Nat.not_lt.mpr j.2
        simp [regStarPortEdge, hnot]
      | some i' =>
        simp only [reduceCtorEq, iff_false, regStar_inc, not_exists]
        intro p hp
        simp only [regStarPortEdge] at hp
        by_cases h0 : p.val = 0
        · simp only [dite_eq_left h0] at hp; cases hp
        · simp only [dite_eq_right h0] at hp; cases hp
    rw [← Set.ncard_coe_finset, hset, Set.ncard_singleton]
  · simp only [reduceCtorEq, exists_false, iff_false]
    rw [← RegGraph.isVirtualEdge_iff_not_isTrueEdge, RegGraph.isVirtualEdge_iff]
    have hset : ((regStar hΔ k hk).endpoints (Sum.inr (Sum.inr (i, q))) : Set (Option (Fin k))) =
        {some i} := by
      ext v
      simp only [Finset.mem_coe, RegGraph.mem_endpoints, mem_singleton_iff]
      cases v with
      | none =>
        simp only [reduceCtorEq, iff_false, regStar_inc, not_exists]
        intro p hp
        simp only [regStarPortEdge] at hp
        by_cases h0 : p.val < k
        · simp only [dite_eq_left h0] at hp; cases hp
        · simp only [dite_eq_right h0] at hp; cases hp
      | some i' =>
        simp only [Option.some.injEq]
        constructor
        · rintro ⟨p, hp⟩
          simp only [regStarPortEdge] at hp
          by_cases h0 : p.val = 0
          · simp only [dite_eq_left h0] at hp; cases hp
          · simp only [dite_eq_right h0] at hp
            exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hp))).1
        · rintro rfl
          exact ⟨⟨q.val + 1, by omega⟩, by simp [regStarPortEdge]⟩
    rw [← Set.ncard_coe_finset, hset, Set.ncard_singleton]

lemma regStar_isVirtualEdge_iff {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) (hk : k ≤ Δ) (e : RegStarEdge Δ k) :
    (regStar hΔ k hk).IsVirtualEdge e ↔
      ∃ r : {j : Fin Δ // k ≤ j.val} ⊕ (Fin k × Fin (Δ - 1)), e = Sum.inr r := by
  rw [RegGraph.isVirtualEdge_iff_not_isTrueEdge, regStar_isTrueEdge_iff]
  cases e <;> simp

lemma vertexColors_regStar {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) (hk : k ≤ Δ) {Λ : Type*}
    (c : (regStar hΔ k hk).HalfEdge → Λ) (v : Option (Fin k)) :
    LCL.vertexColors (regStar hΔ k hk) c v =
      (Finset.univ : Finset (Fin Δ)).val.map
        fun p ↦ c ⟨(v, regStarPortEdge v p), regStar_inc_port hΔ k hk v p⟩ :=
  LCL.vertexColors_eq_map_of_bij (regStar hΔ k hk) c v (regStarPortEdge v)
    (regStar_inc_port hΔ k hk v) (regStarPortEdge_injective v) (Fintype.card_fin Δ)

/-- The half-edge `(y_i, x)` from leaf `some i` toward center `none` in `regStar`. -/
def regStarLeafHalfEdge {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) (hk : k ≤ Δ) (i : Fin k) :
    (regStar hΔ k hk).HalfEdge :=
  ⟨(some i, Sum.inl i), ⟨⟨0, by omega⟩, by simp [regStarPortEdge]⟩⟩

lemma regStarLeafHalfEdge_val {Δ : ℕ} (hΔ : 2 ≤ Δ) (k : ℕ) (hk : k ≤ Δ) (i : Fin k) :
    (regStarLeafHalfEdge hΔ k hk i).1 = (some i, Sum.inl i) := by rfl

/-- A subset `Σ' ⊆ Λ` is greedy for `P` (Definition 13, `def:greedy`). -/
def IsGreedySet {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} (P : LCL Δ Λ) (S : Set Λ) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ Δ) (pre : Fin k → Λ), (∀ i : Fin k, pre i ∈ S) →
    ∃ c : (regStar hΔ k hk).HalfEdge → Λ,
      (∀ i : Fin k, c (regStarLeafHalfEdge hΔ k hk i) = pre i) ∧
      P.IsColoring (regStar hΔ k hk) c ∧
      ∀ (e : RegStarEdge Δ k) (he : (regStar hΔ k hk).inc none e),
        (regStar hΔ k hk).IsVirtualEdge e → c ⟨(none, e), he⟩ ∈ S

lemma isGreedySet_iff {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} (P : LCL Δ Λ) (S : Set Λ) :
    IsGreedySet hΔ P S ↔
      ∀ (k : ℕ) (hk : k ≤ Δ) (pre : Fin k → Λ), (∀ i : Fin k, pre i ∈ S) →
        ∃ c : (regStar hΔ k hk).HalfEdge → Λ,
          (∀ i : Fin k, c (regStarLeafHalfEdge hΔ k hk i) = pre i) ∧
          P.IsColoring (regStar hΔ k hk) c ∧
          ∀ (e : RegStarEdge Δ k) (he : (regStar hΔ k hk).inc none e),
            (regStar hΔ k hk).IsVirtualEdge e → c ⟨(none, e), he⟩ ∈ S := by rfl

/-- `P` is greedy if it admits some greedy subset `S ⊆ Λ` (Definition 13, `def:greedy`). -/
def IsGreedy {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} (P : LCL Δ Λ) : Prop :=
  ∃ S : Set Λ, IsGreedySet hΔ P S

lemma isGreedy_iff {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} (P : LCL Δ Λ) :
    IsGreedy hΔ P ↔ ∃ S : Set Λ, IsGreedySet hΔ P S := by rfl

/-! ### Section 7: Homomorphism LCLs (Definition 20, `def:hom`) -/

/-- The homomorphism LCL `Π_H` for a finite simple graph `H` on vertex set `V`
(Definition 20, `def:hom`). -/
def homLCL (Δ : ℕ) {V : Type*} (H : SimpleGraph V) : LCL Δ V where
  V := {m : Multiset V | ∃ v : V, m = Multiset.replicate Δ v}
  E := {m : Multiset V | ∃ u v : V, H.Adj u v ∧ m = ({u, v} : Multiset V)}
  V_card := by rintro m ⟨v, rfl⟩; simp
  E_card := by rintro m ⟨u, v, _, rfl⟩; simp

@[simp] lemma mem_homLCL_V {Δ : ℕ} {V : Type*} {H : SimpleGraph V} {m : Multiset V} :
    m ∈ (homLCL Δ H).V ↔ ∃ v : V, m = Multiset.replicate Δ v := by rfl

@[simp] lemma mem_homLCL_E {Δ : ℕ} {V : Type*} {H : SimpleGraph V} {m : Multiset V} :
    m ∈ (homLCL Δ H).E ↔ ∃ u v : V, H.Adj u v ∧ m = ({u, v} : Multiset V) := by rfl

end Papers.arxiv_2208_06689
