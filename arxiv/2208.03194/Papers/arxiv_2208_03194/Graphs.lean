module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dixon, "Basic Elements of Logical
   Graphs", arXiv:2208.03194, https://arxiv.org/abs/2208.03194. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.FinCases

/-!
# Logical Graphs, Subgraphs, and Vertex Alpha-Equivalence

Formalizes Sections 3 and 4 of Lucas Dixon, "Basic Elements of Logical Graphs"
(`arXiv:2208.03194`, `paper.md`).

## Main definitions

- `LabelledGraph`: finite vertex-labelled directed graph built on Mathlib's `Digraph`.
- `LabelledGraph.IsStrict`: strictness condition of Definition 1 (`paper.md:104`), proved
  equivalent to `Cslib`'s `Relation.Acyclic`.
- `LabelledGraph.LiteralWellFormed`: the literal biconditional formula from Definition 1
  (`paper.md:107`).
- `LabelledGraph.IsWellFormed` and `LabelledGraph.IsStrongWellFormed`: the repaired one-way
  implication well-formedness condition and its difunctional strengthening (`(WF_→) ∧ (WF_in)`).
- `LogicalGraph`: bundled logical graph (Definition 1).
- `AlphaEquiv` and `IsAlphaEquiv`: vertex alpha-equivalence (Proposition 1, `paper.md:116-122`).
- `IsVertexSubgraph`, `induce`, `IsStrictVertexSubgraph`, `IsConclusion`, `conclusions`,
  `IsAssumptionGraph`, `vertexAssumptionGraph`, and `fullAssumptionGraph` (Definitions 2–6,
  `paper.md:251-280`).

## Main results

- `LabelledGraph.labelOn_surjective`: the vertex labelling onto its image `labelSet` is
  surjective.
- `LabelledGraph.isStrict_iff_acyclic`: strictness is equivalent to `Relation.Acyclic`.
- `LabelledGraph.literalWellFormed_imp_verts_empty`: under strictness, literal Definition 1
  (`paper.md:107`) forces the vertex set to be empty (logged in `README.md`
  `## Formalization Notes`).
- `isAlphaEquiv_equivalence` and `prop1_example_alphaEquiv`: Proposition 1 (`paper.md:116-122`).
- `LabelledGraph.existsUnique_assumptionGraph_conclusions_eq_singleton`: every vertex `v` in a
  strict graph uniquely determines an assumption graph with conclusion `{v}` (Definition 5).
- `LabelledGraph.fullAssumptionGraph_eq_union` and `LabelledGraph.conclusions_fullAssumptionGraph`:
  union characterization (Definition 6) and conclusion characterization of `A(G, v)`.
-/

namespace Papers.arxiv_2208_03194

public section

universe u u₁ u₂ u₃ v

/-- A finite vertex-labelled directed graph over ambient vertex-name type `V` and label type `L`,
using Mathlib's `Digraph V` for the edge relation. Vertices are `verts`, labels are stored as a
partial map `label : V → Option L` whose domain is exactly `verts` (eliminating junk values outside
`verts`), and edges connect only vertices in `verts`. -/
@[ext]
public structure LabelledGraph (V : Type u) (L : Type v) where
  /-- The finite set of vertices `V_G`. -/
  verts : Finset V
  /-- The vertex labelling `l_G : V_G → L_G`, as a partial map supported on `verts`. -/
  label : V → Option L
  /-- The directed implication (edge) relation `E_G`. -/
  edges : Digraph V
  /-- A vertex belongs to `verts` if and only if it carries a label. -/
  mem_verts_iff : ∀ v, v ∈ verts ↔ (label v).isSome
  /-- Every directed edge connects vertices belonging to `verts`. -/
  edges_mem : ∀ {u w}, edges.Adj u w → u ∈ verts ∧ w ∈ verts

namespace LabelledGraph

variable {V : Type u} {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃} {L : Type v}

/-- Two labelled graphs are equal iff their labellings and edge relations agree. -/
public theorem ext_label_edges {G H : LabelledGraph V L}
    (hlabel : G.label = H.label) (hedges : G.edges = H.edges) : G = H := by
  have hverts : G.verts = H.verts := by
    ext x
    rw [G.mem_verts_iff, H.mem_verts_iff, hlabel]
  exact LabelledGraph.ext hverts hlabel hedges

/-- Membership in `verts` implies the label is `some l` for some `l`. -/
public theorem exists_label_of_mem {G : LabelledGraph V L} {x : V} (hx : x ∈ G.verts) :
    ∃ l, G.label x = some l :=
  Option.isSome_iff_exists.mp ((G.mem_verts_iff x).mp hx)

/-- Having a label `some l` implies membership in `verts`. -/
public theorem mem_verts_of_label_eq_some {G : LabelledGraph V L} {x : V} {l : L}
    (hl : G.label x = some l) : x ∈ G.verts :=
  (G.mem_verts_iff x).mpr (by rw [hl]; rfl)

/-- Vertices outside `verts` carry label `none`. -/
public theorem label_eq_none_of_notMem {G : LabelledGraph V L} {x : V} (hx : x ∉ G.verts) :
    G.label x = none :=
  Option.not_isSome_iff_eq_none.mp (mt (G.mem_verts_iff x).mpr hx)

/-- The active label set `L_G` of a labelled graph: all labels occurring on at least one vertex. -/
public def labelSet (G : LabelledGraph V L) : Set L :=
  {l | ∃ x, G.label x = some l}

/-- The total labelling function `l_G : V_G → L_G` restricted to `G.verts` and `G.labelSet`. -/
public def labelOn (G : LabelledGraph V L) (x : {x // x ∈ G.verts}) : {l // l ∈ G.labelSet} :=
  ⟨(G.label x.val).get ((G.mem_verts_iff x.val).mp x.property),
    ⟨x.val, (Option.some_get _).symm⟩⟩

/-- Definition 1 (`paper.md:96`): the restricted labelling `l_G : V_G → L_G` is total and
surjective onto the graph's active label set `L_G`. -/
public theorem labelOn_surjective (G : LabelledGraph V L) : Function.Surjective G.labelOn := by
  rintro ⟨l, x, hx⟩
  refine ⟨⟨x, G.mem_verts_of_label_eq_some hx⟩, ?_⟩
  apply Subtype.ext
  simp only [labelOn, hx, Option.get_some]

/-! ### Definition 1: Strictness and Well-Formedness -/

/-- Definition 1 (Strictness, `paper.md:104`): the transitive closure of the edge relation forms
a strict partial order. -/
public def IsStrict (G : LabelledGraph V L) : Prop :=
  IsStrictOrder V (Relation.TransGen G.edges.Adj)

/-- Strictness of a labelled graph is equivalent to `Cslib`'s `Relation.Acyclic` on its edges. -/
public theorem isStrict_iff_acyclic (G : LabelledGraph V L) :
    G.IsStrict ↔ Relation.Acyclic G.edges.Adj := by
  constructor
  · intro h
    exact ⟨h.irrefl⟩
  · intro h
    exact
      { irrefl := h.irrefl
        trans := fun _ _ _ => Relation.TransGen.trans }

/-- A strict graph has no directed cycles (`¬ TransGen E v v`). -/
public theorem IsStrict.transGen_irrefl {G : LabelledGraph V L} (h : G.IsStrict) (x : V) :
    ¬ Relation.TransGen G.edges.Adj x x :=
  h.irrefl x

/-- A strict graph has no self-loops (`¬ E v v`). -/
public theorem IsStrict.adj_irrefl {G : LabelledGraph V L} (h : G.IsStrict) (x : V) :
    ¬ G.edges.Adj x x :=
  fun hadj => h.irrefl x (Relation.TransGen.single hadj)

/-- In a strict finite graph, the transitive closure of the edge relation is well-founded in the
backward direction (`u →^+ v` means `u` is strictly smaller than `v`). -/
public theorem IsStrict.wellFounded_transGen {G : LabelledGraph V L} (h : G.IsStrict) :
    WellFounded (Relation.TransGen G.edges.Adj) := by
  classical
  have hsub : Subrelation (Relation.TransGen G.edges.Adj)
      (InvImage (· < ·) (fun x : V =>
        (G.verts.filter (fun u => Relation.TransGen G.edges.Adj u x)).card)) := by
    intro a b hab
    change (G.verts.filter (fun u => Relation.TransGen G.edges.Adj u a)).card <
      (G.verts.filter (fun u => Relation.TransGen G.edges.Adj u b)).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.trans hab⟩
    · intro heq
      have ha_mem : a ∈ G.verts := by
        cases hab with
        | single h1 => exact (G.edges_mem h1).1
        | tail _ h2 =>
            clear h2
            rename_i b' h'
            induction h' with
            | single h1 => exact (G.edges_mem h1).1
            | tail _ _ ih => exact ih
      have ha_in_b : a ∈ G.verts.filter (fun u => Relation.TransGen G.edges.Adj u b) :=
        Finset.mem_filter.mpr ⟨ha_mem, hab⟩
      rw [← heq] at ha_in_b
      exact h.irrefl a (Finset.mem_filter.mp ha_in_b).2
  exact Subrelation.wf hsub (InvImage.wf _ wellFounded_lt)

/-- In a strict finite graph, the edge relation itself is well-founded (enabling structural
recursion along incoming edges in DFS traversal). -/
public theorem IsStrict.wellFounded_adj {G : LabelledGraph V L} (h : G.IsStrict) :
    WellFounded G.edges.Adj :=
  Subrelation.wf (fun {_ _} hadj => Relation.TransGen.single hadj) h.wellFounded_transGen

/-- In a strict finite graph, the reverse edge relation (`w` before `v` when `v → w`) is also
well-founded (enabling recursion forward towards conclusions). -/
public theorem IsStrict.wellFounded_revAdj {G : LabelledGraph V L} (h : G.IsStrict) :
    WellFounded (fun w v => G.edges.Adj v w) := by
  classical
  have hsub : Subrelation (fun w v => G.edges.Adj v w)
      (InvImage (· < ·) (fun x : V =>
        (G.verts.filter (fun u => Relation.TransGen G.edges.Adj x u)).card)) := by
    intro w v hvw
    change (G.verts.filter (fun u => Relation.TransGen G.edges.Adj w u)).card <
      (G.verts.filter (fun u => Relation.TransGen G.edges.Adj v u)).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, (Relation.TransGen.single hvw).trans hu.2⟩
    · intro heq
      have hw_in_v : w ∈ G.verts.filter (fun u => Relation.TransGen G.edges.Adj v u) :=
        Finset.mem_filter.mpr ⟨(G.edges_mem hvw).2, Relation.TransGen.single hvw⟩
      rw [← heq] at hw_in_v
      exact h.irrefl w (Finset.mem_filter.mp hw_in_v).2
  exact Subrelation.wf hsub (InvImage.wf _ wellFounded_lt)

/-- Literal well-formedness formula from Definition 1 (`paper.md:107`):
`∀ x, y, z ∈ V_G. (x → y ∧ x → z) ↔ ∀ w ∈ V_G. (y → w ↔ z → w)`. -/
public def LiteralWellFormed (G : LabelledGraph V L) : Prop :=
  ∀ x ∈ G.verts, ∀ y ∈ G.verts, ∀ z ∈ G.verts,
    (G.edges.Adj x y ∧ G.edges.Adj x z) ↔
      ∀ w ∈ G.verts, (G.edges.Adj y w ↔ G.edges.Adj z w)

/-- Formalization Note (Definition 1, `paper.md:107`): the literal biconditional formula in
Definition 1 together with strictness forces the vertex set to be empty, because setting
`x = y = z = v` makes the right-hand side tautological and forces the self-loop `v → v`. -/
public theorem literalWellFormed_imp_verts_empty {G : LabelledGraph V L}
    (hstrict : G.IsStrict) (hlwf : G.LiteralWellFormed) : G.verts = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hloop : G.edges.Adj v v ∧ G.edges.Adj v v :=
    (hlwf v hv v hv v hv).mpr (fun _ _ => Iff.rfl)
  exact hstrict.adj_irrefl v hloop.1

/-- Even restricting the literal biconditional of Definition 1 (`paper.md:107`) to distinct
vertices `y ≠ z` fails on a two-vertex edgeless graph (corresponding to `a ⊗ b`), since two
conclusions share the same (empty) outgoing neighborhood without sharing a predecessor. -/
public theorem literalWellFormed_distinct_counterexample :
    ∃ G : LabelledGraph ℕ String,
      G.IsStrict ∧ G.verts.card = 2 ∧
      ¬ (∀ x ∈ G.verts, ∀ y ∈ G.verts, ∀ z ∈ G.verts, y ≠ z →
          ((G.edges.Adj x y ∧ G.edges.Adj x z) ↔
            ∀ w ∈ G.verts, (G.edges.Adj y w ↔ G.edges.Adj z w))) := by
  let G : LabelledGraph ℕ String :=
    { verts := {0, 1}
      label := fun n => if n = 0 then some "a" else if n = 1 then some "b" else none
      edges := ⊥
      mem_verts_iff := fun n => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> simp_all
      edges_mem := fun h => False.elim h }
  refine ⟨G, ?_, by decide, ?_⟩
  · rw [isStrict_iff_acyclic]
    refine ⟨fun x hx => ?_⟩
    cases hx with
    | single h => exact h
    | tail _ h => exact h
  · intro h
    have h0 : (0 : ℕ) ∈ G.verts := by simp [G]
    have h1 : (1 : ℕ) ∈ G.verts := by simp [G]
    have h01 : (0 : ℕ) ≠ 1 := by decide
    have hbad := (h 0 h0 0 h0 1 h1 h01).mpr (fun _ _ => Iff.rfl)
    exact hbad.1

/-- Repaired one-way well-formedness condition for Definition 1 (`paper.md:107`): if `x → y`
and `x → z`, then `y` and `z` have identical outgoing edges (`∀ w, y → w ↔ z → w`). -/
public def IsWellFormed (G : LabelledGraph V L) : Prop :=
  ∀ x y z, G.edges.Adj x y → G.edges.Adj x z → ∀ w, G.edges.Adj y w ↔ G.edges.Adj z w

/-- Characterization of `IsWellFormed`. -/
public theorem isWellFormed_iff {G : LabelledGraph V L} :
    G.IsWellFormed ↔
      ∀ x y z, G.edges.Adj x y → G.edges.Adj x z → ∀ w, G.edges.Adj y w ↔ G.edges.Adj z w :=
  Iff.rfl

/-- Equivalence between `IsWellFormed` and its vertex-restricted form. -/
public theorem isWellFormed_iff_mem (G : LabelledGraph V L) :
    G.IsWellFormed ↔
      ∀ x ∈ G.verts, ∀ y ∈ G.verts, ∀ z ∈ G.verts,
        G.edges.Adj x y → G.edges.Adj x z →
        ∀ w ∈ G.verts, (G.edges.Adj y w ↔ G.edges.Adj z w) := by
  constructor
  · intro h _ _ _ _ _ _ hxy hxz w _
    exact h _ _ _ hxy hxz w
  · intro h x y z hxy hxz w
    constructor
    · intro hyw
      exact (h x (G.edges_mem hxy).1 y (G.edges_mem hxy).2 z (G.edges_mem hxz).2
        hxy hxz w (G.edges_mem hyw).2).mp hyw
    · intro hzw
      exact (h x (G.edges_mem hxy).1 y (G.edges_mem hxy).2 z (G.edges_mem hxz).2
        hxy hxz w (G.edges_mem hzw).2).mpr hzw

/-- Dual (difunctional / N-free) well-formedness condition: vertices sharing a common target
have identical outgoing neighborhoods (`y → x ∧ z → x → ∀ w, y → w ↔ z → w`). -/
public def IsInWellFormed (G : LabelledGraph V L) : Prop :=
  ∀ x y z, G.edges.Adj y x → G.edges.Adj z x → ∀ w, G.edges.Adj y w ↔ G.edges.Adj z w

/-- Characterization of `IsInWellFormed`. -/
public theorem isInWellFormed_iff {G : LabelledGraph V L} :
    G.IsInWellFormed ↔
      ∀ x y z, G.edges.Adj y x → G.edges.Adj z x → ∀ w, G.edges.Adj y w ↔ G.edges.Adj z w :=
  Iff.rfl

/-- Strong well-formedness (`IsWellFormed ∧ IsInWellFormed`), which is the exact condition
making Section 6's conclusion-clique decomposition (`paper.md:355-362`) hold. -/
public def IsStrongWellFormed (G : LabelledGraph V L) : Prop :=
  G.IsWellFormed ∧ G.IsInWellFormed

/-- Characterization of `IsStrongWellFormed`. -/
public theorem isStrongWellFormed_iff {G : LabelledGraph V L} :
    G.IsStrongWellFormed ↔ G.IsWellFormed ∧ G.IsInWellFormed :=
  Iff.rfl

/-- A labelled graph is a logical graph (Definition 1, repaired) when it is strict and
well-formed. -/
public def IsLogicalGraph (G : LabelledGraph V L) : Prop :=
  G.IsStrict ∧ G.IsWellFormed

/-- Characterization of `IsLogicalGraph`. -/
public theorem isLogicalGraph_iff {G : LabelledGraph V L} :
    G.IsLogicalGraph ↔ G.IsStrict ∧ G.IsWellFormed :=
  Iff.rfl

/-- A labelled graph is a strong logical graph when it is strict and strongly well-formed. -/
public def IsStrongLogicalGraph (G : LabelledGraph V L) : Prop :=
  G.IsStrict ∧ G.IsStrongWellFormed

/-- Characterization of `IsStrongLogicalGraph`. -/
public theorem isStrongLogicalGraph_iff {G : LabelledGraph V L} :
    G.IsStrongLogicalGraph ↔ G.IsStrict ∧ G.IsStrongWellFormed :=
  Iff.rfl

/-- Every strong logical graph is a logical graph. -/
public theorem IsStrongLogicalGraph.isLogicalGraph {G : LabelledGraph V L}
    (h : G.IsStrongLogicalGraph) : G.IsLogicalGraph :=
  ⟨h.1, h.2.1⟩

end LabelledGraph

/-- Definition 1 (Logical Graph, `paper.md:94-110`): a finite vertex-labelled directed graph
whose edge relation is strict (acyclic) and satisfies the repaired well-formedness condition. -/
@[ext]
public structure LogicalGraph (V : Type u) (L : Type v) extends LabelledGraph V L where
  /-- Strictness: the transitive closure of edges is a strict partial order. -/
  strict : toLabelledGraph.IsStrict
  /-- Well-formedness (repaired one-way condition of `paper.md:107`). -/
  wellFormed : toLabelledGraph.IsWellFormed

/-! ### Proposition 1: Vertex Alpha-Equivalence -/

/-- An explicit vertex alpha-equivalence (graph isomorphism preserving labels and edges) between
two labelled graphs (`paper.md:116-122`). -/
public structure AlphaEquiv {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G : LabelledGraph V₁ L) (H : LabelledGraph V₂ L) where
  /-- Bijection between the vertex sets `V_G` and `V_H`. -/
  toEquiv : {x // x ∈ G.verts} ≃ {y // y ∈ H.verts}
  /-- Preservation of vertex labels. -/
  map_label : ∀ x : {x // x ∈ G.verts}, H.label (toEquiv x).val = G.label x.val
  /-- Preservation and reflection of directed edges. -/
  map_adj : ∀ x y : {x // x ∈ G.verts},
    H.edges.Adj (toEquiv x).val (toEquiv y).val ↔ G.edges.Adj x.val y.val

namespace AlphaEquiv

variable {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃} {L : Type v}
variable {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L} {K : LabelledGraph V₃ L}

/-- Reflexivity of explicit vertex alpha-equivalence. -/
public def refl (G : LabelledGraph V₁ L) : AlphaEquiv G G where
  toEquiv := Equiv.refl _
  map_label _ := rfl
  map_adj _ _ := Iff.rfl

/-- Symmetry of explicit vertex alpha-equivalence. -/
public def symm (e : AlphaEquiv G H) : AlphaEquiv H G where
  toEquiv := e.toEquiv.symm
  map_label y := by
    have h := e.map_label (e.toEquiv.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  map_adj x y := by
    have h := e.map_adj (e.toEquiv.symm x) (e.toEquiv.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity (composition) of explicit vertex alpha-equivalence. -/
public def trans (e₁ : AlphaEquiv G H) (e₂ : AlphaEquiv H K) : AlphaEquiv G K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_label x := by
    simp only [Equiv.trans_apply, e₂.map_label, e₁.map_label]
  map_adj x y := by
    simp only [Equiv.trans_apply, e₂.map_adj, e₁.map_adj]

/-- An alpha-equivalence preserves the cardinality of the vertex set. -/
public theorem card_verts (e : AlphaEquiv G H) : G.verts.card = H.verts.card := by
  have h := Fintype.card_congr e.toEquiv
  simpa only [Fintype.card_coe] using h

/-- An alpha-equivalence preserves transitive reachability along edges. -/
public theorem map_transGen (e : AlphaEquiv G H) {x y : {x // x ∈ G.verts}} :
    Relation.TransGen H.edges.Adj (e.toEquiv x).val (e.toEquiv y).val ↔
      Relation.TransGen G.edges.Adj x.val y.val := by
  constructor
  · intro h
    suffices ∀ a b : V₂, Relation.TransGen H.edges.Adj a b →
        ∀ (ha : a ∈ H.verts) (hb : b ∈ H.verts),
          Relation.TransGen G.edges.Adj (e.toEquiv.symm ⟨a, ha⟩).val
            (e.toEquiv.symm ⟨b, hb⟩).val by
      have h' := this _ _ h (e.toEquiv x).property (e.toEquiv y).property
      have hx : e.toEquiv.symm ⟨(e.toEquiv x).val, (e.toEquiv x).property⟩ = x :=
        e.toEquiv.symm_apply_apply x
      have hy : e.toEquiv.symm ⟨(e.toEquiv y).val, (e.toEquiv y).property⟩ = y :=
        e.toEquiv.symm_apply_apply y
      rw [hx, hy] at h'
      exact h'
    intro a b hab
    induction hab with
    | @single b' h1 =>
        intro ha hb
        exact Relation.TransGen.single ((e.symm.map_adj ⟨a, ha⟩ ⟨b', hb⟩).mpr h1)
    | @tail b' c' _ h2 ih =>
        intro ha hc
        have hb : b' ∈ H.verts := (H.edges_mem h2).1
        exact (ih ha hb).tail ((e.symm.map_adj ⟨b', hb⟩ ⟨c', hc⟩).mpr h2)
  · intro h
    suffices ∀ a b : V₁, Relation.TransGen G.edges.Adj a b →
        ∀ (ha : a ∈ G.verts) (hb : b ∈ G.verts),
          Relation.TransGen H.edges.Adj (e.toEquiv ⟨a, ha⟩).val (e.toEquiv ⟨b, hb⟩).val by
      exact this _ _ h x.property y.property
    intro a b hab
    induction hab with
    | @single b' h1 =>
        intro ha hb
        exact Relation.TransGen.single ((e.map_adj ⟨a, ha⟩ ⟨b', hb⟩).mpr h1)
    | @tail b' c' _ h2 ih =>
        intro ha hc
        have hb : b' ∈ G.verts := (G.edges_mem h2).1
        exact (ih ha hb).tail ((e.map_adj ⟨b', hb⟩ ⟨c', hc⟩).mpr h2)

end AlphaEquiv

/-- Vertex alpha-equivalence as a proposition (`paper.md:121`): existence of a label- and
edge-preserving bijection between vertex sets. -/
public def IsAlphaEquiv {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G : LabelledGraph V₁ L) (H : LabelledGraph V₂ L) : Prop :=
  Nonempty (AlphaEquiv G H)

/-- Characterization of `IsAlphaEquiv`. -/
public theorem isAlphaEquiv_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L} :
    IsAlphaEquiv G H ↔ Nonempty (AlphaEquiv G H) :=
  Iff.rfl

/-- Construct `IsAlphaEquiv` from an explicit `AlphaEquiv`. -/
public theorem IsAlphaEquiv.of_equiv {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L} (e : AlphaEquiv G H) :
    IsAlphaEquiv G H :=
  ⟨e⟩

/-- Reflexivity of `IsAlphaEquiv`. -/
public theorem IsAlphaEquiv.refl {V : Type u} {L : Type v} (G : LabelledGraph V L) :
    IsAlphaEquiv G G :=
  ⟨AlphaEquiv.refl G⟩

/-- Symmetry of `IsAlphaEquiv`. -/
public theorem IsAlphaEquiv.symm {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L} (h : IsAlphaEquiv G H) :
    IsAlphaEquiv H G :=
  h.map AlphaEquiv.symm

/-- Transitivity of `IsAlphaEquiv`. -/
public theorem IsAlphaEquiv.trans {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L} {K : LabelledGraph V₃ L}
    (h₁ : IsAlphaEquiv G H) (h₂ : IsAlphaEquiv H K) : IsAlphaEquiv G K :=
  h₁.elim fun e₁ => h₂.elim fun e₂ => ⟨e₁.trans e₂⟩

/-- Proposition 1 (`paper.md:116-122`): vertex alpha-equivalence is an equivalence relation
identifying labelled graphs up to vertex renaming. -/
public theorem isAlphaEquiv_equivalence (V : Type u) (L : Type v) :
    Equivalence (@IsAlphaEquiv V V L) :=
  ⟨IsAlphaEquiv.refl, IsAlphaEquiv.symm, IsAlphaEquiv.trans⟩

/-- Vertex alpha-equivalence preserves strictness. -/
public theorem IsAlphaEquiv.isStrict {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L}
    (h : IsAlphaEquiv G H) (hG : G.IsStrict) : H.IsStrict := by
  obtain ⟨e⟩ := h
  rw [LabelledGraph.isStrict_iff_acyclic]
  refine ⟨fun x hx => ?_⟩
  have hxmem : x ∈ H.verts := by
    cases hx with
    | single h1 => exact (H.edges_mem h1).1
    | tail _ h2 => exact (H.edges_mem h2).2
  have hback := (e.symm.map_transGen (x := ⟨x, hxmem⟩) (y := ⟨x, hxmem⟩)).mpr hx
  exact hG.irrefl _ hback

/-- Vertex alpha-equivalence preserves well-formedness. -/
public theorem IsAlphaEquiv.isWellFormed {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L}
    (h : IsAlphaEquiv G H) (hG : G.IsWellFormed) : H.IsWellFormed := by
  obtain ⟨e⟩ := h
  rw [LabelledGraph.isWellFormed_iff_mem]
  intro x hx y hy z hz hxy hxz w hw
  have hxy' := (e.symm.map_adj ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy
  have hxz' := (e.symm.map_adj ⟨x, hx⟩ ⟨z, hz⟩).mpr hxz
  have heq := hG _ _ _ hxy' hxz' (e.toEquiv.symm ⟨w, hw⟩).val
  rw [← e.symm.map_adj ⟨y, hy⟩ ⟨w, hw⟩, ← e.symm.map_adj ⟨z, hz⟩ ⟨w, hw⟩]
  exact heq

/-- Vertex alpha-equivalence preserves dual well-formedness. -/
public theorem IsAlphaEquiv.isInWellFormed {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L}
    (h : IsAlphaEquiv G H) (hG : G.IsInWellFormed) : H.IsInWellFormed := by
  obtain ⟨e⟩ := h
  intro x y z hyx hzx w
  have hx := (H.edges_mem hyx).2
  have hy := (H.edges_mem hyx).1
  have hz := (H.edges_mem hzx).1
  have hyx' := (e.symm.map_adj ⟨y, hy⟩ ⟨x, hx⟩).mpr hyx
  have hzx' := (e.symm.map_adj ⟨z, hz⟩ ⟨x, hx⟩).mpr hzx
  constructor
  · intro hyw
    have hw := (H.edges_mem hyw).2
    have hyw' := (e.symm.map_adj ⟨y, hy⟩ ⟨w, hw⟩).mpr hyw
    exact (e.symm.map_adj ⟨z, hz⟩ ⟨w, hw⟩).mp ((hG _ _ _ hyx' hzx' _).mp hyw')
  · intro hzw
    have hw := (H.edges_mem hzw).2
    have hzw' := (e.symm.map_adj ⟨z, hz⟩ ⟨w, hw⟩).mpr hzw
    exact (e.symm.map_adj ⟨y, hy⟩ ⟨w, hw⟩).mp ((hG _ _ _ hyx' hzx' _).mpr hzw')

/-- Vertex alpha-equivalence preserves strong well-formedness. -/
public theorem IsAlphaEquiv.isStrongWellFormed {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L}
    (h : IsAlphaEquiv G H) (hG : G.IsStrongWellFormed) : H.IsStrongWellFormed :=
  ⟨h.isWellFormed hG.1, h.isInWellFormed hG.2⟩

/-- Vertex alpha-equivalence preserves the logical-graph property. -/
public theorem IsAlphaEquiv.isLogicalGraph {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L}
    (h : IsAlphaEquiv G H) (hG : G.IsLogicalGraph) : H.IsLogicalGraph :=
  ⟨h.isStrict hG.1, h.isWellFormed hG.2⟩

/-- Vertex alpha-equivalence preserves the strong logical-graph property. -/
public theorem IsAlphaEquiv.isStrongLogicalGraph {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L}
    (h : IsAlphaEquiv G H) (hG : G.IsStrongLogicalGraph) : H.IsStrongLogicalGraph :=
  ⟨h.isStrict hG.1, h.isStrongWellFormed hG.2⟩

/-- Vertex alpha-equivalence preserves vertex counts. -/
public theorem IsAlphaEquiv.card_verts {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L} (h : IsAlphaEquiv G H) :
    G.verts.card = H.verts.card :=
  h.elim AlphaEquiv.card_verts

/-- Concrete example from Proposition 1 (`paper.md:121`): the two 3-vertex presentations
`({v₀ ↦ r, v₁ ↦ p, v₂ ↦ q}, {(v₁, v₀), (v₂, v₀)})` and
`({v₀ ↦ r, v₂ ↦ p, v₁ ↦ q}, {(v₂, v₀), (v₁, v₀)})` are strong logical graphs and are vertex
alpha-equivalent (also serving as a non-degenerate witness for `LogicalGraph` and `AlphaEquiv`). -/
public theorem prop1_example_alphaEquiv :
    ∃ G₁ G₂ : LabelledGraph (Fin 3) String,
      G₁.IsStrongLogicalGraph ∧ G₂.IsStrongLogicalGraph ∧
      G₁ ≠ G₂ ∧ IsAlphaEquiv G₁ G₂ := by
  let G₁ : LabelledGraph (Fin 3) String :=
    { verts := Finset.univ
      label := fun i => match i with | 0 => some "r" | 1 => some "p" | 2 => some "q"
      edges := ⟨fun u v => (u = 1 ∨ u = 2) ∧ v = 0⟩
      mem_verts_iff := fun x => by fin_cases x <;> simp
      edges_mem := fun _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩ }
  let G₂ : LabelledGraph (Fin 3) String :=
    { verts := Finset.univ
      label := fun i => match i with | 0 => some "r" | 1 => some "q" | 2 => some "p"
      edges := ⟨fun u v => (u = 1 ∨ u = 2) ∧ v = 0⟩
      mem_verts_iff := fun x => by fin_cases x <;> simp
      edges_mem := fun _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩ }
  have hG₁_strict : G₁.IsStrict := by
    rw [LabelledGraph.isStrict_iff_acyclic]
    refine ⟨fun x hx => ?_⟩
    cases hx with
    | single h => fin_cases x <;> simp [G₁] at h
    | tail h1 h2 =>
        cases h1 with
        | single h1' =>
            have h0 := h1'.2
            subst h0
            simp [G₁] at h2
        | tail _ h1' =>
            have h0 := h1'.2
            subst h0
            simp [G₁] at h2
  have hG₁_swf : G₁.IsStrongWellFormed := by
    refine ⟨?_, ?_⟩
    · intro x y z hxy hxz w
      have hy : y = 0 := hxy.2
      have hz : z = 0 := hxz.2
      subst hy; subst hz; rfl
    · intro x y z hyx hzx w
      fin_cases y <;> fin_cases z <;> simp [G₁] at hyx hzx ⊢
  have he : AlphaEquiv G₁ G₂ :=
    { toEquiv :=
        { toFun := fun x => ⟨Equiv.swap (1 : Fin 3) 2 x.val, Finset.mem_univ _⟩
          invFun := fun y => ⟨Equiv.swap (1 : Fin 3) 2 y.val, Finset.mem_univ _⟩
          left_inv := fun ⟨x, _⟩ => by apply Subtype.ext; simp
          right_inv := fun ⟨y, _⟩ => by apply Subtype.ext; simp }
      map_label := fun ⟨x, _⟩ => by fin_cases x <;> rfl
      map_adj := fun ⟨x, _⟩ ⟨y, _⟩ => by
        fin_cases x <;> fin_cases y <;> simp [G₁, G₂, Equiv.swap_apply_def] }
  refine ⟨G₁, G₂, ⟨hG₁_strict, hG₁_swf⟩,
    IsAlphaEquiv.isStrongLogicalGraph ⟨he⟩ ⟨hG₁_strict, hG₁_swf⟩, ?_, ⟨he⟩⟩
  intro heq
  have hlab := congr_arg (fun G => G.label 1) heq
  simp [G₁, G₂] at hlab

/-! ### Section 4: Subgraphs, Conclusions, and Assumption Graphs (Definitions 2–6) -/

namespace LabelledGraph

variable {V : Type u} {L : Type v}

/-- Definition 2 (Vertex Subgraph, `paper.md:251`): `G ⊂_v H` when `l_G ⊆ l_H` and `E_G ⊆ E_H`. -/
public def IsVertexSubgraph (G H : LabelledGraph V L) : Prop :=
  (∀ x l, G.label x = some l → H.label x = some l) ∧ G.edges ≤ H.edges

/-- Characterization of `IsVertexSubgraph`. -/
public theorem isVertexSubgraph_iff {G H : LabelledGraph V L} :
    G.IsVertexSubgraph H ↔ (∀ x l, G.label x = some l → H.label x = some l) ∧ G.edges ≤ H.edges :=
  Iff.rfl

/-- A vertex subgraph's vertex set is a subset of the ambient graph's vertex set. -/
public theorem IsVertexSubgraph.verts_subset {G H : LabelledGraph V L}
    (h : G.IsVertexSubgraph H) : G.verts ⊆ H.verts := by
  intro x hx
  obtain ⟨l, hl⟩ := G.exists_label_of_mem hx
  exact H.mem_verts_of_label_eq_some (h.1 x l hl)

/-- Reflexivity of vertex subgraph. -/
public theorem IsVertexSubgraph.refl (G : LabelledGraph V L) : G.IsVertexSubgraph G :=
  ⟨fun _ _ h => h, le_rfl⟩

/-- Transitivity of vertex subgraph. -/
public theorem IsVertexSubgraph.trans {G H K : LabelledGraph V L}
    (h₁ : G.IsVertexSubgraph H) (h₂ : H.IsVertexSubgraph K) : G.IsVertexSubgraph K :=
  ⟨fun x l hx => h₂.1 x l (h₁.1 x l hx), h₁.2.trans h₂.2⟩

/-- Antisymmetry of vertex subgraph. -/
public theorem IsVertexSubgraph.antisymm {G H : LabelledGraph V L}
    (h₁ : G.IsVertexSubgraph H) (h₂ : H.IsVertexSubgraph G) : G = H := by
  apply ext_label_edges
  · funext x
    cases hx : G.label x with
    | none =>
        cases hy : H.label x with
        | none => rfl
        | some l =>
            have := h₂.1 x l hy
            rw [hx] at this
            cases this
    | some l => exact (h₁.1 x l hx).symm
  · exact le_antisymm h₁.2 h₂.2

/-- Definition 2 (Induced Subgraph `W / G`, `paper.md:251`): the subgraph of `G` restricted to
the vertices in `W ∩ G.verts` and all edges of `G` between them. -/
public noncomputable def induce (G : LabelledGraph V L) (W : Finset V) : LabelledGraph V L := by
  classical
  exact
    { verts := G.verts ∩ W
      label := fun x => if x ∈ W then G.label x else none
      edges := ⟨fun x y => x ∈ W ∧ y ∈ W ∧ G.edges.Adj x y⟩
      mem_verts_iff := fun x => by
        by_cases hx : x ∈ W
        · simp only [Finset.mem_inter, hx, and_true, ↓reduceIte, G.mem_verts_iff]
        · simp only [Finset.mem_inter, hx, and_false, ↓reduceIte, Option.isSome_none,
            Bool.false_eq_true]
      edges_mem := fun ⟨hx, hy, hadj⟩ =>
        ⟨Finset.mem_inter.mpr ⟨(G.edges_mem hadj).1, hx⟩,
         Finset.mem_inter.mpr ⟨(G.edges_mem hadj).2, hy⟩⟩ }

@[simp]
public theorem mem_induce_verts {G : LabelledGraph V L} {W : Finset V} {x : V} :
    x ∈ (G.induce W).verts ↔ x ∈ G.verts ∧ x ∈ W := by
  classical
  simp only [induce, Finset.mem_inter]

public theorem induce_label_of_mem {G : LabelledGraph V L} {W : Finset V} {x : V}
    (hx : x ∈ W) : (G.induce W).label x = G.label x := by
  classical
  simp only [induce, hx, ↓reduceIte]

public theorem induce_label_of_notMem {G : LabelledGraph V L} {W : Finset V} {x : V}
    (hx : x ∉ W) : (G.induce W).label x = none := by
  classical
  simp only [induce, hx, ↓reduceIte]

@[simp]
public theorem induce_adj {G : LabelledGraph V L} {W : Finset V} {x y : V} :
    (G.induce W).edges.Adj x y ↔ x ∈ W ∧ y ∈ W ∧ G.edges.Adj x y := by
  classical
  rfl

/-- Definition 3 (Strict Vertex Subgraph, `paper.md:253`): `G ≤_v H` when `G ⊂_v H` and `G`
retains every edge of `H` between vertices of `G`. -/
public def IsStrictVertexSubgraph (G H : LabelledGraph V L) : Prop :=
  G.IsVertexSubgraph H ∧ ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.edges.Adj u v ↔ H.edges.Adj u v

/-- An induced subgraph `W / G` is always a strict vertex subgraph of `G`. -/
public theorem induce_isStrictVertexSubgraph (G : LabelledGraph V L) (W : Finset V) :
    (G.induce W).IsStrictVertexSubgraph G := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x l hx
    by_cases hxW : x ∈ W
    · rwa [induce_label_of_mem hxW] at hx
    · rw [induce_label_of_notMem hxW] at hx
      cases hx
  · intro x y hxy
    exact (induce_adj.mp hxy).2.2
  · intro u hu v hv
    rw [mem_induce_verts] at hu hv
    rw [induce_adj]
    simp only [hu.2, hv.2, true_and]

/-- `G` is a strict vertex subgraph of `H` iff `G.verts ⊆ H.verts` and `G = H.induce G.verts`. -/
public theorem isStrictVertexSubgraph_iff_eq_induce {G H : LabelledGraph V L} :
    G.IsStrictVertexSubgraph H ↔ G.verts ⊆ H.verts ∧ G = H.induce G.verts := by
  constructor
  · intro ⟨hsub, hfull⟩
    refine ⟨hsub.verts_subset, ext_label_edges ?_ ?_⟩
    · funext x
      by_cases hx : x ∈ G.verts
      · rw [induce_label_of_mem hx]
        obtain ⟨l, hl⟩ := G.exists_label_of_mem hx
        rw [hl, hsub.1 x l hl]
      · rw [induce_label_of_notMem hx, G.label_eq_none_of_notMem hx]
    · ext x y
      rw [induce_adj]
      constructor
      · intro hxy
        exact ⟨(G.edges_mem hxy).1, (G.edges_mem hxy).2, hsub.2 hxy⟩
      · rintro ⟨hx, hy, hxy⟩
        exact (hfull x hx y hy).mpr hxy
  · rintro ⟨_, hG⟩
    rw [hG]
    exact H.induce_isStrictVertexSubgraph G.verts

/-- Strictness is hereditary under vertex subgraphs. -/
public theorem IsVertexSubgraph.isStrict {G H : LabelledGraph V L}
    (hsub : G.IsVertexSubgraph H) (hH : H.IsStrict) : G.IsStrict := by
  rw [isStrict_iff_acyclic]
  refine ⟨fun x hx => ?_⟩
  have hx' : Relation.TransGen H.edges.Adj x x :=
    Relation.TransGen.mono (fun _ _ h => hsub.2 h) x x hx
  exact hH.irrefl x hx'

/-- Well-formedness is hereditary under induced (strict) vertex subgraphs. -/
public theorem IsStrictVertexSubgraph.isWellFormed {G H : LabelledGraph V L}
    (hsub : G.IsStrictVertexSubgraph H) (hH : H.IsWellFormed) : G.IsWellFormed := by
  intro x y z hxy hxz w
  have hy := (G.edges_mem hxy).2
  have hz := (G.edges_mem hxz).2
  have heq := hH x y z (hsub.1.2 hxy) (hsub.1.2 hxz) w
  constructor
  · intro hyw
    have hw := (G.edges_mem hyw).2
    exact (hsub.2 z hz w hw).mpr (heq.mp (hsub.1.2 hyw))
  · intro hzw
    have hw := (G.edges_mem hzw).2
    exact (hsub.2 y hy w hw).mpr (heq.mpr (hsub.1.2 hzw))

/-- Dual well-formedness is hereditary under induced (strict) vertex subgraphs. -/
public theorem IsStrictVertexSubgraph.isInWellFormed {G H : LabelledGraph V L}
    (hsub : G.IsStrictVertexSubgraph H) (hH : H.IsInWellFormed) : G.IsInWellFormed := by
  intro x y z hyx hzx w
  have hy := (G.edges_mem hyx).1
  have hz := (G.edges_mem hzx).1
  have heq := hH x y z (hsub.1.2 hyx) (hsub.1.2 hzx) w
  constructor
  · intro hyw
    have hw := (G.edges_mem hyw).2
    exact (hsub.2 z hz w hw).mpr (heq.mp (hsub.1.2 hyw))
  · intro hzw
    have hw := (G.edges_mem hzw).2
    exact (hsub.2 y hy w hw).mpr (heq.mpr (hsub.1.2 hzw))

/-- Strong logical-graph structure is hereditary under induced subgraphs. -/
public theorem induce_isStrongLogicalGraph {G : LabelledGraph V L} (W : Finset V)
    (hG : G.IsStrongLogicalGraph) : (G.induce W).IsStrongLogicalGraph :=
  have hsub := G.induce_isStrictVertexSubgraph W
  ⟨hsub.1.isStrict hG.1, ⟨hsub.isWellFormed hG.2.1, hsub.isInWellFormed hG.2.2⟩⟩

/-- Logical-graph structure is hereditary under induced subgraphs. -/
public theorem induce_isLogicalGraph {G : LabelledGraph V L} (W : Finset V)
    (hG : G.IsLogicalGraph) : (G.induce W).IsLogicalGraph :=
  have hsub := G.induce_isStrictVertexSubgraph W
  ⟨hsub.1.isStrict hG.1, hsub.isWellFormed hG.2⟩

/-- Definition 4 (Conclusion, `paper.md:272`): a vertex `v ∈ V_G` is a conclusion of `G` when it
has no outgoing edges — directly expressed via `Cslib`'s `Relation.Normal`. -/
public def IsConclusion (G : LabelledGraph V L) (x : V) : Prop :=
  x ∈ G.verts ∧ Relation.Normal G.edges.Adj x

/-- Characterization of `IsConclusion`: `x ∈ G.verts` and no vertex `w` has `x → w`. -/
public theorem isConclusion_iff {G : LabelledGraph V L} {x : V} :
    G.IsConclusion x ↔ x ∈ G.verts ∧ ∀ w, ¬ G.edges.Adj x w := by
  rw [IsConclusion]
  exact and_congr_right fun _ => not_exists

/-- The finite set of conclusions `C_G` of a labelled graph (Definition 4, `paper.md:272`). -/
public noncomputable def conclusions (G : LabelledGraph V L) : Finset V := by
  classical
  exact G.verts.filter (fun x => Relation.Normal G.edges.Adj x)

@[simp]
public theorem mem_conclusions {G : LabelledGraph V L} {x : V} :
    x ∈ G.conclusions ↔ G.IsConclusion x := by
  classical
  simp only [conclusions, Finset.mem_filter, IsConclusion]

/-- `C_G ⊆ V_G`. -/
public theorem conclusions_subset_verts (G : LabelledGraph V L) : G.conclusions ⊆ G.verts :=
  fun _ hx => (mem_conclusions.mp hx).1

/-- In a strict finite graph, every vertex reaches at least one conclusion via `ReflTransGen`. -/
public theorem IsStrict.exists_path_to_conclusion {G : LabelledGraph V L} (hG : G.IsStrict)
    {u : V} (hu : u ∈ G.verts) :
    ∃ v ∈ G.conclusions, Relation.ReflTransGen G.edges.Adj u v := by
  induction u using hG.wellFounded_revAdj.induction with
  | h u ih =>
      by_cases hnorm : Relation.Normal G.edges.Adj u
      · exact ⟨u, mem_conclusions.mpr ⟨hu, hnorm⟩, .refl⟩
      · have hred : ∃ w, G.edges.Adj u w := Classical.byContradiction hnorm
        obtain ⟨w, huw⟩ := hred
        obtain ⟨v, hv, hwv⟩ := ih w huw (G.edges_mem huw).2
        exact ⟨v, hv, .head huw hwv⟩

/-- Every nonempty strict finite graph has at least one conclusion. -/
public theorem IsStrict.conclusions_nonempty {G : LabelledGraph V L} (hG : G.IsStrict)
    (hne : G.verts.Nonempty) : G.conclusions.Nonempty := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv, _⟩ := hG.exists_path_to_conclusion hu
  exact ⟨v, hv⟩

/-- Vertex alpha-equivalence preserves conclusions. -/
public theorem map_conclusions_alphaEquiv {V₁ : Type u₁} {V₂ : Type u₂}
    {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L} (e : AlphaEquiv G H)
    (x : {x // x ∈ G.verts}) :
    (e.toEquiv x).val ∈ H.conclusions ↔ x.val ∈ G.conclusions := by
  simp only [mem_conclusions, isConclusion_iff, x.property, (e.toEquiv x).property, true_and]
  constructor
  · intro h w hxw
    exact h (e.toEquiv ⟨w, (G.edges_mem hxw).2⟩).val ((e.map_adj x _).mpr hxw)
  · intro h w hxw
    have hw := (H.edges_mem hxw).2
    have h' := (e.symm.map_adj (e.toEquiv x) ⟨w, hw⟩).mpr hxw
    have hxeq : e.symm.toEquiv (e.toEquiv x) = x := e.toEquiv.symm_apply_apply x
    rw [hxeq] at h'
    exact h _ h'

/-- Definition 5 (Assumption Graph, `paper.md:276`): `G ▷ H` iff `G ⊂_v H` and `G` contains
every incoming edge in `H` targeting any vertex of `G`. -/
public def IsAssumptionGraph (G H : LabelledGraph V L) : Prop :=
  G.IsVertexSubgraph H ∧ ∀ v ∈ G.verts, ∀ w ∈ H.verts, H.edges.Adj w v → G.edges.Adj w v

/-- Characterization of `IsAssumptionGraph`. -/
public theorem isAssumptionGraph_iff {G H : LabelledGraph V L} :
    G.IsAssumptionGraph H ↔
      G.IsVertexSubgraph H ∧ ∀ v ∈ G.verts, ∀ w ∈ H.verts, H.edges.Adj w v → G.edges.Adj w v :=
  Iff.rfl

/-- Every assumption graph `G ▷ H` is a strict (induced) vertex subgraph `G ≤_v H`. -/
public theorem IsAssumptionGraph.isStrictVertexSubgraph {G H : LabelledGraph V L}
    (h : G.IsAssumptionGraph H) : G.IsStrictVertexSubgraph H :=
  ⟨h.1, fun u hu v hv =>
    ⟨fun hadj => h.1.2 hadj, fun hadj => h.2 v hv u (h.1.verts_subset hu) hadj⟩⟩

/-- In an assumption graph `G ▷ H`, membership in `G.verts` is backwards-closed under `H`-paths. -/
public theorem IsAssumptionGraph.mem_of_reflTransGen {G H : LabelledGraph V L}
    (h : G.IsAssumptionGraph H) {u v : V}
    (huv : Relation.ReflTransGen H.edges.Adj u v) (hv : v ∈ G.verts) : u ∈ G.verts := by
  induction huv with
  | refl => exact hv
  | tail _ hbc ih =>
      have hb : _ ∈ G.verts := (G.edges_mem (h.2 _ hv _ (H.edges_mem hbc).1 hbc)).1
      exact ih hb

/-- Definition 5 (`paper.md:276`): the vertex assumption graph `v gtrdot H` induced on all
vertices of `H` with a directed path (`ReflTransGen`) to `v`. -/
public noncomputable def vertexAssumptionGraph (H : LabelledGraph V L) (v : V) :
    LabelledGraph V L := by
  classical
  exact H.induce (H.verts.filter (fun w => Relation.ReflTransGen H.edges.Adj w v))

@[simp]
public theorem mem_vertexAssumptionGraph_verts {H : LabelledGraph V L} {v w : V} :
    w ∈ (H.vertexAssumptionGraph v).verts ↔
      w ∈ H.verts ∧ Relation.ReflTransGen H.edges.Adj w v := by
  classical
  simp only [vertexAssumptionGraph, mem_induce_verts, Finset.mem_filter, and_self_left]

/-- Labels on `v gtrdot H` agree with `H` on its vertices. -/
public theorem vertexAssumptionGraph_label_of_mem {H : LabelledGraph V L} {v x : V}
    (hx : x ∈ (H.vertexAssumptionGraph v).verts) :
    (H.vertexAssumptionGraph v).label x = H.label x := by
  classical
  have hmem : x ∈ H.verts.filter (fun w => Relation.ReflTransGen H.edges.Adj w v) :=
    Finset.mem_filter.mpr (mem_vertexAssumptionGraph_verts.mp hx)
  exact H.induce_label_of_mem hmem

/-- Edges of `v gtrdot H` are the induced edges of `H` on its vertex set. -/
public theorem vertexAssumptionGraph_adj {H : LabelledGraph V L} {v x y : V} :
    (H.vertexAssumptionGraph v).edges.Adj x y ↔
      x ∈ (H.vertexAssumptionGraph v).verts ∧ y ∈ (H.vertexAssumptionGraph v).verts ∧
      H.edges.Adj x y := by
  classical
  simp only [vertexAssumptionGraph, induce_adj, mem_induce_verts, Finset.mem_filter,
    and_self_left]

/-- `v gtrdot H` is an assumption graph of `H`. -/
public theorem vertexAssumptionGraph_isAssumptionGraph (H : LabelledGraph V L) (v : V) :
    (H.vertexAssumptionGraph v).IsAssumptionGraph H := by
  refine ⟨(H.induce_isStrictVertexSubgraph _).1, ?_⟩
  intro x hx w hw hwx
  rw [mem_vertexAssumptionGraph_verts] at hx
  classical
  simp only [vertexAssumptionGraph, induce_adj, Finset.mem_filter]
  exact ⟨⟨hw, .head hwx hx.2⟩, ⟨hx.1, hx.2⟩, hwx⟩

/-- In a strict graph `H`, for every `v ∈ H.verts`, the unique conclusion of `v gtrdot H` is `v`. -/
public theorem vertexAssumptionGraph_conclusions {H : LabelledGraph V L} (hH : H.IsStrict)
    {v : V} (hv : v ∈ H.verts) : (H.vertexAssumptionGraph v).conclusions = {v} := by
  ext x
  simp only [mem_conclusions, isConclusion_iff, Finset.mem_singleton,
    mem_vertexAssumptionGraph_verts]
  constructor
  · rintro ⟨⟨_, hxv⟩, hno⟩
    cases hxv using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a b hab hbv =>
        exfalso
        apply hno b
        classical
        simp only [vertexAssumptionGraph, induce_adj, Finset.mem_filter]
        exact ⟨⟨(H.edges_mem hab).1, .head hab hbv⟩, ⟨(H.edges_mem hab).2, hbv⟩, hab⟩
  · rintro rfl
    refine ⟨⟨hv, .refl⟩, fun w hvw => ?_⟩
    classical
    simp only [vertexAssumptionGraph, induce_adj, Finset.mem_filter] at hvw
    exact hH.irrefl x (Relation.TransGen.head' hvw.2.2 hvw.2.1.2)

/-- Definition 5 uniqueness (`paper.md:276`): in a strict graph `H`, each vertex `v ∈ H.verts`
uniquely determines an assumption graph `G ▷ H` whose sole conclusion is `v`. -/
public theorem existsUnique_assumptionGraph_conclusions_eq_singleton {H : LabelledGraph V L}
    (hH : H.IsStrict) {v : V} (hv : v ∈ H.verts) :
    ∃! G : LabelledGraph V L, G.IsAssumptionGraph H ∧ G.conclusions = {v} := by
  refine ⟨H.vertexAssumptionGraph v,
    ⟨H.vertexAssumptionGraph_isAssumptionGraph v, H.vertexAssumptionGraph_conclusions hH hv⟩, ?_⟩
  intro G ⟨hGass, hGconc⟩
  have hvG : v ∈ G.verts := by
    have : v ∈ G.conclusions := by rw [hGconc]; exact Finset.mem_singleton_self v
    exact (mem_conclusions.mp this).1
  have hverts : G.verts = (H.vertexAssumptionGraph v).verts := by
    ext x
    rw [mem_vertexAssumptionGraph_verts]
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := (hGass.1.isStrict hH).exists_path_to_conclusion hx
      rw [hGconc, Finset.mem_singleton] at hc
      subst hc
      exact ⟨hGass.1.verts_subset hx,
        Relation.ReflTransGen.mono (fun _ _ h => hGass.1.2 h) x c hxc⟩
    · rintro ⟨_, hxv⟩
      exact hGass.mem_of_reflTransGen hxv hvG
  have hGeq := (isStrictVertexSubgraph_iff_eq_induce.mp hGass.isStrictVertexSubgraph).2
  have hVeq :=
    (isStrictVertexSubgraph_iff_eq_induce.mp
      (H.vertexAssumptionGraph_isAssumptionGraph v).isStrictVertexSubgraph).2
  rw [hGeq, hverts, ← hVeq]

/-- Definition 6 (Full Assumption Graph `A(G, v)`, `paper.md:279`): the subgraph of `G` induced
on all strict ancestors `{u ∈ V_G | u →^+ v}` of `v`. -/
public noncomputable def fullAssumptionGraph (G : LabelledGraph V L) (v : V) :
    LabelledGraph V L := by
  classical
  exact G.induce (G.verts.filter (fun u => Relation.TransGen G.edges.Adj u v))

@[simp]
public theorem mem_fullAssumptionGraph_verts {G : LabelledGraph V L} {v u : V} :
    u ∈ (G.fullAssumptionGraph v).verts ↔
      u ∈ G.verts ∧ Relation.TransGen G.edges.Adj u v := by
  classical
  simp only [fullAssumptionGraph, mem_induce_verts, Finset.mem_filter, and_self_left]

/-- Labels on `A(G, v)` agree with `G` on its vertices. -/
public theorem fullAssumptionGraph_label_of_mem {G : LabelledGraph V L} {v x : V}
    (hx : x ∈ (G.fullAssumptionGraph v).verts) :
    (G.fullAssumptionGraph v).label x = G.label x := by
  classical
  have hmem : x ∈ G.verts.filter (fun u => Relation.TransGen G.edges.Adj u v) :=
    Finset.mem_filter.mpr (mem_fullAssumptionGraph_verts.mp hx)
  exact G.induce_label_of_mem hmem

/-- Edges of `A(G, v)` are the induced edges of `G` on its vertex set. -/
public theorem fullAssumptionGraph_adj {G : LabelledGraph V L} {v x y : V} :
    (G.fullAssumptionGraph v).edges.Adj x y ↔
      x ∈ (G.fullAssumptionGraph v).verts ∧ y ∈ (G.fullAssumptionGraph v).verts ∧
      G.edges.Adj x y := by
  classical
  simp only [fullAssumptionGraph, induce_adj, mem_induce_verts, Finset.mem_filter, and_self_left]

/-- `A(G, v)` preserves strong logical-graph structure. -/
public theorem fullAssumptionGraph_isStrongLogicalGraph {G : LabelledGraph V L} (v : V)
    (hG : G.IsStrongLogicalGraph) : (G.fullAssumptionGraph v).IsStrongLogicalGraph := by
  classical
  exact G.induce_isStrongLogicalGraph _ hG

/-- Definition 6 union characterization (`paper.md:279`): `A(G, v)` has vertices and edges
equal to the union `⋃ {w gtrdot G | w →_G v}`. -/
public theorem fullAssumptionGraph_eq_union (G : LabelledGraph V L) (v : V) :
    (∀ u, u ∈ (G.fullAssumptionGraph v).verts ↔
        ∃ w, G.edges.Adj w v ∧ u ∈ (G.vertexAssumptionGraph w).verts) ∧
    (∀ x y, (G.fullAssumptionGraph v).edges.Adj x y ↔
        ∃ w, G.edges.Adj w v ∧ (G.vertexAssumptionGraph w).edges.Adj x y) := by
  constructor
  · intro u
    simp only [mem_fullAssumptionGraph_verts, mem_vertexAssumptionGraph_verts]
    constructor
    · rintro ⟨hu, huv⟩
      cases huv with
      | single h => exact ⟨u, h, hu, .refl⟩
      | @tail w _ huw hwv => exact ⟨w, hwv, hu, huw.to_reflTransGen⟩
    · rintro ⟨w, hwv, hu, huw⟩
      exact ⟨hu, Relation.TransGen.tail' huw hwv⟩
  · intro x y
    classical
    simp only [fullAssumptionGraph, vertexAssumptionGraph, induce_adj, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, hxv⟩, ⟨hy, hyv⟩, hxy⟩
      cases hyv with
      | single h => exact ⟨y, h, ⟨hx, .single hxy⟩, ⟨hy, .refl⟩, hxy⟩
      | @tail w _ hyw hwv =>
          exact ⟨w, hwv, ⟨hx, .head hxy hyw.to_reflTransGen⟩, ⟨hy, hyw.to_reflTransGen⟩, hxy⟩
    · rintro ⟨w, hwv, ⟨hx, hxw⟩, ⟨hy, hyw⟩, hxy⟩
      exact ⟨⟨hx, Relation.TransGen.tail' hxw hwv⟩, ⟨hy, Relation.TransGen.tail' hyw hwv⟩, hxy⟩

/-- `A(G, v)` is an assumption graph of `G`. -/
public theorem fullAssumptionGraph_isAssumptionGraph (G : LabelledGraph V L) (v : V) :
    (G.fullAssumptionGraph v).IsAssumptionGraph G := by
  refine ⟨(G.induce_isStrictVertexSubgraph _).1, ?_⟩
  intro x hx w hw hwx
  rw [mem_fullAssumptionGraph_verts] at hx
  classical
  simp only [fullAssumptionGraph, induce_adj, Finset.mem_filter]
  exact ⟨⟨hw, .head hwx hx.2⟩, ⟨hx.1, hx.2⟩, hwx⟩

/-- In any strict graph `G`, `v ∉ (A(G, v)).verts`, so `(A(G, v)).verts.card < G.verts.card`
whenever `v ∈ G.verts`. -/
public theorem fullAssumptionGraph_card_lt {G : LabelledGraph V L} (hG : G.IsStrict)
    {v : V} (hv : v ∈ G.verts) : (G.fullAssumptionGraph v).verts.card < G.verts.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨(G.fullAssumptionGraph_isAssumptionGraph v).1.verts_subset, ?_⟩
  intro heq
  have hv' : v ∈ (G.fullAssumptionGraph v).verts := by rwa [heq]
  exact hG.irrefl v (mem_fullAssumptionGraph_verts.mp hv').2

/-- Key structural lemma for Section 6: in any logical graph `G`, for every conclusion
`v ∈ C_G`, the conclusions of `A(G, v)` are precisely the direct incoming neighbors of `v`. -/
public theorem conclusions_fullAssumptionGraph {G : LabelledGraph V L} (hG : G.IsLogicalGraph)
    {v : V} (hv : v ∈ G.conclusions) (u : V) :
    u ∈ (G.fullAssumptionGraph v).conclusions ↔ G.edges.Adj u v := by
  simp only [mem_conclusions, isConclusion_iff, mem_fullAssumptionGraph_verts]
  constructor
  · rintro ⟨⟨hu, huv⟩, hno⟩
    cases huv using Relation.TransGen.head_induction_on with
    | single h => exact h
    | @head a b hab hbv =>
        exfalso
        apply hno b
        classical
        simp only [fullAssumptionGraph, induce_adj, Finset.mem_filter]
        exact ⟨⟨hu, .head hab hbv⟩, ⟨(G.edges_mem hab).2, hbv⟩, hab⟩
  · intro huv
    refine ⟨⟨(G.edges_mem huv).1, .single huv⟩, fun w huw => ?_⟩
    classical
    simp only [fullAssumptionGraph, induce_adj, Finset.mem_filter] at huw
    have hwv : Relation.TransGen G.edges.Adj w v := huw.2.1.2
    have hwf := hG.2 u v w huv huw.2.2
    cases hwv using Relation.TransGen.head_induction_on with
    | single h =>
        exact (isConclusion_iff.mp (mem_conclusions.mp hv)).2 v ((hwf v).mpr h)
    | @head a b hab _ =>
        exact (isConclusion_iff.mp (mem_conclusions.mp hv)).2 b ((hwf b).mpr hab)

end LabelledGraph

end

end Papers.arxiv_2208_03194
