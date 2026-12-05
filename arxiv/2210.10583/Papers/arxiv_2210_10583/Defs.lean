module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Label-Induced Dense Subgraphs (`arXiv:2210.10583`)

This module formalizes Section 2 (*Preliminary notation and problem definition*) and the
Boolean-formula extension of Section 5 from Kumpulainen and Tatti,
*Dense subgraphs induced by edge labels* (`arXiv:2210.10583`).

## Main definitions

* `Papers.arxiv_2210_10583.EdgeLabeledGraph`: an undirected simple graph `G = (V, E)` equipped
  with a finite label set `lab e : Finset L` for each edge `e`.
* `Papers.arxiv_2210_10583.incidentVertices`, `edgeDensity`, `edgeAlphaDensity`: incident
  vertex set `V(F)`, edge-to-vertex density `d(F) = |F| / |V(F)|`, and `α`-density
  `g(F; α) = |F| - α |V(F)|`.
* `Papers.arxiv_2210_10583.InducingFn`, `indAnd`, `indOr`: general label-inducing functions
  together with the conjunctive (`f_AND`) and disjunctive (`f_OR`) special cases.
* `Papers.arxiv_2210_10583.EdgeLabeledGraph.inducedEdges`, `inducedVertices`, `inducedDensity`,
  `inducedAlphaDensity`, `IsOptimalLD`, `IsOptimalLDAlpha`: the label-induced subgraph `G(f, B)`
  and optimization problems `LD` (`LDand`, `LDor`) and `LD-α`.
* `Papers.arxiv_2210_10583.evalProp`, `EdgeLabeledGraph.boolInducedEdges`, `IsOptimalBoolAlpha`:
  Boolean-formula-induced subgraphs over `Cslib.Logic.PL.Proposition L`.

## Main results

* `incidentVertices_union`, `incidentVertices_inter_subset`,
  `card_incidentVertices_union_add_inter_le`: set-algebraic and submodularity laws for incident
  vertex sets.
* `EdgeLabeledGraph.exists_isOptimalLD`, `EdgeLabeledGraph.exists_isOptimalLDAlpha`: existence
  of optimal label sets for finite label universes.
-/

public section

namespace Papers.arxiv_2210_10583

open scoped BigOperators

section EdgeSets

variable {V : Type*} [DecidableEq V]

/-- The set of vertices incident to at least one edge in `E`. -/
@[expose] def incidentVertices (E : Finset (Sym2 V)) : Finset V :=
  E.biUnion Sym2.toFinset

/-- A vertex belongs to `incidentVertices E` iff it is an endpoint of some edge in `E`. -/
theorem mem_incidentVertices {E : Finset (Sym2 V)} {v : V} :
    v ∈ incidentVertices E ↔ ∃ e ∈ E, v ∈ e := by
  simp only [incidentVertices, Finset.mem_biUnion, Sym2.mem_toFinset]

/-- The empty edge set has no incident vertices. -/
@[simp]
theorem incidentVertices_empty : incidentVertices (∅ : Finset (Sym2 V)) = ∅ := by
  simp only [incidentVertices, Finset.biUnion_empty]

/-- Taking incident vertices distributes over union of edge sets. -/
@[simp]
theorem incidentVertices_union (E₁ E₂ : Finset (Sym2 V)) :
    incidentVertices (E₁ ∪ E₂) = incidentVertices E₁ ∪ incidentVertices E₂ := by
  ext v
  simp only [mem_incidentVertices, Finset.mem_union, or_and_right, exists_or]

/-- Vertices incident to an intersection of edge sets are incident to both edge sets. -/
theorem incidentVertices_inter_subset (E₁ E₂ : Finset (Sym2 V)) :
    incidentVertices (E₁ ∩ E₂) ⊆ incidentVertices E₁ ∩ incidentVertices E₂ := by
  intro v hv
  rw [mem_incidentVertices] at hv
  obtain ⟨e, he, hve⟩ := hv
  rw [Finset.mem_inter] at he ⊢
  exact ⟨mem_incidentVertices.mpr ⟨e, he.1, hve⟩, mem_incidentVertices.mpr ⟨e, he.2, hve⟩⟩

/-- Taking incident vertices is monotone with respect to edge inclusion. -/
@[gcongr]
theorem incidentVertices_mono {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    incidentVertices E₁ ⊆ incidentVertices E₂ := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_incidentVertices.mp hv
  exact mem_incidentVertices.mpr ⟨e, h he, hve⟩

/-- An edge set has empty incident vertex set iff it is empty. -/
@[simp]
theorem incidentVertices_eq_empty_iff {E : Finset (Sym2 V)} :
    incidentVertices E = ∅ ↔ E = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
    have : v ∈ incidentVertices E := mem_incidentVertices.mpr ⟨e, he, Sym2.mem_toFinset.mp hv⟩
    rw [h] at this
    exact Finset.notMem_empty v this
  · rintro rfl
    exact incidentVertices_empty

/-- A nonempty edge set has strictly positive incident vertex count. -/
theorem card_incidentVertices_pos {E : Finset (Sym2 V)} (h : E.Nonempty) :
    0 < (incidentVertices E).card := by
  rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
  exact mt incidentVertices_eq_empty_iff.mp (Finset.nonempty_iff_ne_empty.mp h)

/-- An edge set containing a non-loop edge has at least two incident vertices. -/
theorem two_le_card_incidentVertices {E : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ E) (hnd : ¬ e.IsDiag) :
    2 ≤ (incidentVertices E).card := by
  have hsub : e.toFinset ⊆ incidentVertices E := by
    intro v hv
    exact mem_incidentVertices.mpr ⟨e, he, Sym2.mem_toFinset.mp hv⟩
  have hcard : e.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e hnd
  exact hcard ▸ Finset.card_le_card hsub

/-- Submodularity of incident-vertex cardinality on edge sets. -/
theorem card_incidentVertices_union_add_inter_le (E₁ E₂ : Finset (Sym2 V)) :
    (incidentVertices (E₁ ∪ E₂)).card + (incidentVertices (E₁ ∩ E₂)).card ≤
      (incidentVertices E₁).card + (incidentVertices E₂).card := by
  have hsub := Finset.card_le_card (incidentVertices_inter_subset E₁ E₂)
  have hunion := Finset.card_union_add_card_inter (incidentVertices E₁) (incidentVertices E₂)
  rw [incidentVertices_union]
  omega

/-- The edge-to-vertex density `d(E) = |E| / |V(E)|` of an edge set (taking value `0` on `∅`). -/
@[expose] noncomputable def edgeDensity (E : Finset (Sym2 V)) : ℝ :=
  (E.card : ℝ) / ((incidentVertices E).card : ℝ)

/-- Quotient formula `edgeDensity E = |E| / |V(E)|`. -/
theorem edgeDensity_eq_div (E : Finset (Sym2 V)) :
    edgeDensity E = (E.card : ℝ) / ((incidentVertices E).card : ℝ) := rfl

/-- The density of the empty edge set is `0`. -/
@[simp]
theorem edgeDensity_empty : edgeDensity (∅ : Finset (Sym2 V)) = 0 := by
  simp only [edgeDensity, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Edge density is always nonnegative. -/
theorem edgeDensity_nonneg (E : Finset (Sym2 V)) : 0 ≤ edgeDensity E := by
  unfold edgeDensity
  positivity

/-- An edge set has strictly positive density iff it is nonempty. -/
theorem edgeDensity_pos_iff {E : Finset (Sym2 V)} :
    0 < edgeDensity E ↔ E.Nonempty := by
  constructor
  · intro hpos
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, edgeDensity_empty] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    unfold edgeDensity
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))
      (Nat.cast_pos.mpr (card_incidentVertices_pos hne))

/-- The `α`-density `g(E; α) = |E| - α |V(E)|` of an edge set. -/
@[expose] noncomputable def edgeAlphaDensity (E : Finset (Sym2 V)) (α : ℝ) : ℝ :=
  (E.card : ℝ) - α * ((incidentVertices E).card : ℝ)

/-- Difference formula `edgeAlphaDensity E α = |E| - α * |V(E)|`. -/
theorem edgeAlphaDensity_eq_sub (E : Finset (Sym2 V)) (α : ℝ) :
    edgeAlphaDensity E α = (E.card : ℝ) - α * ((incidentVertices E).card : ℝ) := rfl

/-- The `α`-density of the empty edge set is `0`. -/
@[simp]
theorem edgeAlphaDensity_empty (α : ℝ) : edgeAlphaDensity (∅ : Finset (Sym2 V)) α = 0 := by
  simp only [edgeAlphaDensity, Finset.card_empty, incidentVertices_empty, Nat.cast_zero, mul_zero,
    sub_zero]

/-- On any nonempty edge set, `g(E; α) = |V(E)| * (d(E) - α)`. -/
theorem edgeAlphaDensity_eq_card_mul_sub {E : Finset (Sym2 V)} (hne : E.Nonempty) (α : ℝ) :
    edgeAlphaDensity E α = ((incidentVertices E).card : ℝ) * (edgeDensity E - α) := by
  have hv : ((incidentVertices E).card : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (card_incidentVertices_pos hne))
  unfold edgeAlphaDensity edgeDensity
  field_simp [hv]

end EdgeSets

section InducingFunctions

/-- An inducing function `f(A; B) ∈ {0, 1}` testing whether an edge label set `A` matches a
query label set `B`. -/
abbrev InducingFn (L : Type*) : Type _ :=
  Finset L → Finset L → Bool

/-- Conjunctive inducing function `f_AND(A; B) = [B ⊆ A]`. -/
@[expose] def indAnd {L : Type*} [DecidableEq L] : InducingFn L :=
  fun A B ↦ decide (B ⊆ A)

/-- Disjunctive inducing function `f_OR(A; B) = [B ∩ A ≠ ∅]`. -/
@[expose] def indOr {L : Type*} [DecidableEq L] : InducingFn L :=
  fun A B ↦ decide (∃ ℓ ∈ B, ℓ ∈ A)

/-- Characterization of `indAnd`. -/
theorem indAnd_eq_true_iff {L : Type*} [DecidableEq L] (A B : Finset L) :
    indAnd A B = true ↔ B ⊆ A := by
  simp only [indAnd, decide_eq_true_eq]

/-- Characterization of `indOr`. -/
theorem indOr_eq_true_iff {L : Type*} [DecidableEq L] (A B : Finset L) :
    indOr A B = true ↔ (B ∩ A).Nonempty := by
  simp only [indOr, decide_eq_true_eq, Finset.Nonempty, Finset.mem_inter]

/-- On the empty query `B = ∅`, `indAnd` accepts every edge label set. -/
@[simp]
theorem indAnd_empty {L : Type*} [DecidableEq L] (A : Finset L) :
    indAnd A ∅ = true := by
  simp only [indAnd, Finset.empty_subset, decide_true]

/-- On the empty query `B = ∅`, `indOr` rejects every edge label set. -/
@[simp]
theorem indOr_empty {L : Type*} [DecidableEq L] (A : Finset L) :
    indOr A ∅ = false := by
  simp only [indOr, Finset.notMem_empty, false_and, exists_false, decide_false]

end InducingFunctions

/-- An undirected simple graph `G = (V, E, lab)` whose edges carry finite subsets of labels
from `L`. -/
@[ext]
structure EdgeLabeledGraph (V L : Type*) where
  /-- Underlying undirected simple graph `(V, E)`. -/
  graph : SimpleGraph V
  /-- Edge labeling `lab : E → 2^L` assigning a finite set of labels to each edge. -/
  lab : Sym2 V → Finset L

namespace EdgeLabeledGraph

section FiniteEdges

variable {V L : Type*} (G : EdgeLabeledGraph V L) [Fintype G.graph.edgeSet]

/-- The set of edges `E(ℓ)` carrying label `ℓ`. -/
@[expose] def edgesOfLabel [DecidableEq L] (ℓ : L) : Finset (Sym2 V) :=
  G.graph.edgeFinset.filter (fun e ↦ ℓ ∈ G.lab e)

/-- The set of vertices `V(ℓ)` incident to edges carrying label `ℓ`. -/
@[expose] def verticesOfLabel [DecidableEq V] [DecidableEq L] (ℓ : L) : Finset V :=
  incidentVertices (G.edgesOfLabel ℓ)

/-- Total number of edge-label pairs `p = |{(e, k) | e ∈ E, k ∈ lab(e)}|`. -/
@[expose] def edgeLabelPairs : ℕ :=
  ∑ e ∈ G.graph.edgeFinset, (G.lab e).card

/-- The set of edges `E(B) = {e ∈ E | f(lab(e); B) = 1}` induced by label set `B`. -/
@[expose] def inducedEdges (f : InducingFn L) (B : Finset L) : Finset (Sym2 V) :=
  G.graph.edgeFinset.filter (fun e ↦ f (G.lab e) B)

/-- The set of vertices `V(B)` incident to `E(B)`. -/
@[expose] def inducedVertices [DecidableEq V] (f : InducingFn L) (B : Finset L) : Finset V :=
  incidentVertices (G.inducedEdges f B)

/-- The label-induced subgraph `G(f, B)` as a `SimpleGraph V`. -/
@[expose] def inducedSubgraph (f : InducingFn L) (B : Finset L) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (G.inducedEdges f B : Set (Sym2 V))

/-- Density `d(G(f, B)) = |E(B)| / |V(B)|` of the label-induced subgraph. -/
@[expose] noncomputable def inducedDensity [DecidableEq V] (f : InducingFn L) (B : Finset L) : ℝ :=
  edgeDensity (G.inducedEdges f B)

/-- `α`-density `g(G(f, B); α) = |E(B)| - α |V(B)|` of the label-induced subgraph. -/
@[expose] noncomputable def inducedAlphaDensity [DecidableEq V] (f : InducingFn L)
    (B : Finset L) (α : ℝ) : ℝ :=
  edgeAlphaDensity (G.inducedEdges f B) α

/-- Membership characterization of `G.edgesOfLabel ℓ`. -/
theorem mem_edgesOfLabel [DecidableEq L] {ℓ : L} {e : Sym2 V} :
    e ∈ G.edgesOfLabel ℓ ↔ e ∈ G.graph.edgeFinset ∧ ℓ ∈ G.lab e := by
  simp only [edgesOfLabel, Finset.mem_filter]

/-- Filter representation of `G.edgesOfLabel ℓ`. -/
theorem edgesOfLabel_eq_filter [DecidableEq L] (ℓ : L) :
    G.edgesOfLabel ℓ = G.graph.edgeFinset.filter (fun e ↦ ℓ ∈ G.lab e) := rfl

/-- `G.verticesOfLabel ℓ` is the incident vertex set of `G.edgesOfLabel ℓ`. -/
theorem verticesOfLabel_eq_incidentVertices [DecidableEq V] [DecidableEq L] (ℓ : L) :
    G.verticesOfLabel ℓ = incidentVertices (G.edgesOfLabel ℓ) := rfl

/-- Membership characterization of `G.verticesOfLabel ℓ`. -/
theorem mem_verticesOfLabel [DecidableEq V] [DecidableEq L] {ℓ : L} {v : V} :
    v ∈ G.verticesOfLabel ℓ ↔ ∃ e ∈ G.edgesOfLabel ℓ, v ∈ e :=
  mem_incidentVertices

/-- Sum formula for `G.edgeLabelPairs`. -/
theorem edgeLabelPairs_eq_sum :
    G.edgeLabelPairs = ∑ e ∈ G.graph.edgeFinset, (G.lab e).card := rfl

/-- Membership characterization of `G.inducedEdges f B`. -/
theorem mem_inducedEdges {f : InducingFn L} {B : Finset L} {e : Sym2 V} :
    e ∈ G.inducedEdges f B ↔ e ∈ G.graph.edgeFinset ∧ f (G.lab e) B = true := by
  simp only [inducedEdges, Finset.mem_filter]

/-- Filter representation of `G.inducedEdges f B`. -/
theorem inducedEdges_eq_filter (f : InducingFn L) (B : Finset L) :
    G.inducedEdges f B = G.graph.edgeFinset.filter (fun e ↦ f (G.lab e) B) := rfl

/-- `G.inducedVertices f B` is the incident vertex set of `G.inducedEdges f B`. -/
theorem inducedVertices_eq_incidentVertices [DecidableEq V] (f : InducingFn L) (B : Finset L) :
    G.inducedVertices f B = incidentVertices (G.inducedEdges f B) := rfl

/-- `G.inducedDensity f B` equals `edgeDensity (G.inducedEdges f B)`. -/
theorem inducedDensity_eq_edgeDensity [DecidableEq V] (f : InducingFn L) (B : Finset L) :
    G.inducedDensity f B = edgeDensity (G.inducedEdges f B) := rfl

/-- `G.inducedAlphaDensity f B α` equals `edgeAlphaDensity (G.inducedEdges f B) α`. -/
theorem inducedAlphaDensity_eq_edgeAlphaDensity [DecidableEq V] (f : InducingFn L)
    (B : Finset L) (α : ℝ) :
    G.inducedAlphaDensity f B α = edgeAlphaDensity (G.inducedEdges f B) α := rfl

/-- Every edge of `G.inducedEdges f B` belongs to `G.graph.edgeFinset`. -/
theorem inducedEdges_subset (f : InducingFn L) (B : Finset L) :
    G.inducedEdges f B ⊆ G.graph.edgeFinset :=
  Finset.filter_subset _ _

/-- Every edge of `G.inducedEdges f B` is non-diagonal (no self-loops). -/
theorem not_isDiag_of_mem_inducedEdges {f : InducingFn L} {B : Finset L} {e : Sym2 V}
    (he : e ∈ G.inducedEdges f B) : ¬ e.IsDiag :=
  G.graph.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (G.inducedEdges_subset f B he))

/-- The disjunctive subgraph induced by `∅` has no edges. -/
@[simp]
theorem inducedEdges_indOr_empty [DecidableEq L] :
    G.inducedEdges indOr ∅ = ∅ := by
  ext e
  simp only [inducedEdges, indOr_empty, Finset.mem_filter, Bool.false_eq_true, and_false,
    Finset.notMem_empty]

/-- The conjunctive subgraph induced by `∅` contains all edges of `G`. -/
@[simp]
theorem inducedEdges_indAnd_empty [DecidableEq L] :
    G.inducedEdges indAnd ∅ = G.graph.edgeFinset := by
  simp only [inducedEdges, indAnd_empty, Finset.filter_true]

/-- A label set `Lstar` solves Problem `LD` for `(G, f)` when it maximizes `d(G(f, B))` over
all finite subsets `B` of labels. -/
@[expose] def IsOptimalLD [DecidableEq V] (f : InducingFn L) (Lstar : Finset L) : Prop :=
  ∀ B : Finset L, G.inducedDensity f B ≤ G.inducedDensity f Lstar

/-- A label set `Lstar` solves Problem `LD-α` for `(G, f, α)` when it maximizes
`g(G(f, B); α)` over all finite subsets `B` of labels. -/
@[expose] def IsOptimalLDAlpha [DecidableEq V] (f : InducingFn L) (α : ℝ)
    (Lstar : Finset L) : Prop :=
  ∀ B : Finset L, G.inducedAlphaDensity f B α ≤ G.inducedAlphaDensity f Lstar α

/-- Over a finite label universe `L`, Problem `LD` always admits an optimal label set. -/
theorem exists_isOptimalLD [DecidableEq V] [Finite L] (f : InducingFn L) :
    ∃ Lstar : Finset L, G.IsOptimalLD f Lstar := by
  have instFL : Fintype L := Fintype.ofFinite L
  obtain ⟨Lstar, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Finset L)) (G.inducedDensity f)
      ⟨∅, Finset.mem_univ ∅⟩
  exact ⟨Lstar, fun B ↦ hmax B (Finset.mem_univ B)⟩

/-- Over a finite label universe `L`, Problem `LD-α` always admits an optimal label set. -/
theorem exists_isOptimalLDAlpha [DecidableEq V] [Finite L] (f : InducingFn L) (α : ℝ) :
    ∃ Lstar : Finset L, G.IsOptimalLDAlpha f α Lstar := by
  have instFL : Fintype L := Fintype.ofFinite L
  obtain ⟨Lstar, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Finset L)) (fun B ↦ G.inducedAlphaDensity f B α)
      ⟨∅, Finset.mem_univ ∅⟩
  exact ⟨Lstar, fun B ↦ hmax B (Finset.mem_univ B)⟩

/-- Maximum density achieved by any label-induced subgraph over a finite label type `L`. -/
@[expose] noncomputable def optDensity [DecidableEq V] [Fintype L] (f : InducingFn L) : ℝ :=
  (Finset.univ : Finset (Finset L)).sup' ⟨∅, Finset.mem_univ ∅⟩ (G.inducedDensity f)

/-- Maximum `α`-density achieved by any label-induced subgraph over a finite label type `L`. -/
@[expose] noncomputable def optAlphaDensity [DecidableEq V] [Fintype L]
    (f : InducingFn L) (α : ℝ) : ℝ :=
  (Finset.univ : Finset (Finset L)).sup' ⟨∅, Finset.mem_univ ∅⟩
    (fun B ↦ G.inducedAlphaDensity f B α)

/-- Every label set has density at most `optDensity`. -/
theorem inducedDensity_le_optDensity [DecidableEq V] [Fintype L]
    (f : InducingFn L) (B : Finset L) :
    G.inducedDensity f B ≤ G.optDensity f :=
  Finset.le_sup' (G.inducedDensity f) (Finset.mem_univ B)

/-- A label set solves `LD` iff its density equals `optDensity`. -/
theorem isOptimalLD_iff_eq_optDensity [DecidableEq V] [Fintype L]
    (f : InducingFn L) (Lstar : Finset L) :
    G.IsOptimalLD f Lstar ↔ G.inducedDensity f Lstar = G.optDensity f := by
  constructor
  · intro h
    apply le_antisymm (G.inducedDensity_le_optDensity f Lstar)
    exact Finset.sup'_le _ _ fun B _ ↦ h B
  · intro h B
    rw [h]
    exact G.inducedDensity_le_optDensity f B

/-- Every label set has `α`-density at most `optAlphaDensity`. -/
theorem inducedAlphaDensity_le_optAlphaDensity [DecidableEq V] [Fintype L]
    (f : InducingFn L) (α : ℝ) (B : Finset L) :
    G.inducedAlphaDensity f B α ≤ G.optAlphaDensity f α :=
  Finset.le_sup' (fun B' ↦ G.inducedAlphaDensity f B' α) (Finset.mem_univ B)

/-- A label set solves `LD-α` iff its `α`-density equals `optAlphaDensity`. -/
theorem isOptimalLDAlpha_iff_eq_optAlphaDensity [DecidableEq V] [Fintype L]
    (f : InducingFn L) (α : ℝ) (Lstar : Finset L) :
    G.IsOptimalLDAlpha f α Lstar ↔ G.inducedAlphaDensity f Lstar α = G.optAlphaDensity f α := by
  constructor
  · intro h
    apply le_antisymm (G.inducedAlphaDensity_le_optAlphaDensity f α Lstar)
    exact Finset.sup'_le _ _ fun B _ ↦ h B
  · intro h B
    rw [h]
    exact G.inducedAlphaDensity_le_optAlphaDensity f α B

end FiniteEdges

end EdgeLabeledGraph

section BooleanFormulas

variable {V L : Type*} [DecidableEq L]

/-- Truth-table evaluation of a propositional Boolean formula `Cslib.Logic.PL.Proposition L`
against the label set `A` of an edge. -/
@[expose] def evalProp (A : Finset L) : Cslib.Logic.PL.Proposition L → Bool
  | .atom ℓ => decide (ℓ ∈ A)
  | .falsum => false
  | .and φ ψ => evalProp A φ && evalProp A ψ
  | .or φ ψ => evalProp A φ || evalProp A ψ
  | .imp φ ψ => !evalProp A φ || evalProp A ψ

/-- Evaluating a conjunction equals the Boolean `and` of evaluations. -/
@[simp]
theorem evalProp_and (A : Finset L) (φ ψ : Cslib.Logic.PL.Proposition L) :
    evalProp A (.and φ ψ) = (evalProp A φ && evalProp A ψ) := rfl

/-- Evaluating a disjunction equals the Boolean `or` of evaluations. -/
@[simp]
theorem evalProp_or (A : Finset L) (φ ψ : Cslib.Logic.PL.Proposition L) :
    evalProp A (.or φ ψ) = (evalProp A φ || evalProp A ψ) := rfl

namespace EdgeLabeledGraph

variable (G : EdgeLabeledGraph V L) [Fintype G.graph.edgeSet]

/-- The edge set `E(B)` induced by a Boolean formula `φ : Cslib.Logic.PL.Proposition L`. -/
@[expose] def boolInducedEdges (φ : Cslib.Logic.PL.Proposition L) : Finset (Sym2 V) :=
  G.graph.edgeFinset.filter (fun e ↦ evalProp (G.lab e) φ)

/-- The vertex set `V(B)` incident to `boolInducedEdges φ`. -/
@[expose] def boolInducedVertices [DecidableEq V] (φ : Cslib.Logic.PL.Proposition L) : Finset V :=
  incidentVertices (G.boolInducedEdges φ)

/-- The `α`-density `g(G(φ); α)` of the subgraph induced by Boolean formula `φ`. -/
@[expose] noncomputable def boolAlphaDensity [DecidableEq V]
    (φ : Cslib.Logic.PL.Proposition L) (α : ℝ) : ℝ :=
  edgeAlphaDensity (G.boolInducedEdges φ) α

/-- Disjunction of Boolean formulas induces the union of their edge sets. -/
theorem boolInducedEdges_or [DecidableEq V] (φ ψ : Cslib.Logic.PL.Proposition L) :
    G.boolInducedEdges (.or φ ψ) = G.boolInducedEdges φ ∪ G.boolInducedEdges ψ := by
  ext e
  simp only [boolInducedEdges, Finset.mem_filter, Finset.mem_union, evalProp_or, Bool.or_eq_true]
  tauto

/-- Conjunction of Boolean formulas induces the intersection of their edge sets. -/
theorem boolInducedEdges_and [DecidableEq V] (φ ψ : Cslib.Logic.PL.Proposition L) :
    G.boolInducedEdges (.and φ ψ) = G.boolInducedEdges φ ∩ G.boolInducedEdges ψ := by
  ext e
  simp only [boolInducedEdges, Finset.mem_filter, Finset.mem_inter, evalProp_and, Bool.and_eq_true]
  tauto

/-- A Boolean formula `φ` optimizes `g(G(·); α)` when no Boolean formula induces higher
`α`-density. -/
@[expose] def IsOptimalBoolAlpha [DecidableEq V] (α : ℝ)
    (φ : Cslib.Logic.PL.Proposition L) : Prop :=
  ∀ ψ : Cslib.Logic.PL.Proposition L, G.boolAlphaDensity ψ α ≤ G.boolAlphaDensity φ α

end EdgeLabeledGraph

end BooleanFormulas

end Papers.arxiv_2210_10583
