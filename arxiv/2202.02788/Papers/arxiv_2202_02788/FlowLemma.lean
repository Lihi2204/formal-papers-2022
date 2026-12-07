module

/- Source paper attribution (adapted work):
   Adapted from: Ralph Keusch, "Vertex-Coloring Graphs with 4-Edge-Weightings",
   arXiv:2202.02788, https://arxiv.org/abs/2202.02788 (Combinatorica, 2023,
   https://doi.org/10.1007/s00493-023-00027-6). Copyright (c) 2022-2023 Ralph Keusch,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeighting
public import TauCeti.Combinatorics.Network.Flow
public import TauCeti.Combinatorics.Network.Walk

import TauCeti.Combinatorics.Network.Decomposition
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Auxiliary Flow Network and Cut-Edge Weight Modification for 4-Edge-Weightings

This module constructs the auxiliary directed multigraph network `G_{C, F, σ}` associated to a
maximum cut `C = (S, T)` of a finite simple graph `G` and an orientation `σ` of a subset
`F ⊆ E(S) ∪ E(T)` of same-side edges, proves the existence of a saturating integer `s`–`t` flow of
value `|F| = |σ|`, extracts `|F|` arrow-disjoint `s`–`t` paths, and deduces the symmetric
`{-1, 0, 1}`-valued cut-edge modification used to adjust vertex weighted degrees.

## Main declarations

- `Papers.arxiv_2202_02788.FourEdgeWeighting.IsEdgeOrientation`: predicate expressing that a finite
  set of ordered pairs `σ` orients an undirected edge set `F : Finset (Sym2 V)`, together with its
  bijection and same-side transfer lemmas (`IsEdgeOrientation.injOn_sym2`,
  `IsEdgeOrientation.image_eq`, `IsEdgeOrientation.card_eq`,
  `IsEdgeOrientation.isSameSideOrientation`).
- `Papers.arxiv_2202_02788.FourEdgeWeighting.IsSameSideOrientation`: predicate expressing that a
  finite set of ordered pairs `σ` is an orientation of a subset of `E(S) ∪ E(T)`, together with
  its bijection onto undirected edges (`IsSameSideOrientation.injOn_sym2`,
  `IsSameSideOrientation.card_image_sym2`, `IsSameSideOrientation.mem_edgeSet_and_same_side`,
  `IsSameSideOrientation.isEdgeOrientation_image`).
- `Papers.arxiv_2202_02788.FourEdgeWeighting.FlowVertex` and
  `Papers.arxiv_2202_02788.FourEdgeWeighting.FlowArc`: the vertex type `V ∪ {s, t}` and directed
  multigraph arrow family of `G_{C, F, σ}`.
- `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_flow_eq_card_of_isEdgeOrientation` and
  `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_flow_card_eq`: existence of an integer
  unit-capacity `s`–`t` flow of value `F.card` (respectively `σ.card`) in `G_{C, F, σ}` whenever
  `(S, T)` is a maximum cut.
- `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_edgeDisjoint_paths_of_isEdgeOrientation` and
  `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_edgeDisjoint_paths`: extraction of `F.card`
  (respectively `σ.card`) arrow-disjoint `s`–`t` paths in `G_{C, F, σ}`.
- `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_cutModification`: existence of a symmetric edge
  labeling `δ : G.EdgeLabeling ℤ` supported on cut edges with values in `{-1, 0, 1}` whose
  `EdgeLabeling.weightedDegree` at each `v ∈ S` equals `deg⁺_σ(v) - deg⁻_σ(v)` and at each `v ∈ T`
  equals `deg⁻_σ(v) - deg⁺_σ(v)`.
- `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_flow_cycleGraph_five`: concrete non-degenerate
  witness on `SimpleGraph.cycleGraph 5` with maximum cut `({0, 2}, {1, 3, 4})` of size `4` and
  nonempty same-side edge set `{s(3, 4)}`.

## Source correspondence

Corresponds to Keusch's paper (`arXiv:2202.02788v3`):
- Lemma 2 (Section 2): `Papers.arxiv_2202_02788.FourEdgeWeighting.IsEdgeOrientation`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.IsSameSideOrientation`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.FlowVertex`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.FlowArc`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_flow_eq_card_of_isEdgeOrientation`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_flow_card_eq`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_edgeDisjoint_paths_of_isEdgeOrientation`, and
  `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_edgeDisjoint_paths`.
- Proof of Theorem 1 (cut-edge modification along the edge-disjoint `s`–`t` paths):
  `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_cutModification`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2202_02788.FourEdgeWeighting

universe u

/-! ### 1. Edge Orientations and Same-Side Edge Orientations -/

section SameSideOrientation

variable {V : Type u}

/-- A finite set of ordered vertex pairs `σ` is an *edge orientation* of a finite set of
undirected edges `F` if every `(u, v) ∈ σ` projects to `s(u, v) ∈ F` without its reverse `(v, u)`
appearing in `σ`, and every `e ∈ F` is represented by some `(u, v) ∈ σ`. -/
def IsEdgeOrientation (F : Finset (Sym2 V)) (σ : Finset (V × V)) : Prop :=
  (∀ p ∈ σ, s(p.1, p.2) ∈ F ∧ (p.2, p.1) ∉ σ) ∧ ∀ e ∈ F, ∃ p ∈ σ, s(p.1, p.2) = e

theorem isEdgeOrientation_def (F : Finset (Sym2 V)) (σ : Finset (V × V)) :
    IsEdgeOrientation F σ ↔
      (∀ p ∈ σ, s(p.1, p.2) ∈ F ∧ (p.2, p.1) ∉ σ) ∧ ∀ e ∈ F, ∃ p ∈ σ, s(p.1, p.2) = e :=
  Iff.rfl

@[simp, grind =]
theorem isEdgeOrientation_iff {F : Finset (Sym2 V)} {σ : Finset (V × V)} :
    IsEdgeOrientation F σ ↔
      (∀ p ∈ σ, s(p.1, p.2) ∈ F ∧ (p.2, p.1) ∉ σ) ∧ ∀ e ∈ F, ∃ p ∈ σ, s(p.1, p.2) = e :=
  Iff.rfl

/-- The empty set of ordered pairs orients the empty set of undirected edges. -/
theorem isEdgeOrientation_empty : IsEdgeOrientation (∅ : Finset (Sym2 V)) ∅ := by
  simp

/-- Every ordered pair in an orientation `σ` of `F` projects into `F`. -/
theorem IsEdgeOrientation.mem_of_mem {F : Finset (Sym2 V)} {σ : Finset (V × V)}
    (hσ : IsEdgeOrientation F σ) {p : V × V} (hp : p ∈ σ) : s(p.1, p.2) ∈ F :=
  (hσ.1 p hp).1

/-- No ordered pair in an orientation `σ` of `F` appears together with its reverse. -/
theorem IsEdgeOrientation.swap_notMem {F : Finset (Sym2 V)} {σ : Finset (V × V)}
    (hσ : IsEdgeOrientation F σ) {p : V × V} (hp : p ∈ σ) : (p.2, p.1) ∉ σ :=
  (hσ.1 p hp).2

/-- Forgetting orientation is injective on any edge orientation `σ` of `F`. -/
theorem IsEdgeOrientation.injOn_sym2 {F : Finset (Sym2 V)} {σ : Finset (V × V)}
    (hσ : IsEdgeOrientation F σ) :
    Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) (σ : Set (V × V)) := by
  intro p hp q hq hpq
  rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    have hswap : (q.2, q.1) = p := Prod.ext h1.symm h2.symm
    exact hσ.swap_notMem hq (hswap ▸ hp)

/-- The image of an edge orientation `σ` of `F` under `p ↦ s(p.1, p.2)` equals `F`. -/
theorem IsEdgeOrientation.image_eq [DecidableEq V] {F : Finset (Sym2 V)} {σ : Finset (V × V)}
    (hσ : IsEdgeOrientation F σ) :
    (σ.image fun p ↦ s(p.1, p.2)) = F := by
  ext e
  simp only [Finset.mem_image]
  exact ⟨fun ⟨p, hp, hpe⟩ ↦ hpe ▸ hσ.mem_of_mem hp, fun he ↦ hσ.2 e he⟩

/-- Any edge orientation `σ` of `F` has the same cardinality as `F`. -/
theorem IsEdgeOrientation.card_eq {F : Finset (Sym2 V)} {σ : Finset (V × V)}
    (hσ : IsEdgeOrientation F σ) :
    σ.card = F.card := by
  classical
  rw [← hσ.image_eq, Finset.card_image_of_injOn hσ.injOn_sym2]

/-- A finite set of ordered vertex pairs `σ` is a *same-side orientation* with respect to a graph
`G` and vertex subsets `S, T` if every `(u, v) ∈ σ` is an edge of `G` with both endpoints in `S`
or both in `T`, and no pair appears in both orientations. -/
def IsSameSideOrientation (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V)) : Prop :=
  ∀ p ∈ σ, G.Adj p.1 p.2 ∧ ((p.1 ∈ S ∧ p.2 ∈ S) ∨ (p.1 ∈ T ∧ p.2 ∈ T)) ∧ (p.2, p.1) ∉ σ

theorem isSameSideOrientation_def (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V)) :
    IsSameSideOrientation G S T σ ↔
      ∀ p ∈ σ, G.Adj p.1 p.2 ∧ ((p.1 ∈ S ∧ p.2 ∈ S) ∨ (p.1 ∈ T ∧ p.2 ∈ T)) ∧ (p.2, p.1) ∉ σ :=
  Iff.rfl

@[simp, grind =]
theorem isSameSideOrientation_iff {G : SimpleGraph V} {S T : Finset V} {σ : Finset (V × V)} :
    IsSameSideOrientation G S T σ ↔
      ∀ p ∈ σ, G.Adj p.1 p.2 ∧ ((p.1 ∈ S ∧ p.2 ∈ S) ∨ (p.1 ∈ T ∧ p.2 ∈ T)) ∧ (p.2, p.1) ∉ σ :=
  Iff.rfl

/-- The empty set of oriented pairs is vacuously a same-side orientation. -/
theorem isSameSideOrientation_empty (G : SimpleGraph V) (S T : Finset V) :
    IsSameSideOrientation G S T ∅ := by
  simp

variable {G : SimpleGraph V} {S T : Finset V} {σ : Finset (V × V)}

/-- Every oriented pair in a same-side orientation connects adjacent vertices in `G`. -/
theorem IsSameSideOrientation.adj (hσ : IsSameSideOrientation G S T σ) {p : V × V} (hp : p ∈ σ) :
    G.Adj p.1 p.2 :=
  (hσ p hp).1

/-- Every oriented pair in a same-side orientation has both endpoints in `S` or both in `T`. -/
theorem IsSameSideOrientation.same_side (hσ : IsSameSideOrientation G S T σ) {p : V × V}
    (hp : p ∈ σ) : (p.1 ∈ S ∧ p.2 ∈ S) ∨ (p.1 ∈ T ∧ p.2 ∈ T) :=
  (hσ p hp).2.1

/-- No oriented pair in a same-side orientation appears together with its reverse. -/
theorem IsSameSideOrientation.swap_notMem (hσ : IsSameSideOrientation G S T σ) {p : V × V}
    (hp : p ∈ σ) : (p.2, p.1) ∉ σ :=
  (hσ p hp).2.2

/-- Every oriented pair in a same-side orientation has distinct endpoints. -/
theorem IsSameSideOrientation.ne (hσ : IsSameSideOrientation G S T σ) {p : V × V} (hp : p ∈ σ) :
    p.1 ≠ p.2 :=
  (hσ.adj hp).ne

/-- Forgetting orientation is injective on a same-side orientation `σ`, so `σ` faithfully orients
its underlying set of undirected edges. -/
theorem IsSameSideOrientation.injOn_sym2 (hσ : IsSameSideOrientation G S T σ) :
    Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) (σ : Set (V × V)) := by
  intro p hp q hq hpq
  rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    have hswap : (q.2, q.1) ∈ σ := by
      have : (q.2, q.1) = p := Prod.ext h1.symm h2.symm
      rw [this]
      exact hp
    exact hσ.swap_notMem hq hswap

/-- The underlying undirected edge set `F = σ.image (fun p ↦ s(p.1, p.2))` of a same-side
orientation `σ` has cardinality equal to `σ.card`. -/
theorem IsSameSideOrientation.card_image_sym2 [DecidableEq V]
    (hσ : IsSameSideOrientation G S T σ) :
    (σ.image fun p ↦ s(p.1, p.2)).card = σ.card :=
  Finset.card_image_of_injOn hσ.injOn_sym2

/-- Every undirected edge in the image of a same-side orientation `σ` belongs to `G.edgeSet` and
has all its endpoints inside `S` or all inside `T`. -/
theorem IsSameSideOrientation.mem_edgeSet_and_same_side [DecidableEq V]
    (hσ : IsSameSideOrientation G S T σ) {e : Sym2 V} (he : e ∈ σ.image fun p ↦ s(p.1, p.2)) :
    e ∈ G.edgeSet ∧ ((∀ v ∈ e, v ∈ S) ∨ (∀ v ∈ e, v ∈ T)) := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  refine ⟨hσ.adj hp, ?_⟩
  rcases hσ.same_side hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  · right
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

/-- Every same-side orientation `σ` is an edge orientation of its underlying undirected edge image
`σ.image (fun p ↦ s(p.1, p.2))`. -/
theorem IsSameSideOrientation.isEdgeOrientation_image [DecidableEq V]
    (hσ : IsSameSideOrientation G S T σ) :
    IsEdgeOrientation (σ.image fun p ↦ s(p.1, p.2)) σ :=
  ⟨fun _ hp ↦ ⟨Finset.mem_image_of_mem _ hp, hσ.swap_notMem hp⟩,
    fun _ he ↦ Finset.mem_image.mp he⟩

end SameSideOrientation

section EdgeToSameSideOrientation

variable {V : Type u}

/-- An orientation `σ` of an undirected edge set `F ⊆ E(S) ∪ E(T)` of `G` is a same-side
orientation with respect to `G`, `S`, and `T`. -/
theorem IsEdgeOrientation.isSameSideOrientation {G : SimpleGraph V} {S T : Finset V}
    {F : Finset (Sym2 V)} {σ : Finset (V × V)} (hσ : IsEdgeOrientation F σ)
    (hF : ∀ e ∈ F, e ∈ G.edgeSet ∧ ((∀ v ∈ e, v ∈ S) ∨ (∀ v ∈ e, v ∈ T))) :
    IsSameSideOrientation G S T σ := by
  intro p hp
  obtain ⟨he_edge, he_side⟩ := hF s(p.1, p.2) (hσ.mem_of_mem hp)
  refine ⟨G.mem_edgeSet.mp he_edge, ?_, hσ.swap_notMem hp⟩
  rcases he_side with hS | hT
  · exact Or.inl ⟨hS p.1 (Sym2.mem_mk_left _ _), hS p.2 (Sym2.mem_mk_right _ _)⟩
  · exact Or.inr ⟨hT p.1 (Sym2.mem_mk_left _ _), hT p.2 (Sym2.mem_mk_right _ _)⟩

end EdgeToSameSideOrientation

/-! ### 2. Auxiliary Directed Multigraph Network `G_{C, F, σ}` -/

section FlowNetwork

variable {V : Type u}

/-- The vertex set `V ∪ {s, t}` of the auxiliary flow network `G_{C, F, σ}`. -/
inductive FlowVertex (V : Type u)
  /-- The auxiliary source vertex `s`. -/
  | source
  /-- The auxiliary sink vertex `t`. -/
  | sink
  /-- An original vertex `v ∈ V` of the underlying graph. -/
  | vert (v : V)
  deriving DecidableEq

/-- Equivalence identifying `FlowVertex V` with `Option (Option V)`. -/
def flowVertexEquiv (V : Type u) : FlowVertex V ≃ Option (Option V) where
  toFun
    | .source => none
    | .sink => some none
    | .vert v => some (some v)
  invFun
    | none => .source
    | some none => .sink
    | some (some v) => .vert v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | v) <;> rfl

@[simp]
theorem flowVertexEquiv_source : flowVertexEquiv V .source = none := rfl

@[simp]
theorem flowVertexEquiv_sink : flowVertexEquiv V .sink = some none := rfl

@[simp]
theorem flowVertexEquiv_vert (v : V) : flowVertexEquiv V (.vert v) = some (some v) := rfl

@[simp]
theorem flowVertexEquiv_symm_none : (flowVertexEquiv V).symm none = .source := rfl

@[simp]
theorem flowVertexEquiv_symm_some_none : (flowVertexEquiv V).symm (some none) = .sink := rfl

@[simp]
theorem flowVertexEquiv_symm_some_some (v : V) :
    (flowVertexEquiv V).symm (some (some v)) = .vert v := rfl

/-- Finite type instance on `FlowVertex V` inherited from `V`. -/
instance instFintypeFlowVertex [Fintype V] : Fintype (FlowVertex V) :=
  Fintype.ofEquiv (Option (Option V)) (flowVertexEquiv V).symm

/-- The directed multigraph arrow family of the auxiliary network `G_{C, F, σ}`:
- both directed arcs `(u, v)` and `(v, u)` for every cut edge `{u, v} ∈ E(S, T)`;
- one multi-arc `(s, u)` and one multi-arc `(v, t)` for each oriented same-side edge `(u, v) ∈ σ`.
-/
inductive FlowArc (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V)) :
    FlowVertex V → FlowVertex V → Type u
  /-- A directed arc `(u, v)` arising from an undirected cut edge `{u, v} ∈ E(S, T)`. -/
  | cutArc {u v : V} (hadj : G.Adj u v) (hcut : (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :
      FlowArc G S T σ (.vert u) (.vert v)
  /-- A source multi-arc `(s, u)` indexed by an oriented same-side edge `(u, v) ∈ σ`. -/
  | sourceArc (u v : V) (hmem : (u, v) ∈ σ) :
      FlowArc G S T σ .source (.vert u)
  /-- A sink multi-arc `(v, t)` indexed by an oriented same-side edge `(u, v) ∈ σ`. -/
  | sinkArc (u v : V) (hmem : (u, v) ∈ σ) :
      FlowArc G S T σ (.vert v) .sink

/-- Decidable equality on arrows of the auxiliary network `G_{C, F, σ}`. -/
instance instDecidableEqFlowArc [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {σ : Finset (V × V)} {x y : FlowVertex V} :
    DecidableEq (FlowArc G S T σ x y)
  | .cutArc _ _, .cutArc _ _ => isTrue rfl
  | .sourceArc _ v₁ _, .sourceArc _ v₂ _ =>
      if h : v₁ = v₂ then isTrue (by subst h; rfl)
      else isFalse (fun heq ↦ by cases heq; exact h rfl)
  | .sinkArc u₁ _ _, .sinkArc u₂ _ _ =>
      if h : u₁ = u₂ then isTrue (by subst h; rfl)
      else isFalse (fun heq ↦ by cases heq; exact h rfl)

/-- Equivalence between source arcs `.source → .vert u` and vertices `v` with `(u, v) ∈ σ`. -/
def flowArcSourceEquiv (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V)) (u : V) :
    FlowArc G S T σ .source (.vert u) ≃ { v : V // (u, v) ∈ σ } where
  toFun
    | .sourceArc _ v hmem => ⟨v, hmem⟩
  invFun p := .sourceArc u p.1 p.2
  left_inv a := by cases a; rfl
  right_inv _ := rfl

@[simp]
theorem flowArcSourceEquiv_sourceArc (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V))
    (u v : V) (hmem : (u, v) ∈ σ) :
    flowArcSourceEquiv G S T σ u (.sourceArc u v hmem) = ⟨v, hmem⟩ := rfl

@[simp]
theorem flowArcSourceEquiv_symm_apply (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V))
    (u : V) (p : { v : V // (u, v) ∈ σ }) :
    (flowArcSourceEquiv G S T σ u).symm p = .sourceArc u p.1 p.2 := rfl

/-- Equivalence between sink arcs `.vert v → .sink` and vertices `u` with `(u, v) ∈ σ`. -/
def flowArcSinkEquiv (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V)) (v : V) :
    FlowArc G S T σ (.vert v) .sink ≃ { u : V // (u, v) ∈ σ } where
  toFun
    | .sinkArc u _ hmem => ⟨u, hmem⟩
  invFun p := .sinkArc p.1 v p.2
  left_inv a := by cases a; rfl
  right_inv _ := rfl

@[simp]
theorem flowArcSinkEquiv_sinkArc (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V))
    (u v : V) (hmem : (u, v) ∈ σ) :
    flowArcSinkEquiv G S T σ v (.sinkArc u v hmem) = ⟨u, hmem⟩ := rfl

@[simp]
theorem flowArcSinkEquiv_symm_apply (G : SimpleGraph V) (S T : Finset V) (σ : Finset (V × V))
    (v : V) (p : { u : V // (u, v) ∈ σ }) :
    (flowArcSinkEquiv G S T σ v).symm p = .sinkArc p.1 v p.2 := rfl

/-- Finite type instance on each arrow type `FlowArc G S T σ x y`. -/
instance instFintypeFlowArc [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {σ : Finset (V × V)} :
    ∀ x y : FlowVertex V, Fintype (FlowArc G S T σ x y)
  | .source, .source => { elems := ∅, complete := fun a ↦ by cases a }
  | .source, .sink => { elems := ∅, complete := fun a ↦ by cases a }
  | .source, .vert u =>
      Fintype.ofEquiv { v : V // (u, v) ∈ σ } (flowArcSourceEquiv G S T σ u).symm
  | .sink, _ => { elems := ∅, complete := fun a ↦ by cases a }
  | .vert _, .source => { elems := ∅, complete := fun a ↦ by cases a }
  | .vert v, .sink =>
      Fintype.ofEquiv { u : V // (u, v) ∈ σ } (flowArcSinkEquiv G S T σ v).symm
  | .vert u, .vert v =>
      if h : G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) then
        { elems := {.cutArc h.1 h.2}, complete := fun a ↦ by cases a; simp }
      else
        { elems := ∅, complete := fun a ↦ by
            cases a with
            | cutArc h1 h2 => exact (h ⟨h1, h2⟩).elim }

end FlowNetwork

/-! ### 3. Auxiliary Summation and Cut-Counting Helpers -/

section Helpers

variable {V : Type u}

private lemma sum_flowVertex {α : Type*} [AddCommMonoid α] [Fintype V] (f : FlowVertex V → α) :
    ∑ x : FlowVertex V, f x = f .source + f .sink + ∑ v : V, f (.vert v) := by
  rw [← Equiv.sum_comp (flowVertexEquiv V).symm f, Fintype.sum_option, Fintype.sum_option]
  simp only [flowVertexEquiv_symm_none, flowVertexEquiv_symm_some_none,
    flowVertexEquiv_symm_some_some]
  rw [add_assoc]

private lemma sum_flowArc_source_eq_zero {α : Type*} [AddCommMonoid α] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V} {σ : Finset (V × V)}
    (x : FlowVertex V) (g : FlowArc G S T σ x .source → α) :
    ∑ e : FlowArc G S T σ x .source, g e = 0 := by
  have hempty : IsEmpty (FlowArc G S T σ x .source) := ⟨fun a ↦ by cases a⟩
  exact Fintype.sum_empty g

private lemma sum_flowArc_sink_eq_zero {α : Type*} [AddCommMonoid α] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V} {σ : Finset (V × V)}
    (y : FlowVertex V) (g : FlowArc G S T σ .sink y → α) :
    ∑ e : FlowArc G S T σ .sink y, g e = 0 := by
  have hempty : IsEmpty (FlowArc G S T σ .sink y) := ⟨fun a ↦ by cases a⟩
  exact Fintype.sum_empty g

private lemma sum_flowArc_source_sink_eq_zero {α : Type*} [AddCommMonoid α] [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    {σ : Finset (V × V)} (g : FlowArc G S T σ .source .sink → α) :
    ∑ e : FlowArc G S T σ .source .sink, g e = 0 := by
  have hempty : IsEmpty (FlowArc G S T σ .source .sink) := ⟨fun a ↦ by cases a⟩
  exact Fintype.sum_empty g

private lemma sum_flowArc_vert_vert {α : Type*} [AddCommMonoid α] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V} {σ : Finset (V × V)}
    (u v : V) (g : FlowArc G S T σ (.vert u) (.vert v) → α) :
    ∑ e : FlowArc G S T σ (.vert u) (.vert v), g e =
      if h : G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) then g (.cutArc h.1 h.2) else 0 := by
  by_cases h : G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
  · simp only [h]
    exact Fintype.sum_eq_single (FlowArc.cutArc h.1 h.2) fun a ha ↦ by cases a; exact (ha rfl).elim
  · simp only [h, ↓reduceDIte]
    have hempty : IsEmpty (FlowArc G S T σ (.vert u) (.vert v)) :=
      ⟨fun a ↦ by cases a with | cutArc h1 h2 => exact h ⟨h1, h2⟩⟩
    exact Fintype.sum_empty g

private lemma card_sourceArc [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {σ : Finset (V × V)} (u : V) :
    ∑ _e : FlowArc G S T σ .source (.vert u), (1 : ℤ) =
      ((σ.filter fun p ↦ p.1 = u).card : ℤ) := by
  rw [← Equiv.sum_comp (flowArcSourceEquiv G S T σ u).symm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  congr 1
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun v _ ↦ (u, v)) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.2, rfl⟩
  · intro v₁ _ v₂ _ h
    exact congrArg Prod.snd h
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hp.2.symm rfl⟩
    have : (u, p.2) = p := Prod.ext hp.2.symm rfl
    rw [this]
    exact hp.1

private lemma card_sinkArc [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {σ : Finset (V × V)} (v : V) :
    ∑ _e : FlowArc G S T σ (.vert v) .sink, (1 : ℤ) =
      ((σ.filter fun p ↦ p.2 = v).card : ℤ) := by
  rw [← Equiv.sum_comp (flowArcSinkEquiv G S T σ v).symm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  congr 1
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun u _ ↦ (u, v)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.2, rfl⟩
  · intro u₁ _ u₂ _ h
    exact congrArg Prod.fst h
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl hp.2.symm⟩
    have : (p.1, v) = p := Prod.ext rfl hp.2.symm
    rw [this]
    exact hp.1

private lemma sum_card_filter_fst [DecidableEq V] (σ : Finset (V × V)) (X : Finset V) :
    ∑ u ∈ X, (σ.filter fun p ↦ p.1 = u).card = (σ.filter fun p ↦ p.1 ∈ X).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨u, hu, hp, hpu⟩ ↦ ⟨hp, hpu ▸ hu⟩, fun ⟨hp, hpx⟩ ↦ ⟨p.1, hpx, hp, rfl⟩⟩
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

private lemma sum_card_filter_snd [DecidableEq V] (σ : Finset (V × V)) (X : Finset V) :
    ∑ v ∈ X, (σ.filter fun p ↦ p.2 = v).card = (σ.filter fun p ↦ p.2 ∈ X).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨v, hv, hp, hpv⟩ ↦ ⟨hp, hpv ▸ hv⟩, fun ⟨hp, hpx⟩ ↦ ⟨p.2, hpx, hp, rfl⟩⟩
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

private lemma sum_sourceArc_univ [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} {σ : Finset (V × V)} :
    ∑ y : FlowVertex V, ∑ _e : FlowArc G S T σ .source y, (1 : ℤ) = (σ.card : ℤ) := by
  rw [sum_flowVertex, sum_flowArc_source_eq_zero, sum_flowArc_source_sink_eq_zero, zero_add,
    zero_add]
  have h1 : ∑ v : V, ∑ _e : FlowArc G S T σ .source (.vert v), (1 : ℤ) =
      ∑ v : V, ((σ.filter fun p ↦ p.1 = v).card : ℤ) :=
    Finset.sum_congr rfl fun v _ ↦ card_sourceArc v
  rw [h1, ← Nat.cast_sum, sum_card_filter_fst]
  simp

private lemma sum_sinkArc_univ [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} {σ : Finset (V × V)} :
    ∑ x : FlowVertex V, ∑ _e : FlowArc G S T σ x .sink, (1 : ℤ) = (σ.card : ℤ) := by
  rw [sum_flowVertex, sum_flowArc_source_sink_eq_zero, sum_flowArc_sink_eq_zero, zero_add, zero_add]
  have h1 : ∑ v : V, ∑ _e : FlowArc G S T σ (.vert v) .sink, (1 : ℤ) =
      ∑ v : V, ((σ.filter fun p ↦ p.2 = v).card : ℤ) :=
    Finset.sum_congr rfl fun v _ ↦ card_sinkArc v
  rw [h1, ← Nat.cast_sum, sum_card_filter_snd]
  simp

private lemma arrowSum_one_singleton_source [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} {σ : Finset (V × V)} :
    TauCeti.arrowSum (1 : TauCeti.Assignment (FlowArc G S T σ) ℤ) {.source} ({.source}ᶜ) =
      (σ.card : ℤ) := by
  rw [TauCeti.arrowSum_def, Finset.sum_singleton]
  have hadd := Finset.sum_add_sum_compl ({FlowVertex.source} : Finset (FlowVertex V))
    (fun y ↦ ∑ _e : FlowArc G S T σ .source y, (1 : ℤ))
  rw [Finset.sum_singleton, sum_flowArc_source_eq_zero, zero_add] at hadd
  exact hadd.trans sum_sourceArc_univ

private lemma cutEdgeCount_eq_card_filter {G : SimpleGraph V} [DecidableRel G.Adj]
    (X Y : Finset V) :
    G.cutEdgeCount X Y = ((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).card := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_left, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_filter]

private lemma sum_ite_adj_mem [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A B X Y : Finset V) :
    ∑ u ∈ A, ∑ v ∈ B, (if G.Adj u v ∧ u ∈ X ∧ v ∈ Y then (1 : ℤ) else 0) =
      (G.cutEdgeCount (X ∩ A) (Y ∩ B) : ℤ) := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_left, Nat.cast_sum]
  have hL : ∀ u ∈ A,
      ∑ v ∈ B, (if G.Adj u v ∧ u ∈ X ∧ v ∈ Y then (1 : ℤ) else 0) =
        if u ∈ X then (G.degreeIn (Y ∩ B) u : ℤ) else 0 := by
    intro u _
    by_cases hu : u ∈ X
    · simp only [hu, ↓reduceIte, G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_filter,
        Nat.cast_sum]
      have hYB : Y ∩ B = B.filter (fun v ↦ v ∈ Y) := by
        ext v; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
      rw [hYB, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ Y <;> by_cases ha : G.Adj u v <;> simp [hv, ha]
    · simp only [hu, ↓reduceIte]
      exact Finset.sum_eq_zero fun v _ ↦ by simp
  rw [Finset.sum_congr rfl hL, ← Finset.sum_filter]
  have hXA : X ∩ A = A.filter (fun u ↦ u ∈ X) := by
    ext u; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
  rw [hXA]

private lemma arrowSum_one_cut_decomp [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} (hdisj : Disjoint S T) {σ : Finset (V × V)}
    {A_H : Finset (FlowVertex V)} (hs : .source ∈ A_H) (ht : .sink ∉ A_H) :
    let A_G : Finset V := Finset.univ.filter fun v ↦ FlowVertex.vert v ∈ A_H
    let B_G : Finset V := A_Gᶜ
    TauCeti.arrowSum (1 : TauCeti.Assignment (FlowArc G S T σ) ℤ) A_H A_Hᶜ =
      ((σ.filter fun p ↦ p.1 ∈ B_G).card : ℤ) + ((σ.filter fun p ↦ p.2 ∈ A_G).card : ℤ) +
        (G.cutEdgeCount (S ∩ A_G) (T ∩ B_G) : ℤ) + (G.cutEdgeCount (T ∩ A_G) (S ∩ B_G) : ℤ) := by
  intro A_G B_G
  have hAG_mem : ∀ v : V, v ∈ A_G ↔ FlowVertex.vert v ∈ A_H := fun v ↦ by
    simp [A_G]
  have hBG_mem : ∀ v : V, v ∈ B_G ↔ FlowVertex.vert v ∈ A_Hᶜ := fun v ↦ by
    simp [B_G, A_G]
  have hAH_eq : A_H = insert .source (A_G.image .vert) := by
    ext x
    cases x with
    | source => simp [hs]
    | sink => simp [ht]
    | vert v =>
        simp only [Finset.mem_insert, Finset.mem_image, FlowVertex.vert.injEq,
          reduceCtorEq, false_or, exists_eq_right, hAG_mem]
  have hAHc_eq : A_Hᶜ = insert .sink (B_G.image .vert) := by
    ext x
    cases x with
    | source => simp [hs]
    | sink => simp [ht]
    | vert v =>
        simp only [Finset.mem_insert, Finset.mem_image, FlowVertex.vert.injEq,
          reduceCtorEq, false_or, exists_eq_right, hBG_mem]
  have hsrc_not : (FlowVertex.source : FlowVertex V) ∉ A_G.image .vert := by simp
  have hsnk_not : (FlowVertex.sink : FlowVertex V) ∉ B_G.image .vert := by simp
  have hinj : Function.Injective (FlowVertex.vert : V → FlowVertex V) := fun _ _ h ↦ by
    cases h; rfl
  rw [TauCeti.arrowSum_def, hAHc_eq, hAH_eq, Finset.sum_insert hsrc_not]
  simp only [Pi.one_apply]
  have h1 :
      ∑ y ∈ insert FlowVertex.sink (B_G.image .vert),
        ∑ _e : FlowArc G S T σ .source y, (1 : ℤ) =
        ((σ.filter fun p ↦ p.1 ∈ B_G).card : ℤ) := by
    rw [Finset.sum_insert hsnk_not, sum_flowArc_source_sink_eq_zero, zero_add,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hcongr : ∑ u ∈ B_G, ∑ _e : FlowArc G S T σ .source (.vert u), (1 : ℤ) =
        ∑ u ∈ B_G, ((σ.filter fun p ↦ p.1 = u).card : ℤ) :=
      Finset.sum_congr rfl fun u _ ↦ card_sourceArc u
    rw [hcongr, ← Nat.cast_sum, sum_card_filter_fst]
  have h2 :
      ∑ x ∈ A_G.image .vert, ∑ y ∈ insert FlowVertex.sink (B_G.image .vert),
        ∑ _e : FlowArc G S T σ x y, (1 : ℤ) =
        ((σ.filter fun p ↦ p.2 ∈ A_G).card : ℤ) +
          ((G.cutEdgeCount (S ∩ A_G) (T ∩ B_G) : ℤ) +
            (G.cutEdgeCount (T ∩ A_G) (S ∩ B_G) : ℤ)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hinner : ∀ u ∈ A_G,
        ∑ y ∈ insert FlowVertex.sink (B_G.image .vert),
          ∑ _e : FlowArc G S T σ (.vert u) y, (1 : ℤ) =
          ((σ.filter fun p ↦ p.2 = u).card : ℤ) +
            ∑ v ∈ B_G,
              ((if G.Adj u v ∧ u ∈ S ∧ v ∈ T then (1 : ℤ) else 0) +
                (if G.Adj u v ∧ u ∈ T ∧ v ∈ S then (1 : ℤ) else 0)) := by
      intro u _
      rw [Finset.sum_insert hsnk_not, card_sinkArc, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [sum_flowArc_vert_vert]
      by_cases hadj : G.Adj u v
      · by_cases huS : u ∈ S <;> by_cases hvT : v ∈ T
        · have huT : u ∉ T := Finset.disjoint_left.mp hdisj huS
          simp [hadj, huS, hvT, huT]
        · by_cases huT : u ∈ T <;> by_cases hvS : v ∈ S <;> simp [hadj, huS, hvT, huT, hvS]
        · by_cases huT : u ∈ T <;> by_cases hvS : v ∈ S <;> simp [hadj, huS, hvT, huT, hvS]
        · by_cases huT : u ∈ T <;> by_cases hvS : v ∈ S <;> simp [hadj, huS, hvT, huT, hvS]
      · simp [hadj]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Nat.cast_sum, sum_card_filter_snd]
    congr 1
    simp only [Finset.sum_add_distrib, sum_ite_adj_mem]
  rw [h1, h2]
  abel

private lemma maxCut_flip_ineq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} (hmax : G.IsMaxCut S T) (A_G : Finset V) :
    G.cutEdgeCount (S ∩ A_G) (S ∩ A_Gᶜ) + G.cutEdgeCount (T ∩ A_G) (T ∩ A_Gᶜ) ≤
      G.cutEdgeCount (S ∩ A_G) (T ∩ A_Gᶜ) + G.cutEdgeCount (T ∩ A_G) (S ∩ A_Gᶜ) := by
  let SA := S ∩ A_G
  let SB := S ∩ A_Gᶜ
  let TA := T ∩ A_G
  let TB := T ∩ A_Gᶜ
  have hS_eq : S = SA ∪ SB := by
    ext v; simp only [SA, SB, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    by_cases hv : v ∈ A_G <;> simp [hv]
  have hT_eq : T = TA ∪ TB := by
    ext v; simp only [TA, TB, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    by_cases hv : v ∈ A_G <;> simp [hv]
  have hSA_SB : Disjoint SA SB :=
    disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right
  have hTA_TB : Disjoint TA TB :=
    disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right
  have hSA_TB : Disjoint SA TB :=
    hmax.1.1.mono Finset.inter_subset_left Finset.inter_subset_left
  have hSB_TA : Disjoint SB TA :=
    hmax.1.1.mono Finset.inter_subset_left Finset.inter_subset_left
  have hbip' : IsBipartition (SA ∪ TB) (SB ∪ TA) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hSA_SB, hmax.1.1.mono Finset.inter_subset_left Finset.inter_subset_left⟩,
        ⟨hmax.1.1.symm.mono Finset.inter_subset_left Finset.inter_subset_left, hTA_TB.symm⟩⟩
    · ext v
      simp only [SA, SB, TA, TB, Finset.mem_union, Finset.mem_inter, Finset.mem_compl,
        Finset.mem_univ, iff_true]
      rcases hmax.1.mem_or_mem v with hvS | hvT <;> by_cases hvA : v ∈ A_G
      · exact Or.inl (Or.inl ⟨hvS, hvA⟩)
      · exact Or.inr (Or.inl ⟨hvS, hvA⟩)
      · exact Or.inr (Or.inr ⟨hvT, hvA⟩)
      · exact Or.inl (Or.inr ⟨hvT, hvA⟩)
  have hcut_orig : G.cutEdgeCount S T =
      G.cutEdgeCount SA TA + G.cutEdgeCount SA TB +
        G.cutEdgeCount SB TA + G.cutEdgeCount SB TB := by
    conv_lhs => rw [hS_eq, hT_eq]
    rw [G.cutEdgeCount_union_left hSA_SB, G.cutEdgeCount_union_right SA hTA_TB,
      G.cutEdgeCount_union_right SB hTA_TB]
    omega
  have hcut_new : G.cutEdgeCount (SA ∪ TB) (SB ∪ TA) =
      G.cutEdgeCount SA SB + G.cutEdgeCount SA TA +
        G.cutEdgeCount SB TB + G.cutEdgeCount TA TB := by
    rw [G.cutEdgeCount_union_left hSA_TB, G.cutEdgeCount_union_right SA hSB_TA,
      G.cutEdgeCount_union_right TB hSB_TA, G.cutEdgeCount_comm TB SB, G.cutEdgeCount_comm TB TA]
    omega
  have hle := hmax.2 (SA ∪ TB) (SB ∪ TA) hbip'
  have hcomm : G.cutEdgeCount SB TA = G.cutEdgeCount TA SB := G.cutEdgeCount_comm SB TA
  change G.cutEdgeCount SA SB + G.cutEdgeCount TA TB ≤
    G.cutEdgeCount SA TB + G.cutEdgeCount TA SB
  omega

private lemma flow_sourceArc_eq_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} {σ : Finset (V × V)}
    (f : TauCeti.Flow (1 : TauCeti.Assignment (FlowArc G S T σ) ℤ) .source .sink)
    (hfval : f.val = (σ.card : ℤ)) {u v : V} (hmem : (u, v) ∈ σ) :
    f.toFun (.sourceArc u v hmem) = 1 := by
  have hsum_f : ∑ y : FlowVertex V, ∑ e : FlowArc G S T σ .source y, f.toFun e = (σ.card : ℤ) := by
    have hex := f.excessAt_source
    rw [TauCeti.excessAt_def, hfval] at hex
    have hin : ∑ x : FlowVertex V, ∑ e : FlowArc G S T σ x .source, f.toFun e = 0 :=
      Finset.sum_eq_zero fun x _ ↦ sum_flowArc_source_eq_zero x _
    rw [hin, zero_sub, neg_inj] at hex
    exact hex
  have hdiff :
      ∑ y : FlowVertex V, ∑ e : FlowArc G S T σ .source y, (1 - f.toFun e) = 0 := by
    simp only [Finset.sum_sub_distrib, sum_sourceArc_univ, hsum_f, sub_self]
  have hnonneg_outer : ∀ y ∈ (Finset.univ : Finset (FlowVertex V)),
      0 ≤ ∑ e : FlowArc G S T σ .source y, (1 - f.toFun e) :=
    fun y _ ↦ Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr (f.le_upper e)
  have hy := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_outer).mp hdiff (.vert u) (Finset.mem_univ _)
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ sub_nonneg.mpr (f.le_upper e)).mp hy
    (.sourceArc u v hmem) (Finset.mem_univ _)
  exact (sub_eq_zero.mp he).symm

private lemma flow_sinkArc_eq_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} {σ : Finset (V × V)}
    (f : TauCeti.Flow (1 : TauCeti.Assignment (FlowArc G S T σ) ℤ) .source .sink)
    (hfval : f.val = (σ.card : ℤ)) {u v : V} (hmem : (u, v) ∈ σ) :
    f.toFun (.sinkArc u v hmem) = 1 := by
  have hsum_f : ∑ x : FlowVertex V, ∑ e : FlowArc G S T σ x .sink, f.toFun e = (σ.card : ℤ) := by
    have hex : TauCeti.excessAt f.toFun .sink = (σ.card : ℤ) := by
      rwa [← TauCeti.BoundedFlow.val_def]
    rw [TauCeti.excessAt_def] at hex
    have hout : ∑ y : FlowVertex V, ∑ e : FlowArc G S T σ .sink y, f.toFun e = 0 :=
      Finset.sum_eq_zero fun y _ ↦ sum_flowArc_sink_eq_zero y _
    rw [hout, sub_zero] at hex
    exact hex
  have hdiff :
      ∑ x : FlowVertex V, ∑ e : FlowArc G S T σ x .sink, (1 - f.toFun e) = 0 := by
    simp only [Finset.sum_sub_distrib, sum_sinkArc_univ, hsum_f, sub_self]
  have hnonneg_outer : ∀ x ∈ (Finset.univ : Finset (FlowVertex V)),
      0 ≤ ∑ e : FlowArc G S T σ x .sink, (1 - f.toFun e) :=
    fun x _ ↦ Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr (f.le_upper e)
  have hx := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_outer).mp hdiff (.vert v) (Finset.mem_univ _)
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ sub_nonneg.mpr (f.le_upper e)).mp hx
    (.sinkArc u v hmem) (Finset.mem_univ _)
  exact (sub_eq_zero.mp he).symm

private lemma flow_vert_balance [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} {σ : Finset (V × V)}
    (f : TauCeti.Flow (1 : TauCeti.Assignment (FlowArc G S T σ) ℤ) .source .sink)
    (hfval : f.val = (σ.card : ℤ)) (v : V) :
    (∑ w : V, ∑ e : FlowArc G S T σ (.vert v) (.vert w), f.toFun e) -
      (∑ w : V, ∑ e : FlowArc G S T σ (.vert w) (.vert v), f.toFun e) =
      ((σ.filter fun p ↦ p.1 = v).card : ℤ) - ((σ.filter fun p ↦ p.2 = v).card : ℤ) := by
  have hcons := f.conserve (.vert v) (by simp) (by simp)
  rw [TauCeti.excessAt_def, sum_flowVertex, sum_flowVertex,
    sum_flowArc_sink_eq_zero, sum_flowArc_source_eq_zero, add_zero, zero_add] at hcons
  have hsrc : ∑ e : FlowArc G S T σ .source (.vert v), f.toFun e =
      ((σ.filter fun p ↦ p.1 = v).card : ℤ) := by
    rw [← card_sourceArc (G := G) (S := S) (T := T) v]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e with
    | sourceArc _ w hmem => exact flow_sourceArc_eq_one f hfval hmem
  have hsnk : ∑ e : FlowArc G S T σ (.vert v) .sink, f.toFun e =
      ((σ.filter fun p ↦ p.2 = v).card : ℤ) := by
    rw [← card_sinkArc (G := G) (S := S) (T := T) v]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e with
    | sinkArc u _ hmem => exact flow_sinkArc_eq_one f hfval hmem
  rw [hsrc, hsnk] at hcons
  omega

end Helpers

/-! ### 4. Main Results: Saturating Flow, Edge-Disjoint Paths, and Cut Modification -/

section MainResults

variable {V : Type u}

/-- **Auxiliary flow lemma.** If `(S, T)` is a maximum cut of a finite simple graph `G` and `σ` is
a same-side orientation of a subset of `E(S) ∪ E(T)`, then the unit-capacity auxiliary network
`G_{C, F, σ}` admits an integer `s`–`t` flow of value `σ.card`. -/
theorem exists_flow_card_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hmax : G.IsMaxCut S T) {σ : Finset (V × V)}
    (hσ : IsSameSideOrientation G S T σ) :
    ∃ f : TauCeti.Flow (1 : TauCeti.Assignment (FlowArc G S T σ) ℤ) .source .sink,
      f.val = σ.card := by
  have hst : (FlowVertex.source : FlowVertex V) ≠ .sink := by simp
  have hcap : (0 : TauCeti.Assignment (FlowArc G S T σ) ℤ) ≤ 1 := fun _ _ _ ↦ zero_le_one
  obtain ⟨f, A_H, hs, ht, hfval⟩ := TauCeti.Flow.exists_val_eq_arrowSum hst hcap
  refine ⟨f, le_antisymm ?_ ?_⟩
  · calc
      f.val ≤ TauCeti.arrowSum (1 : TauCeti.Assignment (FlowArc G S T σ) ℤ)
          {.source} ({.source}ᶜ) :=
        f.val_le_arrowSum (Finset.mem_singleton_self _) (by simp)
      _ = (σ.card : ℤ) := arrowSum_one_singleton_source
  · rw [hfval, arrowSum_one_cut_decomp hmax.1.1 hs ht]
    let A_G : Finset V := Finset.univ.filter fun v ↦ FlowVertex.vert v ∈ A_H
    let B_G : Finset V := A_Gᶜ
    let σ' : Finset (V × V) := σ.filter fun p ↦ p.1 ∈ A_G ∧ p.2 ∈ B_G
    have hσ'_sub : σ' ⊆ σ := Finset.filter_subset _ _
    have hsplit : σ.card = σ'.card + (σ \ σ').card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hσ'_sub]
    have hsdiff_le : (σ \ σ').card ≤
        (σ.filter fun p ↦ p.1 ∈ B_G).card + (σ.filter fun p ↦ p.2 ∈ A_G).card := by
      have hsub : σ \ σ' ⊆ (σ.filter fun p ↦ p.1 ∈ B_G) ∪ (σ.filter fun p ↦ p.2 ∈ A_G) := by
        intro p hp
        rw [Finset.mem_sdiff, Finset.mem_filter] at hp
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases h1 : p.1 ∈ A_G
        · right
          refine ⟨hp.1, ?_⟩
          by_contra h2
          exact hp.2 ⟨hp.1, h1, Finset.mem_compl.mpr h2⟩
        · left
          exact ⟨hp.1, Finset.mem_compl.mpr h1⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hσ'_le : σ'.card ≤
        G.cutEdgeCount (S ∩ A_G) (S ∩ B_G) + G.cutEdgeCount (T ∩ A_G) (T ∩ B_G) := by
      rw [cutEdgeCount_eq_card_filter, cutEdgeCount_eq_card_filter]
      have hsub : σ' ⊆ (((S ∩ A_G) ×ˢ (S ∩ B_G)).filter fun p ↦ G.Adj p.1 p.2) ∪
          (((T ∩ A_G) ×ˢ (T ∩ B_G)).filter fun p ↦ G.Adj p.1 p.2) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
          Finset.mem_product]
        rcases hσ.same_side hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨⟨Finset.mem_inter.mpr ⟨h1, hp.2.1⟩, Finset.mem_inter.mpr ⟨h2, hp.2.2⟩⟩,
            hσ.adj hp.1⟩
        · right
          exact ⟨⟨Finset.mem_inter.mpr ⟨h1, hp.2.1⟩, Finset.mem_inter.mpr ⟨h2, hp.2.2⟩⟩,
            hσ.adj hp.1⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hflip :
        G.cutEdgeCount (S ∩ A_G) (S ∩ B_G) + G.cutEdgeCount (T ∩ A_G) (T ∩ B_G) ≤
          G.cutEdgeCount (S ∩ A_G) (T ∩ B_G) + G.cutEdgeCount (T ∩ A_G) (S ∩ B_G) :=
      maxCut_flip_ineq hmax A_G
    have hnat : σ.card ≤
        (σ.filter fun p ↦ p.1 ∈ B_G).card + (σ.filter fun p ↦ p.2 ∈ A_G).card +
          G.cutEdgeCount (S ∩ A_G) (T ∩ B_G) + G.cutEdgeCount (T ∩ A_G) (S ∩ B_G) := by
      omega
    exact_mod_cast hnat

/-- **Edge-disjoint `s`–`t` paths.** Under the hypotheses of `exists_flow_card_eq`, the auxiliary
network `G_{C, F, σ}` contains `σ.card` pairwise arrow-disjoint directed `s`–`t` paths. -/
theorem exists_edgeDisjoint_paths [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} (hmax : G.IsMaxCut S T) {σ : Finset (V × V)}
    (hσ : IsSameSideOrientation G S T σ) :
    ∃ P : Fin σ.card → TauCeti.ArrowWalk (FlowArc G S T σ) .source .sink,
      (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  obtain ⟨f, hfval⟩ := exists_flow_card_eq hmax hσ
  obtain ⟨k, P, hk, hpath, _, hdisj⟩ :=
    f.exists_paths_card_eq_val (fun _ _ e ↦ f.le_upper e)
  obtain rfl : k = σ.card := Int.ofNat.inj (hk.trans hfval)
  exact ⟨P, hpath, hdisj⟩

/-- **Auxiliary flow lemma (edge-set orientation form).** If `(S, T)` is a maximum cut of a finite
simple graph `G`, `F` is a finite set of edges of `G` each having both endpoints in `S` or both in
`T`, and `σ` is an orientation of `F`, then the unit-capacity auxiliary network `G_{C, F, σ}`
admits an integer `s`–`t` flow of value `F.card`. -/
theorem exists_flow_eq_card_of_isEdgeOrientation [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V} (hmax : G.IsMaxCut S T)
    {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, e ∈ G.edgeSet ∧ ((∀ v ∈ e, v ∈ S) ∨ (∀ v ∈ e, v ∈ T)))
    {σ : Finset (V × V)} (hσ : IsEdgeOrientation F σ) :
    ∃ f : TauCeti.Flow (1 : TauCeti.Assignment (FlowArc G S T σ) ℤ) .source .sink,
      f.val = F.card := by
  obtain ⟨f, hf⟩ := exists_flow_card_eq hmax (hσ.isSameSideOrientation hF)
  exact ⟨f, hf.trans (congrArg Nat.cast hσ.card_eq)⟩

/-- **Edge-disjoint `s`–`t` paths (edge-set orientation form).** Under the hypotheses of
`exists_flow_eq_card_of_isEdgeOrientation`, the auxiliary network `G_{C, F, σ}` contains `F.card`
pairwise arrow-disjoint directed `s`–`t` paths. -/
theorem exists_edgeDisjoint_paths_of_isEdgeOrientation [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V} (hmax : G.IsMaxCut S T)
    {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, e ∈ G.edgeSet ∧ ((∀ v ∈ e, v ∈ S) ∨ (∀ v ∈ e, v ∈ T)))
    {σ : Finset (V × V)} (hσ : IsEdgeOrientation F σ) :
    ∃ P : Fin F.card → TauCeti.ArrowWalk (FlowArc G S T σ) .source .sink,
      (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  obtain ⟨f, hfval⟩ := exists_flow_eq_card_of_isEdgeOrientation hmax hF hσ
  obtain ⟨k, P, hk, hpath, _, hdisj⟩ :=
    f.exists_paths_card_eq_val (fun _ _ e ↦ f.le_upper e)
  obtain rfl : k = F.card := Int.ofNat.inj (hk.trans hfval)
  exact ⟨P, hpath, hdisj⟩

/-- **Cut-edge weight modification.** Given a maximum cut `(S, T)` of a finite simple graph `G` and
a same-side orientation `σ` of a subset of `E(S) ∪ E(T)`, there exists a symmetric edge labeling
`δ : G.EdgeLabeling ℤ` taking values in `{-1, 0, 1}`, vanishing on all same-side edges in
`E(S) ∪ E(T)`, such that every `v ∈ S` has `δ`-weighted degree `deg⁺_σ(v) - deg⁻_σ(v)` and every
`v ∈ T` has `δ`-weighted degree `deg⁻_σ(v) - deg⁺_σ(v)`. -/
theorem exists_cutModification [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} (hmax : G.IsMaxCut S T) {σ : Finset (V × V)}
    (hσ : IsSameSideOrientation G S T σ) :
    ∃ δ : G.EdgeLabeling ℤ,
      (∀ e : G.edgeSet, -1 ≤ δ e ∧ δ e ≤ 1) ∧
      (∀ u v (h : G.Adj u v), (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T) → δ.get u v h = 0) ∧
      (∀ v ∈ S,
        δ.weightedDegree v =
          ((σ.filter fun p ↦ p.1 = v).card : ℤ) - ((σ.filter fun p ↦ p.2 = v).card : ℤ)) ∧
      (∀ v ∈ T,
        δ.weightedDegree v =
          ((σ.filter fun p ↦ p.2 = v).card : ℤ) - ((σ.filter fun p ↦ p.1 = v).card : ℤ)) := by
  obtain ⟨f, hfval⟩ := exists_flow_card_eq hmax hσ
  have hdisj : Disjoint S T := hmax.1.1
  let raw (u v : V) (h : G.Adj u v) : ℤ :=
    if huS : u ∈ S then
      if hvT : v ∈ T then
        f.toFun (.cutArc h (Or.inl ⟨huS, hvT⟩)) - f.toFun (.cutArc h.symm (Or.inr ⟨hvT, huS⟩))
      else 0
    else if huT : u ∈ T then
      if hvS : v ∈ S then
        f.toFun (.cutArc h.symm (Or.inl ⟨hvS, huT⟩)) - f.toFun (.cutArc h (Or.inr ⟨huT, hvS⟩))
      else 0
    else 0
  have hraw_symm : ∀ u v (h : G.Adj u v), raw v u h.symm = raw u v h := by
    intro u v h
    by_cases huS : u ∈ S
    · have huT : u ∉ T := Finset.disjoint_left.mp hdisj huS
      by_cases hvT : v ∈ T
      · have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hvT
        simp only [raw, huS, hvT, hvS, ↓reduceDIte]
      · by_cases hvS : v ∈ S <;> simp only [raw, huS, huT, hvT, hvS, ↓reduceDIte]
    · by_cases huT : u ∈ T
      · by_cases hvS : v ∈ S
        · have hvT : v ∉ T := Finset.disjoint_left.mp hdisj hvS
          simp only [raw, huS, huT, hvS, ↓reduceDIte]
        · by_cases hvT : v ∈ T <;> simp only [raw, huS, huT, hvS, hvT, ↓reduceDIte]
      · by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;>
          simp only [raw, huS, huT, hvS, hvT, ↓reduceDIte]
  let δ : G.EdgeLabeling ℤ := SimpleGraph.EdgeLabeling.mk raw hraw_symm
  refine ⟨δ, ?_, ?_, ?_, ?_⟩
  · intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change -1 ≤ raw u v he ∧ raw u v he ≤ 1
      dsimp only [raw]
      split_ifs with huS hvT huT hvS
      · have h1 : 0 ≤ f.toFun (.cutArc he (Or.inl ⟨huS, hvT⟩)) := f.nonneg _
        have h2 : f.toFun (.cutArc he (Or.inl ⟨huS, hvT⟩)) ≤ 1 := f.le_upper _
        have h3 : 0 ≤ f.toFun (.cutArc he.symm (Or.inr ⟨hvT, huS⟩)) := f.nonneg _
        have h4 : f.toFun (.cutArc he.symm (Or.inr ⟨hvT, huS⟩)) ≤ 1 := f.le_upper _
        omega
      · omega
      · have h1 : 0 ≤ f.toFun (.cutArc he.symm (Or.inl ⟨hvS, huT⟩)) := f.nonneg _
        have h2 : f.toFun (.cutArc he.symm (Or.inl ⟨hvS, huT⟩)) ≤ 1 := f.le_upper _
        have h3 : 0 ≤ f.toFun (.cutArc he (Or.inr ⟨huT, hvS⟩)) := f.nonneg _
        have h4 : f.toFun (.cutArc he (Or.inr ⟨huT, hvS⟩)) ≤ 1 := f.le_upper _
        omega
      · omega
      · omega
  · intro u v h hsame
    change raw u v h = 0
    rcases hsame with ⟨huS, hvS⟩ | ⟨huT, hvT⟩
    · have hvT : v ∉ T := Finset.disjoint_left.mp hdisj hvS
      simp only [raw, huS, hvT, ↓reduceDIte]
    · have huS : u ∉ S := Finset.disjoint_right.mp hdisj huT
      have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hvT
      simp only [raw, huS, huT, hvS, ↓reduceDIte]
  · intro v hvS
    have hvT : v ∉ T := Finset.disjoint_left.mp hdisj hvS
    have hterm : ∀ w ∈ (G.neighborFinset v).attach,
        δ.get v w.1 ((G.mem_neighborFinset v w.1).mp w.2) =
          (∑ e : FlowArc G S T σ (.vert v) (.vert w.1), f.toFun e) -
            (∑ e : FlowArc G S T σ (.vert w.1) (.vert v), f.toFun e) := by
      intro w _
      have hadj : G.Adj v w.1 := (G.mem_neighborFinset v w.1).mp w.2
      rw [sum_flowArc_vert_vert, sum_flowArc_vert_vert]
      change raw v w.1 hadj = _
      by_cases hwT : w.1 ∈ T
      · simp only [raw, hvS, hwT, hadj, hadj.symm, true_and, true_or, or_true, ↓reduceDIte]
      · simp only [raw, hvS, hvT, hwT, and_false, false_and, or_self, ↓reduceDIte, sub_self]
    rw [EdgeLabeling.weightedDegree_def, Finset.sum_congr rfl hterm,
      Finset.sum_attach (G.neighborFinset v)
        (fun w ↦ (∑ e : FlowArc G S T σ (.vert v) (.vert w), f.toFun e) -
          (∑ e : FlowArc G S T σ (.vert w) (.vert v), f.toFun e))]
    have hzero : ∀ w : V, w ∉ G.neighborFinset v →
        (∑ e : FlowArc G S T σ (.vert v) (.vert w), f.toFun e) -
          (∑ e : FlowArc G S T σ (.vert w) (.vert v), f.toFun e) = 0 := by
      intro w hw
      have hna : ¬ G.Adj v w := by simpa [G.mem_neighborFinset] using hw
      have hna' : ¬ G.Adj w v := fun h ↦ hna h.symm
      rw [sum_flowArc_vert_vert, sum_flowArc_vert_vert]
      simp [hna, hna']
    rw [Finset.sum_subset (Finset.subset_univ _) (fun w _ hw ↦ hzero w hw),
      Finset.sum_sub_distrib, flow_vert_balance f hfval v]
  · intro v hvT
    have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hvT
    have hterm : ∀ w ∈ (G.neighborFinset v).attach,
        δ.get v w.1 ((G.mem_neighborFinset v w.1).mp w.2) =
          (∑ e : FlowArc G S T σ (.vert w.1) (.vert v), f.toFun e) -
            (∑ e : FlowArc G S T σ (.vert v) (.vert w.1), f.toFun e) := by
      intro w _
      have hadj : G.Adj v w.1 := (G.mem_neighborFinset v w.1).mp w.2
      rw [sum_flowArc_vert_vert, sum_flowArc_vert_vert]
      change raw v w.1 hadj = _
      by_cases hwS : w.1 ∈ S
      · simp only [raw, hvS, hvT, hwS, hadj, hadj.symm, true_and, true_or, or_true, ↓reduceDIte]
      · simp only [raw, hvS, hvT, hwS, and_false, false_and, or_self, ↓reduceDIte, sub_self]
    rw [EdgeLabeling.weightedDegree_def, Finset.sum_congr rfl hterm,
      Finset.sum_attach (G.neighborFinset v)
        (fun w ↦ (∑ e : FlowArc G S T σ (.vert w) (.vert v), f.toFun e) -
          (∑ e : FlowArc G S T σ (.vert v) (.vert w), f.toFun e))]
    have hzero : ∀ w : V, w ∉ G.neighborFinset v →
        (∑ e : FlowArc G S T σ (.vert w) (.vert v), f.toFun e) -
          (∑ e : FlowArc G S T σ (.vert v) (.vert w), f.toFun e) = 0 := by
      intro w hw
      have hna : ¬ G.Adj v w := by simpa [G.mem_neighborFinset] using hw
      have hna' : ¬ G.Adj w v := fun h ↦ hna h.symm
      rw [sum_flowArc_vert_vert, sum_flowArc_vert_vert]
      simp [hna, hna']
    rw [Finset.sum_subset (Finset.subset_univ _) (fun w _ hw ↦ hzero w hw),
      Finset.sum_sub_distrib]
    have hbal := flow_vert_balance f hfval v
    omega

end MainResults

/-! ### 5. Concrete Intended-Domain Witness -/

section Witness

private lemma isMaxCut_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).IsMaxCut {0, 2} {1, 3, 4} := by
  have hnbip : ¬ (SimpleGraph.cycleGraph 5).IsBipartite := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by decide)
    have h12 : c 1 ≠ c 2 := c.valid (by decide)
    have h23 : c 2 ≠ c 3 := c.valid (by decide)
    have h34 : c 3 ≠ c 4 := c.valid (by decide)
    have h40 : c 4 ≠ c 0 := c.valid (by decide)
    have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt
    have := (c 3).isLt; have := (c 4).isLt
    omega
  have hbd_ne : (SimpleGraph.cycleGraph 5).bipartiteDist ≠ 0 :=
    mt (SimpleGraph.cycleGraph 5).bipartiteDist_eq_zero_iff_isBipartite.mp hnbip
  have hcards : (SimpleGraph.cycleGraph 5).edgeFinset.card = 5 := by
    have hdeg : ∑ v : Fin 5, (SimpleGraph.cycleGraph 5).degree v = 10 := by
      simp [SimpleGraph.cycleGraph_degree_three_le]
    have hhand := (SimpleGraph.cycleGraph 5).sum_degrees_eq_twice_card_edges
    omega
  have hmax_le : (SimpleGraph.cycleGraph 5).maxCutSize ≤ 4 := by
    have hsum := (SimpleGraph.cycleGraph 5).bipartiteDist_add_maxCutSize
    omega
  have hbip : IsBipartition ({0, 2} : Finset (Fin 5)) {1, 3, 4} := by decide
  have hcut : (SimpleGraph.cycleGraph 5).cutEdgeCount {0, 2} {1, 3, 4} = 4 := by decide
  rw [SimpleGraph.isMaxCut_iff_cutEdgeCount_eq_maxCutSize]
  exact ⟨hbip, le_antisymm ((SimpleGraph.cycleGraph 5).cutEdgeCount_le_maxCutSize hbip) (by omega)⟩

/-- Concrete non-degenerate witness on the sparse 5-cycle `SimpleGraph.cycleGraph 5`:
the bipartition `S = {0, 2}`, `T = {1, 3, 4}` is a maximum cut of size `4`, the nonempty
same-side edge set `F = {s(3, 4)}` lies inside `E(T)` with orientation `σ = {(3, 4)}`, and the
resulting auxiliary network admits an integer unit-capacity `s`–`t` flow of value `1`. -/
theorem exists_flow_cycleGraph_five :
    let G := SimpleGraph.cycleGraph 5
    let S : Finset (Fin 5) := {0, 2}
    let T : Finset (Fin 5) := {1, 3, 4}
    let F : Finset (Sym2 (Fin 5)) := {s(3, 4)}
    let σ : Finset (Fin 5 × Fin 5) := {(3, 4)}
    G ≠ ⊥ ∧ G ≠ ⊤ ∧
    G.IsMaxCut S T ∧
    G.cutEdgeCount S T = 4 ∧
    (∀ e ∈ F, e ∈ G.edgeSet ∧ ((∀ v ∈ e, v ∈ S) ∨ (∀ v ∈ e, v ∈ T))) ∧
    IsEdgeOrientation F σ ∧
    0 < F.card ∧
    ∃ f : TauCeti.Flow (1 : TauCeti.Assignment (FlowArc G S T σ) ℤ) .source .sink,
      f.val = 1 := by
  intro G S T F σ
  have hne_bot : G ≠ ⊥ := by
    intro h
    have hadj : G.Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  have hne_top : G ≠ ⊤ := SimpleGraph.cycleGraph_eq_top_iff.not.mpr (by omega)
  have hmax : G.IsMaxCut S T := isMaxCut_cycleGraph_five
  have hcut : G.cutEdgeCount S T = 4 := by decide
  have hF : ∀ e ∈ F, e ∈ G.edgeSet ∧ ((∀ v ∈ e, v ∈ S) ∨ (∀ v ∈ e, v ∈ T)) := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    refine ⟨by decide, Or.inr fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide
  have hσ : IsEdgeOrientation F σ := by
    rw [isEdgeOrientation_iff]
    exact ⟨fun p hp ↦ by rw [Finset.mem_singleton.mp hp]; decide,
      fun e he ↦ ⟨(3, 4), Finset.mem_singleton_self _, (Finset.mem_singleton.mp he).symm⟩⟩
  have hpos : 0 < F.card := by simp [F]
  obtain ⟨f, hf⟩ := exists_flow_eq_card_of_isEdgeOrientation hmax hF hσ
  have hcard : F.card = 1 := by simp [F]
  rw [hcard] at hf
  exact ⟨hne_bot, hne_top, hmax, hcut, hF, hσ, hpos, f, by simpa using hf⟩

end Witness

end Papers.arxiv_2202_02788.FourEdgeWeighting
