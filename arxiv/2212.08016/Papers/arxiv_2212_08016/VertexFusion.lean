module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Lebedeva, Anton Petrunin, "Graph
   comparison meets Alexandrov", arXiv:2212.08016, https://arxiv.org/abs/2212.08016, DOI:
   https://doi.org/10.1134/S0037446623030102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Adjacent Vertex Fusion and Graph Reductions (`arXiv:2212.08016`)

This module formalizes the adjacent vertex fusion operation, the multi-step vertex fusion relation
`Δ ≺ Γ`, the induced-subgraph reduction for connected finite graphs, and the concrete reductions to
the four-cycle `cycleGraph 4` (`C₄`) and tripod `starGraph (0 : Fin 4)` (`T₃`) from Nina Lebedeva
and Anton Petrunin, *Graph comparison meets Alexandrov* (`arXiv:2212.08016v2`,
`graph-alexandrov-en.tex`, lines 208–242 and 303–312).

## Main declarations

* `Papers.arxiv_2212_08016.IsValidFusionPred`: valid neighborhood predicates `S` on the
  remaining vertices when
  fusing `v₁` and `v₂` (`graph-alexandrov-en.tex`, lines 208–214), together with standard choices
  `isValidFusionPred_left`, `isValidFusionPred_right`, `isValidFusionPred_or`, and
  `isValidFusionPred_and`.
* `Papers.arxiv_2212_08016.fuseVertices`: one-step vertex fusion on
  `Option {u : V // u ≠ v₁ ∧ u ≠ v₂}` (`none` as the fused vertex, `some u` as each remaining
  vertex), with `Papers.arxiv_2212_08016.Iso.fusePred` and
  `Papers.arxiv_2212_08016.Iso.fuseVertices` transporting fusion
  along graph isomorphisms.
* `Papers.arxiv_2212_08016.FusesChain` and `Papers.arxiv_2212_08016.VertexFusesTo`:
  same-universe adjacent fusion chains
  and the universe-polymorphic multi-step relation `H ≺ G` (`graph-alexandrov-en.tex`, line 225),
  with reflexivity, isomorphism invariance, single-step fusion, and transitivity.
* `Papers.arxiv_2212_08016.vertexFusesTo_induce_of_connected`: every nonempty induced subgraph
  of a connected
  finite graph `G` satisfies `(VertexFusesTo (G.induce s)) G` (`graph-alexandrov-en.tex`, line 229).
* `Papers.arxiv_2212_08016.vertexFusesTo_cycleGraph_four` and
  `Papers.arxiv_2212_08016.vertexFusesTo_cycleGraph_four_of_induce`: reduction of `cycleGraph
  k` (`4 ≤ k`) and
  induced `k`-cycles in connected finite graphs to `cycleGraph 4`.
* `Papers.arxiv_2212_08016.vertexFusesTo_starGraph_of_connected_touching`: contraction of a
  nonempty connected
  vertex subset `B` touching three pairwise distinct, pairwise non-adjacent outside vertices to the
  tripod `starGraph (0 : Fin 4)`.
* `Papers.arxiv_2212_08016.fanGraph5`,
  `Papers.arxiv_2212_08016.vertexFusesTo_starGraph_fanGraph5`, and
  `Papers.arxiv_2212_08016.vertexFusesTo_starGraph_of_induce_fanGraph5`: the 5-vertex fan
  graph (`pic-26`,
  `graph-alexandrov-en.tex`, lines 310–311) and its fusion to `starGraph (0 : Fin 4)`.

## Source correspondence

* Vertex fusion definition (`Γ'` from `Γ`) — `graph-alexandrov-en.tex`, lines 208–215:
  `Papers.arxiv_2212_08016.IsValidFusionPred`, `Papers.arxiv_2212_08016.fuseVertices`.
* Multi-step vertex fusion relation `Δ ≺ Γ` — `graph-alexandrov-en.tex`, lines 224–225:
  `Papers.arxiv_2212_08016.FusesChain`, `Papers.arxiv_2212_08016.VertexFusesTo`.
* Induced-subgraph observation (`Δ ≺ Γ` for connected finite `Γ`) — `graph-alexandrov-en.tex`,
  line 229: `Papers.arxiv_2212_08016.vertexFusesTo_induce_of_connected`.
* Cycle and three-path reductions (`C₄ ≺ Δ`, `T₃ ≺ Δ`) — `graph-alexandrov-en.tex`, lines 277–280:
  `Papers.arxiv_2212_08016.vertexFusesTo_cycleGraph_four`,
  `Papers.arxiv_2212_08016.vertexFusesTo_cycleGraph_four_of_induce`,
  `Papers.arxiv_2212_08016.vertexFusesTo_starGraph_of_connected_touching`.
* Five-vertex fan graph reduction (`pic-26`) — `graph-alexandrov-en.tex`, lines 303–312:
  `Papers.arxiv_2212_08016.fanGraph5`,
  `Papers.arxiv_2212_08016.vertexFusesTo_starGraph_fanGraph5`,
  `Papers.arxiv_2212_08016.vertexFusesTo_starGraph_of_induce_fanGraph5`.

## Formalization Notes

* In `graph-alexandrov-en.tex` (lines 208–225), the prose description of vertex fusion omits the
  requirement that the two fused vertices `v₁` and `v₂` be adjacent (`G.Adj v₁ v₂`). As documented
  in `README.md#formalization-notes`, adjacency `G.Adj v₁ v₂` is needed in the Claim (lines 217–222)
  so that setting
  `v₁ = v₂` in the metric space forces the model points in Hilbert space to coincide (`|ṽ₁ - ṽ₂| ≤
  |v₁ - v₂| = 0`), and every vertex fusion performed in the paper (the connected finite
  induced-subgraph observation, cycle contractions, three-path contractions, the fan graph `pic-26`,
  and the multipath reductions `pic-30`) fuses adjacent vertices. Accordingly, `FusesChain.step` and
  `VertexFusesTo.of_fuseVertices` require `G.Adj v₁ v₂`.
-/

public section

universe u v

namespace Papers.arxiv_2212_08016

open SimpleGraph

/-! ### Section 1: One-Step Adjacent Vertex Fusion -/

section OneStepFusion

variable {V : Type*}

/-- A predicate `S` on the vertices distinct from `v₁` and `v₂` is a valid vertex-fusion
neighborhood predicate in `G` if every common neighbor of `v₁` and `v₂` satisfies `S`, and no
common non-neighbor of `v₁` and `v₂` satisfies `S`. -/
def IsValidFusionPred (G : SimpleGraph V) (v₁ v₂ : V)
    (S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop) : Prop :=
  ∀ u, (G.Adj u.1 v₁ ∧ G.Adj u.1 v₂ → S u) ∧ (¬ G.Adj u.1 v₁ ∧ ¬ G.Adj u.1 v₂ → ¬ S u)

/-- Definitional unfolding of `Papers.arxiv_2212_08016.IsValidFusionPred`. -/
theorem isValidFusionPred_def (G : SimpleGraph V) (v₁ v₂ : V)
    (S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop) :
    (IsValidFusionPred G) v₁ v₂ S =
      ∀ u, (G.Adj u.1 v₁ ∧ G.Adj u.1 v₂ → S u) ∧ (¬ G.Adj u.1 v₁ ∧ ¬ G.Adj u.1 v₂ → ¬ S u) := by
  rfl

@[simp, grind =]
theorem isValidFusionPred_iff {G : SimpleGraph V} {v₁ v₂ : V}
    {S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop} :
    (IsValidFusionPred G) v₁ v₂ S ↔
      ∀ u, (G.Adj u.1 v₁ ∧ G.Adj u.1 v₂ → S u) ∧ (¬ G.Adj u.1 v₁ ∧ ¬ G.Adj u.1 v₂ → ¬ S u) := by
  rfl

/-- Inheriting adjacency solely from `v₁` yields a valid vertex-fusion predicate. -/
theorem isValidFusionPred_left (G : SimpleGraph V) (v₁ v₂ : V) :
    (IsValidFusionPred G) v₁ v₂ (fun u ↦ G.Adj u.1 v₁) :=
  fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ h.1⟩

/-- Inheriting adjacency solely from `v₂` yields a valid vertex-fusion predicate. -/
theorem isValidFusionPred_right (G : SimpleGraph V) (v₁ v₂ : V) :
    (IsValidFusionPred G) v₁ v₂ (fun u ↦ G.Adj u.1 v₂) :=
  fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ h.2⟩

/-- Edge contraction (taking the union of neighborhoods of `v₁` and `v₂`) yields a valid
vertex-fusion predicate. -/
theorem isValidFusionPred_or (G : SimpleGraph V) (v₁ v₂ : V) :
    (IsValidFusionPred G) v₁ v₂ (fun u ↦ G.Adj u.1 v₁ ∨ G.Adj u.1 v₂) :=
  fun _ ↦ ⟨fun h ↦ Or.inl h.1, fun h h' ↦ h'.elim h.1 h.2⟩

/-- Taking the intersection of neighborhoods of `v₁` and `v₂` yields a valid vertex-fusion
predicate. -/
theorem isValidFusionPred_and (G : SimpleGraph V) (v₁ v₂ : V) :
    (IsValidFusionPred G) v₁ v₂ (fun u ↦ G.Adj u.1 v₁ ∧ G.Adj u.1 v₂) :=
  fun _ ↦ ⟨id, fun h h' ↦ h.1 h'.1⟩

/-- One-step vertex fusion of `v₁` and `v₂` in `G` with neighborhood choice `S` on the remaining
vertices `{u : V // u ≠ v₁ ∧ u ≠ v₂}`: `none` is the new fused vertex and `some u` is each
remaining vertex `u`. -/
def fuseVertices (G : SimpleGraph V) (v₁ v₂ : V) (S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop) :
    SimpleGraph (Option {u : V // u ≠ v₁ ∧ u ≠ v₂}) where
  Adj x y :=
    match x, y with
    | none, none => False
    | some u, none => S u
    | none, some u => S u
    | some u₁, some u₂ => G.Adj u₁.1 u₂.1
  symm.symm x y := by cases x <;> cases y <;> simp [adj_comm]
  loopless.irrefl x := by cases x <;> simp

/-- Definitional unfolding of adjacency in `Papers.arxiv_2212_08016.fuseVertices`. -/
theorem fuseVertices_def (G : SimpleGraph V) (v₁ v₂ : V)
    (S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop) :
    ((fuseVertices G) v₁ v₂ S).Adj =
      fun x y ↦
        match x, y with
        | none, none => False
        | some u, none => S u
        | none, some u => S u
        | some u₁, some u₂ => G.Adj u₁.1 u₂.1 := by
  rfl

/-- Self-adjacency at the fused vertex `none` is false. -/
@[grind =]
theorem fuseVertices_adj_none_none {G : SimpleGraph V} {v₁ v₂ : V}
    {S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop} :
    ((fuseVertices G) v₁ v₂ S).Adj none none ↔ False := by
  rfl

@[simp, grind =]
theorem fuseVertices_adj_some_none {G : SimpleGraph V} {v₁ v₂ : V}
    {S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop} {u : {u : V // u ≠ v₁ ∧ u ≠ v₂}} :
    ((fuseVertices G) v₁ v₂ S).Adj (some u) none ↔ S u := by
  rfl

@[simp, grind =]
theorem fuseVertices_adj_none_some {G : SimpleGraph V} {v₁ v₂ : V}
    {S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop} {u : {u : V // u ≠ v₁ ∧ u ≠ v₂}} :
    ((fuseVertices G) v₁ v₂ S).Adj none (some u) ↔ S u := by
  rfl

@[simp, grind =]
theorem fuseVertices_adj_some_some {G : SimpleGraph V} {v₁ v₂ : V}
    {S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop} {u₁ u₂ : {u : V // u ≠ v₁ ∧ u ≠ v₂}} :
    ((fuseVertices G) v₁ v₂ S).Adj (some u₁) (some u₂) ↔ G.Adj u₁.1 u₂.1 := by
  rfl

/-- Decidability of adjacency in `(fuseVertices G) v₁ v₂ S` when `G.Adj` and `S` are decidable. -/
instance instDecidableRelFuseVerticesAdj (G : SimpleGraph V) (v₁ v₂ : V)
    (S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop) [DecidableRel G.Adj] [DecidablePred S] :
    DecidableRel ((fuseVertices G) v₁ v₂ S).Adj
  | none, none => decidable_of_iff False fuseVertices_adj_none_none.symm
  | some u, none => decidable_of_iff (S u) fuseVertices_adj_some_none.symm
  | none, some u => decidable_of_iff (S u) fuseVertices_adj_none_some.symm
  | some u₁, some u₂ => decidable_of_iff (G.Adj u₁.1 u₂.1) fuseVertices_adj_some_some.symm

end OneStepFusion

namespace Iso

section FuseVertices

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Transport a vertex-fusion neighborhood predicate along a graph isomorphism `e : G₁ ≃g G₂`. -/
def fusePred (e : G₁ ≃g G₂) (v₁ v₂ : V₁) (S : {u : V₁ // u ≠ v₁ ∧ u ≠ v₂} → Prop) :
    {u : V₂ // u ≠ e v₁ ∧ u ≠ e v₂} → Prop :=
  fun u ↦ S ⟨e.symm u.1,
    fun h ↦ u.2.1 (by simpa using congrArg e h),
    fun h ↦ u.2.2 (by simpa using congrArg e h)⟩

/-- Definitional unfolding of `Papers.arxiv_2212_08016.Iso.fusePred`. -/
theorem fusePred_def (e : G₁ ≃g G₂) (v₁ v₂ : V₁) (S : {u : V₁ // u ≠ v₁ ∧ u ≠ v₂} → Prop) :
    (Iso.fusePred e) v₁ v₂ S =
      fun u ↦ S ⟨e.symm u.1,
        fun h ↦ u.2.1 (by simpa using congrArg e h),
        fun h ↦ u.2.2 (by simpa using congrArg e h)⟩ := by
  rfl

@[simp, grind =]
theorem fusePred_apply (e : G₁ ≃g G₂) (v₁ v₂ : V₁) (S : {u : V₁ // u ≠ v₁ ∧ u ≠ v₂} → Prop)
    (u : {u : V₂ // u ≠ e v₁ ∧ u ≠ e v₂}) :
    (Iso.fusePred e) v₁ v₂ S u ↔
      S ⟨e.symm u.1,
        fun h ↦ u.2.1 (by simpa using congrArg e h),
        fun h ↦ u.2.2 (by simpa using congrArg e h)⟩ := by
  rfl

/-- Validity of a transported vertex-fusion predicate is equivalent to validity of the original. -/
theorem isValidFusionPred_fusePred (e : G₁ ≃g G₂) (v₁ v₂ : V₁)
    (S : {u : V₁ // u ≠ v₁ ∧ u ≠ v₂} → Prop) :
    (IsValidFusionPred G₂) (e v₁) (e v₂) ((Iso.fusePred e) v₁ v₂ S) ↔
      (IsValidFusionPred G₁) v₁ v₂ S := by
  constructor
  · intro h u
    have hu := h ⟨e u.1, e.injective.ne u.2.1, e.injective.ne u.2.2⟩
    simpa [fusePred_apply, e.map_adj_iff] using hu
  · intro h u
    have hu := h ⟨e.symm u.1,
      fun h₁ ↦ u.2.1 (by simpa using congrArg e h₁),
      fun h₂ ↦ u.2.2 (by simpa using congrArg e h₂)⟩
    have h₁ : G₂.Adj u.1 (e v₁) ↔ G₁.Adj (e.symm u.1) v₁ := by
      rw [← e.map_adj_iff, RelIso.apply_symm_apply]
    have h₂ : G₂.Adj u.1 (e v₂) ↔ G₁.Adj (e.symm u.1) v₂ := by
      rw [← e.map_adj_iff, RelIso.apply_symm_apply]
    simpa [fusePred_apply, h₁, h₂] using hu

/-- Transport `Papers.arxiv_2212_08016.fuseVertices` along a graph isomorphism `e : G₁ ≃g
G₂`. -/
def fuseVertices (e : G₁ ≃g G₂) (v₁ v₂ : V₁) (S : {u : V₁ // u ≠ v₁ ∧ u ≠ v₂} → Prop) :
    (fuseVertices G₁) v₁ v₂ S ≃g (fuseVertices G₂) (e v₁) (e v₂) ((Iso.fusePred e) v₁ v₂ S) where
  toFun
    | none => none
    | some u => some ⟨e u.1, e.injective.ne u.2.1, e.injective.ne u.2.2⟩
  invFun
    | none => none
    | some u => some ⟨e.symm u.1,
        fun h ↦ u.2.1 (by simpa using congrArg e h),
        fun h ↦ u.2.2 (by simpa using congrArg e h)⟩
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [e.map_adj_iff]

@[simp]
theorem fuseVertices_none (e : G₁ ≃g G₂) (v₁ v₂ : V₁)
    (S : {u : V₁ // u ≠ v₁ ∧ u ≠ v₂} → Prop) :
    (fuseVertices e) v₁ v₂ S none = none := by
  rfl

@[simp]
theorem fuseVertices_some (e : G₁ ≃g G₂) (v₁ v₂ : V₁)
    (S : {u : V₁ // u ≠ v₁ ∧ u ≠ v₂} → Prop) (u : {u : V₁ // u ≠ v₁ ∧ u ≠ v₂}) :
    (fuseVertices e) v₁ v₂ S (some u) =
      some ⟨e u.1, e.injective.ne u.2.1, e.injective.ne u.2.2⟩ := by
  rfl

@[simp]
theorem fuseVertices_symm_none (e : G₁ ≃g G₂) (v₁ v₂ : V₁)
    (S : {u : V₁ // u ≠ v₁ ∧ u ≠ v₂} → Prop) :
    ((fuseVertices e) v₁ v₂ S).symm none = none := by
  rfl

@[simp]
theorem fuseVertices_symm_some (e : G₁ ≃g G₂) (v₁ v₂ : V₁)
    (S : {u : V₁ // u ≠ v₁ ∧ u ≠ v₂} → Prop) (u : {u : V₂ // u ≠ e v₁ ∧ u ≠ e v₂}) :
    ((fuseVertices e) v₁ v₂ S).symm (some u) =
      some ⟨e.symm u.1,
        fun h ↦ u.2.1 (by simpa using congrArg e h),
        fun h ↦ u.2.2 (by simpa using congrArg e h)⟩ := by
  rfl

end FuseVertices

end Iso

/-! ### Section 2: Multi-Step Vertex Fusion Relation (`VertexFusesTo`) -/

/-- Same-universe multi-step adjacent vertex fusion chain from `G₂` down to `G₁`. -/
inductive FusesChain : {A B : Type u} → SimpleGraph A → SimpleGraph B → Prop
  | refl {A : Type u} (G : SimpleGraph A) : FusesChain G G
  | step {A B : Type u} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
      {v₁ v₂ : B} (hadj : G₂.Adj v₁ v₂)
      {S : {u : B // u ≠ v₁ ∧ u ≠ v₂} → Prop} (hS : (IsValidFusionPred G₂) v₁ v₂ S)
      (hrest : FusesChain G₁ ((fuseVertices G₂) v₁ v₂ S)) :
      FusesChain G₁ G₂

/-- Multi-step adjacent vertex fusion relation `H ≺ G`: `H` is isomorphic to a graph obtained from
`G` by zero or more adjacent vertex fusions. -/
def VertexFusesTo {W : Type*} {V : Type u} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (A : Type u) (G' : SimpleGraph A), Nonempty (H ≃g G') ∧ FusesChain G' G

/-- Definitional unfolding of `Papers.arxiv_2212_08016.VertexFusesTo`. -/
theorem vertexFusesTo_def {W : Type*} {V : Type u} (H : SimpleGraph W) (G : SimpleGraph V) :
    (VertexFusesTo H) G =
      ∃ (A : Type u) (G' : SimpleGraph A), Nonempty (H ≃g G') ∧ FusesChain G' G := by
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2212_08016.VertexFusesTo`. -/
theorem vertexFusesTo_iff {W : Type*} {V : Type u} {H : SimpleGraph W} {G : SimpleGraph V} :
    (VertexFusesTo H) G ↔
      ∃ (A : Type u) (G' : SimpleGraph A), Nonempty (H ≃g G') ∧ FusesChain G' G := by
  rfl

/-- Transitivity of same-universe adjacent vertex fusion chains. -/
theorem FusesChain.trans {A B C : Type u} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    {G₃ : SimpleGraph C} (h₁₂ : FusesChain G₁ G₂) (h₂₃ : FusesChain G₂ G₃) :
    FusesChain G₁ G₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | step hadj hS _ ih => exact .step hadj hS (ih h₁₂)

/-- Transport a `FusesChain` along a graph isomorphism across arbitrary universes. -/
theorem FusesChain.transport_iso {U W : Type v} {A : Type u}
    {K : SimpleGraph U} {H₂ : SimpleGraph W} {G' : SimpleGraph A}
    (hc : FusesChain K H₂) (he : Nonempty (H₂ ≃g G')) :
    ∃ (A₀ : Type u) (K' : SimpleGraph A₀), Nonempty (K ≃g K') ∧ FusesChain K' G' := by
  induction hc generalizing A G' with
  | refl => exact ⟨A, G', he, .refl G'⟩
  | step hadj hS _ ih =>
    obtain ⟨e⟩ := he
    obtain ⟨A₀, K', hK', hchain⟩ := ih ⟨(Iso.fuseVertices e) _ _ _⟩
    exact ⟨A₀, K', hK', .step (e.map_adj_iff.mpr hadj)
      (((Iso.isValidFusionPred_fusePred e) _ _ _).mpr hS) hchain⟩

/-- Every graph fuses to itself in zero steps. -/
theorem VertexFusesTo.refl {V : Type*} (G : SimpleGraph V) : (VertexFusesTo G) G :=
  ⟨V, G, ⟨Iso.refl⟩, .refl G⟩

/-- Isomorphic graphs satisfy `VertexFusesTo`. -/
theorem VertexFusesTo.of_iso {W : Type*} {V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) : (VertexFusesTo H) G :=
  ⟨V, G, ⟨e⟩, .refl G⟩

/-- One-step adjacent vertex fusion satisfies `VertexFusesTo`. -/
theorem VertexFusesTo.of_fuseVertices {V : Type*} {G : SimpleGraph V} {v₁ v₂ : V}
    (hadj : G.Adj v₁ v₂) {S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop}
    (hS : (IsValidFusionPred G) v₁ v₂ S) :
    (VertexFusesTo ((fuseVertices G) v₁ v₂ S)) G :=
  ⟨Option {u : V // u ≠ v₁ ∧ u ≠ v₂}, (fuseVertices G) v₁ v₂ S, ⟨Iso.refl⟩, .step hadj hS (.refl _)⟩

/-- Transitivity of `Papers.arxiv_2212_08016.VertexFusesTo` across arbitrary vertex
universes. -/
theorem VertexFusesTo.trans {U : Type*} {W : Type*} {V : Type*}
    {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} {H₃ : SimpleGraph V}
    (h₁₂ : (VertexFusesTo H₁) H₂) (h₂₃ : (VertexFusesTo H₂) H₃) :
    (VertexFusesTo H₁) H₃ := by
  obtain ⟨W₀, K, ⟨e₁⟩, hc₁⟩ := h₁₂
  obtain ⟨V₁, G', he₂, hc₂⟩ := h₂₃
  obtain ⟨V₀, K', ⟨eK⟩, hcK⟩ := FusesChain.transport_iso hc₁ he₂
  exact ⟨V₀, K', ⟨eK.comp e₁⟩, hcK.trans hc₂⟩

/-- Left isomorphism invariance of `Papers.arxiv_2212_08016.VertexFusesTo`. -/
theorem Iso.vertexFusesTo_iff_left {W₁ W₂ V : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {G : SimpleGraph V}
    (e : H₁ ≃g H₂) :
    (VertexFusesTo H₁) G ↔ (VertexFusesTo H₂) G :=
  ⟨fun h ↦ (VertexFusesTo.of_iso e.symm).trans h, fun h ↦ (VertexFusesTo.of_iso e).trans h⟩

/-- Right isomorphism invariance of `Papers.arxiv_2212_08016.VertexFusesTo`. -/
theorem Iso.vertexFusesTo_iff_right {W V₁ V₂ : Type*}
    {H : SimpleGraph W} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) :
    (VertexFusesTo H) G₁ ↔ (VertexFusesTo H) G₂ :=
  ⟨fun h ↦ h.trans (.of_iso e), fun h ↦ h.trans (.of_iso e.symm)⟩

/-! ### Section 3: Induced Subgraph Observation -/

private lemma natCard_option {α : Type*} [Finite α] : Nat.card (Option α) = Nat.card α + 1 := by
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} α), Nat.card_sum,
    Nat.card_unique (α := PUnit.{1})]

private lemma exists_adj_mem_not_mem_of_walk {V : Type*} {G : SimpleGraph V} {s : Set V}
    {x y : V} (p : G.Walk x y) (hx : x ∉ s) (hy : y ∈ s) :
    ∃ v₁ v₂ : V, v₁ ∈ s ∧ v₂ ∉ s ∧ G.Adj v₁ v₂ := by
  induction p with
  | nil => exact False.elim (hx hy)
  | @cons u z _ hadj _ ih =>
    by_cases hz : z ∈ s
    · exact ⟨z, u, hz, hx, hadj.symm⟩
    · exact ih hz hy

private def induceSubsetFusePred {V : Type*} (G : SimpleGraph V) (s : Set V) (v₁ v₂ : V) :
    {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop :=
  fun u ↦ (u.1 ∈ s ∧ G.Adj u.1 v₁) ∨ (u.1 ∉ s ∧ (G.Adj u.1 v₁ ∨ G.Adj u.1 v₂))

private lemma isValidFusionPred_induceSubsetFusePred {V : Type*} (G : SimpleGraph V)
    (s : Set V) (v₁ v₂ : V) :
    (IsValidFusionPred G) v₁ v₂ (induceSubsetFusePred G s v₁ v₂) := by
  intro u
  constructor
  · intro h
    by_cases hu : u.1 ∈ s
    · exact Or.inl ⟨hu, h.1⟩
    · exact Or.inr ⟨hu, Or.inl h.1⟩
  · rintro ⟨hn₁, hn₂⟩ (⟨_, h₁⟩ | ⟨_, h₁ | h₂⟩)
    · exact hn₁ h₁
    · exact hn₁ h₁
    · exact hn₂ h₂

private def induceSubsetExtended {V : Type*} (s : Set V) (v₁ v₂ : V) :
    Set (Option {u : V // u ≠ v₁ ∧ u ≠ v₂}) :=
  {w | match w with | none => True | some u => u.1 ∈ s}

private noncomputable def induceSubsetFuseIso {V : Type*} (G : SimpleGraph V) (s : Set V)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ s) (hv₂ : v₂ ∉ s) :
    ((fuseVertices G) v₁ v₂ (induceSubsetFusePred G s v₁ v₂)).induce
        (induceSubsetExtended s v₁ v₂) ≃g G.induce s := by
  classical
  refine
    { toFun := fun w ↦ match w with
        | ⟨none, _⟩ => ⟨v₁, hv₁⟩
        | ⟨some u, hu⟩ => ⟨u.1, hu⟩
      invFun := fun x ↦
        if h : x.1 = v₁ then ⟨none, trivial⟩
        else ⟨some ⟨x.1, h, fun h₂ ↦ hv₂ (h₂ ▸ x.2)⟩, x.2⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · rintro ⟨none | u, hw⟩
    · simp
    · simp [u.2.1]
  · rintro ⟨x, hx⟩
    by_cases h : x = v₁
    · subst h; simp
    · simp [h]
  · rintro ⟨none | u₁, h₁⟩ ⟨none | u₂, h₂⟩
    · simp
    · simp only [Equiv.coe_fn_mk, induce_adj, fuseVertices_adj_none_some,
        induceSubsetFusePred, adj_comm]
      exact ⟨fun h ↦ Or.inl ⟨h₂, h⟩, fun h ↦ h.elim And.right (fun h' ↦ False.elim (h'.1 h₂))⟩
    · simp only [Equiv.coe_fn_mk, induce_adj, fuseVertices_adj_some_none,
        induceSubsetFusePred]
      exact ⟨fun h ↦ Or.inl ⟨h₁, h⟩, fun h ↦ h.elim And.right (fun h' ↦ False.elim (h'.1 h₁))⟩
    · rfl

private lemma reachable_induceSubsetExtended_of_walk {V : Type*} {G : SimpleGraph V}
    {s : Set V} {v₁ v₂ : V} (hv₁ : v₁ ∈ s) {x y : V} (p : G.Walk x y)
    (hx : x ∉ s) (hx₂ : x ≠ v₂) (hy : y ∈ s) :
    ∃ b ∈ induceSubsetExtended s v₁ v₂,
      ((fuseVertices G) v₁ v₂ (induceSubsetFusePred G s v₁ v₂)).Reachable
        (some ⟨x, fun h ↦ hx (h ▸ hv₁), hx₂⟩) b := by
  induction p with
  | nil => exact False.elim (hx hy)
  | @cons u z _ hadj _ ih =>
    by_cases hz₂ : z = v₂
    · subst hz₂
      exact ⟨none, trivial, Adj.reachable (Or.inr ⟨hx, Or.inr hadj⟩)⟩
    · by_cases hz₁ : z = v₁
      · subst hz₁
        exact ⟨none, trivial, Adj.reachable (Or.inr ⟨hx, Or.inl hadj⟩)⟩
      · by_cases hzs : z ∈ s
        · exact ⟨some ⟨z, hz₁, hz₂⟩, hzs, Adj.reachable hadj⟩
        · obtain ⟨b, hb, hreach⟩ := ih hzs hz₂ hy
          have hstep :
              ((fuseVertices G) v₁ v₂ (induceSubsetFusePred G s v₁ v₂)).Adj
                (some ⟨u, fun h ↦ hx (h ▸ hv₁), hx₂⟩) (some ⟨z, hz₁, hz₂⟩) := hadj
          exact ⟨b, hb, hstep.reachable.trans hreach⟩

private lemma natCard_compl_induceSubsetExtended {V : Type*} [Finite V] {s : Set V}
    {v₁ v₂ : V} (hv₁ : v₁ ∈ s) (hv₂ : v₂ ∉ s) :
    Nat.card {x : V // x ∉ s} =
      Nat.card {w : Option {u : V // u ≠ v₁ ∧ u ≠ v₂} // w ∉ induceSubsetExtended s v₁ v₂} + 1 := by
  classical
  let e : Option {w : Option {u : V // u ≠ v₁ ∧ u ≠ v₂} // w ∉ induceSubsetExtended s v₁ v₂} ≃
      {x : V // x ∉ s} :=
    { toFun := fun
        | none => ⟨v₂, hv₂⟩
        | some ⟨none, hn⟩ => False.elim (hn trivial)
        | some ⟨some u, hu⟩ => ⟨u.1, hu⟩
      invFun := fun x ↦
        if h₂ : x.1 = v₂ then none
        else some ⟨some ⟨x.1, fun h₁ ↦ x.2 (h₁ ▸ hv₁), h₂⟩, x.2⟩
      left_inv := fun
        | none => by simp
        | some ⟨none, hn⟩ => False.elim (hn trivial)
        | some ⟨some u, hu⟩ => by simp [u.2.2]
      right_inv := fun ⟨x, _⟩ ↦ by by_cases h₂ : x = v₂ <;> simp [h₂] }
  rw [← Nat.card_congr e, natCard_option]

private lemma vertexFusesTo_induce_of_reachable_aux :
    ∀ (n : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V) (s : Set V),
      (∀ x : V, ∃ a ∈ s, G.Reachable x a) →
      Nat.card {x : V // x ∉ s} = n →
      (VertexFusesTo (G.induce s)) G
  | 0, V, _, G, s, _, hcard => by
    have hall : ∀ x : V, x ∈ s := fun x ↦ by
      by_contra hx
      have hpos : 0 < Nat.card {y : V // y ∉ s} :=
        @Nat.card_pos {y : V // y ∉ s} ⟨⟨x, hx⟩⟩ inferInstance
      omega
    exact VertexFusesTo.of_iso
      { toFun := Subtype.val, invFun := fun x ↦ ⟨x, hall x⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  | n + 1, V, _, G, s, hreach, hcard => by
    obtain ⟨⟨x₀, hx₀⟩⟩ := (Nat.card_ne_zero.mp (by omega : Nat.card {x : V // x ∉ s} ≠ 0)).1
    obtain ⟨a₀, ha₀, ⟨p₀⟩⟩ := hreach x₀
    obtain ⟨v₁, v₂, hv₁, hv₂, hadj⟩ := exists_adj_mem_not_mem_of_walk p₀ hx₀ ha₀
    let S := induceSubsetFusePred G s v₁ v₂
    let G' := (fuseVertices G) v₁ v₂ S
    let s' := induceSubsetExtended s v₁ v₂
    have hreach' : ∀ w : Option {u : V // u ≠ v₁ ∧ u ≠ v₂}, ∃ b ∈ s', G'.Reachable w b := by
      rintro (none | u)
      · exact ⟨none, trivial, .refl _⟩
      · by_cases hu : u.1 ∈ s
        · exact ⟨some u, hu, .refl _⟩
        · obtain ⟨a, ha, ⟨p⟩⟩ := hreach u.1
          exact reachable_induceSubsetExtended_of_walk hv₁ p hu u.2.2 ha
    have hcard' : Nat.card {w // w ∉ s'} = n := by
      have hc := natCard_compl_induceSubsetExtended hv₁ hv₂
      dsimp only [s']; omega
    have hstep := vertexFusesTo_induce_of_reachable_aux n G' s' hreach' hcard'
    exact ((VertexFusesTo.of_iso (induceSubsetFuseIso G s hv₁ hv₂).symm).trans hstep).trans
      (VertexFusesTo.of_fuseVertices hadj (isValidFusionPred_induceSubsetFusePred G s v₁ v₂))

/-- Every nonempty induced subgraph of a connected finite graph `G` is obtained from `G` by
multi-step adjacent vertex fusion (`graph-alexandrov-en.tex`, line 229). -/
theorem vertexFusesTo_induce_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {s : Set V} (hs : s.Nonempty) :
    (VertexFusesTo (G.induce s)) G := by
  obtain ⟨a₀, ha₀⟩ := hs
  exact vertexFusesTo_induce_of_reachable_aux (Nat.card {x : V // x ∉ s}) G s
    (fun x ↦ ⟨a₀, ha₀, hconn x a₀⟩) rfl

/-! ### Section 4: Concrete Fusion Reductions -/

/-! #### 4A. Cycle Reduction -/

private lemma cycleGraph_adj_val {m : ℕ} {a b : Fin (m + 3)} :
    (cycleGraph (m + 3)).Adj a b ↔
      a.val = b.val + 1 ∨ b.val = a.val + 1 ∨
        (a.val = 0 ∧ b.val = m + 2) ∨ (b.val = 0 ∧ a.val = m + 2) := by
  rw [cycleGraph_adj']
  have hsub (x y : Fin (m + 3)) :
      (x - y).val = 1 ↔ x.val = y.val + 1 ∨ (x.val = 0 ∧ y.val = m + 2) := by
    have hx := x.isLt; have hy := y.isLt
    rcases le_or_gt y.val x.val with hle | hlt
    · rw [Fin.sub_val_of_le hle]; omega
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]; omega
  rw [hsub a b, hsub b a]; tauto

private lemma vertexFusesTo_cycleGraph_step (n : ℕ) :
    (VertexFusesTo (cycleGraph (n + 4))) (cycleGraph (n + 5)) := by
  let N := n + 4
  let v₁ : Fin (N + 1) := ⟨0, by omega⟩
  let v₂ : Fin (N + 1) := ⟨N, by omega⟩
  have hadj : (cycleGraph (N + 1)).Adj v₁ v₂ := by
    change (cycleGraph ((n + 2) + 3)).Adj ⟨0, _⟩ ⟨n + 4, _⟩
    rw [cycleGraph_adj_val]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let S : {u : Fin (N + 1) // u ≠ v₁ ∧ u ≠ v₂} → Prop :=
    fun u ↦ (cycleGraph (N + 1)).Adj u.1 v₁ ∨ (cycleGraph (N + 1)).Adj u.1 v₂
  let eEquiv : Fin N ≃ Option {u : Fin (N + 1) // u ≠ v₁ ∧ u ≠ v₂} :=
    { toFun := fun x ↦
        if hx : x.val = 0 then none
        else some ⟨⟨x.val, by omega⟩, fun h ↦ hx (congrArg Fin.val h),
          fun h ↦ by have := congrArg Fin.val h; dsimp [v₂] at this; omega⟩
      invFun := fun
        | none => ⟨0, by omega⟩
        | some u => ⟨u.1.val, by
            have hu := u.1.isLt; have : u.1.val ≠ N := fun h ↦ u.2.2 (Fin.ext h); omega⟩
      left_inv := fun x ↦ by by_cases hx : x.val = 0 <;> simp [hx, Fin.ext_iff]
      right_inv := fun
        | none => by simp
        | some u => by simp [show u.1.val ≠ 0 from fun h ↦ u.2.1 (Fin.ext h)] }
  have hiso : cycleGraph N ≃g (fuseVertices (cycleGraph (N + 1))) v₁ v₂ S :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {x y} ↦ by
        have hx := x.isLt; have hy := y.isLt
        dsimp only [RelIso.coe_fn_mk, eEquiv, Equiv.coe_fn_mk]
        by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
        · simp only [hx0, hy0, ↓reduceDIte, fuseVertices_adj_none_none, false_iff]
          obtain rfl : x = y := Fin.ext (by omega)
          exact (cycleGraph N).loopless.irrefl x
        · simp only [hx0, hy0, ↓reduceDIte, fuseVertices_adj_none_some, S]
          change ((cycleGraph ((n + 2) + 3)).Adj ⟨y.val, _⟩ ⟨0, _⟩ ∨
              (cycleGraph ((n + 2) + 3)).Adj ⟨y.val, _⟩ ⟨n + 4, _⟩) ↔
            (cycleGraph ((n + 1) + 3)).Adj x y
          rw [cycleGraph_adj_val, cycleGraph_adj_val, cycleGraph_adj_val]; dsimp; omega
        · simp only [hx0, hy0, ↓reduceDIte, fuseVertices_adj_some_none, S]
          change ((cycleGraph ((n + 2) + 3)).Adj ⟨x.val, _⟩ ⟨0, _⟩ ∨
              (cycleGraph ((n + 2) + 3)).Adj ⟨x.val, _⟩ ⟨n + 4, _⟩) ↔
            (cycleGraph ((n + 1) + 3)).Adj x y
          rw [cycleGraph_adj_val, cycleGraph_adj_val, cycleGraph_adj_val]; dsimp; omega
        · simp only [hx0, hy0, ↓reduceDIte, fuseVertices_adj_some_some]
          change (cycleGraph ((n + 2) + 3)).Adj ⟨x.val, _⟩ ⟨y.val, _⟩ ↔
            (cycleGraph ((n + 1) + 3)).Adj x y
          rw [cycleGraph_adj_val, cycleGraph_adj_val]; dsimp; omega }
  exact (VertexFusesTo.of_iso hiso).trans
    (VertexFusesTo.of_fuseVertices hadj (isValidFusionPred_or (cycleGraph (N + 1)) v₁ v₂))

/-- Every cycle `cycleGraph k` of length `4 ≤ k` fuses down to the four-cycle `cycleGraph 4`. -/
theorem vertexFusesTo_cycleGraph_four {k : ℕ} (hk : 4 ≤ k) :
    (VertexFusesTo (cycleGraph 4)) (cycleGraph k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact .refl (cycleGraph 4)
  | succ d ih =>
    have hstep : (VertexFusesTo (cycleGraph (d + 4))) (cycleGraph (d + 5)) :=
      vertexFusesTo_cycleGraph_step d
    rw [show 4 + (d + 1) = d + 5 by omega]
    rw [show 4 + d = d + 4 by omega] at ih
    exact ih.trans hstep

/-- If a connected finite graph `G` contains an induced `k`-cycle with `4 ≤ k`, then `cycleGraph 4`
is obtained from `G` by multi-step adjacent vertex fusion. -/
theorem vertexFusesTo_cycleGraph_four_of_induce {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 4 ≤ k) {s : Set V}
    (hiso : Nonempty (cycleGraph k ≃g G.induce s)) :
    (VertexFusesTo (cycleGraph 4)) G := by
  obtain ⟨e⟩ := hiso
  have hs : s.Nonempty := ⟨(e ⟨0, by omega⟩).1, (e ⟨0, by omega⟩).2⟩
  exact (vertexFusesTo_cycleGraph_four hk).trans
    ((VertexFusesTo.of_iso e).trans (vertexFusesTo_induce_of_connected hconn hs))

/-! #### 4B. Connected-Subset Contraction to the Tripod `starGraph (0 : Fin 4)` -/

private noncomputable def contractCoreMap {W : Type*} {B : Set W} {v₁ v₂ : W} :
    B → ({w : Option {u : W // u ≠ v₁ ∧ u ≠ v₂} |
      match w with | none => True | some u => u.1 ∈ B} : Set _) := by
  classical
  exact fun b ↦
    if h : b.1 = v₁ ∨ b.1 = v₂ then ⟨none, trivial⟩
    else ⟨some ⟨b.1, fun h₁ ↦ h (Or.inl h₁), fun h₂ ↦ h (Or.inr h₂)⟩, b.2⟩

private lemma reachable_contractCoreMap_of_adj {W : Type*} {H : SimpleGraph W} {B : Set W}
    {v₁ v₂ : W} {b₁ b₂ : B} (hadj : (H.induce B).Adj b₁ b₂) :
    (((fuseVertices H) v₁ v₂ (fun u ↦ H.Adj u.1 v₁ ∨ H.Adj u.1 v₂)).induce
      {w | match w with | none => True | some u => u.1 ∈ B}).Reachable
      (contractCoreMap (v₁ := v₁) (v₂ := v₂) b₁)
      (contractCoreMap (v₁ := v₁) (v₂ := v₂) b₂) := by
  classical
  have hbb : H.Adj b₁.1 b₂.1 := hadj
  by_cases h₁ : b₁.1 = v₁ ∨ b₁.1 = v₂ <;> by_cases h₂ : b₂.1 = v₁ ∨ b₂.1 = v₂
  · simp only [contractCoreMap, h₁, h₂, ↓reduceDIte]
    exact .refl _
  · simp only [contractCoreMap, h₁, h₂, ↓reduceDIte]
    refine Adj.reachable ?_
    change H.Adj b₂.1 v₁ ∨ H.Adj b₂.1 v₂
    rcases h₁ with h₁ | h₁
    · exact Or.inl (h₁ ▸ hbb.symm)
    · exact Or.inr (h₁ ▸ hbb.symm)
  · simp only [contractCoreMap, h₁, h₂, ↓reduceDIte]
    refine Adj.reachable ?_
    change H.Adj b₁.1 v₁ ∨ H.Adj b₁.1 v₂
    rcases h₂ with h₂ | h₂
    · exact Or.inl (h₂ ▸ hbb)
    · exact Or.inr (h₂ ▸ hbb)
  · simp only [contractCoreMap, h₁, h₂, ↓reduceDIte]
    exact Adj.reachable hbb

private lemma reachable_contractCoreMap_of_walk {W : Type*} {H : SimpleGraph W} {B : Set W}
    {v₁ v₂ : W} {b₁ b₂ : B} (p : (H.induce B).Walk b₁ b₂) :
    (((fuseVertices H) v₁ v₂ (fun u ↦ H.Adj u.1 v₁ ∨ H.Adj u.1 v₂)).induce
      {w | match w with | none => True | some u => u.1 ∈ B}).Reachable
      (contractCoreMap (v₁ := v₁) (v₂ := v₂) b₁)
      (contractCoreMap (v₁ := v₁) (v₂ := v₂) b₂) := by
  induction p with
  | nil => exact .refl _
  | cons hadj _ ih => exact (reachable_contractCoreMap_of_adj hadj).trans ih

private lemma preconnected_contractCore {W : Type*} {H : SimpleGraph W} {B : Set W}
    {v₁ v₂ : W} (hv₁ : v₁ ∈ B) (hBconn : (H.induce B).Preconnected) :
    (((fuseVertices H) v₁ v₂ (fun u ↦ H.Adj u.1 v₁ ∨ H.Adj u.1 v₂)).induce
      {w | match w with | none => True | some u => u.1 ∈ B}).Preconnected := by
  classical
  have hsurj : Function.Surjective (contractCoreMap (B := B) (v₁ := v₁) (v₂ := v₂)) := by
    rintro ⟨none | u, hw⟩
    · refine ⟨⟨v₁, hv₁⟩, ?_⟩
      simp [contractCoreMap]
    · refine ⟨⟨u.1, hw⟩, ?_⟩
      simp [contractCoreMap, u.2.1, u.2.2]
  intro x y
  obtain ⟨b₁, rfl⟩ := hsurj x
  obtain ⟨b₂, rfl⟩ := hsurj y
  obtain ⟨p⟩ := hBconn b₁ b₂
  exact reachable_contractCoreMap_of_walk p

private lemma natCard_contractCore {W : Type*} [Finite W] {B : Set W} {v₁ v₂ : W}
    (hv₁ : v₁ ∈ B) (hv₂ : v₂ ∈ B) (hne : v₁ ≠ v₂) :
    Nat.card B =
      Nat.card ({w : Option {u : W // u ≠ v₁ ∧ u ≠ v₂} |
        match w with | none => True | some u => u.1 ∈ B} : Set _) + 1 := by
  classical
  let B' : Set (Option {u : W // u ≠ v₁ ∧ u ≠ v₂}) :=
    {w | match w with | none => True | some u => u.1 ∈ B}
  let e : Option B' ≃ B :=
    { toFun := fun
        | none => ⟨v₁, hv₁⟩
        | some ⟨none, _⟩ => ⟨v₂, hv₂⟩
        | some ⟨some u, hu⟩ => ⟨u.1, hu⟩
      invFun := fun b ↦
        if h₁ : b.1 = v₁ then none
        else if h₂ : b.1 = v₂ then some ⟨none, trivial⟩
        else some ⟨some ⟨b.1, h₁, h₂⟩, b.2⟩
      left_inv := fun
        | none => by simp
        | some ⟨none, _⟩ => by simp [hne.symm]
        | some ⟨some u, hu⟩ => by simp [u.2.1, u.2.2]
      right_inv := fun ⟨b, hb⟩ ↦ by
        by_cases h₁ : b = v₁
        · subst h₁; simp
        · by_cases h₂ : b = v₂
          · subst h₂; simp [h₁]
          · simp [h₁, h₂] }
  rw [← Nat.card_congr e, natCard_option]

private lemma exists_touching_contractCore {W : Type*} {H : SimpleGraph W} {B : Set W}
    {v₁ v₂ u : W} (hu₁ : u ≠ v₁) (hu₂ : u ≠ v₂) (ht : ∃ b ∈ B, H.Adj b u) :
    ∃ b' ∈ ({w : Option {x : W // x ≠ v₁ ∧ x ≠ v₂} |
        match w with | none => True | some x => x.1 ∈ B} : Set _),
      ((fuseVertices H) v₁ v₂ (fun x ↦ H.Adj x.1 v₁ ∨ H.Adj x.1 v₂)).Adj
        b' (some ⟨u, hu₁, hu₂⟩) := by
  obtain ⟨b, hb, hadj⟩ := ht
  by_cases hb₁ : b = v₁
  · subst hb₁
    exact ⟨none, trivial, Or.inl hadj.symm⟩
  · by_cases hb₂ : b = v₂
    · subst hb₂
      exact ⟨none, trivial, Or.inr hadj.symm⟩
    · exact ⟨some ⟨b, hb₁, hb₂⟩, hb, hadj⟩

private noncomputable def starGraphFourIsoOfSingletonCore {W : Type*} {H : SimpleGraph W}
    {b₀ u₁ u₂ u₃ : W}
    (hne₁₂ : u₁ ≠ u₂) (hne₂₃ : u₂ ≠ u₃) (hne₁₃ : u₁ ≠ u₃)
    (hnadj₁₂ : ¬ H.Adj u₁ u₂) (hnadj₂₃ : ¬ H.Adj u₂ u₃) (hnadj₁₃ : ¬ H.Adj u₁ u₃)
    (hb₁ : b₀ ≠ u₁) (hb₂ : b₀ ≠ u₂) (hb₃ : b₀ ≠ u₃)
    (hcov : ∀ w : W, w = b₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃)
    (ha₁ : H.Adj b₀ u₁) (ha₂ : H.Adj b₀ u₂) (ha₃ : H.Adj b₀ u₃) :
    starGraph (0 : Fin 4) ≃g H := by
  classical
  let φ : Fin 4 → W := fun
    | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => u₁ | ⟨2, _⟩ => u₂ | ⟨3, _⟩ => u₃
  have hinj : Function.Injective φ := fun i j hij ↦ by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (hb₁ hij)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (hb₂ hij)
    | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (hb₃ hij)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (hb₁ hij.symm)
    | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (hb₂ hij.symm)
    | ⟨3, _⟩, ⟨0, _⟩ => exact False.elim (hb₃ hij.symm)
    | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (hne₁₂ hij)
    | ⟨2, _⟩, ⟨3, _⟩ => exact False.elim (hne₂₃ hij)
    | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (hne₁₃ hij)
    | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (hne₁₂ hij.symm)
    | ⟨3, _⟩, ⟨2, _⟩ => exact False.elim (hne₂₃ hij.symm)
    | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (hne₁₃ hij.symm)
  have hsurj : Function.Surjective φ := fun w ↦ by
    rcases hcov w with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  refine { toEquiv := Equiv.ofBijective φ ⟨hinj, hsurj⟩, map_rel_iff' := fun {i j} ↦ ?_ }
  change H.Adj (φ i) (φ j) ↔ (starGraph (0 : Fin 4)).Adj i j
  have hn₂₁ : ¬ H.Adj u₂ u₁ := fun h ↦ hnadj₁₂ h.symm
  have hn₃₂ : ¬ H.Adj u₃ u₂ := fun h ↦ hnadj₂₃ h.symm
  have hn₃₁ : ¬ H.Adj u₃ u₁ := fun h ↦ hnadj₁₃ h.symm
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨0, _⟩
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨1, _⟩ =>
    simp [φ, ha₁, ha₂, ha₃, ha₁.symm, ha₂.symm, ha₃.symm,
      hnadj₁₂, hnadj₂₃, hnadj₁₃, hn₂₁, hn₃₂, hn₃₁]

private lemma vertexFusesTo_starGraph_of_covering_aux :
    ∀ (n : ℕ) {W : Type*} [Finite W] (H : SimpleGraph W) (u₁ u₂ u₃ : W) (B : Set W),
      u₁ ≠ u₂ → u₂ ≠ u₃ → u₁ ≠ u₃ →
      ¬ H.Adj u₁ u₂ → ¬ H.Adj u₂ u₃ → ¬ H.Adj u₁ u₃ →
      u₁ ∉ B → u₂ ∉ B → u₃ ∉ B →
      (∀ w : W, w ∈ B ∨ w = u₁ ∨ w = u₂ ∨ w = u₃) →
      B.Nonempty →
      (H.induce B).Preconnected →
      (∃ b ∈ B, H.Adj b u₁) → (∃ b ∈ B, H.Adj b u₂) → (∃ b ∈ B, H.Adj b u₃) →
      Nat.card B = n →
      (VertexFusesTo (starGraph (0 : Fin 4))) H
  | 0, W, _, _, _, _, _, B, _, _, _, _, _, _, _, _, _, _, ⟨b₀, hb₀⟩, _, _, _, _, hcard => by
    have hpos : 0 < Nat.card B := @Nat.card_pos B ⟨⟨b₀, hb₀⟩⟩ inferInstance
    omega
  | 1, W, _, H, u₁, u₂, u₃, B, hne₁₂, hne₂₃, hne₁₃, hnadj₁₂, hnadj₂₃, hnadj₁₃,
      hu₁, hu₂, hu₃, hcov, _, _, ht₁, ht₂, ht₃, hcard => by
    obtain ⟨⟨b₀, hb₀⟩, huniq⟩ := Nat.card_eq_one_iff_exists.mp hcard
    have heq : ∀ {x : W}, x ∈ B → x = b₀ := fun {x} hx ↦ congrArg Subtype.val (huniq ⟨x, hx⟩)
    obtain ⟨b₁, hb₁, ha₁⟩ := ht₁
    obtain ⟨b₂, hb₂, ha₂⟩ := ht₂
    obtain ⟨b₃, hb₃, ha₃⟩ := ht₃
    rw [heq hb₁] at ha₁
    rw [heq hb₂] at ha₂
    rw [heq hb₃] at ha₃
    refine VertexFusesTo.of_iso (starGraphFourIsoOfSingletonCore
      hne₁₂ hne₂₃ hne₁₃ hnadj₁₂ hnadj₂₃ hnadj₁₃
      (fun h ↦ hu₁ (h ▸ hb₀)) (fun h ↦ hu₂ (h ▸ hb₀)) (fun h ↦ hu₃ (h ▸ hb₀))
      (fun w ↦ (hcov w).imp_left heq) ha₁ ha₂ ha₃)
  | n + 2, W, _, H, u₁, u₂, u₃, B, hne₁₂, hne₂₃, hne₁₃, hnadj₁₂, hnadj₂₃, hnadj₁₃,
      hu₁, hu₂, hu₃, hcov, ⟨x₀, hx₀⟩, hBconn, ht₁, ht₂, ht₃, hcard => by
    have hex : ∃ y : B, y ≠ ⟨x₀, hx₀⟩ := by
      by_contra! hall
      have hsub : Subsingleton B := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      have hc1 : Nat.card B = 1 := @Nat.card_of_subsingleton B ⟨x₀, hx₀⟩ hsub
      omega
    obtain ⟨⟨y₀, hy₀⟩, hxy⟩ := hex
    obtain ⟨p⟩ := hBconn ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
    cases p with
    | nil => exact False.elim (hxy rfl)
    | @cons _ z _ hadj_ind _ =>
      let v₁ : W := x₀
      let v₂ : W := z.1
      have hv₁ : v₁ ∈ B := hx₀
      have hv₂ : v₂ ∈ B := z.2
      have hadj : H.Adj v₁ v₂ := hadj_ind
      let S : {w : W // w ≠ v₁ ∧ w ≠ v₂} → Prop := fun w ↦ H.Adj w.1 v₁ ∨ H.Adj w.1 v₂
      let H' := (fuseVertices H) v₁ v₂ S
      let B' : Set (Option {w : W // w ≠ v₁ ∧ w ≠ v₂}) :=
        {w' | match w' with | none => True | some w => w.1 ∈ B}
      have hu₁_ne : u₁ ≠ v₁ ∧ u₁ ≠ v₂ := ⟨fun h ↦ hu₁ (h ▸ hv₁), fun h ↦ hu₁ (h ▸ hv₂)⟩
      have hu₂_ne : u₂ ≠ v₁ ∧ u₂ ≠ v₂ := ⟨fun h ↦ hu₂ (h ▸ hv₁), fun h ↦ hu₂ (h ▸ hv₂)⟩
      have hu₃_ne : u₃ ≠ v₁ ∧ u₃ ≠ v₂ := ⟨fun h ↦ hu₃ (h ▸ hv₁), fun h ↦ hu₃ (h ▸ hv₂)⟩
      let u₁' : Option {w : W // w ≠ v₁ ∧ w ≠ v₂} := some ⟨u₁, hu₁_ne⟩
      let u₂' : Option {w : W // w ≠ v₁ ∧ w ≠ v₂} := some ⟨u₂, hu₂_ne⟩
      let u₃' : Option {w : W // w ≠ v₁ ∧ w ≠ v₂} := some ⟨u₃, hu₃_ne⟩
      have hcov' : ∀ w', w' ∈ B' ∨ w' = u₁' ∨ w' = u₂' ∨ w' = u₃' := by
        rintro (none | w)
        · exact Or.inl trivial
        · rcases hcov w.1 with hw | hw | hw | hw
          · exact Or.inl hw
          · exact Or.inr (Or.inl (congrArg some (Subtype.ext hw)))
          · exact Or.inr (Or.inr (Or.inl (congrArg some (Subtype.ext hw))))
          · exact Or.inr (Or.inr (Or.inr (congrArg some (Subtype.ext hw))))
      have hcard' : Nat.card B' = n + 1 := by
        have hc := natCard_contractCore hv₁ hv₂ hadj.ne
        dsimp only [B']
        omega
      have hstep : (VertexFusesTo (starGraph (0 : Fin 4))) H' :=
        vertexFusesTo_starGraph_of_covering_aux (n + 1) H' u₁' u₂' u₃' B'
          (fun h ↦ hne₁₂ (congrArg Subtype.val (Option.some.inj h)))
          (fun h ↦ hne₂₃ (congrArg Subtype.val (Option.some.inj h)))
          (fun h ↦ hne₁₃ (congrArg Subtype.val (Option.some.inj h)))
          hnadj₁₂ hnadj₂₃ hnadj₁₃ hu₁ hu₂ hu₃ hcov' ⟨none, trivial⟩
          (preconnected_contractCore hv₁ hBconn)
          (exists_touching_contractCore hu₁_ne.1 hu₁_ne.2 ht₁)
          (exists_touching_contractCore hu₂_ne.1 hu₂_ne.2 ht₂)
          (exists_touching_contractCore hu₃_ne.1 hu₃_ne.2 ht₃)
          hcard'
      exact hstep.trans (VertexFusesTo.of_fuseVertices hadj (isValidFusionPred_or H v₁ v₂))

/-- If a connected finite graph `G` has three pairwise distinct, pairwise non-adjacent vertices
`u₁, u₂, u₃` outside a nonempty induced-connected vertex subset `B` that touches each of
`u₁, u₂, u₃`, then the tripod `starGraph (0 : Fin 4)` is obtained from `G` by multi-step adjacent
vertex fusion. -/
theorem vertexFusesTo_starGraph_of_connected_touching {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u₁ u₂ u₃ : V}
    (hne₁₂ : u₁ ≠ u₂) (hne₂₃ : u₂ ≠ u₃) (hne₁₃ : u₁ ≠ u₃)
    (hnadj₁₂ : ¬ G.Adj u₁ u₂) (hnadj₂₃ : ¬ G.Adj u₂ u₃) (hnadj₁₃ : ¬ G.Adj u₁ u₃)
    {B : Set V} (hB : B.Nonempty) (hu₁ : u₁ ∉ B) (hu₂ : u₂ ∉ B) (hu₃ : u₃ ∉ B)
    (hBconn : (G.induce B).Preconnected)
    (ht₁ : ∃ b ∈ B, G.Adj b u₁) (ht₂ : ∃ b ∈ B, G.Adj b u₂) (ht₃ : ∃ b ∈ B, G.Adj b u₃) :
    (VertexFusesTo (starGraph (0 : Fin 4))) G := by
  let s : Set V := B ∪ {u₁, u₂, u₃}
  let H₀ := G.induce s
  let u₁₀ : s := ⟨u₁, Or.inr (by simp)⟩
  let u₂₀ : s := ⟨u₂, Or.inr (by simp)⟩
  let u₃₀ : s := ⟨u₃, Or.inr (by simp)⟩
  let B₀ : Set s := {x : s | x.1 ∈ B}
  obtain ⟨b₀, hb₀⟩ := hB
  have hB₀ : B₀.Nonempty := ⟨⟨b₀, Or.inl hb₀⟩, hb₀⟩
  have hcov₀ : ∀ x : s, x ∈ B₀ ∨ x = u₁₀ ∨ x = u₂₀ ∨ x = u₃₀ := by
    rintro ⟨x, hx | hx⟩
    · exact Or.inl hx
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hisoB : G.induce B ≃g H₀.induce B₀ :=
    { toFun := fun b ↦ ⟨⟨b.1, Or.inl b.2⟩, b.2⟩
      invFun := fun b ↦ ⟨b.1.1, b.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hB₀conn : (H₀.induce B₀).Preconnected :=
    hBconn.map hisoB.toHom hisoB.surjective
  have hred : (VertexFusesTo (starGraph (0 : Fin 4))) H₀ :=
    vertexFusesTo_starGraph_of_covering_aux (Nat.card B₀) H₀ u₁₀ u₂₀ u₃₀ B₀
      (fun h ↦ hne₁₂ (congrArg Subtype.val h))
      (fun h ↦ hne₂₃ (congrArg Subtype.val h))
      (fun h ↦ hne₁₃ (congrArg Subtype.val h))
      hnadj₁₂ hnadj₂₃ hnadj₁₃ hu₁ hu₂ hu₃ hcov₀ hB₀ hB₀conn
      (let ⟨b, hb, ha⟩ := ht₁; ⟨⟨b, Or.inl hb⟩, hb, ha⟩)
      (let ⟨b, hb, ha⟩ := ht₂; ⟨⟨b, Or.inl hb⟩, hb, ha⟩)
      (let ⟨b, hb, ha⟩ := ht₃; ⟨⟨b, Or.inl hb⟩, hb, ha⟩)
      rfl
  exact hred.trans (vertexFusesTo_induce_of_connected hconn ⟨u₁, Or.inr (by simp)⟩)

/-! #### 4C. Five-Vertex Fan Graph (`pic-26`) -/

/-- The 5-vertex fan graph (`pic-26` in `arXiv:2212.08016v2`, `graph-alexandrov-en.tex`,
lines 310–311): vertex `0` is the universal apex adjacent to `1, 2, 3, 4`, and `{1, 2, 3, 4}`
has path edges `1 ~ 2`, `2 ~ 3`, and `3 ~ 4`. -/
def fanGraph5 : SimpleGraph (Fin 5) :=
  .fromRel fun u v ↦ u = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

/-- Definitional unfolding of `Papers.arxiv_2212_08016.fanGraph5`. -/
theorem fanGraph5_def :
    fanGraph5 =
      .fromRel (fun u v : Fin 5 ↦
        u = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)) := by
  rfl

@[simp, grind =]
theorem fanGraph5_adj {u v : Fin 5} :
    fanGraph5.Adj u v ↔
      u ≠ v ∧
        (u = 0 ∨ v = 0 ∨
          (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) := by
  simp only [fanGraph5, fromRel_adj]
  tauto

/-- Decidability of adjacency in `Papers.arxiv_2212_08016.fanGraph5`. -/
instance instDecidableRelFanGraph5Adj : DecidableRel fanGraph5.Adj :=
  fun _ _ ↦ decidable_of_iff _ fanGraph5_adj.symm

/-- Fusing the middle path edge `2 ~ 3` of `fanGraph5` (making the fused vertex adjacent to `0`
and non-adjacent to `1` and `4`) yields the tripod `starGraph (0 : Fin 4)`
(`graph-alexandrov-en.tex`, lines 310–311). -/
theorem vertexFusesTo_starGraph_fanGraph5 :
    (VertexFusesTo (starGraph (0 : Fin 4))) fanGraph5 := by
  let S : {u : Fin 5 // u ≠ 2 ∧ u ≠ 3} → Prop := fun u ↦ u.1 = 0
  have hadj : fanGraph5.Adj 2 3 := by decide
  have hS : (IsValidFusionPred fanGraph5) 2 3 S := fun u ↦ by
    match u with
    | ⟨⟨0, _⟩, _⟩ | ⟨⟨1, _⟩, _⟩ | ⟨⟨4, _⟩, _⟩ => simp [S]
    | ⟨⟨2, _⟩, h⟩ => exact False.elim (h.1 rfl)
    | ⟨⟨3, _⟩, h⟩ => exact False.elim (h.2 rfl)
  let eEquiv : Fin 4 ≃ Option {u : Fin 5 // u ≠ 2 ∧ u ≠ 3} :=
    { toFun := fun
        | ⟨0, _⟩ => some ⟨0, by decide, by decide⟩
        | ⟨1, _⟩ => none
        | ⟨2, _⟩ => some ⟨1, by decide, by decide⟩
        | ⟨3, _⟩ => some ⟨4, by decide, by decide⟩
      invFun := fun
        | none => 1
        | some ⟨⟨0, _⟩, _⟩ => 0 | some ⟨⟨1, _⟩, _⟩ => 2 | some ⟨⟨4, _⟩, _⟩ => 3
        | some ⟨⟨2, _⟩, h⟩ => False.elim (h.1 rfl)
        | some ⟨⟨3, _⟩, h⟩ => False.elim (h.2 rfl)
      left_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
      right_inv := fun
        | none | some ⟨⟨0, _⟩, _⟩ | some ⟨⟨1, _⟩, _⟩ | some ⟨⟨4, _⟩, _⟩ => rfl
        | some ⟨⟨2, _⟩, h⟩ => False.elim (h.1 rfl)
        | some ⟨⟨3, _⟩, h⟩ => False.elim (h.2 rfl) }
  have hiso : starGraph (0 : Fin 4) ≃g (fuseVertices fanGraph5) 2 3 S :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {i j} ↦ by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
        | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
          dsimp [eEquiv]; simp [S] }
  exact (VertexFusesTo.of_iso hiso).trans (VertexFusesTo.of_fuseVertices hadj hS)

/-- If a connected finite graph `G` contains an induced subgraph isomorphic to `fanGraph5`, then
the tripod `starGraph (0 : Fin 4)` is obtained from `G` by multi-step adjacent vertex fusion. -/
theorem vertexFusesTo_starGraph_of_induce_fanGraph5 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {s : Set V} (hiso : Nonempty (fanGraph5 ≃g G.induce s)) :
    (VertexFusesTo (starGraph (0 : Fin 4))) G := by
  obtain ⟨e⟩ := hiso
  have hs : s.Nonempty := ⟨(e 0).1, (e 0).2⟩
  exact (VertexFusesTo.trans vertexFusesTo_starGraph_fanGraph5)
    ((VertexFusesTo.of_iso e).trans (vertexFusesTo_induce_of_connected hconn hs))

end Papers.arxiv_2212_08016
