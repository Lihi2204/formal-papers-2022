module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.XP
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Papers.arxiv_2208_12543.GraphParams
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Problem Definitions and Encodings for `BinCSP`, `ListColoring`, and `PrecoloringExtension`

This module defines the graph parameters on `Cslib.Complexity.Graph`, the decision problems
`BinCSP`, `ListColoring`, `PrecoloringExtension`, `BinCSPTD`, and `ListColoringTD`, their binary
encodings, and polynomial-time field constructor/projection lemmas.
-/

public section

namespace Papers.arxiv_2208_12543

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph

/-! ### Parameters on `Cslib.Complexity.Graph` -/

section ComplexityGraphParams

/-- The treedepth of a `Cslib.Complexity.Graph`, evaluated on its induced simple graph on declared
vertices. -/
@[expose] noncomputable def graphTreedepth (G : Cslib.Complexity.Graph) : ℕ :=
  treedepth G.induced

/-- The feedback vertex number of a `Cslib.Complexity.Graph`. -/
@[expose] noncomputable def graphFeedbackVertexNum (G : Cslib.Complexity.Graph) : ℕ :=
  G.induced.feedbackVertexNum.toNat

theorem graphFeedbackVertexNum_eq (G : Cslib.Complexity.Graph) :
    graphFeedbackVertexNum G = (G.induced.feedbackVertexNum.toNat) := rfl

/-- Minimum size of a modulator to treedepth `d` in `G`. -/
@[expose] noncomputable def graphModToTreedepth (d : ℕ) (G : Cslib.Complexity.Graph) : ℕ :=
  modToTreedepthNum d G.induced

theorem graphModToTreedepth_eq (d : ℕ) (G : Cslib.Complexity.Graph) :
    graphModToTreedepth d G = (modToTreedepthNum d G.induced) := rfl

/-- Minimum size of a modulator to a depth-`d` forest in `G`. -/
@[expose] noncomputable def graphModToDepthForest (d : ℕ) (G : Cslib.Complexity.Graph) : ℕ :=
  modToDepthForestNum d G.induced

theorem graphModToDepthForest_eq (d : ℕ) (G : Cslib.Complexity.Graph) :
    graphModToDepthForest d G = (modToDepthForestNum d G.induced) := rfl

/-- The `d`-fold vertex cover number `vc_d(G)` of `G`. -/
@[expose] noncomputable def graphDFoldVertexCover (d : ℕ) (G : Cslib.Complexity.Graph) : ℕ :=
  dFoldVertexCoverNum d G.induced

/-- On `Cslib.Complexity.Graph`, `graphModToTreedepth 1 G = G.vertexCoverNum`. -/
theorem graphModToTreedepth_one_eq_vertexCoverNum (G : Cslib.Complexity.Graph) :
    graphModToTreedepth 1 G = G.vertexCoverNum := by
  rw [graphModToTreedepth, modToTreedepthNum_one_eq_vertexCoverNum, Graph.vertexCoverNum]

end ComplexityGraphParams

/-! ### Binary CSP, List Coloring, and Precoloring Extension -/

section ProblemDefs

/-- An instance of **Binary CSP** (`BinCSP`):
a Gaifman graph `G`, a list of domain memberships `(u, a)` (`a ∈ D(u)`), and a list of allowed
constraint pairs `((u, v), (a, b))` (`(a, b) ∈ C(u, v)`, read symmetrically as in
`arXiv:2208.12543` Section 2). -/
@[ext]
structure BinCSPInstance where
  /-- The Gaifman (primal) graph of the instance. -/
  graph : Cslib.Complexity.Graph
  /-- Domain entries `(u, a)` indicating `a ∈ D(u)`. -/
  domains : List (ℕ × ℕ)
  /-- Allowed pairs `((u, v), (a, b))` indicating `(a, b) ∈ C(u, v)`. -/
  constraints : List ((ℕ × ℕ) × (ℕ × ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `BinCSPInstance`. -/
@[expose] def encBinCSP : BinCSPInstance ↪ List Bool :=
  ⟨fun I => encPair encGraph
      (encPair (encList (encPair encNat encNat))
        (encList (encPair (encPair encNat encNat) (encPair encNat encNat))))
      (I.graph, (I.domains, I.constraints)),
    fun I₁ I₂ h => by
      have h' := (encPair encGraph
        (encPair (encList (encPair encNat encNat))
          (encList (encPair (encPair encNat encNat) (encPair encNat encNat))))).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      rfl⟩

theorem encBinCSP_eq :
    encBinCSP = (
  ⟨fun I => encPair encGraph
      (encPair (encList (encPair encNat encNat))
        (encList (encPair (encPair encNat encNat) (encPair encNat encNat))))
      (I.graph, (I.domains, I.constraints)),
    fun I₁ I₂ h => by
      have h' := (encPair encGraph
        (encPair (encList (encPair encNat encNat))
          (encList (encPair (encPair encNat encNat) (encPair encNat encNat))))).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      rfl⟩
    ) := rfl

/-- Symmetry convention for binary constraints: `(a, b) ∈ C(u, v)` iff `((u, v), (a, b))` or
`((v, u), (b, a))` is listed in `I.constraints`. -/
@[expose] def BinCSPInstance.allows (I : BinCSPInstance) (u v a b : ℕ) : Prop :=
  ((u, v), (a, b)) ∈ I.constraints ∨ ((v, u), (b, a)) ∈ I.constraints

theorem BinCSPInstance.allows_eq (I : BinCSPInstance) (u v a b : ℕ) :
    BinCSPInstance.allows I u v a b =
      (((u, v), (a, b)) ∈ I.constraints ∨ ((v, u), (b, a)) ∈ I.constraints) := rfl

theorem BinCSPInstance.allows_symm (I : BinCSPInstance) {u v a b : ℕ} :
    I.allows u v a b ↔ I.allows v u b a :=
  or_comm

/-- A satisfying assignment `η : ℕ → ℕ` for a `BinCSPInstance`. -/
@[expose] def BinCSPInstance.IsSatisfyingAssignment (I : BinCSPInstance) (η : ℕ → ℕ) : Prop :=
  (∀ u ∈ I.graph.vertices, (u, η u) ∈ I.domains) ∧
    ∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
      I.graph.toSimpleGraph.Adj u v → I.allows u v (η u) (η v)

/-- The **Binary CSP** decision problem: satisfiable instances. -/
@[expose] def BinCSP : Set BinCSPInstance :=
  {I | ∃ η : ℕ → ℕ, I.IsSatisfyingAssignment η}

/-- An instance of **List Coloring**: a graph `G` and color list memberships `(u, c)`
(`c ∈ L(u)`). -/
@[ext]
structure ListColoringInstance where
  /-- The underlying graph. -/
  graph : Cslib.Complexity.Graph
  /-- Color list entries `(u, c)` indicating `c ∈ L(u)`. -/
  lists : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ListColoringInstance`. -/
@[expose] def encListColoring : ListColoringInstance ↪ List Bool :=
  ⟨fun I => encPair encGraph (encList (encPair encNat encNat)) (I.graph, I.lists),
    fun I₁ I₂ h => by
      have h' := (encPair encGraph (encList (encPair encNat encNat))).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩

/-- A proper list coloring `f : ℕ → ℕ` for a `ListColoringInstance`. -/
@[expose] def ListColoringInstance.IsListColoring (I : ListColoringInstance) (f : ℕ → ℕ) : Prop :=
  (∀ u ∈ I.graph.vertices, (u, f u) ∈ I.lists) ∧
    ∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
      I.graph.toSimpleGraph.Adj u v → f u ≠ f v

/-- The **List Coloring** decision problem. -/
@[expose] def ListColoring : Set ListColoringInstance :=
  {I | ∃ f : ℕ → ℕ, I.IsListColoring f}

/-- Embedding of `ListColoringInstance` into `BinCSPInstance` preserving the Gaifman graph
(`arXiv:2208.12543` Section 2, line 241). -/
@[expose] def ListColoringInstance.toBinCSP (I : ListColoringInstance) : BinCSPInstance where
  graph := I.graph
  domains := I.lists
  constraints :=
    I.graph.edges.flatMap fun e =>
      (I.lists.filter (fun p => p.1 == e.1)).flatMap fun p =>
        (I.lists.filter (fun q => q.1 == e.2 && p.2 != q.2)).map fun q =>
          ((e.1, e.2), (p.2, q.2))

theorem ListColoringInstance.toBinCSP_graph (I : ListColoringInstance) :
    I.toBinCSP.graph = I.graph := rfl

theorem ListColoringInstance.toBinCSP_domains (I : ListColoringInstance) :
    I.toBinCSP.domains = I.lists := rfl

theorem ListColoringInstance.toBinCSP_constraints (I : ListColoringInstance) :
    I.toBinCSP.constraints =
      (I.graph.edges.flatMap fun e =>
        (I.lists.filter (fun p => p.1 == e.1)).flatMap fun p =>
          (I.lists.filter (fun q => q.1 == e.2 && p.2 != q.2)).map fun q =>
            ((e.1, e.2), (p.2, q.2))) := rfl

theorem ListColoringInstance.toBinCSP_mem_iff (I : ListColoringInstance) :
    I.toBinCSP ∈ BinCSP ↔ I ∈ ListColoring := by
  constructor
  · rintro ⟨f, hdom, hcon⟩
    refine ⟨f, hdom, fun u hu v hv huv => ?_⟩
    have hall := hcon u hu v hv huv
    simp only [BinCSPInstance.allows, toBinCSP, List.mem_flatMap, List.mem_map, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hall
    rcases hall with ⟨e, _, p, _, q, ⟨_, _, hne⟩, heq⟩ | ⟨e, _, p, _, q, ⟨_, _, hne⟩, heq⟩
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨_, _⟩, ⟨hp, hq⟩⟩
      rw [← hp, ← hq]; exact hne
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨_, _⟩, ⟨hp, hq⟩⟩
      rw [← hp, ← hq]; exact hne.symm
  · rintro ⟨f, hdom, hcol⟩
    refine ⟨f, hdom, fun u hu v hv huv => ?_⟩
    have hne : f u ≠ f v := hcol u hu v hv huv
    rw [Graph.toSimpleGraph_adj] at huv
    simp only [BinCSPInstance.allows, toBinCSP, List.mem_flatMap, List.mem_map, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    rcases huv.2 with he | he
    · left
      exact ⟨(u, v), he, (u, f u), ⟨hdom u hu, rfl⟩, (v, f v), ⟨hdom v hv, rfl, hne⟩, rfl⟩
    · right
      exact ⟨(v, u), he, (v, f v), ⟨hdom v hv, rfl⟩, (u, f u), ⟨hdom u hu, rfl, hne.symm⟩, rfl⟩

/-- An instance of **Precoloring Extension** (`arXiv:2208.12543` Section C.2, line 1429):
a graph `G`, a palette `colors`, and a partial precoloring `precoloring : List (ℕ × ℕ)`. -/
@[ext]
structure PrecoloringInstance where
  /-- The underlying graph. -/
  graph : Cslib.Complexity.Graph
  /-- Palette of available colors `𝒞`. -/
  colors : List ℕ
  /-- Partial precoloring pairs `(w, c)` requiring `f(w) = c`. -/
  precoloring : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `PrecoloringInstance`. -/
@[expose] def encPrecoloring : PrecoloringInstance ↪ List Bool :=
  ⟨fun I => encPair encGraph (encPair (encList encNat) (encList (encPair encNat encNat)))
      (I.graph, (I.colors, I.precoloring)),
    fun I₁ I₂ h => by
      have h' := (encPair encGraph
        (encPair (encList encNat) (encList (encPair encNat encNat)))).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      rfl⟩

/-- A proper coloring extending the partial precoloring of a `PrecoloringInstance`. -/
@[expose] def PrecoloringInstance.IsExtension (I : PrecoloringInstance) (f : ℕ → ℕ) : Prop :=
  (∀ u ∈ I.graph.vertices, f u ∈ I.colors) ∧
    (∀ p ∈ I.precoloring, p.1 ∈ I.graph.vertices → f p.1 = p.2) ∧
    ∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
      I.graph.toSimpleGraph.Adj u v → f u ≠ f v

/-- The **Precoloring Extension** decision problem. -/
@[expose] def PrecoloringExtension : Set PrecoloringInstance :=
  {I | ∃ f : ℕ → ℕ, I.IsExtension f}

/-! ### Explicit elimination forest instances for `BinCSP / td` and `List Coloring / td` -/

/-- Explicit representation of an elimination forest of a graph: a parent table `parents`
mapping each vertex `u` to its parent (with `p(r) = r` for roots) and a depth bound `depth`. -/
@[ext]
structure ElimForestData where
  /-- Parent pairs `(u, p)` declaring `parent(u) = p` (roots satisfy `(r, r)`). -/
  parents : List (ℕ × ℕ)
  /-- Prescribed depth bound `k` (maximum number of vertices on any root-to-leaf path). -/
  depth : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ElimForestData`. -/
@[expose] def encElimForestData : ElimForestData ↪ List Bool :=
  ⟨fun F => encPair (encList (encPair encNat encNat)) encNat (F.parents, F.depth),
    fun F₁ F₂ h => by
      have h' := (encPair (encList (encPair encNat encNat)) encNat).injective h
      cases F₁; cases F₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩

/-- Parent lookup in `ElimForestData`: returns the first declared parent of `u`, or `u` itself. -/
@[expose] def ElimForestData.parentOf (F : ElimForestData) (u : ℕ) : ℕ :=
  match F.parents.find? (fun p => p.1 == u) with
  | some (_, p) => p
  | none => u

theorem ElimForestData.parentOf_eq (F : ElimForestData) (u : ℕ) :
    ElimForestData.parentOf F u = (
  match F.parents.find? (fun p => p.1 == u) with
  | some (_, p) => p
  | none => u
    ) := rfl

/-- Ancestor relation induced by `ElimForestData.parentOf`. -/
@[expose] def ElimForestData.IsAncestor (F : ElimForestData) (u v : ℕ) : Prop :=
  ∃ m : ℕ, (F.parentOf)^[m] v = u

/-- `F` is a valid elimination forest of `G` of depth at most `F.depth`. -/
@[expose] def ElimForestData.IsValidFor (F : ElimForestData) (G : Cslib.Complexity.Graph) : Prop :=
  (∀ v ∈ G.vertices, F.parentOf v ∈ G.vertices) ∧
  (∀ v ∈ G.vertices, ∃ m < F.depth, F.parentOf ((F.parentOf)^[m] v) = (F.parentOf)^[m] v) ∧
  (∀ u ∈ G.vertices, ∀ v ∈ G.vertices,
    G.toSimpleGraph.Adj u v → F.IsAncestor u v ∨ F.IsAncestor v u)

theorem ElimForestData.IsValidFor_eq (F : ElimForestData) (G : Cslib.Complexity.Graph) :
    ElimForestData.IsValidFor F G = (
  (∀ v ∈ G.vertices, F.parentOf v ∈ G.vertices) ∧
  (∀ v ∈ G.vertices, ∃ m < F.depth, F.parentOf ((F.parentOf)^[m] v) = (F.parentOf)^[m] v) ∧
  (∀ u ∈ G.vertices, ∀ v ∈ G.vertices,
    G.toSimpleGraph.Adj u v → F.IsAncestor u v ∨ F.IsAncestor v u)
    ) := rfl

/-- Every valid `ElimForestData` for `G` certifies `graphTreedepth G ≤ F.depth`. -/
theorem ElimForestData.treedepth_le_of_isValidFor {F : ElimForestData}
    {G : Cslib.Complexity.Graph} (h : F.IsValidFor G) :
    graphTreedepth G ≤ F.depth := by
  obtain ⟨hclosed, hreach, hedge⟩ := h
  rw [graphTreedepth, treedepth_le_iff]
  let V := {v : ℕ // v ∈ G.vertices}
  let pV : V → V := fun x => ⟨F.parentOf x.1, hclosed x.1 x.2⟩
  have hiter_val : ∀ (m : ℕ) (x : V), (pV^[m] x).1 = (F.parentOf)^[m] x.1 := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg F.parentOf (ih x)
  let RF : RootedForest V := {
    parent := pV
    depthBound := F.depth
    reachesRoot := fun x => by
      obtain ⟨m, hm, hpm⟩ := hreach x.1 x.2
      refine ⟨m, hm, Subtype.ext ?_⟩
      change F.parentOf (pV^[m] x).1 = (pV^[m] x).1
      rwa [hiter_val m x]
  }
  refine ⟨RF, le_rfl, fun {x y} hxy => ?_⟩
  rcases hedge x.1 x.2 y.1 y.2 hxy with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact Or.inl ⟨m, Subtype.ext ((hiter_val m y).trans hm)⟩
  · exact Or.inr ⟨m, Subtype.ext ((hiter_val m x).trans hm)⟩

/-- An instance of **`BinCSP / td`** (`arXiv:2208.12543` Section 4, line 408). -/
@[ext]
structure BinCSPTDInstance where
  /-- The underlying Binary CSP instance. -/
  csp : BinCSPInstance
  /-- The provided elimination forest and depth bound. -/
  forest : ElimForestData
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `BinCSPTDInstance`. -/
@[expose] def encBinCSPTD : BinCSPTDInstance ↪ List Bool :=
  ⟨fun I => encPair encBinCSP encElimForestData (I.csp, I.forest),
    fun I₁ I₂ h => by
      have h' := (encPair encBinCSP encElimForestData).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩

theorem encBinCSPTD_eq :
    encBinCSPTD = (
  ⟨fun I => encPair encBinCSP encElimForestData (I.csp, I.forest),
    fun I₁ I₂ h => by
      have h' := (encPair encBinCSP encElimForestData).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩
    ) := rfl

/-- Parameter of `BinCSPTDInstance`: the depth bound of the provided elimination forest. -/
@[expose] def BinCSPTDInstance.param (I : BinCSPTDInstance) : ℕ := I.forest.depth

theorem BinCSPTDInstance.param_eq (I : BinCSPTDInstance) : I.param = I.forest.depth := rfl

/-- The **`BinCSP / td`** parameterized problem: valid elimination forest and satisfiable CSP. -/
@[expose] def BinCSPTD : Set BinCSPTDInstance :=
  {I | I.forest.IsValidFor I.csp.graph ∧ I.csp ∈ BinCSP}

/-- An instance of **`List Coloring / td`**. -/
@[ext]
structure ListColoringTDInstance where
  /-- The underlying List Coloring instance. -/
  lc : ListColoringInstance
  /-- The provided elimination forest and depth bound. -/
  forest : ElimForestData
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ListColoringTDInstance`. -/
@[expose] def encListColoringTD : ListColoringTDInstance ↪ List Bool :=
  ⟨fun I => encPair encListColoring encElimForestData (I.lc, I.forest),
    fun I₁ I₂ h => by
      have h' := (encPair encListColoring encElimForestData).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩

/-- Parameter of `ListColoringTDInstance`: the depth bound of the provided elimination forest. -/
@[expose] def ListColoringTDInstance.param (I : ListColoringTDInstance) : ℕ := I.forest.depth

theorem ListColoringTDInstance.param_eq (I : ListColoringTDInstance) :
    I.param = I.forest.depth := rfl

/-- The **`List Coloring / td`** parameterized problem. -/
@[expose] def ListColoringTD : Set ListColoringTDInstance :=
  {I | I.forest.IsValidFor I.lc.graph ∧ I.lc ∈ ListColoring}

/-! ### Polynomial-time encoding constructors and projections -/

private theorem computableInDegree_binCSPFields :
    ComputableInDegree (fun I : BinCSPInstance => (I.graph, (I.domains, I.constraints)))
      encBinCSP
      (encPair encGraph
        (encPair (encList (encPair encNat encNat))
          (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))))
      1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

theorem computableInPolyTime_binCSPMk {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Cslib.Complexity.Graph} {d : γ → List (ℕ × ℕ)}
    {c : γ → List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hg : ComputableInPolyTime g encIn encGraph)
    (hd : ComputableInPolyTime d encIn (encList (encPair encNat encNat)))
    (hc : ComputableInPolyTime c encIn
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))) :
    ComputableInPolyTime (fun a => (⟨g a, d a, c a⟩ : BinCSPInstance)) encIn encBinCSP :=
  (hg.prod (hd.prod hc)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_binCSPGraph {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → BinCSPInstance} (hf : ComputableInPolyTime f encIn encBinCSP) :
    ComputableInPolyTime (fun a => (f a).graph) encIn encGraph :=
  (ComputableInDegree.fst' computableInDegree_binCSPFields).computableInPolyTime.comp hf

theorem computableInPolyTime_binCSPDomains {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → BinCSPInstance} (hf : ComputableInPolyTime f encIn encBinCSP) :
    ComputableInPolyTime (fun a => (f a).domains) encIn (encList (encPair encNat encNat)) :=
  (ComputableInDegree.fst'
    (ComputableInDegree.snd' computableInDegree_binCSPFields)).computableInPolyTime.comp hf

theorem computableInPolyTime_binCSPConstraints {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → BinCSPInstance} (hf : ComputableInPolyTime f encIn encBinCSP) :
    ComputableInPolyTime (fun a => (f a).constraints) encIn
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) :=
  (ComputableInDegree.snd'
    (ComputableInDegree.snd' computableInDegree_binCSPFields)).computableInPolyTime.comp hf

private theorem computableInDegree_listColoringFields :
    ComputableInDegree (fun I : ListColoringInstance => (I.graph, I.lists))
      encListColoring (encPair encGraph (encList (encPair encNat encNat))) 1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

theorem computableInPolyTime_listColoringMk {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Cslib.Complexity.Graph} {l : γ → List (ℕ × ℕ)}
    (hg : ComputableInPolyTime g encIn encGraph)
    (hl : ComputableInPolyTime l encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun a => (⟨g a, l a⟩ : ListColoringInstance)) encIn encListColoring :=
  (hg.prod hl).of_enc_eq fun _ => rfl

theorem computableInPolyTime_listColoringGraph {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ListColoringInstance} (hf : ComputableInPolyTime f encIn encListColoring) :
    ComputableInPolyTime (fun a => (f a).graph) encIn encGraph :=
  (ComputableInDegree.fst' computableInDegree_listColoringFields).computableInPolyTime.comp hf

theorem computableInPolyTime_listColoringLists {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ListColoringInstance} (hf : ComputableInPolyTime f encIn encListColoring) :
    ComputableInPolyTime (fun a => (f a).lists) encIn (encList (encPair encNat encNat)) :=
  (ComputableInDegree.snd' computableInDegree_listColoringFields).computableInPolyTime.comp hf

private theorem computableInDegree_precoloringFields :
    ComputableInDegree (fun I : PrecoloringInstance => (I.graph, (I.colors, I.precoloring)))
      encPrecoloring
      (encPair encGraph (encPair (encList encNat) (encList (encPair encNat encNat)))) 1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

theorem computableInPolyTime_precoloringMk {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Cslib.Complexity.Graph} {c : γ → List ℕ} {p : γ → List (ℕ × ℕ)}
    (hg : ComputableInPolyTime g encIn encGraph)
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hp : ComputableInPolyTime p encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun a => (⟨g a, c a, p a⟩ : PrecoloringInstance)) encIn encPrecoloring :=
  (hg.prod (hc.prod hp)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_precoloringGraph {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → PrecoloringInstance} (hf : ComputableInPolyTime f encIn encPrecoloring) :
    ComputableInPolyTime (fun a => (f a).graph) encIn encGraph :=
  (ComputableInDegree.fst' computableInDegree_precoloringFields).computableInPolyTime.comp hf

theorem computableInPolyTime_precoloringColors {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → PrecoloringInstance} (hf : ComputableInPolyTime f encIn encPrecoloring) :
    ComputableInPolyTime (fun a => (f a).colors) encIn (encList encNat) :=
  (ComputableInDegree.fst'
    (ComputableInDegree.snd' computableInDegree_precoloringFields)).computableInPolyTime.comp hf

theorem computableInPolyTime_precoloringPartial {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → PrecoloringInstance} (hf : ComputableInPolyTime f encIn encPrecoloring) :
    ComputableInPolyTime (fun a => (f a).precoloring) encIn (encList (encPair encNat encNat)) :=
  (ComputableInDegree.snd'
    (ComputableInDegree.snd' computableInDegree_precoloringFields)).computableInPolyTime.comp hf

private theorem computableInDegree_elimForestFields :
    ComputableInDegree (fun F : ElimForestData => (F.parents, F.depth))
      encElimForestData (encPair (encList (encPair encNat encNat)) encNat) 1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

theorem computableInPolyTime_elimForestMk {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → List (ℕ × ℕ)} {d : γ → ℕ}
    (hp : ComputableInPolyTime p encIn (encList (encPair encNat encNat)))
    (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun a => (⟨p a, d a⟩ : ElimForestData)) encIn encElimForestData :=
  (hp.prod hd).of_enc_eq fun _ => rfl

theorem computableInPolyTime_elimForestParents {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ElimForestData} (hf : ComputableInPolyTime f encIn encElimForestData) :
    ComputableInPolyTime (fun a => (f a).parents) encIn (encList (encPair encNat encNat)) :=
  (ComputableInDegree.fst' computableInDegree_elimForestFields).computableInPolyTime.comp hf

theorem computableInPolyTime_elimForestDepth {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ElimForestData} (hf : ComputableInPolyTime f encIn encElimForestData) :
    ComputableInPolyTime (fun a => (f a).depth) encIn encNat :=
  (ComputableInDegree.snd' computableInDegree_elimForestFields).computableInPolyTime.comp hf

private theorem computableInDegree_binCSPTDFields :
    ComputableInDegree (fun I : BinCSPTDInstance => (I.csp, I.forest))
      encBinCSPTD (encPair encBinCSP encElimForestData) 1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

theorem computableInPolyTime_binCSPTDMk {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → BinCSPInstance} {f : γ → ElimForestData}
    (hc : ComputableInPolyTime c encIn encBinCSP)
    (hf : ComputableInPolyTime f encIn encElimForestData) :
    ComputableInPolyTime (fun a => (⟨c a, f a⟩ : BinCSPTDInstance)) encIn encBinCSPTD :=
  (hc.prod hf).of_enc_eq fun _ => rfl

theorem computableInPolyTime_binCSPTDCsp {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → BinCSPTDInstance} (hf : ComputableInPolyTime f encIn encBinCSPTD) :
    ComputableInPolyTime (fun a => (f a).csp) encIn encBinCSP :=
  (ComputableInDegree.fst' computableInDegree_binCSPTDFields).computableInPolyTime.comp hf

theorem computableInPolyTime_binCSPTDForest {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → BinCSPTDInstance} (hf : ComputableInPolyTime f encIn encBinCSPTD) :
    ComputableInPolyTime (fun a => (f a).forest) encIn encElimForestData :=
  (ComputableInDegree.snd' computableInDegree_binCSPTDFields).computableInPolyTime.comp hf

private theorem computableInDegree_listColoringTDFields :
    ComputableInDegree (fun I : ListColoringTDInstance => (I.lc, I.forest))
      encListColoringTD (encPair encListColoring encElimForestData) 1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

theorem computableInPolyTime_listColoringTDMk {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → ListColoringInstance} {f : γ → ElimForestData}
    (hl : ComputableInPolyTime l encIn encListColoring)
    (hf : ComputableInPolyTime f encIn encElimForestData) :
    ComputableInPolyTime (fun a => (⟨l a, f a⟩ : ListColoringTDInstance)) encIn encListColoringTD :=
  (hl.prod hf).of_enc_eq fun _ => rfl

theorem computableInPolyTime_listColoringTDLc {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ListColoringTDInstance} (hf : ComputableInPolyTime f encIn encListColoringTD) :
    ComputableInPolyTime (fun a => (f a).lc) encIn encListColoring :=
  (ComputableInDegree.fst' computableInDegree_listColoringTDFields).computableInPolyTime.comp hf

theorem computableInPolyTime_listColoringTDForest {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ListColoringTDInstance} (hf : ComputableInPolyTime f encIn encListColoringTD) :
    ComputableInPolyTime (fun a => (f a).forest) encIn encElimForestData :=
  (ComputableInDegree.snd' computableInDegree_listColoringTDFields).computableInPolyTime.comp hf

end ProblemDefs

end Papers.arxiv_2208_12543
