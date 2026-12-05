module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "State Complexity
   of Chromatic Memory in Infinite-Duration Games", arXiv:2201.09297,
   https://arxiv.org/abs/2201.09297. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Order.Defs.Unbundled
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Preliminaries for Chromatic Memory in Infinite-Duration Games

Core definitions and foundational lemmas for Alexander Kozachinskiy,
*"State Complexity of Chromatic Memory in Infinite-Duration Games"* (`arXiv:2201.09297`,
Section 2, `main.tex`).

## Main definitions

* `ColoredEdge` and `Arena`: finite deterministic two-player turn-based edge-colored arenas
  (Definition 1, `main.tex:189-191`).
* `FinitePath` and `InfPath`: finite (including zero-length `λ_v`) and infinite paths in an arena,
  with color projections into `List C` and `Cslib.ωSequence C`.
* `Strategy`, `FinitePath.IsConsistent`, `InfPath.IsConsistent`, `Arena.colorsFrom`,
  `Arena.colorsOn`: Player 0 strategies, consistent plays, and induced color sets.
* `Arena.IsWinningFrom`, `Arena.IsBetterFrom`, `Arena.IsAtLeastAsGoodFrom`: winning conditions and
  preference-relation comparisons between strategies.
* `MemoryStructure` (`Cslib.Automata.DA`), `MemoryStructure.IsChromatic`,
  `Strategy.IsMemoryStrategy`, `Strategy.IsStateStrategy`, `Strategy.IsChromaticStateStrategy`:
  general and chromatic finite-memory structures and strategies.

## Main results

* `isPreorder_atLeastAsGoodFrom` and `total_atLeastAsGoodFrom`: the "at least as good from `u`"
  relation is a total preorder on Player 0 strategies (`main.tex:228`).
* `Strategy.isStateStrategy_iff` and `Strategy.isChromaticStateStrategy_iff`: universe-polymorphic
  characterizations of `q`-state and chromatic `q`-state strategies over arbitrary finite state
  types.
* `Arena.exists_infPath_of_forall_prefix_finitePath`: Kőnig's lemma for finite arenas, lifting
  arbitrarily long consistent finite paths matching a color sequence to an infinite consistent path.
* `exists_maximal_of_total_preorder`: every nonempty finite set attains a maximum under a total
  preorder.
-/

public section

namespace Papers.arxiv_2201_09297

open Cslib

section ArenaDefs

/-- A directed colored edge `(source, col, target)` in an arena over node type `V` and color
type `C`. -/
@[ext]
structure ColoredEdge (V C : Type*) where
  /-- The source node of the edge (`source(e)`). -/
  source : V
  /-- The color of the edge (`col(e)`). -/
  col : C
  /-- The target node of the edge (`target(e)`). -/
  target : V
  deriving DecidableEq

/-- A finite two-player turn-based edge-colored arena `A = ⟨V, V₀, V₁, E⟩` over a color set `C`
(Definition 1, `main.tex:189-191`). Every node has positive out-degree. -/
@[ext]
structure Arena (V C : Type*) where
  /-- The set of nodes controlled by Player 0 (`V₀`). -/
  player0 : Set V
  /-- The set of nodes controlled by Player 1 (`V₁`). -/
  player1 : Set V
  /-- The finite set of colored directed edges (`E ⊆ V × C × V`). -/
  edges : Set (ColoredEdge V C)
  /-- The node set `V` is finite. -/
  finite_nodes : Finite V
  /-- `V₀` and `V₁` cover `V`. -/
  union_eq_univ : player0 ∪ player1 = Set.univ
  /-- `V₀` and `V₁` are disjoint (`V = V₀ ⊔ V₁`). -/
  disjoint_players : Disjoint player0 player1
  /-- The edge set `E` is finite. -/
  edges_finite : edges.Finite
  /-- Every node has positive out-degree. -/
  out_nonempty : ∀ s : V, ∃ e ∈ edges, e.source = s

variable {V C : Type*}

/-- Every node of an arena belongs to Player 0 or Player 1. -/
theorem Arena.mem_player0_or_player1 (A : Arena V C) (v : V) :
    v ∈ A.player0 ∨ v ∈ A.player1 := by
  have hv : v ∈ A.player0 ∪ A.player1 := by
    rw [A.union_eq_univ]
    trivial
  exact hv

/-- A node belongs to Player 1 if and only if it does not belong to Player 0. -/
theorem Arena.mem_player1_iff_not_mem_player0 (A : Arena V C) (v : V) :
    v ∈ A.player1 ↔ v ∉ A.player0 := by
  constructor
  · intro hv1 hv0
    exact Set.disjoint_left.mp A.disjoint_players hv0 hv1
  · intro hnot0
    exact (A.mem_player0_or_player1 v).resolve_left hnot0

/-- Choose an arbitrary outgoing edge from a node `v` in `A`. -/
noncomputable def Arena.defaultOutEdge (A : Arena V C) (v : V) : A.edges :=
  let h := A.out_nonempty v
  ⟨h.choose, h.choose_spec.1⟩

/-- The chosen default outgoing edge from `v` has source `v`. -/
@[simp]
theorem Arena.defaultOutEdge_source (A : Arena V C) (v : V) :
    (A.defaultOutEdge v).val.source = v :=
  (A.out_nonempty v).choose_spec.2

/-- The endpoint of a list of edges starting at `v` (`v` itself if the list is empty). -/
def edgeListTarget (v : V) (es : List (ColoredEdge V C)) : V :=
  match es.getLast? with
  | none => v
  | some e => e.target

@[simp]
theorem edgeListTarget_nil (v : V) : edgeListTarget (C := C) v [] = v := by rfl

@[simp]
theorem edgeListTarget_cons (v : V) (e : ColoredEdge V C) (es : List (ColoredEdge V C)) :
    edgeListTarget v (e :: es) = edgeListTarget e.target es := by
  unfold edgeListTarget
  cases es with
  | nil => rfl
  | cons e' es' =>
    rw [List.getLast?_cons_cons]
    cases h : (e' :: es').getLast? <;> simp [List.getLast?_eq_none_iff] at h ⊢

@[simp]
theorem edgeListTarget_append_singleton (v : V) (es : List (ColoredEdge V C))
    (e : ColoredEdge V C) :
    edgeListTarget v (es ++ [e]) = e.target := by
  simp [edgeListTarget]

theorem edgeListTarget_append (v : V) (es₁ es₂ : List (ColoredEdge V C)) :
    edgeListTarget v (es₁ ++ es₂) = edgeListTarget (edgeListTarget v es₁) es₂ := by
  induction es₁ generalizing v with
  | nil => simp
  | cons e es₁ ih => simp [ih]

/-- `A.IsValidEdgesFrom v es` states that `es` is a valid edge sequence starting from node `v`. -/
def Arena.IsValidEdgesFrom (A : Arena V C) : V → List A.edges → Prop
  | _, [] => True
  | v, e :: es => e.val.source = v ∧ A.IsValidEdgesFrom e.val.target es

@[simp]
theorem Arena.isValidEdgesFrom_nil (A : Arena V C) (v : V) :
    A.IsValidEdgesFrom v [] := trivial

theorem Arena.isValidEdgesFrom_cons (A : Arena V C) (v : V) (e : A.edges) (es : List A.edges) :
    A.IsValidEdgesFrom v (e :: es) ↔ e.val.source = v ∧ A.IsValidEdgesFrom e.val.target es :=
  Iff.rfl

/-- Concatenation criterion for valid edge sequences. -/
theorem Arena.isValidEdgesFrom_append (A : Arena V C) (v : V) (es₁ es₂ : List A.edges) :
    A.IsValidEdgesFrom v (es₁ ++ es₂) ↔
      A.IsValidEdgesFrom v es₁ ∧
        A.IsValidEdgesFrom (edgeListTarget v (es₁.map Subtype.val)) es₂ := by
  induction es₁ generalizing v with
  | nil => simp [IsValidEdgesFrom]
  | cons e es₁ ih =>
    simp only [List.cons_append, List.map_cons, edgeListTarget_cons, isValidEdgesFrom_cons, ih]
    tauto

/-- Every prefix of a valid edge sequence is valid. -/
theorem Arena.isValidEdgesFrom_take (A : Arena V C) {v : V} {es : List A.edges}
    (h : A.IsValidEdgesFrom v es) (k : ℕ) :
    A.IsValidEdgesFrom v (es.take k) := by
  have hsplit : es.take k ++ es.drop k = es := List.take_append_drop k es
  rw [← hsplit, A.isValidEdgesFrom_append] at h
  exact h.1

/-- A finite path in an arena `A` (including the zero-length path `λ_v` at each node `v`). -/
@[ext]
structure FinitePath (A : Arena V C) where
  /-- The starting node of the path (`source(p)`). -/
  source : V
  /-- The sequence of edges along the path (empty for `λ_v`). -/
  edges : List A.edges
  /-- Consecutive edges chain properly starting at `source`. -/
  valid : A.IsValidEdgesFrom source edges

/-- The zero-length path `λ_v` at a node `v`. -/
def FinitePath.nil {A : Arena V C} (v : V) : FinitePath A where
  source := v
  edges := []
  valid := trivial

@[simp]
theorem FinitePath.nil_source {A : Arena V C} (v : V) : (FinitePath.nil (A := A) v).source = v := by
  rfl

@[simp]
theorem FinitePath.nil_edges {A : Arena V C} (v : V) : (FinitePath.nil (A := A) v).edges = [] := by
  rfl

/-- The ending node (`target(p)`) of a finite path `p`. -/
def FinitePath.target {A : Arena V C} (p : FinitePath A) : V :=
  edgeListTarget p.source (p.edges.map Subtype.val)

theorem FinitePath.target_eq_edgeListTarget {A : Arena V C} (p : FinitePath A) :
    p.target = edgeListTarget p.source (p.edges.map Subtype.val) := by rfl

@[simp]
theorem FinitePath.target_nil {A : Arena V C} (v : V) :
    (FinitePath.nil (A := A) v).target = v := by rfl

/-- The color word `col(p) ∈ C*` of a finite path `p`. -/
def FinitePath.colors {A : Arena V C} (p : FinitePath A) : List C :=
  p.edges.map (fun e ↦ e.val.col)

theorem FinitePath.colors_eq_map {A : Arena V C} (p : FinitePath A) :
    p.colors = p.edges.map (fun e ↦ e.val.col) := by rfl

@[simp]
theorem FinitePath.colors_nil {A : Arena V C} (v : V) :
    (FinitePath.nil (A := A) v).colors = [] := by rfl

@[simp]
theorem FinitePath.length_colors {A : Arena V C} (p : FinitePath A) :
    p.colors.length = p.edges.length := by
  simp [FinitePath.colors]

/-- Append one edge `e` starting at `p.target` to the end of a finite path `p`. -/
def FinitePath.snoc {A : Arena V C} (p : FinitePath A) (e : A.edges)
    (hsrc : e.val.source = p.target) : FinitePath A where
  source := p.source
  edges := p.edges ++ [e]
  valid := by
    rw [A.isValidEdgesFrom_append]
    exact ⟨p.valid, hsrc, trivial⟩

@[simp]
theorem FinitePath.snoc_source {A : Arena V C} (p : FinitePath A) (e : A.edges)
    (hsrc : e.val.source = p.target) :
    (p.snoc e hsrc).source = p.source := by rfl

@[simp]
theorem FinitePath.snoc_edges {A : Arena V C} (p : FinitePath A) (e : A.edges)
    (hsrc : e.val.source = p.target) :
    (p.snoc e hsrc).edges = p.edges ++ [e] := by rfl

@[simp]
theorem FinitePath.snoc_target {A : Arena V C} (p : FinitePath A) (e : A.edges)
    (hsrc : e.val.source = p.target) :
    (p.snoc e hsrc).target = e.val.target := by
  simp [FinitePath.target, FinitePath.snoc]

@[simp]
theorem FinitePath.snoc_colors {A : Arena V C} (p : FinitePath A) (e : A.edges)
    (hsrc : e.val.source = p.target) :
    (p.snoc e hsrc).colors = p.colors ++ [e.val.col] := by
  simp [FinitePath.colors, FinitePath.snoc]

/-- Prefix of a finite path `p` consisting of its first `k` edges. -/
def FinitePath.take {A : Arena V C} (p : FinitePath A) (k : ℕ) : FinitePath A where
  source := p.source
  edges := p.edges.take k
  valid := A.isValidEdgesFrom_take p.valid k

@[simp]
theorem FinitePath.take_source {A : Arena V C} (p : FinitePath A) (k : ℕ) :
    (p.take k).source = p.source := by rfl

@[simp]
theorem FinitePath.take_edges {A : Arena V C} (p : FinitePath A) (k : ℕ) :
    (p.take k).edges = p.edges.take k := by rfl

@[simp]
theorem FinitePath.take_zero {A : Arena V C} (p : FinitePath A) :
    p.take 0 = FinitePath.nil p.source := by
  ext <;> simp

@[simp]
theorem FinitePath.take_colors {A : Arena V C} (p : FinitePath A) (k : ℕ) :
    (p.take k).colors = p.colors.take k := by
  simp [FinitePath.colors, List.map_take]

theorem FinitePath.take_eq_self {A : Arena V C} {p : FinitePath A} {k : ℕ}
    (hk : p.edges.length ≤ k) : p.take k = p := by
  ext
  · rfl
  · simp [List.take_of_length_le hk]

theorem FinitePath.take_take {A : Arena V C} (p : FinitePath A) (k m : ℕ) :
    (p.take m).take k = p.take (min k m) := by
  ext
  · rfl
  · simp [List.take_take]

theorem FinitePath.take_snoc_of_le {A : Arena V C} (p : FinitePath A) (e : A.edges)
    (hsrc : e.val.source = p.target) {k : ℕ} (hk : k ≤ p.edges.length) :
    (p.snoc e hsrc).take k = p.take k := by
  ext
  · rfl
  · simp [List.take_append_of_le_length hk]

/-- The `i`-th edge of a finite path `p` starts at `(p.take i).target`. -/
theorem FinitePath.getElem_source {A : Arena V C} (p : FinitePath A) {i : ℕ}
    (hi : i < p.edges.length) :
    p.edges[i].val.source = (p.take i).target := by
  have hsplit : p.edges = p.edges.take i ++ p.edges[i] :: p.edges.drop (i + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hvalid := p.valid
  rw [hsplit, A.isValidEdgesFrom_append] at hvalid
  exact hvalid.2.1

/-- The target of `p.take (i + 1)` is the target of `p.edges[i]`. -/
theorem FinitePath.take_succ_target {A : Arena V C} (p : FinitePath A) {i : ℕ}
    (hi : i < p.edges.length) :
    (p.take (i + 1)).target = p.edges[i].val.target := by
  have htake : p.edges.take (i + 1) = p.edges.take i ++ [p.edges[i]] :=
    List.take_succ_eq_append_getElem hi
  simp only [FinitePath.target, FinitePath.take_edges, htake, List.map_append, List.map_singleton,
    edgeListTarget_append_singleton]

/-- Concatenation of two finite paths when `p.target = q.source`. -/
def FinitePath.append {A : Arena V C} (p q : FinitePath A) (h : p.target = q.source) :
    FinitePath A where
  source := p.source
  edges := p.edges ++ q.edges
  valid := by
    rw [A.isValidEdgesFrom_append]
    refine ⟨p.valid, ?_⟩
    change A.IsValidEdgesFrom p.target q.edges
    rw [h]
    exact q.valid

@[simp]
theorem FinitePath.append_source {A : Arena V C} (p q : FinitePath A) (h : p.target = q.source) :
    (p.append q h).source = p.source := by rfl

@[simp]
theorem FinitePath.append_edges {A : Arena V C} (p q : FinitePath A) (h : p.target = q.source) :
    (p.append q h).edges = p.edges ++ q.edges := by rfl

@[simp]
theorem FinitePath.append_target {A : Arena V C} (p q : FinitePath A) (h : p.target = q.source) :
    (p.append q h).target = q.target := by
  simp only [FinitePath.target, FinitePath.append, List.map_append, edgeListTarget_append]
  change edgeListTarget p.target (q.edges.map Subtype.val) =
    edgeListTarget q.source (q.edges.map Subtype.val)
  rw [h]

@[simp]
theorem FinitePath.append_colors {A : Arena V C} (p q : FinitePath A) (h : p.target = q.source) :
    (p.append q h).colors = p.colors ++ q.colors := by
  simp [FinitePath.colors, FinitePath.append]

/-- Right-induction principle on finite paths: every path is either `nil v` or `p'.snoc e hsrc`. -/
theorem FinitePath.reverseRecOn {A : Arena V C} {motive : FinitePath A → Prop}
    (p : FinitePath A)
    (nil : ∀ v : V, motive (FinitePath.nil v))
    (snoc : ∀ (p' : FinitePath A) (e : A.edges) (hsrc : e.val.source = p'.target),
      motive p' → motive (p'.snoc e hsrc)) :
    motive p := by
  rcases p with ⟨s, es, hvalid⟩
  induction es using List.reverseRecOn with
  | nil => exact nil s
  | append_singleton es e ih =>
    rw [A.isValidEdgesFrom_append] at hvalid
    let p' : FinitePath A := ⟨s, es, hvalid.1⟩
    have hsrc : e.val.source = p'.target := hvalid.2.1
    exact snoc p' e hsrc (ih hvalid.1)

/-- An infinite path in an arena `A`: an infinite sequence of arena edges whose targets and sources
match consecutively. -/
@[ext]
structure InfPath (A : Arena V C) where
  /-- The infinite sequence of edges traversed by the path. -/
  edges : ωSequence A.edges
  /-- Consecutive edges match target-to-source. -/
  chain : ∀ i : ℕ, (edges i).val.target = (edges (i + 1)).val.source

/-- The starting node (`source(P)`) of an infinite path `P`. -/
def InfPath.source {A : Arena V C} (P : InfPath A) : V :=
  (P.edges 0).val.source

theorem InfPath.source_eq {A : Arena V C} (P : InfPath A) :
    P.source = (P.edges 0).val.source := by rfl

/-- The infinite color sequence `col(P) ∈ C^ω` of an infinite path `P`. -/
def InfPath.colors {A : Arena V C} (P : InfPath A) : ωSequence C :=
  P.edges.map (fun e ↦ e.val.col)

@[simp]
theorem InfPath.colors_apply {A : Arena V C} (P : InfPath A) (i : ℕ) :
    P.colors i = (P.edges i).val.col := by rfl

/-- The finite prefix of length `k` of an infinite path `P`. -/
def InfPath.prefixPath {A : Arena V C} (P : InfPath A) (k : ℕ) : FinitePath A where
  source := P.source
  edges := P.edges.take k
  valid := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ωSequence.take_succ', A.isValidEdgesFrom_append]
      refine ⟨ih, ?_, trivial⟩
      cases k with
      | zero => rfl
      | succ m =>
        rw [ωSequence.take_succ', List.map_append, List.map_singleton,
          edgeListTarget_append_singleton]
        exact (P.chain m).symm

@[simp]
theorem InfPath.prefixPath_source {A : Arena V C} (P : InfPath A) (k : ℕ) :
    (P.prefixPath k).source = P.source := by rfl

@[simp]
theorem InfPath.prefixPath_edges {A : Arena V C} (P : InfPath A) (k : ℕ) :
    (P.prefixPath k).edges = P.edges.take k := by rfl

@[simp]
theorem InfPath.prefixPath_zero {A : Arena V C} (P : InfPath A) :
    P.prefixPath 0 = FinitePath.nil P.source := by
  ext <;> simp

@[simp]
theorem InfPath.prefixPath_colors {A : Arena V C} (P : InfPath A) (k : ℕ) :
    (P.prefixPath k).colors = P.colors.take k := by
  change (P.edges.take k).map (fun e ↦ e.val.col) = (P.edges.map (fun e ↦ e.val.col)).take k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ωSequence.take_succ', List.map_append, List.map_singleton, ih, ωSequence.take_succ']
    rfl

theorem InfPath.prefixPath_target {A : Arena V C} (P : InfPath A) (k : ℕ) :
    (P.prefixPath k).target = (P.edges k).val.source := by
  cases k with
  | zero => rfl
  | succ m =>
    simp only [FinitePath.target, InfPath.prefixPath, ωSequence.take_succ', List.map_append,
      List.map_singleton, edgeListTarget_append_singleton]
    exact P.chain m

theorem InfPath.prefixPath_take {A : Arena V C} (P : InfPath A) {i k : ℕ} (hik : i ≤ k) :
    (P.prefixPath k).take i = P.prefixPath i := by
  ext
  · rfl
  · simp [Nat.min_eq_right hik]

end ArenaDefs

section StrategyDefs

variable {V C : Type*}

/-- A strategy of Player 0 in an arena `A`: maps every finite path ending in `V₀` to an outgoing
edge from its endpoint (`main.tex:204-206`). -/
@[ext]
structure Strategy (A : Arena V C) where
  /-- The edge chosen by Player 0 after a finite path `p` ending in `V₀`. -/
  move : (p : FinitePath A) → p.target ∈ A.player0 → A.edges
  /-- The chosen edge starts at `p.target`. -/
  move_source : ∀ (p : FinitePath A) (hp : p.target ∈ A.player0), (move p hp).val.source = p.target

/-- A finite path `p` is consistent with a Player 0 strategy `S` (`main.tex:212-216`). -/
def FinitePath.IsConsistent {A : Arena V C} (p : FinitePath A) (S : Strategy A) : Prop :=
  ∀ (i : ℕ) (hi : i < p.edges.length) (hv : (p.take i).target ∈ A.player0),
    p.edges[i] = S.move (p.take i) hv

theorem FinitePath.isConsistent_iff {A : Arena V C} (p : FinitePath A) (S : Strategy A) :
    p.IsConsistent S ↔
      ∀ (i : ℕ) (hi : i < p.edges.length) (hv : (p.take i).target ∈ A.player0),
        p.edges[i] = S.move (p.take i) hv := Iff.rfl

@[simp]
theorem FinitePath.isConsistent_nil {A : Arena V C} (v : V) (S : Strategy A) :
    (FinitePath.nil (A := A) v).IsConsistent S := by
  intro i hi
  simp at hi

/-- Consistency of a `snoc` extension `p.snoc e hsrc` with a strategy `S`. -/
theorem FinitePath.isConsistent_snoc_iff {A : Arena V C} (p : FinitePath A) (e : A.edges)
    (hsrc : e.val.source = p.target) (S : Strategy A) :
    (p.snoc e hsrc).IsConsistent S ↔
      p.IsConsistent S ∧ ∀ hv : p.target ∈ A.player0, e = S.move p hv := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi hv
      have hi' : i < (p.snoc e hsrc).edges.length := by simp; omega
      have htake : (p.snoc e hsrc).take i = p.take i := p.take_snoc_of_le e hsrc (Nat.le_of_lt hi)
      have hv' : ((p.snoc e hsrc).take i).target ∈ A.player0 := htake ▸ hv
      have hstep := h i hi' hv'
      have helem : (p.snoc e hsrc).edges[i]'hi' = p.edges[i]'hi := by
        simp [FinitePath.snoc, List.getElem_append_left hi]
      rw [helem] at hstep
      simpa [htake] using hstep
    · intro hv
      have hi' : p.edges.length < (p.snoc e hsrc).edges.length := by simp
      have htake : (p.snoc e hsrc).take p.edges.length = p := by
        rw [p.take_snoc_of_le e hsrc le_rfl, p.take_eq_self le_rfl]
      have hv' : ((p.snoc e hsrc).take p.edges.length).target ∈ A.player0 := by
        rw [htake]
        exact hv
      have hstep := h p.edges.length hi' hv'
      have helem : (p.snoc e hsrc).edges[p.edges.length]'hi' = e := by
        simp [FinitePath.snoc]
      rw [helem] at hstep
      simpa [htake] using hstep
  · rintro ⟨hp, he⟩ i hi hv
    simp only [FinitePath.snoc_edges, List.length_append, List.length_singleton] at hi
    by_cases hlt : i < p.edges.length
    · have htake : (p.snoc e hsrc).take i = p.take i := p.take_snoc_of_le e hsrc (Nat.le_of_lt hlt)
      have helem : (p.snoc e hsrc).edges[i] = p.edges[i] := by
        simp [FinitePath.snoc, List.getElem_append_left hlt]
      rw [helem]
      have hv' : (p.take i).target ∈ A.player0 := htake ▸ hv
      simpa [htake] using hp i hlt hv'
    · have hi_eq : i = p.edges.length := by omega
      subst hi_eq
      have htake : (p.snoc e hsrc).take p.edges.length = p := by
        rw [p.take_snoc_of_le e hsrc le_rfl, p.take_eq_self le_rfl]
      have helem : (p.snoc e hsrc).edges[p.edges.length] = e := by
        simp [FinitePath.snoc]
      rw [helem]
      have hv' : p.target ∈ A.player0 := htake ▸ hv
      simpa [htake] using he hv'

/-- Every prefix of a consistent finite path is consistent. -/
theorem FinitePath.IsConsistent.take {A : Arena V C} {p : FinitePath A} {S : Strategy A}
    (hp : p.IsConsistent S) (k : ℕ) : (p.take k).IsConsistent S := by
  intro i hi hv
  have hik : i < k := by
    simp only [FinitePath.take_edges, List.length_take] at hi
    omega
  have hil : i < p.edges.length := by
    simp only [FinitePath.take_edges, List.length_take] at hi
    omega
  have htake : (p.take k).take i = p.take i := by
    rw [p.take_take, Nat.min_eq_left (Nat.le_of_lt hik)]
  have helem : (p.take k).edges[i] = p.edges[i] := by simp
  rw [helem]
  have hv' : (p.take i).target ∈ A.player0 := htake ▸ hv
  simpa [htake] using hp i hil hv'

/-- An infinite path `P` is consistent with a Player 0 strategy `S` (`main.tex:212-216`). -/
def InfPath.IsConsistent {A : Arena V C} (P : InfPath A) (S : Strategy A) : Prop :=
  ∀ (i : ℕ) (hv : (P.prefixPath i).target ∈ A.player0), P.edges i = S.move (P.prefixPath i) hv

theorem InfPath.isConsistent_iff {A : Arena V C} (P : InfPath A) (S : Strategy A) :
    P.IsConsistent S ↔
      ∀ (i : ℕ) (hv : (P.prefixPath i).target ∈ A.player0),
        P.edges i = S.move (P.prefixPath i) hv := Iff.rfl

/-- An infinite path is consistent with `S` iff every finite prefix of it is consistent with `S`. -/
theorem InfPath.isConsistent_iff_forall_prefixPath {A : Arena V C} (P : InfPath A)
    (S : Strategy A) :
    P.IsConsistent S ↔ ∀ k : ℕ, (P.prefixPath k).IsConsistent S := by
  constructor
  · intro hP k i hi hv
    have hik : i < k := by simpa using hi
    have htake : (P.prefixPath k).take i = P.prefixPath i := P.prefixPath_take (Nat.le_of_lt hik)
    have helem : (P.prefixPath k).edges[i] = P.edges i := by
      simp [InfPath.prefixPath]
    rw [helem]
    have hv' : (P.prefixPath i).target ∈ A.player0 := htake ▸ hv
    simpa [htake] using hP i hv'
  · intro h i hv
    have hstep := h (i + 1) i (by simp)
    have htake : (P.prefixPath (i + 1)).take i = P.prefixPath i := P.prefixPath_take (Nat.le_succ i)
    have helem : (P.prefixPath (i + 1)).edges[i]'(by simp) = P.edges i := by
      simp [InfPath.prefixPath]
    have hv' : ((P.prefixPath (i + 1)).take i).target ∈ A.player0 := htake ▸ hv
    have hres := hstep hv'
    rw [helem] at hres
    simpa [htake] using hres

private noncomputable def extendStep {A : Arena V C} (S : Strategy A) (p : FinitePath A) :
    FinitePath A := by
  classical
  exact if hv : p.target ∈ A.player0 then
    p.snoc (S.move p hv) (S.move_source p hv)
  else
    p.snoc (A.defaultOutEdge p.target) (A.defaultOutEdge_source p.target)

private noncomputable def extendEdge {A : Arena V C} (S : Strategy A) (p : FinitePath A) :
    A.edges := by
  classical
  exact if hv : p.target ∈ A.player0 then S.move p hv else A.defaultOutEdge p.target

private theorem extendEdge_source {A : Arena V C} (S : Strategy A) (p : FinitePath A) :
    (extendEdge S p).val.source = p.target := by
  classical
  unfold extendEdge
  split_ifs with hv
  · exact S.move_source p hv
  · exact A.defaultOutEdge_source p.target

private theorem extendStep_eq_snoc {A : Arena V C} (S : Strategy A) (p : FinitePath A) :
    extendStep S p = p.snoc (extendEdge S p) (extendEdge_source S p) := by
  classical
  unfold extendStep extendEdge
  split_ifs <;> rfl

private theorem extendStep_isConsistent {A : Arena V C} (S : Strategy A) {p : FinitePath A}
    (hp : p.IsConsistent S) : (extendStep S p).IsConsistent S := by
  classical
  rw [extendStep_eq_snoc, FinitePath.isConsistent_snoc_iff]
  refine ⟨hp, fun hv ↦ ?_⟩
  simp [extendEdge, hv]

private theorem extendStep_iter_source {A : Arena V C} (S : Strategy A) (p : FinitePath A)
    (k : ℕ) : ((extendStep S)^[k] p).source = p.source := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', extendStep_eq_snoc, FinitePath.snoc_source, ih]

private theorem extendStep_iter_length {A : Arena V C} (S : Strategy A) (p : FinitePath A)
    (k : ℕ) : ((extendStep S)^[k] p).edges.length = p.edges.length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', extendStep_eq_snoc, FinitePath.snoc_edges,
      List.length_append, List.length_singleton, ih, Nat.add_assoc]

private theorem extendStep_iter_isConsistent {A : Arena V C} (S : Strategy A) {p : FinitePath A}
    (hp : p.IsConsistent S) (k : ℕ) : ((extendStep S)^[k] p).IsConsistent S := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact extendStep_isConsistent S ih

private theorem extendStep_iter_take {A : Arena V C} (S : Strategy A) (p : FinitePath A)
    {k m : ℕ} (hkm : k ≤ m) :
    (((extendStep S)^[m] p).take (p.edges.length + k)) = (extendStep S)^[k] p := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk
    simpa using p.take_eq_self le_rfl
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h
      exact ((extendStep S)^[m + 1] p).take_eq_self (le_of_eq (extendStep_iter_length S p (m + 1)))
    · have hkm' : k ≤ m := by omega
      rw [Function.iterate_succ_apply', extendStep_eq_snoc, FinitePath.take_snoc_of_le]
      · exact ih hkm'
      · rw [extendStep_iter_length]; omega

/-- Every finite path `p` consistent with `S` extends to an infinite path consistent with `S`. -/
theorem FinitePath.exists_infPath_consistent_extending {A : Arena V C} (p : FinitePath A)
    (S : Strategy A) (hp : p.IsConsistent S) :
    ∃ P : InfPath A,
      P.source = p.source ∧ P.IsConsistent S ∧ P.prefixPath p.edges.length = p := by
  let seq : ℕ → A.edges := fun i ↦
    if hi : i < p.edges.length then
      p.edges[i]
    else
      extendEdge S ((extendStep S)^[i - p.edges.length] p)
  have hpref : ∀ m : ℕ, (ωSequence.mk seq).take (p.edges.length + m) =
      ((extendStep S)^[m] p).edges := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, Function.iterate_zero_apply]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        rw [ωSequence.take_get]
        simp [seq, hi₂]
    | succ m ih =>
      rw [← Nat.add_assoc, ωSequence.take_succ', ih, Function.iterate_succ_apply',
        extendStep_eq_snoc, FinitePath.snoc_edges]
      have hnot : ¬ (p.edges.length + m < p.edges.length) := by omega
      simp [seq, hnot]
  have htarget : ∀ i : ℕ, (seq i).val.target = (seq (i + 1)).val.source := by
    intro i
    by_cases hi : i + 1 < p.edges.length
    · have hi0 : i < p.edges.length := by omega
      simp only [seq, hi0, hi, ↓reduceDIte]
      rw [p.getElem_source hi, p.take_succ_target hi0]
    · by_cases hi0 : i < p.edges.length
      · have hieq : i + 1 = p.edges.length := by omega
        simp only [seq, hi0, ↓reduceDIte, hieq, lt_self_iff_false, Nat.sub_self,
          Function.iterate_zero_apply]
        rw [extendEdge_source, ← p.take_succ_target hi0, hieq, p.take_eq_self le_rfl]
      · have hsub : i + 1 - p.edges.length = (i - p.edges.length) + 1 := by omega
        simp only [seq, hi0, hi, ↓reduceDIte, hsub, Function.iterate_succ_apply',
          extendEdge_source, extendStep_eq_snoc, FinitePath.snoc_target]
  let P : InfPath A := ⟨ωSequence.mk seq, htarget⟩
  have hPsrc : P.source = p.source := by
    change (seq 0).val.source = p.source
    by_cases h0 : 0 < p.edges.length
    · simp only [seq, h0, ↓reduceDIte]
      simpa using p.getElem_source h0
    · simp only [seq, h0, ↓reduceDIte, Nat.zero_sub, Function.iterate_zero_apply]
      rw [extendEdge_source]
      have hempty : p.edges = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [FinitePath.target, hempty]
  have hPpref : ∀ m : ℕ, P.prefixPath (p.edges.length + m) = (extendStep S)^[m] p := by
    intro m
    apply FinitePath.ext
    · rw [InfPath.prefixPath_source, hPsrc, extendStep_iter_source]
    · exact hpref m
  refine ⟨P, hPsrc, ?_, ?_⟩
  · rw [InfPath.isConsistent_iff_forall_prefixPath]
    intro k
    have hle : k ≤ p.edges.length + k := Nat.le_add_left k p.edges.length
    rw [← P.prefixPath_take hle, hPpref k]
    exact (extendStep_iter_isConsistent S hp k).take k
  · simpa using hPpref 0

/-- The set `col(S, v) ⊆ C^ω` of color sequences of infinite plays from `v` consistent with `S`
(`main.tex:218`). -/
def Arena.colorsFrom {A : Arena V C} (S : Strategy A) (v : V) : Set (ωSequence C) :=
  { α | ∃ P : InfPath A, P.source = v ∧ P.IsConsistent S ∧ P.colors = α }

/-- The set `col(S, U) = ⋃ v ∈ U, col(S, v)` (`main.tex:218`). -/
def Arena.colorsOn {A : Arena V C} (S : Strategy A) (U : Set V) : Set (ωSequence C) :=
  ⋃ v ∈ U, A.colorsFrom S v

theorem Arena.mem_colorsFrom_iff {A : Arena V C} (S : Strategy A) (v : V) (α : ωSequence C) :
    α ∈ A.colorsFrom S v ↔ ∃ P : InfPath A, P.source = v ∧ P.IsConsistent S ∧ P.colors = α :=
  Iff.rfl

theorem Arena.mem_colorsOn_iff {A : Arena V C} (S : Strategy A) (U : Set V) (α : ωSequence C) :
    α ∈ A.colorsOn S U ↔ ∃ v ∈ U, α ∈ A.colorsFrom S v := by
  simp [Arena.colorsOn]

/-- From every node `v`, there is at least one infinite play consistent with `S`. -/
theorem Arena.colorsFrom_nonempty (A : Arena V C) (S : Strategy A) (v : V) :
    (A.colorsFrom S v).Nonempty := by
  obtain ⟨P, hsrc, hcons, _⟩ :=
    (FinitePath.nil (A := A) v).exists_infPath_consistent_extending S
      (FinitePath.isConsistent_nil v S)
  exact ⟨P.colors, P, hsrc, hcons, rfl⟩

/-- `S` is winning from `v` with respect to a winning condition `W ⊆ C^ω` (`main.tex:220`). -/
def Arena.IsWinningFrom (A : Arena V C) (S : Strategy A) (v : V) (W : Set (ωSequence C)) : Prop :=
  A.colorsFrom S v ⊆ W

theorem Arena.isWinningFrom_iff (A : Arena V C) (S : Strategy A) (v : V) (W : Set (ωSequence C)) :
    A.IsWinningFrom S v W ↔ A.colorsFrom S v ⊆ W := Iff.rfl

/-- `S₁` is strictly better than `S₂` from `u` w.r.t. a preference relation `pref`
(`main.tex:226`). -/
def Arena.IsBetterFrom (A : Arena V C) (pref : ωSequence C → ωSequence C → Prop)
    (S₁ S₂ : Strategy A) (u : V) : Prop :=
  ∃ β ∈ A.colorsFrom S₂ u, ∀ α ∈ A.colorsFrom S₁ u, ¬ pref α β

/-- `S₂` is at least as good as `S₁` from `u` w.r.t. a preference relation `pref`
(`main.tex:226`). -/
def Arena.IsAtLeastAsGoodFrom (A : Arena V C) (pref : ωSequence C → ωSequence C → Prop)
    (S₂ S₁ : Strategy A) (u : V) : Prop :=
  ∀ β ∈ A.colorsFrom S₂ u, ∃ α ∈ A.colorsFrom S₁ u, pref α β

theorem Arena.isAtLeastAsGoodFrom_iff (A : Arena V C)
    (pref : ωSequence C → ωSequence C → Prop) (S₂ S₁ : Strategy A) (u : V) :
    A.IsAtLeastAsGoodFrom pref S₂ S₁ u ↔
      ∀ β ∈ A.colorsFrom S₂ u, ∃ α ∈ A.colorsFrom S₁ u, pref α β := Iff.rfl

/-- `S₂` is at least as good as `S₁` from `u` iff `S₁` is not better than `S₂` from `u`
(`main.tex:226`). -/
theorem Arena.isAtLeastAsGoodFrom_iff_not_isBetterFrom (A : Arena V C)
    (pref : ωSequence C → ωSequence C → Prop) (S₂ S₁ : Strategy A) (u : V) :
    A.IsAtLeastAsGoodFrom pref S₂ S₁ u ↔ ¬ A.IsBetterFrom pref S₁ S₂ u := by
  unfold Arena.IsAtLeastAsGoodFrom Arena.IsBetterFrom
  push Not
  rfl

/-- For any total preorder `pref` on `C^ω` and node `u`, "at least as good from `u`" is a preorder
on Player 0 strategies (`main.tex:228`). -/
theorem isPreorder_atLeastAsGoodFrom (A : Arena V C)
    (pref : ωSequence C → ωSequence C → Prop) (hpre : IsPreorder (ωSequence C) pref) (u : V) :
    IsPreorder (Strategy A) (fun S₁ S₂ ↦ A.IsAtLeastAsGoodFrom pref S₂ S₁ u) where
  refl S β hβ := ⟨β, hβ, hpre.refl β⟩
  trans S₁ S₂ S₃ h₁₂ h₂₃ γ hγ := by
    obtain ⟨β, hβ, hβγ⟩ := h₂₃ γ hγ
    obtain ⟨α, hα, hαβ⟩ := h₁₂ β hβ
    exact ⟨α, hα, hpre.trans α β γ hαβ hβγ⟩

/-- For any total preorder `pref` on `C^ω` and node `u`, "at least as good from `u`" is total on
Player 0 strategies (`main.tex:228`). -/
theorem total_atLeastAsGoodFrom (A : Arena V C)
    (pref : ωSequence C → ωSequence C → Prop) (htot : Std.Total pref) (u : V) :
    Std.Total (fun S₁ S₂ : Strategy A ↦ A.IsAtLeastAsGoodFrom pref S₂ S₁ u) where
  total S₁ S₂ := by
    by_cases h : A.IsAtLeastAsGoodFrom pref S₂ S₁ u
    · exact Or.inl h
    · right
      unfold Arena.IsAtLeastAsGoodFrom at h
      push Not at h
      obtain ⟨β, hβ, hnot⟩ := h
      intro α hα
      exact ⟨β, hβ, (htot.total α β).resolve_left (hnot α hα)⟩

end StrategyDefs

section MemoryDefs

variable {V C : Type*}

/-- A memory structure in an arena `A` with state type `M` is a deterministic automaton
(`Cslib.Automata.DA`) over the edge set `A.edges` (`main.tex:231-237`). -/
abbrev MemoryStructure (A : Arena V C) (M : Type*) := Cslib.Automata.DA M A.edges

/-- A memory structure is chromatic if its transition depends only on edge colors
(`main.tex:239`). -/
def MemoryStructure.IsChromatic {A : Arena V C} {M : Type*} (mem : MemoryStructure A M) : Prop :=
  ∃ σ : M → C → M, ∀ (m : M) (e : A.edges), mem.tr m e = σ m e.val.col

theorem MemoryStructure.isChromatic_iff {A : Arena V C} {M : Type*} (mem : MemoryStructure A M) :
    mem.IsChromatic ↔ ∃ σ : M → C → M, ∀ (m : M) (e : A.edges), mem.tr m e = σ m e.val.col :=
  Iff.rfl

/-- Evaluating a chromatic memory structure on a list of edges equals evaluating its color
transition function `σ` on the list of colors. -/
theorem MemoryStructure.mtr_eq_foldl_colors {A : Arena V C} {M : Type*}
    (mem : MemoryStructure A M) {σ : M → C → M}
    (hσ : ∀ (m : M) (e : A.edges), mem.tr m e = σ m e.val.col) (m : M) (es : List A.edges) :
    mem.mtr m es = (FLTS.mk σ).mtr m (es.map (fun e ↦ e.val.col)) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    change (e :: es).foldl mem.tr m = (e.val.col :: es.map (fun e ↦ e.val.col)).foldl σ m
    simp only [List.foldl_cons, hσ]
    exact ih (σ m e.val.col)

/-- Transport a memory structure along an equivalence `e : M ≃ M'`. -/
def MemoryStructure.reindex {A : Arena V C} {M M' : Type*} (e : M ≃ M')
    (mem : MemoryStructure A M) : MemoryStructure A M' where
  tr s edge := e (mem.tr (e.symm s) edge)
  start := e mem.start

theorem MemoryStructure.mtr_reindex {A : Arena V C} {M M' : Type*} (e : M ≃ M')
    (mem : MemoryStructure A M) (s : M) (es : List A.edges) :
    (mem.reindex e).mtr (e s) es = e (mem.mtr s es) := by
  induction es generalizing s with
  | nil => rfl
  | cons edge es ih =>
    change (edge :: es).foldl (mem.reindex e).tr (e s) = e ((edge :: es).foldl mem.tr s)
    simp only [List.foldl_cons, MemoryStructure.reindex, Equiv.symm_apply_apply]
    exact ih (mem.tr s edge)

theorem MemoryStructure.isChromatic_reindex {A : Arena V C} {M M' : Type*} (e : M ≃ M')
    {mem : MemoryStructure A M} (h : mem.IsChromatic) :
    (mem.reindex e).IsChromatic := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun s c ↦ e (σ (e.symm s) c), fun s edge ↦ ?_⟩
  simp [MemoryStructure.reindex, hσ]

/-- A strategy `S` is a `mem`-strategy if its choice at `p` depends only on `p.target` and the
state of `mem` after reading `p.edges` (`main.tex:244-245`). -/
def Strategy.IsMemoryStrategy {A : Arena V C} (S : Strategy A) {M : Type*}
    (mem : MemoryStructure A M) : Prop :=
  ∀ (p₁ p₂ : FinitePath A) (h₁ : p₁.target ∈ A.player0) (h₂ : p₂.target ∈ A.player0),
    p₁.target = p₂.target →
    mem.mtr mem.start p₁.edges = mem.mtr mem.start p₂.edges →
    S.move p₁ h₁ = S.move p₂ h₂

theorem Strategy.move_eq_of_isMemoryStrategy {A : Arena V C} {S : Strategy A} {M : Type*}
    {mem : MemoryStructure A M} (hS : S.IsMemoryStrategy mem)
    {p₁ p₂ : FinitePath A} (h₁ : p₁.target ∈ A.player0) (h₂ : p₂.target ∈ A.player0)
    (htgt : p₁.target = p₂.target)
    (hstate : mem.mtr mem.start p₁.edges = mem.mtr mem.start p₂.edges) :
    S.move p₁ h₁ = S.move p₂ h₂ :=
  hS p₁ p₂ h₁ h₂ htgt hstate

theorem Strategy.isMemoryStrategy_reindex {A : Arena V C} {S : Strategy A} {M M' : Type*}
    (e : M ≃ M') {mem : MemoryStructure A M} (hS : S.IsMemoryStrategy mem) :
    S.IsMemoryStrategy (mem.reindex e) := by
  intro p₁ p₂ h₁ h₂ htarget hstate
  have hstart : (mem.reindex e).start = e mem.start := rfl
  rw [hstart, mem.mtr_reindex, mem.mtr_reindex] at hstate
  exact hS p₁ p₂ h₁ h₂ htarget (e.injective hstate)

/-- Construct a strategy directly from a memory structure `mem` and a next-move function
(`main.tex:246`). -/
def Strategy.ofMemory {A : Arena V C} {M : Type*} (mem : MemoryStructure A M)
    (next : (v : V) → v ∈ A.player0 → M → A.edges)
    (hsrc : ∀ (v : V) (hv : v ∈ A.player0) (m : M), (next v hv m).val.source = v) :
    Strategy A where
  move p hp := next p.target hp (mem.mtr mem.start p.edges)
  move_source p hp := hsrc p.target hp _

@[simp]
theorem Strategy.ofMemory_move {A : Arena V C} {M : Type*} (mem : MemoryStructure A M)
    (next : (v : V) → v ∈ A.player0 → M → A.edges)
    (hsrc : ∀ (v : V) (hv : v ∈ A.player0) (m : M), (next v hv m).val.source = v)
    (p : FinitePath A) (hp : p.target ∈ A.player0) :
    (Strategy.ofMemory mem next hsrc).move p hp = next p.target hp (mem.mtr mem.start p.edges) := by
  rfl

/-- Every strategy built by `Strategy.ofMemory mem` is a `mem`-strategy. -/
theorem Strategy.isMemoryStrategy_ofMemory {A : Arena V C} {M : Type*} (mem : MemoryStructure A M)
    (next : (v : V) → v ∈ A.player0 → M → A.edges)
    (hsrc : ∀ (v : V) (hv : v ∈ A.player0) (m : M), (next v hv m).val.source = v) :
    (Strategy.ofMemory mem next hsrc).IsMemoryStrategy mem := by
  intro p₁ p₂ h₁ h₂ htarget hstate
  simp only [Strategy.ofMemory_move]
  have hcongr : ∀ {v₁ v₂ : V} (hv₁ : v₁ ∈ A.player0) (hv₂ : v₂ ∈ A.player0) {m₁ m₂ : M},
      v₁ = v₂ → m₁ = m₂ → next v₁ hv₁ m₁ = next v₂ hv₂ m₂ := by
    rintro v _ hv₁ hv₂ m _ rfl rfl
    rfl
  exact hcongr h₁ h₂ htarget hstate

/-- The next-move function `n_S : V₀ × M → E` associated with a `mem`-strategy `S`
(`main.tex:246`). -/
noncomputable def Strategy.nextMove {A : Arena V C} (S : Strategy A) {M : Type*}
    (mem : MemoryStructure A M) (v : V) (hv : v ∈ A.player0) (m : M) : A.edges := by
  classical
  exact if h : ∃ p : FinitePath A, p.target = v ∧ mem.mtr mem.start p.edges = m then
    S.move h.choose (by rw [h.choose_spec.1]; exact hv)
  else
    A.defaultOutEdge v

theorem Strategy.nextMove_source {A : Arena V C} (S : Strategy A) {M : Type*}
    (mem : MemoryStructure A M) (v : V) (hv : v ∈ A.player0) (m : M) :
    (S.nextMove mem v hv m).val.source = v := by
  classical
  unfold Strategy.nextMove
  split_ifs with h
  · rw [S.move_source, h.choose_spec.1]
  · exact A.defaultOutEdge_source v

/-- On every reachable `(p.target, mem.mtr mem.start p.edges)`, `S.nextMove mem` agrees with
`S.move p`. -/
theorem Strategy.nextMove_eq_move {A : Arena V C} {S : Strategy A} {M : Type*}
    {mem : MemoryStructure A M} (hS : S.IsMemoryStrategy mem)
    (p : FinitePath A) (hp : p.target ∈ A.player0) :
    S.nextMove mem p.target hp (mem.mtr mem.start p.edges) = S.move p hp := by
  classical
  have hex : ∃ q : FinitePath A, q.target = p.target ∧
      mem.mtr mem.start q.edges = mem.mtr mem.start p.edges := ⟨p, rfl, rfl⟩
  simp only [Strategy.nextMove, hex, ↓reduceDIte]
  exact hS hex.choose p (by rw [hex.choose_spec.1]; exact hp) hp hex.choose_spec.1 hex.choose_spec.2

/-- A strategy `S` is a `q`-state strategy if it is an `M`-strategy for a `q`-state memory
structure (`main.tex:251`). -/
def Strategy.IsStateStrategy {A : Arena V C} (S : Strategy A) (q : ℕ) : Prop :=
  ∃ mem : MemoryStructure A (Fin q), S.IsMemoryStrategy mem

theorem Strategy.isStateStrategy_iff_fin {A : Arena V C} (S : Strategy A) (q : ℕ) :
    S.IsStateStrategy q ↔ ∃ mem : MemoryStructure A (Fin q), S.IsMemoryStrategy mem := Iff.rfl

/-- A strategy `S` is a chromatic `q`-state strategy if it is an `M`-strategy for a chromatic
`q`-state memory structure (`main.tex:251`). -/
def Strategy.IsChromaticStateStrategy {A : Arena V C} (S : Strategy A) (q : ℕ) : Prop :=
  ∃ mem : MemoryStructure A (Fin q), mem.IsChromatic ∧ S.IsMemoryStrategy mem

theorem Strategy.isChromaticStateStrategy_iff_fin {A : Arena V C} (S : Strategy A) (q : ℕ) :
    S.IsChromaticStateStrategy q ↔
      ∃ mem : MemoryStructure A (Fin q), mem.IsChromatic ∧ S.IsMemoryStrategy mem := Iff.rfl

/-- Any `mem`-strategy over a finite state type `M` with `Nat.card M = q` is a `q`-state
strategy. -/
theorem Strategy.isStateStrategy_of_memory {A : Arena V C} {S : Strategy A} {M : Type*}
    [Finite M] {q : ℕ} (hcard : Nat.card M = q) (mem : MemoryStructure A M)
    (hS : S.IsMemoryStrategy mem) :
    S.IsStateStrategy q := by
  let e : M ≃ Fin q := Finite.equivFinOfCardEq hcard
  exact ⟨mem.reindex e, Strategy.isMemoryStrategy_reindex e hS⟩

/-- Any chromatic `mem`-strategy over a finite state type `M` with `Nat.card M = q` is a chromatic
`q`-state strategy. -/
theorem Strategy.isChromaticStateStrategy_of_memory {A : Arena V C} {S : Strategy A} {M : Type*}
    [Finite M] {q : ℕ} (hcard : Nat.card M = q) (mem : MemoryStructure A M)
    (hchr : mem.IsChromatic) (hS : S.IsMemoryStrategy mem) :
    S.IsChromaticStateStrategy q := by
  let e : M ≃ Fin q := Finite.equivFinOfCardEq hcard
  exact ⟨mem.reindex e, MemoryStructure.isChromatic_reindex e hchr,
    Strategy.isMemoryStrategy_reindex e hS⟩

/-- Universe-polymorphic characterization of `q`-state strategies over any universe `w`. -/
theorem Strategy.isStateStrategy_iff.{u, v, w} {V : Type u} {C : Type v} {A : Arena V C}
    {S : Strategy A} {q : ℕ} :
    S.IsStateStrategy q ↔
      ∃ (M : Type w) (_ : Finite M) (mem : MemoryStructure A M),
        Nat.card M = q ∧ S.IsMemoryStrategy mem := by
  constructor
  · rintro ⟨mem, hS⟩
    refine ⟨ULift.{w} (Fin q), inferInstance, mem.reindex Equiv.ulift.symm, ?_,
      Strategy.isMemoryStrategy_reindex Equiv.ulift.symm hS⟩
    simp
  · rintro ⟨M, hfin, mem, hcard, hS⟩
    exact S.isStateStrategy_of_memory hcard mem hS

/-- Universe-polymorphic characterization of chromatic `q`-state strategies over any universe
`w`. -/
theorem Strategy.isChromaticStateStrategy_iff.{u, v, w} {V : Type u} {C : Type v} {A : Arena V C}
    {S : Strategy A} {q : ℕ} :
    S.IsChromaticStateStrategy q ↔
      ∃ (M : Type w) (_ : Finite M) (mem : MemoryStructure A M),
        Nat.card M = q ∧ mem.IsChromatic ∧ S.IsMemoryStrategy mem := by
  constructor
  · rintro ⟨mem, hchr, hS⟩
    refine ⟨ULift.{w} (Fin q), inferInstance, mem.reindex Equiv.ulift.symm, ?_,
      MemoryStructure.isChromatic_reindex Equiv.ulift.symm hchr,
      Strategy.isMemoryStrategy_reindex Equiv.ulift.symm hS⟩
    simp
  · rintro ⟨M, hfin, mem, hcard, hchr, hS⟩
    exact S.isChromaticStateStrategy_of_memory hcard mem hchr hS

end MemoryDefs

section CombinatorialLemmas

variable {V C : Type*}

/-- Every nonempty finite set has a maximal element with respect to any total preorder. -/
theorem exists_maximal_of_total_preorder {α β : Type*} (r : β → β → Prop)
    (hpre : IsPreorder β r) (htot : Std.Total r) (s : Finset α) (hs : s.Nonempty) (φ : α → β) :
    ∃ x ∈ s, ∀ y ∈ s, r (φ y) (φ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨x, hxt, hxmax⟩ := ih ht
      rcases htot.total (φ a) (φ x) with hax | hxa
      · refine ⟨x, Finset.mem_insert_of_mem hxt, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hax
        · exact hxmax y hyt
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hpre.refl (φ y)
        · exact hpre.trans (φ y) (φ x) (φ a) (hxmax y hyt) hxa
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun y hy ↦ by
        rw [Finset.mem_singleton.mp hy]
        exact hpre.refl (φ a)⟩

private def InfinitelyExtendable {A : Arena V C} (S : Strategy A) (α : ωSequence C)
    (p : FinitePath A) : Prop :=
  ∀ m : ℕ, ∃ q : FinitePath A,
    q.source = p.source ∧
    p.edges <+: q.edges ∧
    q.edges.length = p.edges.length + m ∧
    q.IsConsistent S ∧
    q.colors = α.take q.edges.length

private theorem infinitelyExtendable_root {A : Arena V C} (S : Strategy A) (U : Set V)
    (α : ωSequence C)
    (h : ∀ k : ℕ, ∃ p : FinitePath A, p.source ∈ U ∧ p.IsConsistent S ∧ p.colors = α.take k) :
    ∃ v ∈ U, InfinitelyExtendable S α (FinitePath.nil (A := A) v) := by
  classical
  have : Finite V := A.finite_nodes
  choose p hpU hpCons hpCol using h
  obtain ⟨v, hinf⟩ := Finite.exists_infinite_fiber (fun k : ℕ ↦ (p k).source)
  have hfiber_inf : { k : ℕ | (p k).source = v }.Infinite := Set.infinite_coe_iff.mp hinf
  obtain ⟨k₀, hk₀⟩ := hfiber_inf.nonempty
  refine ⟨v, hk₀ ▸ hpU k₀, fun m ↦ ?_⟩
  obtain ⟨k, hk, hmk⟩ := hfiber_inf.exists_gt m
  have hlen : (p k).edges.length = k := by
    have hcl := congrArg List.length (hpCol k)
    simpa using hcl
  refine ⟨(p k).take m, hk, List.nil_prefix, ?_, (hpCons k).take m, ?_⟩
  · simp [hlen, Nat.le_of_lt hmk]
  · simp [hpCol k, hlen, Nat.le_of_lt hmk]

private theorem infinitelyExtendable_step {A : Arena V C} {S : Strategy A} {α : ωSequence C}
    {p : FinitePath A} (hp : InfinitelyExtendable S α p) :
    ∃ (e : A.edges) (hsrc : e.val.source = p.target),
      InfinitelyExtendable S α (p.snoc e hsrc) := by
  classical
  have : Finite A.edges := A.edges_finite.to_subtype
  have hsucc : ∀ m : ℕ, ∃ q : FinitePath A,
      q.source = p.source ∧
      p.edges <+: q.edges ∧
      q.edges.length = p.edges.length + (m + 1) ∧
      q.IsConsistent S ∧
      q.colors = α.take q.edges.length := fun m ↦ hp (m + 1)
  choose q hqSrc hqPref hqLen hqCons hqCol using hsucc
  let nextEdge : ℕ → A.edges := fun m ↦
    (q m).edges[p.edges.length]'(by rw [hqLen m]; omega)
  obtain ⟨e, hinf⟩ := Finite.exists_infinite_fiber nextEdge
  have hfiber_inf : { m : ℕ | nextEdge m = e }.Infinite := Set.infinite_coe_iff.mp hinf
  obtain ⟨m₀, hm₀⟩ := hfiber_inf.nonempty
  have htake_eq : ∀ m : ℕ, (q m).take p.edges.length = p := by
    intro m
    apply FinitePath.ext
    · exact hqSrc m
    · rcases hqPref m with ⟨t, ht⟩
      simp [FinitePath.take, ← ht]
  have hsrc : e.val.source = p.target := by
    rw [← hm₀]
    have hlt : p.edges.length < (q m₀).edges.length := by rw [hqLen m₀]; omega
    simpa [nextEdge, htake_eq m₀] using (q m₀).getElem_source hlt
  refine ⟨e, hsrc, fun r ↦ ?_⟩
  obtain ⟨m, hm, hrm⟩ := hfiber_inf.exists_gt r
  have hle : p.edges.length + 1 + r ≤ (q m).edges.length := by rw [hqLen m]; omega
  refine ⟨(q m).take (p.edges.length + 1 + r), hqSrc m, ?_, ?_, (hqCons m).take _, ?_⟩
  · have htake_succ : (q m).edges.take (p.edges.length + 1) = p.edges ++ [e] := by
      have hlt : p.edges.length < (q m).edges.length := by rw [hqLen m]; omega
      rw [List.take_succ_eq_append_getElem hlt]
      have h1 : (q m).edges.take p.edges.length = p.edges := by
        simpa using congrArg FinitePath.edges (htake_eq m)
      rw [h1]
      simpa [nextEdge] using congrArg (fun x ↦ p.edges ++ [x]) hm
    rw [FinitePath.snoc_edges, ← htake_succ]
    simp only [FinitePath.take_edges]
    have hsplit : (q m).edges.take (p.edges.length + 1) =
        ((q m).edges.take (p.edges.length + 1 + r)).take (p.edges.length + 1) := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    rw [hsplit]
    exact List.take_prefix _ _
  · simp only [FinitePath.take_edges, List.length_take, FinitePath.snoc_edges,
      List.length_append, List.length_singleton, hqLen m]
    omega
  · simp only [FinitePath.take_colors, hqCol m, ωSequence.take_take, FinitePath.take_edges,
      List.length_take, hqLen m]
    congr 1
    omega

/-- **Kőnig's lemma for finite arenas**: if for every length `k` there exists a finite path of
length `k` starting in `U`, consistent with `S`, and colored by `α.take k`, then there exists an
infinite path starting in `U`, consistent with `S`, and colored by `α` (`main.tex:397-400`,
`main.tex:455-456`). -/
theorem Arena.exists_infPath_of_forall_prefix_finitePath (A : Arena V C) (S : Strategy A)
    (U : Set V) (α : ωSequence C)
    (h : ∀ k : ℕ, ∃ p : FinitePath A, p.source ∈ U ∧ p.IsConsistent S ∧ p.colors = α.take k) :
    ∃ P : InfPath A, P.source ∈ U ∧ P.IsConsistent S ∧ P.colors = α := by
  classical
  obtain ⟨v, hvU, hvExt⟩ := infinitelyExtendable_root S U α h
  let stepRec : { p : FinitePath A // InfinitelyExtendable S α p } →
      { p : FinitePath A // InfinitelyExtendable S α p } := fun ⟨p, hp⟩ ↦
    let hstep := infinitelyExtendable_step hp
    let hstep2 := hstep.choose_spec
    ⟨p.snoc hstep.choose hstep2.choose, hstep2.choose_spec⟩
  let seqPath : ℕ → { p : FinitePath A // InfinitelyExtendable S α p } :=
    fun k ↦ stepRec^[k] ⟨FinitePath.nil v, hvExt⟩
  let seqEdge : ℕ → A.edges := fun k ↦
    (infinitelyExtendable_step (seqPath k).property).choose
  have hEdgeSrc : ∀ k : ℕ, (seqEdge k).val.source = (seqPath k).val.target := fun k ↦
    (infinitelyExtendable_step (seqPath k).property).choose_spec.choose
  have hStepEq : ∀ k : ℕ, (seqPath (k + 1)).val =
      (seqPath k).val.snoc (seqEdge k) (hEdgeSrc k) := by
    intro k
    have hiter : seqPath (k + 1) = stepRec (seqPath k) := Function.iterate_succ_apply' stepRec k _
    rw [hiter]
  have hChain : ∀ k : ℕ, (seqEdge k).val.target = (seqEdge (k + 1)).val.source := by
    intro k
    rw [hEdgeSrc (k + 1), hStepEq k, FinitePath.snoc_target]
  let P : InfPath A := ⟨ωSequence.mk seqEdge, hChain⟩
  have hPrefEq : ∀ k : ℕ, P.prefixPath k = (seqPath k).val := by
    intro k
    induction k with
    | zero =>
      apply FinitePath.ext
      · change (seqEdge 0).val.source = v
        rw [hEdgeSrc 0]
        rfl
      · rfl
    | succ k ih =>
      apply FinitePath.ext
      · rw [InfPath.prefixPath_source, hStepEq k, FinitePath.snoc_source]
        exact congrArg FinitePath.source ih
      · rw [InfPath.prefixPath_edges, ωSequence.take_succ', hStepEq k, FinitePath.snoc_edges]
        exact congrArg (· ++ [seqEdge k]) (congrArg FinitePath.edges ih)
  have hExtZero : ∀ k : ℕ, (seqPath k).val.IsConsistent S ∧
      (seqPath k).val.colors = α.take (seqPath k).val.edges.length := by
    intro k
    obtain ⟨q, hqSrc, hqPref, hqLen, hqCons, hqCol⟩ := (seqPath k).property 0
    have hqEq : q = (seqPath k).val := by
      apply FinitePath.ext
      · exact hqSrc
      · rcases hqPref with ⟨t, ht⟩
        have htNil : t = [] := by
          have := congrArg List.length ht
          simp only [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        simpa [htNil] using ht.symm
    subst hqEq
    exact ⟨hqCons, hqCol⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · have h0 : P.source = v := by
      have := congrArg FinitePath.source (hPrefEq 0)
      simpa [seqPath] using this
    rw [h0]
    exact hvU
  · rw [InfPath.isConsistent_iff_forall_prefixPath]
    intro k
    rw [hPrefEq k]
    exact (hExtZero k).1
  · ext k
    have hcol := (hExtZero (k + 1)).2
    rw [← hPrefEq (k + 1), InfPath.prefixPath_colors, InfPath.prefixPath_edges,
      ωSequence.length_take] at hcol
    have hget := congrArg (fun l : List C ↦ l[k]?) hcol
    simp only [ωSequence.getElem?_take_succ, Option.some.injEq] at hget
    exact hget

end CombinatorialLemmas

end Papers.arxiv_2201_09297
