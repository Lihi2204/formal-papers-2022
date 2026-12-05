module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Infinite
   Separation between General and Chromatic Memory", arXiv:2208.02691,
   https://arxiv.org/abs/2208.02691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Data.ENat.Lattice

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.CompleteLattice.Basic

/-!
# Arenas, Strategies, Memory Structures, and Memory Complexity (`arXiv:2208.02691`, Sections 1–2)

Core definitions for infinite-duration turn-based games on finite edge-colored arenas, finite and
infinite paths, Protagonist strategies, general and chromatic memory structures (built on
`Cslib.Automata.DA`), Muller winning conditions, and general/chromatic memory complexity
`genMem` and `chrMem`.

## Main definitions

- `ArenaEdge`, `Arena`, `Arena.Edge`: finite directed edge-colored arenas (`main.tex:213-218`).
- `FinPath`, `InfPath`: finite (including zero-length) and infinite paths (`main.tex:224-231`).
- `Strategy`, `Strategy.IsConsistentFin`, `Strategy.IsConsistentInf`: Protagonist strategies and
  consistent plays (`main.tex:234-245`).
- `MemoryStructure`, `MemoryStructure.IsChromatic`, `Strategy.IsBuiltOn`,
  `Strategy.HasGeneralMemory`, `Strategy.HasChromaticMemory`: general and chromatic memory
  structures built on `Cslib.Automata.DA` (`main.tex:248-265`).
- `IsMuller`, `Strategy.IsWinningFrom`, `Strategy.IsOptimal`, `genMem`, `chrMem`: winning
  conditions, optimality, and memory complexity (`main.tex:132-134, 267-273`).

## Main results

- `Strategy.exists_infPath_consistent_extending`: every consistent finite play extends to a
  consistent infinite play.
- `Strategy.exists_optimal_strategy`: every arena admits an optimal strategy w.r.t. any winning
  condition.
- `genMem_le_chrMem`: `genMem W ≤ chrMem W` (`main.tex:118`).
- `genMem_eq_one_iff_chrMem_eq_one`: `genMem W = 1 ↔ chrMem W = 1` (`main.tex:162`).
-/

public section

namespace Papers.arxiv_2208_02691

universe u v w

/-! ### Arenas and Edges (`main.tex:211-223`) -/

/-- A directed colored edge triple `(source, color, target)` over color type `C` and vertex
type `V`. -/
@[ext]
structure ArenaEdge (C : Type u) (V : Type v) where
  /-- The source vertex of the edge. -/
  source : V
  /-- The color label of the edge. -/
  color : C
  /-- The target vertex of the edge. -/
  target : V

/-- A finite edge-colored turn-based game arena over color set `C` and vertex set `V`
(`main.tex:213-218`). Protagonist controls `protagonist`, Antagonist controls `protagonistᶜ`,
the edge set `edges` is finite, and every vertex has at least one outgoing edge. -/
@[ext]
structure Arena (C : Type u) (V : Type v) where
  /-- Finiteness of the vertex set. -/
  finiteV : Finite V
  /-- Nonemptiness of the vertex set. -/
  nonemptyV : Nonempty V
  /-- Vertices controlled by Protagonist (Antagonist controls the complement). -/
  protagonist : Set V
  /-- Directed colored edges of the arena. -/
  edges : Set (ArenaEdge C V)
  /-- Finiteness of the edge set. -/
  finite_edges : edges.Finite
  /-- Every vertex has at least one outgoing edge. -/
  total : ∀ s : V, ∃ c : C, ∃ t : V, ArenaEdge.mk s c t ∈ edges

namespace Arena

variable {C : Type u} {V : Type v}

/-- An edge belonging to an arena `A`. -/
@[ext]
structure Edge (A : Arena C V) where
  /-- The source vertex of the edge. -/
  source : V
  /-- The color label of the edge. -/
  color : C
  /-- The target vertex of the edge. -/
  target : V
  /-- Membership of the edge triple in `A.edges`. -/
  mem : ArenaEdge.mk source color target ∈ A.edges

/-- The set of edges of an arena `A` is finite. -/
theorem finite_edge (A : Arena C V) : Finite A.Edge := by
  have _ : Finite { e : ArenaEdge C V // e ∈ A.edges } := A.finite_edges.to_subtype
  refine Finite.of_injective (fun e : A.Edge ↦ (⟨⟨e.source, e.color, e.target⟩, e.mem⟩ :
    { e : ArenaEdge C V // e ∈ A.edges })) ?_
  intro e₁ e₂ h
  have h' : ArenaEdge.mk e₁.source e₁.color e₁.target =
      ArenaEdge.mk e₂.source e₂.color e₂.target := congrArg Subtype.val h
  cases e₁; cases e₂
  cases h'
  rfl

/-- Every vertex in an arena has at least one outgoing edge. -/
theorem exists_outgoing (A : Arena C V) (s : V) : ∃ e : A.Edge, e.source = s := by
  obtain ⟨c, t, hmem⟩ := A.total s
  exact ⟨⟨s, c, t, hmem⟩, rfl⟩

end Arena

/-! ### Finite and Infinite Paths (`main.tex:224-231`) -/

section Paths

variable {C : Type u} {V : Type v}

/-- Predicate stating that a list of arena edges forms a valid directed path starting at `v`. -/
def IsValidEdgeList {A : Arena C V} : V → List A.Edge → Prop
  | _, [] => True
  | v, e :: es => e.source = v ∧ IsValidEdgeList e.target es

/-- The empty edge list is always valid from any starting vertex. -/
@[simp]
theorem isValidEdgeList_nil {A : Arena C V} (v : V) : IsValidEdgeList (A := A) v [] := by trivial

/-- Validity of a nonempty edge list `e :: es`. -/
theorem isValidEdgeList_cons_iff {A : Arena C V} {v : V} {e : A.Edge} {es : List A.Edge} :
    IsValidEdgeList v (e :: es) ↔ e.source = v ∧ IsValidEdgeList e.target es := by rfl

/-- Target vertex reached by traversing a list of edges from starting vertex `v`. -/
def listTarget {A : Arena C V} : V → List A.Edge → V
  | v, [] => v
  | _, e :: es => listTarget e.target es

/-- Concatenation validity for edge lists. -/
theorem isValidEdgeList_append {A : Arena C V} {v : V} {es₁ es₂ : List A.Edge} :
    IsValidEdgeList v (es₁ ++ es₂) ↔
      IsValidEdgeList v es₁ ∧ IsValidEdgeList (listTarget v es₁) es₂ := by
  induction es₁ generalizing v with
  | nil => simp [IsValidEdgeList, listTarget]
  | cons e es ih =>
    simp only [List.cons_append, IsValidEdgeList, listTarget, ih, and_assoc]

/-- Target vertex of a concatenated edge list. -/
theorem listTarget_append {A : Arena C V} {v : V} {es₁ es₂ : List A.Edge} :
    listTarget v (es₁ ++ es₂) = listTarget (listTarget v es₁) es₂ := by
  induction es₁ generalizing v with
  | nil => rfl
  | cons e es ih => exact ih

/-- Target of the empty edge list is the starting vertex. -/
@[simp]
theorem listTarget_nil {A : Arena C V} (v : V) : listTarget (A := A) v [] = v := by rfl

/-- Target of a nonempty edge list starts from the first edge's target. -/
@[simp]
theorem listTarget_cons {A : Arena C V} (v : V) (e : A.Edge) (es : List A.Edge) :
    listTarget v (e :: es) = listTarget e.target es := by rfl

/-- Target of an edge list ending with `e` is `e.target`. -/
@[simp]
theorem listTarget_snoc {A : Arena C V} (v : V) (es : List A.Edge) (e : A.Edge) :
    listTarget v (es ++ [e]) = e.target := by
  rw [listTarget_append]
  rfl

/-- Every prefix of a valid edge list is valid. -/
theorem isValidEdgeList_take {A : Arena C V} {v : V} {es : List A.Edge}
    (h : IsValidEdgeList v es) (n : ℕ) : IsValidEdgeList v (es.take n) := by
  induction es generalizing v n with
  | nil => simp
  | cons e es ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, IsValidEdgeList] at h ⊢
      exact ⟨h.1, ih h.2 k⟩

/-- In a valid edge list, edge `i` starts at the target of the first `i` edges. -/
theorem isValidEdgeList_getElem_source {A : Arena C V} {v : V} {es : List A.Edge}
    (h : IsValidEdgeList v es) {i : ℕ} (hi : i < es.length) :
    es[i].source = listTarget v (es.take i) := by
  induction es generalizing v i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.take_zero, listTarget_nil]
      exact h.1
    | succ k =>
      simp only [List.getElem_cons_succ, List.take_succ_cons, listTarget_cons]
      exact ih h.2 (Nat.lt_of_succ_lt_succ hi)

/-- The target after taking `i + 1` edges equals the target of edge `i`. -/
theorem listTarget_take_succ {A : Arena C V} {v : V} {es : List A.Edge}
    {i : ℕ} (hi : i < es.length) :
    listTarget v (es.take (i + 1)) = es[i].target := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, listTarget_snoc]

/-- A finite path in an arena `A`, including zero-length paths `λ_v` (`main.tex:227-230`). -/
@[ext]
structure FinPath (A : Arena C V) where
  /-- The starting vertex `source(p)`. -/
  start : V
  /-- The list of traversed edges. -/
  edges : List A.Edge
  /-- Consecutive edge validity from `start`. -/
  valid : IsValidEdgeList start edges

namespace FinPath

variable {A : Arena C V}

/-- The length of a finite path (number of edges). -/
def length (p : FinPath A) : ℕ := p.edges.length

/-- Length equals the length of the underlying edge list. -/
theorem length_eq (p : FinPath A) : p.length = p.edges.length := by rfl

/-- The target vertex `target(p)` of a finite path. -/
def target (p : FinPath A) : V := listTarget p.start p.edges

/-- Target equals `listTarget p.start p.edges`. -/
theorem target_eq (p : FinPath A) : p.target = listTarget p.start p.edges := by rfl

/-- The finite sequence of edge colors along a finite path. -/
def colors (p : FinPath A) : List C := p.edges.map Arena.Edge.color

/-- Colors equal the edge list mapped by `Arena.Edge.color`. -/
theorem colors_eq (p : FinPath A) : p.colors = p.edges.map Arena.Edge.color := by rfl

/-- The zero-length path `λ_v` at vertex `v` (`main.tex:228`). -/
def nil (v : V) : FinPath A where
  start := v
  edges := []
  valid := trivial

/-- Starting vertex of `nil v`. -/
@[simp]
theorem start_nil (v : V) : (nil (A := A) v).start = v := by rfl

/-- Edge list of `nil v`. -/
@[simp]
theorem edges_nil (v : V) : (nil (A := A) v).edges = [] := by rfl

/-- Length of `nil v`. -/
@[simp]
theorem length_nil (v : V) : (nil (A := A) v).length = 0 := by rfl

/-- Target vertex of `nil v`. -/
@[simp]
theorem target_nil (v : V) : (nil (A := A) v).target = v := by rfl

/-- Color list of `nil v`. -/
@[simp]
theorem colors_nil (v : V) : (nil (A := A) v).colors = [] := by rfl

/-- Append a single outgoing edge `e` (with `e.source = p.target`) to a finite path `p`. -/
def snoc (p : FinPath A) (e : A.Edge) (he : e.source = p.target) : FinPath A where
  start := p.start
  edges := p.edges ++ [e]
  valid := isValidEdgeList_append.mpr ⟨p.valid, he, trivial⟩

/-- Starting vertex of `p.snoc e he`. -/
@[simp]
theorem start_snoc (p : FinPath A) (e : A.Edge) (he : e.source = p.target) :
    (p.snoc e he).start = p.start := by rfl

/-- Edge list of `p.snoc e he`. -/
@[simp]
theorem edges_snoc (p : FinPath A) (e : A.Edge) (he : e.source = p.target) :
    (p.snoc e he).edges = p.edges ++ [e] := by rfl

/-- Length of `p.snoc e he`. -/
@[simp]
theorem length_snoc (p : FinPath A) (e : A.Edge) (he : e.source = p.target) :
    (p.snoc e he).length = p.length + 1 := by
  simp [length, snoc]

/-- Target vertex of `p.snoc e he`. -/
@[simp]
theorem target_snoc (p : FinPath A) (e : A.Edge) (he : e.source = p.target) :
    (p.snoc e he).target = e.target := by
  simp [target, snoc]

/-- Color list of `p.snoc e he`. -/
@[simp]
theorem colors_snoc (p : FinPath A) (e : A.Edge) (he : e.source = p.target) :
    (p.snoc e he).colors = p.colors ++ [e.color] := by
  simp [colors, snoc]

/-- Take the prefix of length `min n p.length` of a finite path `p`. -/
def take (p : FinPath A) (n : ℕ) : FinPath A where
  start := p.start
  edges := p.edges.take n
  valid := isValidEdgeList_take p.valid n

/-- Starting vertex of `p.take n`. -/
@[simp]
theorem start_take (p : FinPath A) (n : ℕ) : (p.take n).start = p.start := by rfl

/-- Edge list of `p.take n`. -/
@[simp]
theorem edges_take (p : FinPath A) (n : ℕ) : (p.take n).edges = p.edges.take n := by rfl

/-- Taking `0` edges yields `nil p.start`. -/
@[simp]
theorem take_zero (p : FinPath A) : p.take 0 = nil p.start :=
  FinPath.ext rfl rfl

/-- Taking `p.length` edges yields `p`. -/
theorem take_length (p : FinPath A) : p.take p.length = p :=
  FinPath.ext rfl (List.take_length)

/-- Length of `p.take n`. -/
theorem length_take (p : FinPath A) (n : ℕ) : (p.take n).length = min n p.length :=
  List.length_take

/-- Source of edge `i` in `p` equals the target of `p.take i`. -/
theorem target_take_eq_source (p : FinPath A) {i : ℕ} (hi : i < p.edges.length) :
    p.edges[i].source = (p.take i).target :=
  isValidEdgeList_getElem_source p.valid hi

/-- Taking `i + 1` edges equals extending `p.take i` by `p.edges[i]`. -/
theorem take_succ_eq_snoc (p : FinPath A) {i : ℕ} (hi : i < p.edges.length) :
    p.take (i + 1) = (p.take i).snoc p.edges[i] (p.target_take_eq_source hi) :=
  FinPath.ext rfl (by
    rw [edges_take, edges_snoc, edges_take, List.take_add_one, List.getElem?_eq_getElem hi,
      Option.toList_some])

/-- Taking at most `p.length` edges from `p.snoc e he` agrees with `p.take i`. -/
theorem take_snoc_le (p : FinPath A) (e : A.Edge) (he : e.source = p.target) {i : ℕ}
    (hi : i ≤ p.length) : (p.snoc e he).take i = p.take i :=
  FinPath.ext rfl (by simp [take, snoc, List.take_append_of_le_length hi])

/-- Prefix relation on finite paths (`main.tex:230`): `p₁` is a prefix of `p₂` iff they have
the same starting vertex and `p₁.edges` is a list prefix of `p₂.edges`. -/
def IsPrefix (p₁ p₂ : FinPath A) : Prop :=
  p₁.start = p₂.start ∧ p₁.edges <+: p₂.edges

/-- Characterization of `FinPath.IsPrefix`. -/
theorem isPrefix_iff {p₁ p₂ : FinPath A} :
    p₁.IsPrefix p₂ ↔ p₁.start = p₂.start ∧ p₁.edges <+: p₂.edges := by rfl

/-- Reflexivity of `FinPath.IsPrefix`. -/
theorem isPrefix_refl (p : FinPath A) : p.IsPrefix p :=
  ⟨rfl, List.prefix_refl _⟩

/-- Transitivity of `FinPath.IsPrefix`. -/
theorem isPrefix_trans {p₁ p₂ p₃ : FinPath A} (h₁ : p₁.IsPrefix p₂) (h₂ : p₂.IsPrefix p₃) :
    p₁.IsPrefix p₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- A zero-length path `λ_v` is a prefix of `p` iff `v = p.start` (`main.tex:230`). -/
theorem isPrefix_nil_iff {v : V} {p : FinPath A} :
    (nil v).IsPrefix p ↔ v = p.start := by
  simp [IsPrefix, nil]

/-- `p` is a prefix of `p.snoc e he`. -/
theorem isPrefix_snoc_self (p : FinPath A) (e : A.Edge) (he : e.source = p.target) :
    p.IsPrefix (p.snoc e he) :=
  ⟨rfl, List.prefix_append _ _⟩

/-- `p.take n` is a prefix of `p`. -/
theorem isPrefix_take (p : FinPath A) (n : ℕ) : (p.take n).IsPrefix p :=
  ⟨rfl, List.take_prefix n p.edges⟩

/-- Characterization of `FinPath.IsPrefix` via `FinPath.take`. -/
theorem isPrefix_iff_eq_take {p₁ p₂ : FinPath A} :
    p₁.IsPrefix p₂ ↔ p₁.length ≤ p₂.length ∧ p₁ = p₂.take p₁.length := by
  constructor
  · rintro ⟨hs, hpre⟩
    refine ⟨hpre.length_le, ?_⟩
    rcases hpre with ⟨t, ht⟩
    refine FinPath.ext hs ?_
    simp only [edges_take, length, ← ht, List.take_left]
  · rintro ⟨_, heq⟩
    rw [heq]
    exact isPrefix_take p₂ _

/-- Every prefix of `p.snoc e he` is either `p.snoc e he` itself or a prefix of `p`. -/
theorem eq_or_isPrefix_of_isPrefix_snoc {p q : FinPath A} {e : A.Edge}
    (he : e.source = p.target) (hq : q.IsPrefix (p.snoc e he)) :
    q = p.snoc e he ∨ q.IsPrefix p := by
  rw [isPrefix_iff_eq_take] at hq
  rcases hq with ⟨hlen, hqeq⟩
  simp only [length_snoc] at hlen
  rcases Nat.eq_or_lt_of_le hlen with heq | hlt
  · left
    rw [hqeq, heq]
    have := take_length (p.snoc e he)
    simpa [length_snoc] using this
  · right
    have hle : q.length ≤ p.length := Nat.lt_succ_iff.mp hlt
    rw [hqeq, take_snoc_le p e he hle]
    exact isPrefix_take p _

/-- Decompose any finite path by peeling off its last edge, or recognize it as `nil`. -/
theorem eq_nil_or_exists_snoc (p : FinPath A) :
    p = nil p.start ∨ ∃ (q : FinPath A) (e : A.Edge) (he : e.source = q.target),
      p = q.snoc e he := by
  cases h : p.edges.reverse with
  | nil =>
    left
    have he : p.edges = [] := List.reverse_eq_nil_iff.mp h
    exact FinPath.ext rfl he
  | cons e rev =>
    right
    have hp : p.edges = rev.reverse ++ [e] := by
      have := congrArg List.reverse h
      simpa using this
    have hv := p.valid
    rw [hp, isValidEdgeList_append] at hv
    refine ⟨⟨p.start, rev.reverse, hv.1⟩, e, hv.2.1, FinPath.ext rfl hp⟩

/-- Induction principle on finite paths via `nil` and `snoc`. -/
theorem snoc_induction {motive : FinPath A → Prop}
    (hnil : ∀ v : V, motive (nil v))
    (hsnoc : ∀ (p : FinPath A) (e : A.Edge) (he : e.source = p.target),
      motive p → motive (p.snoc e he)) (p : FinPath A) : motive p := by
  suffices ∀ n (p : FinPath A), p.length = n → motive p from this p.length p rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    have he : p.edges = [] := List.eq_nil_of_length_eq_zero hp
    have : p = nil p.start := FinPath.ext rfl he
    rw [this]
    exact hnil p.start
  | succ k ih =>
    intro p hp
    rcases eq_nil_or_exists_snoc p with h0 | ⟨q, e, he, rfl⟩
    · rw [h0] at hp
      simp at hp
    · simp only [length_snoc] at hp
      exact hsnoc q e he (ih q (Nat.succ.inj hp))

/-- For fixed length `n`, the set of finite paths of length `n` is finite. -/
theorem finite_length (A : Arena C V) (n : ℕ) :
    { p : FinPath A | p.length = n }.Finite := by
  have _ : Finite V := A.finiteV
  have _ : Finite A.Edge := A.finite_edge
  let g : { p : FinPath A // p.length = n } → V × (Fin n → A.Edge) :=
    fun ⟨p, hp⟩ ↦ (p.start, fun i ↦ p.edges[i.1]'(hp.symm ▸ i.2))
  have hg : Function.Injective g := by
    intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h
    have hs : p₁.start = p₂.start := congrArg Prod.fst h
    have hf : (fun i : Fin n ↦ p₁.edges[i.1]'(hp₁.symm ▸ i.2)) =
        (fun i : Fin n ↦ p₂.edges[i.1]'(hp₂.symm ▸ i.2)) := congrArg Prod.snd h
    have hed : p₁.edges = p₂.edges := by
      refine List.ext_getElem (hp₁.trans hp₂.symm) fun i hi₁ hi₂ ↦ ?_
      have := congrFun hf ⟨i, hp₁ ▸ hi₁⟩
      simpa using this
    exact Subtype.ext (FinPath.ext hs hed)
  exact Set.finite_coe_iff.mp (Finite.of_injective g hg)

end FinPath

/-- An infinite path in an arena `A` (`main.tex:224-228`), represented using `Cslib.ωSequence`. -/
@[ext]
structure InfPath (A : Arena C V) where
  /-- The infinite sequence of edges traversed by the path. -/
  edges : Cslib.ωSequence A.Edge
  /-- Consecutive edge compatibility: each edge's target equals the next edge's source. -/
  valid : ∀ i : ℕ, (edges i).target = (edges (i + 1)).source

namespace InfPath

variable {A : Arena C V}

/-- The starting vertex `source(P)` of an infinite path. -/
def source (P : InfPath A) : V := (P.edges 0).source

/-- Source equals the source of the initial edge. -/
theorem source_eq (P : InfPath A) : P.source = (P.edges 0).source := by rfl

/-- The infinite sequence of edge colors `col(P)` along an infinite path. -/
def colors (P : InfPath A) : Cslib.ωSequence C := P.edges.map Arena.Edge.color

/-- Entrywise colors of an infinite path. -/
theorem colors_apply (P : InfPath A) (i : ℕ) : P.colors i = (P.edges i).color := by rfl

/-- Color sequence equals `P.edges.map Arena.Edge.color`. -/
theorem colors_eq (P : InfPath A) : P.colors = P.edges.map Arena.Edge.color := by rfl

private theorem list_ofFn_succ_last {α : Type*} (n : ℕ) (f : ℕ → α) :
    List.ofFn (fun i : Fin (n + 1) ↦ f i.1) =
      List.ofFn (fun i : Fin n ↦ f i.1) ++ [f n] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_ofFn]
  have hi : i < n + 1 := by simpa using hi₁
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · rw [List.getElem_append_left (by simpa using hlt)]
    simp
  · rw [List.getElem_append_right (by simp)]
    simp

/-- The finite prefix of `P` of length `n`. -/
def take (P : InfPath A) (n : ℕ) : FinPath A where
  start := P.source
  edges := List.ofFn (fun i : Fin n ↦ P.edges i.1)
  valid := by
    suffices ∀ m k,
        IsValidEdgeList (P.edges k).source (List.ofFn fun i : Fin m ↦ P.edges (k + i.1)) by
      simpa [source] using this n 0
    intro m
    induction m with
    | zero =>
      intro k
      simp
    | succ m ih =>
      intro k
      rw [List.ofFn_succ]
      refine ⟨by simp, ?_⟩
      have hnext := ih (k + 1)
      have hvalid := P.valid k
      simp only [Fin.val_zero, Nat.add_zero]
      rw [hvalid]
      have heq : (fun i : Fin m ↦ P.edges (k + i.succ.1)) =
          (fun i : Fin m ↦ P.edges (k + 1 + i.1)) := by
        funext i
        congr 1
        simp only [Fin.val_succ]
        omega
      rw [heq]
      exact hnext

/-- Starting vertex of `P.take n`. -/
@[simp]
theorem start_take (P : InfPath A) (n : ℕ) : (P.take n).start = P.source := by rfl

/-- Edge list of `P.take n`. -/
theorem edges_take (P : InfPath A) (n : ℕ) :
    (P.take n).edges = List.ofFn (fun i : Fin n ↦ P.edges i.1) := by rfl

/-- Length of `P.take n`. -/
@[simp]
theorem length_take (P : InfPath A) (n : ℕ) : (P.take n).length = n := by
  simp [take, FinPath.length]

/-- Taking `0` edges from `P` yields `FinPath.nil P.source`. -/
@[simp]
theorem take_zero (P : InfPath A) : P.take 0 = FinPath.nil P.source :=
  FinPath.ext rfl rfl

/-- The edges of `P.take n` coincide with `P.edges.take n`. -/
theorem take_edges_eq_ωTake (P : InfPath A) (n : ℕ) :
    (P.take n).edges = P.edges.take n := by
  have h : ∀ k (s : Cslib.ωSequence A.Edge),
      List.ofFn (fun i : Fin k ↦ s i.1) = s.take k := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [List.ofFn_succ]
      exact congrArg (List.cons (s 0)) (ih s.tail)
  exact h n P.edges

/-- The colors of `P.take n` coincide with `P.colors.take n`. -/
theorem colors_take_eq_ωTake (P : InfPath A) (n : ℕ) :
    (P.take n).colors = P.colors.take n := by
  rw [FinPath.colors, take_edges_eq_ωTake]
  have h : ∀ k (s : Cslib.ωSequence A.Edge),
      (s.take k).map Arena.Edge.color = (s.map Arena.Edge.color).take k := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      exact congrArg (List.cons (s 0).color) (ih s.tail)
  exact h n P.edges

/-- Target vertex of `P.take n` equals the source of `P.edges n`. -/
theorem target_take (P : InfPath A) (n : ℕ) : (P.take n).target = (P.edges n).source := by
  induction n with
  | zero => rfl
  | succ k _ =>
    have htake : (P.take (k + 1)).edges = (P.take k).edges ++ [P.edges k] :=
      list_ofFn_succ_last k (fun i ↦ P.edges i)
    have ht : (P.take (k + 1)).target = (P.edges k).target := by
      rw [FinPath.target, htake, listTarget_snoc]
    exact ht.trans (P.valid k)

/-- Extending `P.take n` by `P.edges n` yields `P.take (n + 1)`. -/
theorem take_succ (P : InfPath A) (n : ℕ) :
    P.take (n + 1) = (P.take n).snoc (P.edges n) (P.target_take n).symm :=
  FinPath.ext rfl (list_ofFn_succ_last n (fun i ↦ P.edges i))

end InfPath

end Paths

/-! ### Strategies and Memory Structures (`main.tex:232-273`) -/

section StrategiesAndMemory

variable {C : Type u} {V : Type v}

/-- A Protagonist strategy in an arena `A` (`main.tex:234-236`): assigns an outgoing edge from
`p.target` to every finite path `p` ending at a Protagonist vertex. -/
@[ext]
structure Strategy (A : Arena C V) where
  /-- Edge chosen by Protagonist after a finite path `p` ending in `A.protagonist`. -/
  move : (p : FinPath A) → p.target ∈ A.protagonist → A.Edge
  /-- The chosen edge originates at `p.target`. -/
  source_move : ∀ (p : FinPath A) (hp : p.target ∈ A.protagonist), (move p hp).source = p.target

namespace Strategy

variable {A : Arena C V}

/-- Consistency of a finite path `p` with a Protagonist strategy `S` (`main.tex:240-245`). -/
def IsConsistentFin (S : Strategy A) (p : FinPath A) : Prop :=
  ∀ (i : ℕ) (hi : i < p.edges.length) (hp : (p.take i).target ∈ A.protagonist),
    p.edges[i] = S.move (p.take i) hp

/-- Characterization of finite-play consistency. -/
theorem isConsistentFin_iff (S : Strategy A) (p : FinPath A) :
    S.IsConsistentFin p ↔
      ∀ (i : ℕ) (hi : i < p.edges.length) (hp : (p.take i).target ∈ A.protagonist),
        p.edges[i] = S.move (p.take i) hp := by rfl

/-- Consistency of an infinite path `P` with a Protagonist strategy `S` (`main.tex:240-245`). -/
def IsConsistentInf (S : Strategy A) (P : InfPath A) : Prop :=
  ∀ (i : ℕ) (hp : (P.take i).target ∈ A.protagonist),
    P.edges i = S.move (P.take i) hp

/-- Characterization of infinite-play consistency. -/
theorem isConsistentInf_iff (S : Strategy A) (P : InfPath A) :
    S.IsConsistentInf P ↔
      ∀ (i : ℕ) (hp : (P.take i).target ∈ A.protagonist),
        P.edges i = S.move (P.take i) hp := by rfl

/-- Every zero-length path `λ_v` is consistent with every strategy (`main.tex:240`). -/
theorem isConsistentFin_nil (S : Strategy A) (v : V) :
    S.IsConsistentFin (FinPath.nil v) := by
  intro i hi
  simp at hi

/-- Congruence of `Strategy.move` with respect to path equality. -/
theorem move_congr (S : Strategy A) {p₁ p₂ : FinPath A} (heq : p₁ = p₂)
    (h₁ : p₁.target ∈ A.protagonist) (h₂ : p₂.target ∈ A.protagonist) :
    S.move p₁ h₁ = S.move p₂ h₂ := by
  subst heq
  rfl

/-- One-step characterization of finite-play consistency. -/
theorem isConsistentFin_snoc_iff (S : Strategy A) (p : FinPath A) (e : A.Edge)
    (he : e.source = p.target) :
    S.IsConsistentFin (p.snoc e he) ↔
      S.IsConsistentFin p ∧ ∀ hp : p.target ∈ A.protagonist, e = S.move p hp := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi hp
      have hi' : i < (p.snoc e he).edges.length := by
        simp [FinPath.snoc]
        omega
      have hi_le : i ≤ p.length := by rw [FinPath.length_eq]; omega
      have htake : (p.snoc e he).take i = p.take i := FinPath.take_snoc_le p e he hi_le
      have hp' : ((p.snoc e he).take i).target ∈ A.protagonist := htake ▸ hp
      have hstep := h i hi' hp'
      have hget : (p.snoc e he).edges[i]'hi' = p.edges[i]'hi := by
        simp [FinPath.snoc, List.getElem_append_left hi]
      rw [hget] at hstep
      exact hstep.trans (move_congr S htake hp' hp)
    · intro hp
      have hi' : p.edges.length < (p.snoc e he).edges.length := by simp [FinPath.snoc]
      have htake : (p.snoc e he).take p.edges.length = p := by
        rw [← FinPath.length_eq]
        exact (FinPath.take_snoc_le p e he le_rfl).trans p.take_length
      have hp' : ((p.snoc e he).take p.edges.length).target ∈ A.protagonist := htake.symm ▸ hp
      have hstep := h p.edges.length hi' hp'
      have hget : (p.snoc e he).edges[p.edges.length]'hi' = e := by
        simp [FinPath.snoc]
      rw [hget] at hstep
      exact hstep.trans (move_congr S htake hp' hp)
  · rintro ⟨hp_cons, he_cons⟩ i hi hp
    have hi_lt : i < p.edges.length + 1 := by simpa [FinPath.snoc] using hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hlt | rfl
    · have hi_le : i ≤ p.length := by rw [FinPath.length_eq]; omega
      have htake : (p.snoc e he).take i = p.take i := FinPath.take_snoc_le p e he hi_le
      have hp' : (p.take i).target ∈ A.protagonist := htake ▸ hp
      have hget : (p.snoc e he).edges[i] = p.edges[i]'hlt := by
        simp [FinPath.snoc, List.getElem_append_left hlt]
      exact hget.trans ((hp_cons i hlt hp').trans (move_congr S htake.symm hp' hp))
    · have htake : (p.snoc e he).take p.edges.length = p := by
        rw [← FinPath.length_eq]
        exact (FinPath.take_snoc_le p e he le_rfl).trans p.take_length
      have hp' : p.target ∈ A.protagonist := htake ▸ hp
      have hget : (p.snoc e he).edges[p.edges.length] = e := by
        simp [FinPath.snoc]
      exact hget.trans ((he_cons hp').trans (move_congr S htake.symm hp' hp))

/-- Every prefix of a consistent finite play is consistent. -/
theorem isConsistentFin_of_isPrefix {S : Strategy A} {p q : FinPath A}
    (hpq : p.IsPrefix q) (hq : S.IsConsistentFin q) : S.IsConsistentFin p := by
  rw [FinPath.isPrefix_iff_eq_take] at hpq
  rcases hpq with ⟨hlen, hp_eq⟩
  intro i hi hp
  have hiq : i < q.edges.length := by
    rw [FinPath.length_eq, FinPath.length_eq] at hlen
    omega
  have hi_le : i ≤ p.length := by rw [FinPath.length_eq]; omega
  have htake : p.take i = q.take i := by
    rw [hp_eq]
    refine FinPath.ext rfl ?_
    simp [FinPath.take, List.take_take, Nat.min_eq_left hi_le]
  have hp' : (q.take i).target ∈ A.protagonist := htake ▸ hp
  have hstep := hq i hiq hp'
  have hget : p.edges[i]'hi = q.edges[i]'hiq := by
    have hed : p.edges = q.edges.take p.length := congrArg FinPath.edges hp_eq
    have hi' : i < (q.edges.take p.length).length := hed ▸ hi
    calc p.edges[i]'hi = (q.edges.take p.length)[i]'hi' := by
          congr 1
      _ = q.edges[i]'hiq := List.getElem_take
  exact hget.trans (hstep.trans (move_congr S htake.symm hp' hp))

/-- An infinite path is consistent with `S` iff every finite prefix of it is consistent with `S`. -/
theorem isConsistentInf_iff_forall_take (S : Strategy A) (P : InfPath A) :
    S.IsConsistentInf P ↔ ∀ n : ℕ, S.IsConsistentFin (P.take n) := by
  constructor
  · intro h n
    induction n with
    | zero =>
      rw [InfPath.take_zero]
      exact S.isConsistentFin_nil P.source
    | succ k ih =>
      rw [InfPath.take_succ, isConsistentFin_snoc_iff]
      exact ⟨ih, fun hp ↦ h k hp⟩
  · intro h i hp
    have hsucc := h (i + 1)
    rw [InfPath.take_succ, isConsistentFin_snoc_iff] at hsucc
    exact hsucc.2 hp

/-- Every finite play consistent with `S` extends to an infinite play consistent with `S`. -/
theorem exists_infPath_consistent_extending (S : Strategy A) (p : FinPath A)
    (hp : S.IsConsistentFin p) :
    ∃ P : InfPath A, P.take p.length = p ∧ S.IsConsistentInf P := by
  classical
  let nextStep : (q : FinPath A) → { e : A.Edge // e.source = q.target ∧
      ∀ hq : q.target ∈ A.protagonist, e = S.move q hq } := fun q ↦
    if hq : q.target ∈ A.protagonist then
      ⟨S.move q hq, S.source_move q hq, fun _ ↦ rfl⟩
    else
      let e := (A.exists_outgoing q.target).choose
      ⟨e, (A.exists_outgoing q.target).choose_spec, fun h ↦ absurd h hq⟩
  let seq : ℕ → FinPath A := Nat.rec p (fun _ q ↦ q.snoc (nextStep q).1 (nextStep q).2.1)
  have hseq_zero : seq 0 = p := rfl
  have hseq_succ : ∀ k, seq (k + 1) = (seq k).snoc (nextStep (seq k)).1 (nextStep (seq k)).2.1 :=
    fun _ ↦ rfl
  have hseq_cons : ∀ k, S.IsConsistentFin (seq k) := by
    intro k
    induction k with
    | zero => exact hp
    | succ k ih =>
      rw [hseq_succ, isConsistentFin_snoc_iff]
      exact ⟨ih, (nextStep (seq k)).2.2⟩
  let edgeAt : ℕ → A.Edge := fun i ↦
    if hi : i < p.length then
      p.edges[i]
    else
      (nextStep (seq (i - p.length))).1
  have htake_seq : ∀ k, (seq k).edges = List.ofFn (fun i : Fin (p.length + k) ↦ edgeAt i.1) := by
    intro k
    induction k with
    | zero =>
      refine List.ext_getElem (by simp [hseq_zero, FinPath.length]) fun i hi₁ hi₂ ↦ ?_
      have hi' : i < p.length := by simpa [hseq_zero, FinPath.length] using hi₁
      simp only [List.getElem_ofFn, edgeAt, hi', ↓reduceDIte]
      rfl
    | succ k ih =>
      rw [hseq_succ, FinPath.edges_snoc, ih]
      refine List.ext_getElem (by simp [Nat.add_assoc]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn]
      by_cases hlt : i < p.length + k
      · rw [List.getElem_append_left (by simpa using hlt)]
        simp
      · have hieq : i = p.length + k := by
          have : i < p.length + k + 1 := by simpa [Nat.add_assoc] using hi₂
          omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        have hnot : ¬ (p.length + k < p.length) := by omega
        have hsub : p.length + k - p.length = k := by omega
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, edgeAt, hnot,
          ↓reduceDIte]
        exact congrArg (fun m ↦ (nextStep (seq m)).1) hsub.symm
  have hvalid : ∀ i : ℕ, (edgeAt i).target = (edgeAt (i + 1)).source := by
    intro i
    by_cases h1 : i + 1 < p.length
    · have h0 : i < p.length := Nat.lt_of_succ_lt h1
      simp only [edgeAt, h0, h1, ↓reduceDIte]
      have hsrc := FinPath.target_take_eq_source p h1
      rw [FinPath.target, FinPath.edges_take, listTarget_take_succ h0] at hsrc
      exact hsrc.symm
    · by_cases h0 : i < p.length
      · have hieq : i + 1 = p.length := by omega
        simp only [edgeAt, h0, h1, ↓reduceDIte]
        have hsub : i + 1 - p.length = 0 := by omega
        rw [hsub, hseq_zero]
        have hsrc : (nextStep p).1.source = p.target := (nextStep p).2.1
        rw [hsrc, FinPath.target]
        have ht := listTarget_take_succ (v := p.start) (es := p.edges) h0
        have htake_all : p.edges.take (i + 1) = p.edges := by
          rw [hieq]; exact List.take_length
        rw [htake_all] at ht
        exact ht.symm
      · simp only [edgeAt, h0, h1, ↓reduceDIte]
        have hsub : i + 1 - p.length = (i - p.length) + 1 := by omega
        rw [hsub]
        have hsrc : (nextStep (seq ((i - p.length) + 1))).1.source =
            (seq ((i - p.length) + 1)).target := (nextStep (seq ((i - p.length) + 1))).2.1
        exact (FinPath.target_snoc (seq (i - p.length)) _ _).symm.trans hsrc.symm
  let P : InfPath A := ⟨⟨edgeAt⟩, hvalid⟩
  have hPsrc : P.source = p.start := by
    change (edgeAt 0).source = p.start
    by_cases hpos : 0 < p.length
    · simp only [edgeAt, hpos, ↓reduceDIte]
      exact (FinPath.target_take_eq_source p hpos).trans (by simp)
    · have h0 : p.length = 0 := Nat.eq_zero_of_not_pos hpos
      have hp0 : p = FinPath.nil p.start := FinPath.ext rfl (List.eq_nil_of_length_eq_zero h0)
      have hsub : 0 - p.length = 0 := Nat.zero_sub _
      change (if hi : 0 < p.length then p.edges[0] else (nextStep (seq (0 - p.length))).1).source =
        p.start
      simp only [hpos, ↓reduceDIte]
      rw [hsub, hseq_zero]
      exact (nextStep p).2.1.trans (by rw [hp0, FinPath.target_nil, FinPath.start_nil])
  have hPtake_seq : ∀ k, P.take (p.length + k) = seq k := by
    intro k
    have hstart : (seq k).start = p.start := by
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    refine FinPath.ext (hPsrc.trans hstart.symm) ?_
    rw [htake_seq k]
    rfl
  refine ⟨P, ?_, ?_⟩
  · simpa [hseq_zero] using hPtake_seq 0
  · rw [isConsistentInf_iff_forall_take]
    intro n
    have hpre : (P.take n).IsPrefix (P.take (p.length + n)) := by
      refine ⟨rfl, ?_⟩
      refine ⟨List.ofFn (fun i : Fin p.length ↦ P.edges (n + i.1)), ?_⟩
      refine List.ext_getElem (by simp [InfPath.take]; omega) fun i hi₁ hi₂ ↦ ?_
      simp only [InfPath.take, List.getElem_ofFn]
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by simpa using hlt)]
        simp
      · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt)]
        simp only [List.length_ofFn, List.getElem_ofFn]
        congr 1
        omega
    rw [hPtake_seq n] at hpre
    exact isConsistentFin_of_isPrefix hpre (hseq_cons n)

/-- A Protagonist strategy `S` is winning from `u` w.r.t. winning condition `W` (`main.tex:268`)
if every infinite play starting at `u` consistent with `S` has color sequence in `W`. -/
def IsWinningFrom (S : Strategy A) (W : Cslib.ωLanguage C) (u : V) : Prop :=
  ∀ P : InfPath A, P.source = u → S.IsConsistentInf P → P.colors ∈ W

/-- Characterization of `Strategy.IsWinningFrom`. -/
theorem isWinningFrom_iff (S : Strategy A) (W : Cslib.ωLanguage C) (u : V) :
    S.IsWinningFrom W u ↔
      ∀ P : InfPath A, P.source = u → S.IsConsistentInf P → P.colors ∈ W := by rfl

/-- A Protagonist strategy `S` is optimal w.r.t. `W` (`main.tex:269`) if it wins from every
vertex from which some Protagonist strategy wins w.r.t. `W`. -/
def IsOptimal (S : Strategy A) (W : Cslib.ωLanguage C) : Prop :=
  ∀ u : V, (∃ S' : Strategy A, S'.IsWinningFrom W u) → S.IsWinningFrom W u

/-- Characterization of `Strategy.IsOptimal`. -/
theorem isOptimal_iff (S : Strategy A) (W : Cslib.ωLanguage C) :
    S.IsOptimal W ↔
      ∀ u : V, (∃ S' : Strategy A, S'.IsWinningFrom W u) → S.IsWinningFrom W u := by rfl

/-- Every arena admits an (unbounded-memory) optimal strategy w.r.t. any winning condition `W`:
dispatch on the starting vertex `p.start` of the play. -/
theorem exists_optimal_strategy (A : Arena C V) (W : Cslib.ωLanguage C) :
    ∃ S : Strategy A, S.IsOptimal W := by
  classical
  let winStrat : (u : V) → Strategy A := fun u ↦
    if h : ∃ S : Strategy A, S.IsWinningFrom W u then
      h.choose
    else
      { move := fun p _ ↦ (A.exists_outgoing p.target).choose
        source_move := fun p _ ↦ (A.exists_outgoing p.target).choose_spec }
  refine ⟨{
    move := fun p hp ↦ (winStrat p.start).move p hp
    source_move := fun p hp ↦ (winStrat p.start).source_move p hp
  }, ?_⟩
  intro u hu P hsrc hcons
  have hstrat : (winStrat u).IsWinningFrom W u := by
    simp only [winStrat, hu, ↓reduceDIte]
    exact hu.choose_spec
  refine hstrat P hsrc ?_
  intro i hp
  have hstep := hcons i hp
  have hst : (P.take i).start = u := hsrc
  exact hstep.trans (by dsimp only; rw [hst])

end Strategy

/-- A finite-state memory structure in an arena `A` (`main.tex:250-256`), extending
`Cslib.Automata.DA M A.Edge` with finiteness of the state set `M`. -/
structure MemoryStructure (A : Arena C V) (M : Type w) extends
    Cslib.Automata.DA M A.Edge where
  /-- The state set `M` is finite. -/
  finiteM : Finite M

namespace MemoryStructure

variable {A : Arena C V} {M : Type w}

/-- The memory state reached after reading the edges of a finite path `p` (`main.tex:264`). -/
def stateAfter (𝓜 : MemoryStructure A M) (p : FinPath A) : M :=
  𝓜.mtr 𝓜.start p.edges

/-- State after a zero-length path `λ_v` is the initial memory state. -/
@[simp]
theorem stateAfter_nil (𝓜 : MemoryStructure A M) (v : V) :
    𝓜.stateAfter (FinPath.nil v) = 𝓜.start := by rfl

/-- State transition upon extending a path by one edge. -/
@[simp]
theorem stateAfter_snoc (𝓜 : MemoryStructure A M) (p : FinPath A) (e : A.Edge)
    (he : e.source = p.target) :
    𝓜.stateAfter (p.snoc e he) = 𝓜.tr (𝓜.stateAfter p) e :=
  Cslib.FLTS.mtr_concat_eq

/-- A memory structure is chromatic (`main.tex:258`) if its transition function depends on an edge
only through its color. -/
def IsChromatic (𝓜 : MemoryStructure A M) : Prop :=
  ∀ (m : M) (e₁ e₂ : A.Edge), e₁.color = e₂.color → 𝓜.tr m e₁ = 𝓜.tr m e₂

/-- Characterization of `MemoryStructure.IsChromatic`. -/
theorem isChromatic_iff (𝓜 : MemoryStructure A M) :
    𝓜.IsChromatic ↔
      ∀ (m : M) (e₁ e₂ : A.Edge), e₁.color = e₂.color → 𝓜.tr m e₁ = 𝓜.tr m e₂ := by rfl

/-- Every memory structure on a subsingleton state type is chromatic (`main.tex:162`). -/
theorem isChromatic_of_subsingleton [Subsingleton M] (𝓜 : MemoryStructure A M) :
    𝓜.IsChromatic := fun _ _ _ _ ↦ Subsingleton.elim _ _

/-- A memory structure is chromatic iff it factors through a deterministic automaton over the
color alphabet `C` (`main.tex:258`). -/
theorem isChromatic_iff_exists_colorDA (𝓜 : MemoryStructure A M) :
    𝓜.IsChromatic ↔
      ∃ σ : Cslib.Automata.DA M C,
        σ.start = 𝓜.start ∧ ∀ (m : M) (e : A.Edge), 𝓜.tr m e = σ.tr m e.color := by
  classical
  constructor
  · intro hchr
    refine ⟨{
      tr := fun m c ↦
        if h : ∃ e : A.Edge, e.color = c then 𝓜.tr m h.choose else 𝓜.start
      start := 𝓜.start
    }, rfl, ?_⟩
    intro m e
    have hex : ∃ e' : A.Edge, e'.color = e.color := ⟨e, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hchr m e hex.choose hex.choose_spec.symm
  · rintro ⟨σ, _, htr⟩ m e₁ e₂ hcol
    rw [htr m e₁, htr m e₂, hcol]

/-- If a chromatic memory structure factors through `σ : DA M C`, then `stateAfter p` equals
`σ.mtr σ.start p.colors`. -/
theorem stateAfter_eq_colorDA (𝓜 : MemoryStructure A M) (σ : Cslib.Automata.DA M C)
    (hstart : σ.start = 𝓜.start) (htr : ∀ (m : M) (e : A.Edge), 𝓜.tr m e = σ.tr m e.color)
    (p : FinPath A) : 𝓜.stateAfter p = σ.mtr σ.start p.colors := by
  induction p using FinPath.snoc_induction with
  | hnil v => simp [hstart]
  | hsnoc p e he ih =>
    rw [stateAfter_snoc, ih, htr, FinPath.colors_snoc, Cslib.FLTS.mtr_concat_eq]

/-- Transport a memory structure along a bijection of state sets `eM : M ≃ M'`. -/
def mapState {M' : Type*} (𝓜 : MemoryStructure A M) (eM : M ≃ M') :
    MemoryStructure A M' where
  tr := fun m' e ↦ eM (𝓜.tr (eM.symm m') e)
  start := eM 𝓜.start
  finiteM := (Equiv.finite_iff eM).mp 𝓜.finiteM

/-- `stateAfter` commutes with `mapState`. -/
theorem stateAfter_mapState {M' : Type*} (𝓜 : MemoryStructure A M) (eM : M ≃ M')
    (p : FinPath A) : (𝓜.mapState eM).stateAfter p = eM (𝓜.stateAfter p) := by
  induction p using FinPath.snoc_induction with
  | hnil v => rfl
  | hsnoc p e he ih =>
    rw [stateAfter_snoc, ih, stateAfter_snoc]
    simp [mapState]

/-- `mapState` preserves chromaticity. -/
theorem isChromatic_mapState {M' : Type*} {𝓜 : MemoryStructure A M} (eM : M ≃ M')
    (h : 𝓜.IsChromatic) : (𝓜.mapState eM).IsChromatic := by
  intro m' e₁ e₂ hc
  exact congrArg eM (h (eM.symm m') e₁ e₂ hc)

end MemoryStructure

namespace Strategy

variable {A : Arena C V}

/-- A strategy `S` is built on top of a memory structure `𝓜` (`main.tex:260`) if its moves depend
only on the current vertex and current memory state. -/
def IsBuiltOn {M : Type w} (S : Strategy A) (𝓜 : MemoryStructure A M) : Prop :=
  ∀ (p₁ p₂ : FinPath A) (h₁ : p₁.target ∈ A.protagonist) (h₂ : p₂.target ∈ A.protagonist),
    p₁.target = p₂.target → 𝓜.stateAfter p₁ = 𝓜.stateAfter p₂ → S.move p₁ h₁ = S.move p₂ h₂

/-- Characterization of `Strategy.IsBuiltOn`. -/
theorem isBuiltOn_iff {M : Type w} (S : Strategy A) (𝓜 : MemoryStructure A M) :
    S.IsBuiltOn 𝓜 ↔
      ∀ (p₁ p₂ : FinPath A) (h₁ : p₁.target ∈ A.protagonist) (h₂ : p₂.target ∈ A.protagonist),
        p₁.target = p₂.target → 𝓜.stateAfter p₁ = 𝓜.stateAfter p₂ →
          S.move p₁ h₁ = S.move p₂ h₂ := by rfl

/-- Construct an `𝓜`-strategy from a memory structure `𝓜` and a next-move function
`nextMove : (v : V) → v ∈ A.protagonist → M → A.Edge` (`main.tex:260`). -/
def ofMemory {M : Type w} (𝓜 : MemoryStructure A M)
    (nextMove : (v : V) → v ∈ A.protagonist → M → A.Edge)
    (hsrc : ∀ (v : V) (hv : v ∈ A.protagonist) (m : M), (nextMove v hv m).source = v) :
    Strategy A where
  move := fun p hp ↦ nextMove p.target hp (𝓜.stateAfter p)
  source_move := fun p hp ↦ hsrc p.target hp (𝓜.stateAfter p)

/-- Move selected by `Strategy.ofMemory`. -/
@[simp]
theorem ofMemory_move {M : Type w} (𝓜 : MemoryStructure A M)
    (nextMove : (v : V) → v ∈ A.protagonist → M → A.Edge)
    (hsrc : ∀ (v : V) (hv : v ∈ A.protagonist) (m : M), (nextMove v hv m).source = v)
    (p : FinPath A) (hp : p.target ∈ A.protagonist) :
    (ofMemory 𝓜 nextMove hsrc).move p hp = nextMove p.target hp (𝓜.stateAfter p) := by rfl

/-- A strategy built via `Strategy.ofMemory 𝓜` is built on top of `𝓜`. -/
theorem ofMemory_isBuiltOn {M : Type w} (𝓜 : MemoryStructure A M)
    (nextMove : (v : V) → v ∈ A.protagonist → M → A.Edge)
    (hsrc : ∀ (v : V) (hv : v ∈ A.protagonist) (m : M), (nextMove v hv m).source = v) :
    (ofMemory 𝓜 nextMove hsrc).IsBuiltOn 𝓜 := by
  intro p₁ p₂ h₁ h₂ ht hs
  simp only [ofMemory]
  rw [hs]
  generalize h₁' : p₁.target = v₁ at h₁ ht ⊢
  generalize h₂' : p₂.target = v₂ at h₂ ht ⊢
  subst ht
  rfl

/-- `IsBuiltOn` is invariant under renaming memory states. -/
theorem isBuiltOn_mapState {M : Type w} {M' : Type*} {S : Strategy A}
    {𝓜 : MemoryStructure A M} (eM : M ≃ M') (h : S.IsBuiltOn 𝓜) :
    S.IsBuiltOn (𝓜.mapState eM) := by
  intro p₁ p₂ h₁ h₂ ht hs
  rw [MemoryStructure.stateAfter_mapState, MemoryStructure.stateAfter_mapState] at hs
  exact h p₁ p₂ h₁ h₂ ht (eM.injective hs)

/-- A strategy has `k` states of general memory (`main.tex:262`) if it is built on top of a
memory structure with `k` states. -/
def HasGeneralMemory (S : Strategy A) (k : ℕ) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (𝓜 : MemoryStructure A M),
    Fintype.card M = k ∧ S.IsBuiltOn 𝓜

/-- Characterization of `Strategy.HasGeneralMemory`. -/
theorem hasGeneralMemory_iff (S : Strategy A) (k : ℕ) :
    S.HasGeneralMemory k ↔
      ∃ (M : Type) (_ : Fintype M) (𝓜 : MemoryStructure A M),
        Fintype.card M = k ∧ S.IsBuiltOn 𝓜 := by rfl

/-- A strategy has `k` states of chromatic memory (`main.tex:262`) if it is built on top of a
chromatic memory structure with `k` states. -/
def HasChromaticMemory (S : Strategy A) (k : ℕ) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (𝓜 : MemoryStructure A M),
    Fintype.card M = k ∧ 𝓜.IsChromatic ∧ S.IsBuiltOn 𝓜

/-- Characterization of `Strategy.HasChromaticMemory`. -/
theorem hasChromaticMemory_iff (S : Strategy A) (k : ℕ) :
    S.HasChromaticMemory k ↔
      ∃ (M : Type) (_ : Fintype M) (𝓜 : MemoryStructure A M),
        Fintype.card M = k ∧ 𝓜.IsChromatic ∧ S.IsBuiltOn 𝓜 := by rfl

/-- Every strategy with `k` states of chromatic memory has `k` states of general memory. -/
theorem HasChromaticMemory.hasGeneralMemory {S : Strategy A} {k : ℕ}
    (h : S.HasChromaticMemory k) : S.HasGeneralMemory k := by
  rcases h with ⟨M, hFin, 𝓜, hcard, _, hbuilt⟩
  exact ⟨M, hFin, 𝓜, hcard, hbuilt⟩

/-- Any memory count `k` realized by a strategy is positive. -/
theorem hasGeneralMemory_pos {S : Strategy A} {k : ℕ} (h : S.HasGeneralMemory k) : 0 < k := by
  rcases h with ⟨M, hFin, 𝓜, rfl, _⟩
  have : Nonempty M := ⟨𝓜.start⟩
  exact Fintype.card_pos

/-- For `k = 1`, general memory and chromatic memory coincide (`main.tex:162`). -/
theorem hasGeneralMemory_one_iff_hasChromaticMemory_one {S : Strategy A} :
    S.HasGeneralMemory 1 ↔ S.HasChromaticMemory 1 := by
  constructor
  · rintro ⟨M, hFin, 𝓜, hcard, hbuilt⟩
    have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact ⟨M, hFin, 𝓜, hcard, 𝓜.isChromatic_of_subsingleton, hbuilt⟩
  · exact HasChromaticMemory.hasGeneralMemory

/-- Any `MemoryStructure` on a finite type `M` in any universe witnesses `HasGeneralMemory`. -/
theorem hasGeneralMemory_of_memoryStructure {M : Type w} [Fintype M]
    {S : Strategy A} (𝓜 : MemoryStructure A M) (h : S.IsBuiltOn 𝓜) :
    S.HasGeneralMemory (Fintype.card M) := by
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  exact ⟨Fin (Fintype.card M), inferInstance, 𝓜.mapState e, Fintype.card_fin _,
    isBuiltOn_mapState e h⟩

/-- Any chromatic `MemoryStructure` on a finite type `M` witnesses `HasChromaticMemory`. -/
theorem hasChromaticMemory_of_memoryStructure {M : Type w} [Fintype M]
    {S : Strategy A} (𝓜 : MemoryStructure A M) (hchr : 𝓜.IsChromatic) (h : S.IsBuiltOn 𝓜) :
    S.HasChromaticMemory (Fintype.card M) := by
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  exact ⟨Fin (Fintype.card M), inferInstance, 𝓜.mapState e, Fintype.card_fin _,
    MemoryStructure.isChromatic_mapState e hchr, isBuiltOn_mapState e h⟩

/-- A strategy with `k` states of general memory can be padded to any `k' ≥ k` states. -/
theorem HasGeneralMemory.mono {S : Strategy A} {k k' : ℕ} (h : S.HasGeneralMemory k)
    (hle : k ≤ k') : S.HasGeneralMemory k' := by
  rcases h with ⟨M, hFin, 𝓜, rfl, hbuilt⟩
  let M' := M ⊕ Fin (k' - Fintype.card M)
  let 𝓜' : MemoryStructure A M' :=
    { tr := fun m' e ↦ match m' with
        | Sum.inl m => Sum.inl (𝓜.tr m e)
        | Sum.inr x => Sum.inr x
      start := Sum.inl 𝓜.start
      finiteM := inferInstance }
  have hst : ∀ p : FinPath A, 𝓜'.stateAfter p = Sum.inl (𝓜.stateAfter p) := by
    intro p
    induction p using FinPath.snoc_induction with
    | hnil v => rfl
    | hsnoc p e he ih =>
      rw [MemoryStructure.stateAfter_snoc, ih, MemoryStructure.stateAfter_snoc]
  refine ⟨M', inferInstance, 𝓜', ?_, ?_⟩
  · simp [M', Nat.add_sub_of_le hle]
  · intro p₁ p₂ h₁ h₂ ht hs
    rw [hst, hst] at hs
    exact hbuilt p₁ p₂ h₁ h₂ ht (Sum.inl.inj hs)

/-- A strategy with `k` states of chromatic memory can be padded to any `k' ≥ k` states. -/
theorem HasChromaticMemory.mono {S : Strategy A} {k k' : ℕ} (h : S.HasChromaticMemory k)
    (hle : k ≤ k') : S.HasChromaticMemory k' := by
  rcases h with ⟨M, hFin, 𝓜, rfl, hchr, hbuilt⟩
  let M' := M ⊕ Fin (k' - Fintype.card M)
  let 𝓜' : MemoryStructure A M' :=
    { tr := fun m' e ↦ match m' with
        | Sum.inl m => Sum.inl (𝓜.tr m e)
        | Sum.inr x => Sum.inr x
      start := Sum.inl 𝓜.start
      finiteM := inferInstance }
  have hst : ∀ p : FinPath A, 𝓜'.stateAfter p = Sum.inl (𝓜.stateAfter p) := by
    intro p
    induction p using FinPath.snoc_induction with
    | hnil v => rfl
    | hsnoc p e he ih =>
      rw [MemoryStructure.stateAfter_snoc, ih, MemoryStructure.stateAfter_snoc]
  refine ⟨M', inferInstance, 𝓜', ?_, ?_, ?_⟩
  · simp [M', Nat.add_sub_of_le hle]
  · intro m' e₁ e₂ hc
    cases m' with
    | inl m => exact congrArg Sum.inl (hchr m e₁ e₂ hc)
    | inr x => rfl
  · intro p₁ p₂ h₁ h₂ ht hs
    rw [hst, hst] at hs
    exact hbuilt p₁ p₂ h₁ h₂ ht (Sum.inl.inj hs)

end Strategy

/-! ### Winning Conditions, Muller Conditions, and Memory Complexity -/

/-- A winning condition `W` over `C` is Muller (`main.tex:132-134`) if `C` is finite and
membership in `W` depends only on the set of colors occurring infinitely often (`infOcc`). -/
def IsMuller (W : Cslib.ωLanguage C) : Prop :=
  Finite C ∧ ∀ α β : Cslib.ωSequence C, α.infOcc = β.infOcc → (α ∈ W ↔ β ∈ W)

/-- Characterization of Muller winning conditions. -/
theorem isMuller_iff (W : Cslib.ωLanguage C) :
    IsMuller W ↔
      Finite C ∧ ∀ α β : Cslib.ωSequence C, α.infOcc = β.infOcc → (α ∈ W ↔ β ∈ W) := by rfl

/-- Pull back a winning condition `W` over `C'` along a color map `f : C → C'`. -/
def comapCondition {C' : Type*} (f : C → C') (W : Cslib.ωLanguage C') : Cslib.ωLanguage C :=
  Cslib.ωLanguage.ofSet { α | α.map f ∈ W }

/-- Membership in `comapCondition f W`. -/
@[simp]
theorem mem_comapCondition {C' : Type*} (f : C → C') (W : Cslib.ωLanguage C')
    (α : Cslib.ωSequence C) : α ∈ comapCondition f W ↔ α.map f ∈ W := by rfl

/-- Restrict a winning condition `W` over `C` to a subset of colors `S ⊆ C` (`W ∩ S^ω`). -/
abbrev restrictCondition (W : Cslib.ωLanguage C) (S : Set C) : Cslib.ωLanguage S :=
  comapCondition Subtype.val W

/-- Every arena over `C` admits an optimal Protagonist strategy with `k` states of general
memory w.r.t. `W` (`main.tex:271`). -/
def HasGeneralMemoryBound (W : Cslib.ωLanguage C) (k : ℕ) : Prop :=
  0 < k ∧ ∀ (V : Type) (A : Arena C V),
    ∃ S : Strategy A, S.HasGeneralMemory k ∧ S.IsOptimal W

/-- Characterization of `HasGeneralMemoryBound`. -/
theorem hasGeneralMemoryBound_iff (W : Cslib.ωLanguage C) (k : ℕ) :
    HasGeneralMemoryBound W k ↔
      0 < k ∧ ∀ (V : Type) (A : Arena C V),
        ∃ S : Strategy A, S.HasGeneralMemory k ∧ S.IsOptimal W := by rfl

/-- Every arena over `C` admits an optimal Protagonist strategy with `k` states of chromatic
memory w.r.t. `W` (`main.tex:116, 272`). -/
def HasChromaticMemoryBound (W : Cslib.ωLanguage C) (k : ℕ) : Prop :=
  0 < k ∧ ∀ (V : Type) (A : Arena C V),
    ∃ S : Strategy A, S.HasChromaticMemory k ∧ S.IsOptimal W

/-- Characterization of `HasChromaticMemoryBound`. -/
theorem hasChromaticMemoryBound_iff (W : Cslib.ωLanguage C) (k : ℕ) :
    HasChromaticMemoryBound W k ↔
      0 < k ∧ ∀ (V : Type) (A : Arena C V),
        ∃ S : Strategy A, S.HasChromaticMemory k ∧ S.IsOptimal W := by rfl

/-- General memory complexity `GenMem(W) ∈ ℕ ∪ {+∞}` (`main.tex:271`). -/
noncomputable def genMem (W : Cslib.ωLanguage C) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasGeneralMemoryBound W n }

/-- Chromatic memory complexity `ChrMem(W) ∈ ℕ ∪ {+∞}` (`main.tex:116, 272`). -/
noncomputable def chrMem (W : Cslib.ωLanguage C) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasChromaticMemoryBound W n }

/-- General memory complexity is always at least `1`. -/
theorem one_le_genMem (W : Cslib.ωLanguage C) : 1 ≤ genMem W := by
  refine le_sInf ?_
  rintro k ⟨n, rfl, hpos, _⟩
  exact_mod_cast hpos

/-- Chromatic memory complexity is always at least `1`. -/
theorem one_le_chrMem (W : Cslib.ωLanguage C) : 1 ≤ chrMem W := by
  refine le_sInf ?_
  rintro k ⟨n, rfl, hpos, _⟩
  exact_mod_cast hpos

/-- For every winning condition `W`, `GenMem(W) ≤ ChrMem(W)` (`main.tex:118`). -/
theorem genMem_le_chrMem (W : Cslib.ωLanguage C) : genMem W ≤ chrMem W := by
  refine sInf_le_sInf ?_
  rintro k ⟨n, rfl, hpos, hbound⟩
  refine ⟨n, rfl, hpos, fun V A ↦ ?_⟩
  obtain ⟨S, hchr, hopt⟩ := hbound V A
  exact ⟨S, hchr.hasGeneralMemory, hopt⟩

/-- Upper bound on `genMem W` from a uniform `n`-state general memory bound. -/
theorem genMem_le_of_bound {W : Cslib.ωLanguage C} {n : ℕ} (h : HasGeneralMemoryBound W n) :
    genMem W ≤ n :=
  sInf_le ⟨n, rfl, h⟩

/-- Upper bound on `chrMem W` from a uniform `n`-state chromatic memory bound. -/
theorem chrMem_le_of_bound {W : Cslib.ωLanguage C} {n : ℕ} (h : HasChromaticMemoryBound W n) :
    chrMem W ≤ n :=
  sInf_le ⟨n, rfl, h⟩

/-- One-state general and chromatic memory bounds are equivalent. -/
theorem hasGeneralMemoryBound_one_iff_chromatic (W : Cslib.ωLanguage C) :
    HasGeneralMemoryBound W 1 ↔ HasChromaticMemoryBound W 1 := by
  simp only [HasGeneralMemoryBound, HasChromaticMemoryBound,
    Strategy.hasGeneralMemory_one_iff_hasChromaticMemory_one]

/-- `GenMem(W) = 1 ↔ ChrMem(W) = 1` (`main.tex:162`): one state of general memory is equivalent
to one state of chromatic memory. -/
theorem genMem_eq_one_iff_chrMem_eq_one (W : Cslib.ωLanguage C) :
    genMem W = 1 ↔ chrMem W = 1 := by
  have h1 : ∀ (P : ℕ → Prop), (∀ n, P n → 0 < n) →
      (sInf { k : ℕ∞ | ∃ n : ℕ, k = n ∧ P n } = 1 ↔ P 1) := by
    intro P hpos
    constructor
    · intro heq
      by_contra hnot
      have hge : (2 : ℕ∞) ≤ sInf { k : ℕ∞ | ∃ n : ℕ, k = n ∧ P n } := by
        refine le_sInf ?_
        rintro k ⟨n, rfl, hn⟩
        have h1lt : 1 < n := Nat.lt_of_le_of_ne (hpos n hn) (fun h ↦ hnot (h ▸ hn))
        exact_mod_cast h1lt
      rw [heq] at hge
      exact absurd hge (by decide)
    · intro hP1
      refine le_antisymm (sInf_le ⟨1, rfl, hP1⟩) (le_sInf ?_)
      rintro k ⟨n, rfl, hn⟩
      exact_mod_cast hpos n hn
  rw [genMem, chrMem, h1 _ (fun _ h ↦ h.1), h1 _ (fun _ h ↦ h.1)]
  exact hasGeneralMemoryBound_one_iff_chromatic W

/-- Strict lower bound on `genMem W` when no `n ≤ m` suffices. -/
theorem lt_genMem_of_not_bound {W : Cslib.ωLanguage C} {m : ℕ}
    (h : ∀ n ≤ m, ¬ HasGeneralMemoryBound W n) : (m : ℕ∞) < genMem W := by
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ genMem W := by
    refine le_sInf ?_
    rintro k ⟨n, rfl, hn⟩
    by_contra hlt
    have hle' : n ≤ m := by
      have : ¬ (m + 1 ≤ n) := by exact_mod_cast hlt
      omega
    exact h n hle' hn
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hle

/-- Strict lower bound on `chrMem W` when no `n ≤ m` suffices. -/
theorem lt_chrMem_of_not_bound {W : Cslib.ωLanguage C} {m : ℕ}
    (h : ∀ n ≤ m, ¬ HasChromaticMemoryBound W n) : (m : ℕ∞) < chrMem W := by
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ chrMem W := by
    refine le_sInf ?_
    rintro k ⟨n, rfl, hn⟩
    by_contra hlt
    have hle' : n ≤ m := by
      have : ¬ (m + 1 ≤ n) := by exact_mod_cast hlt
      omega
    exact h n hle' hn
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hle

/-- If no finite chromatic memory bound holds for `W`, then `chrMem W = ⊤`. -/
theorem chrMem_eq_top_of_forall_not_bound {W : Cslib.ωLanguage C}
    (h : ∀ n : ℕ, ¬ HasChromaticMemoryBound W n) : chrMem W = ⊤ := by
  have hempty : { k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasChromaticMemoryBound W n } = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro n _ hn
    exact h n hn
  rw [chrMem, hempty, sInf_empty]

/-- Monotonicity of `genMem` from implication of general memory bounds. -/
theorem genMem_le_genMem_of_imp {C' : Type*} {W : Cslib.ωLanguage C} {W' : Cslib.ωLanguage C'}
    (h : ∀ n, HasGeneralMemoryBound W' n → HasGeneralMemoryBound W n) :
    genMem W ≤ genMem W' := by
  refine sInf_le_sInf ?_
  rintro k ⟨n, rfl, hn⟩
  exact ⟨n, rfl, h n hn⟩

/-- Monotonicity of `chrMem` from implication of chromatic memory bounds. -/
theorem chrMem_le_chrMem_of_imp {C' : Type*} {W : Cslib.ωLanguage C} {W' : Cslib.ωLanguage C'}
    (h : ∀ n, HasChromaticMemoryBound W' n → HasChromaticMemoryBound W n) :
    chrMem W ≤ chrMem W' := by
  refine sInf_le_sInf ?_
  rintro k ⟨n, rfl, hn⟩
  exact ⟨n, rfl, h n hn⟩

end StrategiesAndMemory

end Papers.arxiv_2208_02691
