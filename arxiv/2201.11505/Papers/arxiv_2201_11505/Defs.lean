module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Pentagraphs, Petersen Subgraphs, Linkage, and Pentagon Jumps

Core definitions and foundational API for Maria Chudnovsky and Paul Seymour, *Proof of a conjecture
of Plummer and Zha* (`arXiv:2201.11505`). Cutset definitions and properties live in
`Papers.arxiv_2201_11505.Cutsets`.

## Main declarations

- `Papers.arxiv_2201_11505.IsInducedPath`, `Papers.arxiv_2201_11505.IsInducedCycle`,
  `Papers.arxiv_2201_11505.IsHoleWalk`, `Papers.arxiv_2201_11505.IsOddHoleWalk`,
  `Papers.arxiv_2201_11505.IsFiveHole`, `Papers.arxiv_2201_11505.interiorVerts`,
  `Papers.arxiv_2201_11505.IsAnticomplete`: induced paths, induced cycles, holes, internal vertex
  sets $P^*$, and anticomplete vertex sets.
- `Papers.arxiv_2201_11505.IsPentagraph`: graphs in which every cycle has length at least $5$ and
  every induced cycle of odd length has length $5$.
- `Papers.arxiv_2201_11505.IsLinked`, `Papers.arxiv_2201_11505.IsOddLinked`: opposite-parity
  long induced path linkage and long odd induced path linkage.
- `Papers.arxiv_2201_11505.petersenZero`, `Papers.arxiv_2201_11505.petersenOne`,
  `Papers.arxiv_2201_11505.petersenTwo`: the graphs $\mathcal{P}^0, \mathcal{P}^1, \mathcal{P}^2$
  obtained from `SimpleGraph.petersenGraph` by deleting one edge, one vertex, and two adjacent
  vertices respectively.
- `Papers.arxiv_2201_11505.IsJump`, `Papers.arxiv_2201_11505.IsSTJump`,
  `Papers.arxiv_2201_11505.IsJumpAcross`, `Papers.arxiv_2201_11505.IsLocalJumpAcross`,
  `Papers.arxiv_2201_11505.IsLocalJump`, `Papers.arxiv_2201_11505.IsShortJump`,
  `Papers.arxiv_2201_11505.IsShortJumpAcross`: jumps over a hole of length five.

## Source correspondence

All references are to `main.tex` (`arXiv:2201.11505`):
- Lines 69–70, 84–87: `IsPentagraph`, `IsInducedPath`, `IsInducedCycle`, `IsHoleWalk`,
  `IsOddHoleWalk`, `IsFiveHole`.
- Lines 217–222: `interiorVerts`, `IsAnticomplete`, `IsLinked`, `IsOddLinked`.
- Lines 334–337 (`fig:Petersen`, `fig:Petersen-1`): `petersenZero`, `petersenOne`, `petersenTwo`.
- Lines 752–758: `IsJump`, `IsSTJump`, `IsJumpAcross`, `IsLocalJumpAcross`, `IsLocalJump`,
  `IsShortJump`, `IsShortJumpAcross`.

## Formalization Notes

See `README.md#formalization-notes` (none in this module).
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

section WalksAndPentagraphs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A walk `p` in `G` is an *induced path* if it is a simple path with no chords in `G`. -/
def IsInducedPath {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ p.IsChordless

lemma isInducedPath_def {u v : V} (p : G.Walk u v) :
    IsInducedPath p = (p.IsPath ∧ p.IsChordless) := by rfl

@[simp, grind =]
lemma isInducedPath_iff {u v : V} {p : G.Walk u v} :
    IsInducedPath p ↔ p.IsPath ∧ p.IsChordless := by rfl

/-- A closed walk `c` in `G` is an *induced cycle* if it is a simple cycle with no chords in `G`. -/
def IsInducedCycle {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ c.IsChordless

lemma isInducedCycle_def {u : V} (c : G.Walk u u) :
    IsInducedCycle c = (c.IsCycle ∧ c.IsChordless) := by rfl

@[simp, grind =]
lemma isInducedCycle_iff {u : V} {c : G.Walk u u} :
    IsInducedCycle c ↔ c.IsCycle ∧ c.IsChordless := by rfl

/-- A *hole* walk in `G` is an induced cycle of length at least $4$. -/
def IsHoleWalk {u : V} (c : G.Walk u u) : Prop :=
  IsInducedCycle c ∧ 4 ≤ c.length

lemma isHoleWalk_def {u : V} (c : G.Walk u u) :
    IsHoleWalk c = (IsInducedCycle c ∧ 4 ≤ c.length) := by rfl

@[simp, grind =]
lemma isHoleWalk_iff {u : V} {c : G.Walk u u} :
    IsHoleWalk c ↔ IsInducedCycle c ∧ 4 ≤ c.length := by rfl

/-- An *odd hole* walk in `G` is a hole walk of odd length. -/
def IsOddHoleWalk {u : V} (c : G.Walk u u) : Prop :=
  IsHoleWalk c ∧ Odd c.length

lemma isOddHoleWalk_def {u : V} (c : G.Walk u u) :
    IsOddHoleWalk c = (IsHoleWalk c ∧ Odd c.length) := by rfl

@[simp, grind =]
lemma isOddHoleWalk_iff {u : V} {c : G.Walk u u} :
    IsOddHoleWalk c ↔ IsHoleWalk c ∧ Odd c.length := by rfl

/-- A subset `C : Set V` is a *hole of length five* in `G` if `G.induce C` is isomorphic to
`SimpleGraph.cycleGraph 5`. -/
def IsFiveHole (G : SimpleGraph V) (C : Set V) : Prop :=
  Nonempty (G.induce C ≃g cycleGraph 5)

lemma isFiveHole_def (G : SimpleGraph V) (C : Set V) :
    IsFiveHole G C = Nonempty (G.induce C ≃g cycleGraph 5) := by rfl

@[simp, grind =]
lemma isFiveHole_iff {C : Set V} :
    IsFiveHole G C ↔ Nonempty (G.induce C ≃g cycleGraph 5) := by rfl

/-- The set $P^*$ of internal vertices of a walk `p`, obtained by dropping its start and end
vertices from `p.support`. -/
def interiorVerts {u v : V} (p : G.Walk u v) : Set V :=
  {x : V | x ∈ p.support.tail.dropLast}

lemma interiorVerts_def {u v : V} (p : G.Walk u v) :
    interiorVerts p = {x : V | x ∈ p.support.tail.dropLast} := by rfl

@[simp, grind =]
lemma mem_interiorVerts_iff {u v x : V} {p : G.Walk u v} :
    x ∈ interiorVerts p ↔ x ∈ p.support.tail.dropLast := by rfl

/-- Every internal vertex of a walk belongs to `p.support`. -/
lemma mem_support_of_mem_interiorVerts {u v x : V} {p : G.Walk u v}
    (hx : x ∈ interiorVerts p) : x ∈ p.support :=
  List.mem_of_mem_tail (List.dropLast_subset _ hx)

/-- For a simple path `p`, its internal vertices are precisely the vertices of `p.support` other
than its two endpoints. -/
lemma interiorVerts_eq_of_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    interiorVerts p = {x : V | x ∈ p.support} \ {u, v} := by
  ext x
  simp only [mem_interiorVerts_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  cases p with
  | nil => simp
  | @cons _ w _ h q =>
    have hnodup : (u :: q.support).Nodup := by simpa using hp.support_nodup
    rcases List.nodup_cons.mp hnodup with ⟨hu_not_mem, hq_nodup⟩
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
    have hlast : q.support.getLast (Walk.support_ne_nil q) = v := Walk.getLast_support q
    have hq_eq : q.support = q.support.dropLast ++ [v] := by
      have := (List.dropLast_append_getLast (Walk.support_ne_nil q)).symm
      rwa [hlast] at this
    set init := q.support.dropLast
    rw [hq_eq] at hu_not_mem hq_nodup
    have hv_not_init : v ∉ init := by
      rw [List.nodup_append] at hq_nodup
      intro hv_in
      exact hq_nodup.2.2 v hv_in v (List.mem_singleton_self v) rfl
    have hmem_q : ∀ z, z ∈ q.support ↔ z ∈ init ∨ z = v := by
      intro z
      rw [hq_eq, List.mem_append, List.mem_singleton]
    rw [hmem_q]
    constructor
    · intro hx
      refine ⟨Or.inr (Or.inl hx), ?_⟩
      rintro (rfl | rfl)
      · exact hu_not_mem (List.mem_append_left _ hx)
      · exact hv_not_init hx
    · rintro ⟨hx, hne⟩
      rcases hx with rfl | hx | rfl
      · exact absurd (Or.inl rfl) hne
      · exact hx
      · exact absurd (Or.inr rfl) hne

/-- Two subsets `X` and `Y` of `V` are *anticomplete* in `G` if they are disjoint and no edge of `G`
has one end in `X` and the other end in `Y`. -/
def IsAnticomplete (G : SimpleGraph V) (X Y : Set V) : Prop :=
  Disjoint X Y ∧ ∀ ⦃x : V⦄, x ∈ X → ∀ ⦃y : V⦄, y ∈ Y → ¬ G.Adj x y

lemma isAnticomplete_def (G : SimpleGraph V) (X Y : Set V) :
    IsAnticomplete G X Y =
      (Disjoint X Y ∧ ∀ ⦃x : V⦄, x ∈ X → ∀ ⦃y : V⦄, y ∈ Y → ¬ G.Adj x y) := by rfl

@[simp, grind =]
lemma isAnticomplete_iff {X Y : Set V} :
    IsAnticomplete G X Y ↔
      Disjoint X Y ∧ ∀ ⦃x : V⦄, x ∈ X → ∀ ⦃y : V⦄, y ∈ Y → ¬ G.Adj x y := by rfl

/-- Symmetry of `IsAnticomplete`. -/
lemma IsAnticomplete.symm {X Y : Set V} (h : IsAnticomplete G X Y) : IsAnticomplete G Y X :=
  ⟨h.1.symm, fun _ hy _ hx hadj ↦ h.2 hx hy hadj.symm⟩

/-- Monotonicity of `IsAnticomplete` in both set arguments. -/
lemma IsAnticomplete.mono {X X' Y Y' : Set V} (h : IsAnticomplete G X Y)
    (hX : X' ⊆ X) (hY : Y' ⊆ Y) : IsAnticomplete G X' Y' :=
  ⟨h.1.mono hX hY, fun _ hx _ hy ↦ h.2 (hX hx) (hY hy)⟩

/-- A simple graph `G` is a *pentagraph* if every cycle of `G` has length at least $5$, and every
induced cycle of `G` of odd length has length $5$. -/
def IsPentagraph (G : SimpleGraph V) : Prop :=
  (∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → 5 ≤ c.length) ∧
    ∀ ⦃u : V⦄ (c : G.Walk u u), IsInducedCycle c → Odd c.length → c.length = 5

lemma isPentagraph_def (G : SimpleGraph V) :
    IsPentagraph G =
      ((∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → 5 ≤ c.length) ∧
        ∀ ⦃u : V⦄ (c : G.Walk u u), IsInducedCycle c → Odd c.length → c.length = 5) := by rfl

@[simp, grind =]
lemma isPentagraph_iff :
    IsPentagraph G ↔
      (∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → 5 ≤ c.length) ∧
        ∀ ⦃u : V⦄ (c : G.Walk u u), IsInducedCycle c → Odd c.length → c.length = 5 := by rfl

/-- Every cycle in a pentagraph has length at least $5$. -/
lemma IsPentagraph.five_le_length_of_isCycle (hG : IsPentagraph G) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : 5 ≤ c.length :=
  hG.1 c hc

/-- Extended-girth reformulation of the girth condition of a pentagraph (`5 ≤ G.egirth`). -/
lemma IsPentagraph.five_le_egirth (hG : IsPentagraph G) : 5 ≤ G.egirth := by
  rw [le_egirth]
  intro u c hc
  exact Nat.cast_le.mpr (hG.1 c hc)

/-- Equivalence of `IsPentagraph` with `5 ≤ G.egirth` together with exclusion of odd induced cycles
of length other than $5$. -/
lemma isPentagraph_iff_egirth :
    IsPentagraph G ↔
      5 ≤ G.egirth ∧
        ∀ ⦃u : V⦄ (c : G.Walk u u), IsInducedCycle c → Odd c.length → c.length = 5 := by
  rw [isPentagraph_iff, le_egirth]
  refine and_congr_left' ⟨fun h a w hw ↦ Nat.cast_le.mpr (h w hw), fun h a w hw ↦ ?_⟩
  exact Nat.cast_le.mp (h a w hw)

/-- Every odd induced cycle in a pentagraph has length $5$. -/
lemma IsPentagraph.length_eq_five_of_isInducedCycle_of_odd (hG : IsPentagraph G) {u : V}
    {c : G.Walk u u} (hc : IsInducedCycle c) (hodd : Odd c.length) : c.length = 5 :=
  hG.2 c hc hodd

/-- An induced cycle of length at least $6$ in a pentagraph has even length. -/
lemma IsPentagraph.even_length_of_isInducedCycle_of_six_le (hG : IsPentagraph G) {u : V}
    {c : G.Walk u u} (hc : IsInducedCycle c) (hlen : 6 ≤ c.length) : Even c.length := by
  rw [← Nat.not_odd_iff_even]
  intro hodd
  have h5 := hG.2 c hc hodd
  omega

/-- No pentagraph contains a triangle (`G.CliqueFree 3`). -/
lemma IsPentagraph.cliqueFree_three (hG : IsPentagraph G) : G.CliqueFree 3 := by
  rw [cliqueFree_three_iff_five_le_eoddGirth]
  exact le_trans hG.five_le_egirth egirth_le_eoddGirth

/-- No three vertices of a clique in a pentagraph are pairwise distinct: every clique has
cardinality at most $2$. -/
lemma IsPentagraph.eq_or_eq_or_eq_of_isClique (hG : IsPentagraph G) {s : Set V}
    (hs : G.IsClique s) {x y z : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    x = y ∨ y = z ∨ z = x := by
  classical
  by_contra! hne
  rcases hne with ⟨hxy, hyz, hzx⟩
  have hcard : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hzx.symm]
  have hsub : (({x, y, z} : Finset V) : Set V) ⊆ s := by
    rintro w hw
    rcases (by simpa using hw : w = x ∨ w = y ∨ w = z) with rfl | rfl | rfl <;> assumption
  have hcl : G.IsClique (({x, y, z} : Finset V) : Set V) :=
    fun _ ha _ hb hne ↦ hs (hsub ha) (hsub hb) hne
  exact hG.cliqueFree_three {x, y, z} ⟨hcl, hcard⟩

/-- Pushing an induced path forward along an induced graph embedding yields an induced path. -/
lemma isInducedPath_map_embedding (f : H ↪g G) {u v : W} {p : H.Walk u v}
    (hp : IsInducedPath p) : IsInducedPath (p.map f.toHom) := by
  refine ⟨hp.1.map f.injective, ?_⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  rw [Walk.support_map, List.mem_map] at hx hy
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  have hadj' : H.Adj x' y' := f.map_adj_iff.mp hadj
  have hedge := hp.2.mem_edges hx' hy' hadj'
  rw [Walk.edges_map, List.mem_map]
  exact ⟨s(x', y'), hedge, rfl⟩

/-- Pulling an induced path back along an induced graph embedding preserves `IsInducedPath`. -/
lemma isInducedPath_of_map_embedding (f : H ↪g G) {u v : W} {p : H.Walk u v}
    (hp : IsInducedPath (p.map f.toHom)) : IsInducedPath p := by
  refine ⟨Walk.IsPath.of_map hp.1, ?_⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  have hx' : f x ∈ (p.map f.toHom).support := by
    rw [Walk.support_map]; exact List.mem_map_of_mem hx
  have hy' : f y ∈ (p.map f.toHom).support := by
    rw [Walk.support_map]; exact List.mem_map_of_mem hy
  have hedge := hp.2.mem_edges hx' hy' (f.map_adj_iff.mpr hadj)
  rw [Walk.edges_map, List.mem_map] at hedge
  rcases hedge with ⟨e, he, he_eq⟩
  have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  have : e = s(x, y) := hmap_inj (by simpa using he_eq)
  rwa [← this]

/-- Pulling an induced cycle back along an induced graph embedding preserves `IsInducedCycle`. -/
lemma isInducedCycle_of_map_embedding (f : H ↪g G) {u : W} {c : H.Walk u u}
    (hc : IsInducedCycle (c.map f.toHom)) : IsInducedCycle c := by
  refine ⟨Walk.IsCycle.of_map hc.1, ?_⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  have hx' : f x ∈ (c.map f.toHom).support := by
    rw [Walk.support_map]; exact List.mem_map_of_mem hx
  have hy' : f y ∈ (c.map f.toHom).support := by
    rw [Walk.support_map]; exact List.mem_map_of_mem hy
  have hedge := hc.2.mem_edges hx' hy' (f.map_adj_iff.mpr hadj)
  rw [Walk.edges_map, List.mem_map] at hedge
  rcases hedge with ⟨e, he, he_eq⟩
  have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  have : e = s(x, y) := hmap_inj (by simpa using he_eq)
  rwa [← this]

/-- Pushing an induced cycle forward along an induced graph embedding yields an induced cycle. -/
lemma isInducedCycle_map_embedding (f : H ↪g G) {u : W} {c : H.Walk u u}
    (hc : IsInducedCycle c) : IsInducedCycle (c.map f.toHom) := by
  refine ⟨hc.1.map f.injective, ?_⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  rw [Walk.support_map, List.mem_map] at hx hy
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  have hedge := hc.2.mem_edges hx' hy' (f.map_adj_iff.mp hadj)
  rw [Walk.edges_map, List.mem_map]
  exact ⟨s(x', y'), hedge, rfl⟩

/-- Every induced subgraph (via `H ↪g G`) of a pentagraph is a pentagraph. -/
lemma isPentagraph_of_embedding (f : H ↪g G) (hG : IsPentagraph G) : IsPentagraph H := by
  refine ⟨fun u c hc ↦ ?_, fun u c hc hodd ↦ ?_⟩
  · simpa using hG.1 (c.map f.toHom) (hc.map f.injective)
  · simpa using hG.2 (c.map f.toHom) (isInducedCycle_map_embedding f hc) (by simpa using hodd)

/-- Every vertex-induced subgraph `G.induce s` of a pentagraph `G` is a pentagraph. -/
lemma IsPentagraph.induce (hG : IsPentagraph G) (s : Set V) : IsPentagraph (G.induce s) :=
  isPentagraph_of_embedding (Embedding.induce s) hG

/-- `IsPentagraph` is invariant under graph isomorphism. -/
lemma isPentagraph_iff_of_iso (e : G ≃g H) : IsPentagraph G ↔ IsPentagraph H :=
  ⟨isPentagraph_of_embedding e.symm.toEmbedding, isPentagraph_of_embedding e.toEmbedding⟩

/-- Every bipartite graph of girth at least $5$ (`5 ≤ G.egirth`) is a pentagraph. -/
lemma isPentagraph_of_isBipartite_of_five_le_egirth (hbip : G.IsBipartite) (hg : 5 ≤ G.egirth) :
    IsPentagraph G := by
  rw [isPentagraph_iff_egirth]
  refine ⟨hg, fun u c hc hodd ↦ ?_⟩
  rw [isBipartite_iff_not_exists_odd_isCycle] at hbip
  exact absurd ⟨u, c, hc.1, hodd⟩ hbip

end WalksAndPentagraphs

/-! ### Linkage, Petersen subgraphs, and jumps over a $5$-hole -/

section LinkageAndJumps

variable {V : Type*} {G : SimpleGraph V}

/-- Two nonadjacent vertices `s` and `t` of `G` are *linked* in `G` if there exist induced paths
`Q₁, Q₂` of `G` between `s` and `t`, both of length at least $3$, whose lengths have opposite
parity. -/
def IsLinked (G : SimpleGraph V) (s t : V) : Prop :=
  s ≠ t ∧ ¬ G.Adj s t ∧
    ∃ Q₁ Q₂ : G.Walk s t, IsInducedPath Q₁ ∧ IsInducedPath Q₂ ∧
      3 ≤ Q₁.length ∧ 3 ≤ Q₂.length ∧ Even Q₁.length ∧ Odd Q₂.length

lemma isLinked_def (G : SimpleGraph V) (s t : V) :
    IsLinked G s t =
      (s ≠ t ∧ ¬ G.Adj s t ∧
        ∃ Q₁ Q₂ : G.Walk s t, IsInducedPath Q₁ ∧ IsInducedPath Q₂ ∧
          3 ≤ Q₁.length ∧ 3 ≤ Q₂.length ∧ Even Q₁.length ∧ Odd Q₂.length) := by rfl

@[simp, grind =]
lemma isLinked_iff {s t : V} :
    IsLinked G s t ↔
      s ≠ t ∧ ¬ G.Adj s t ∧
        ∃ Q₁ Q₂ : G.Walk s t, IsInducedPath Q₁ ∧ IsInducedPath Q₂ ∧
          3 ≤ Q₁.length ∧ 3 ≤ Q₂.length ∧ Even Q₁.length ∧ Odd Q₂.length := by rfl

/-- Symmetry of `IsLinked`. -/
lemma IsLinked.symm {s t : V} (h : IsLinked G s t) : IsLinked G t s := by
  rcases h with ⟨hne, hnadj, Q₁, Q₂, hQ₁, hQ₂, hl₁, hl₂, hev, hodd⟩
  have hrev : ∀ {u v : V} {p : G.Walk u v}, IsInducedPath p → IsInducedPath p.reverse := by
    intro u v p hp
    refine ⟨hp.1.reverse, ?_⟩
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro x y hx hy hadj
    rw [Walk.support_reverse, List.mem_reverse] at hx hy
    rw [Walk.edges_reverse, List.mem_reverse]
    exact hp.2.mem_edges hx hy hadj
  exact ⟨hne.symm, fun hadj ↦ hnadj hadj.symm, Q₁.reverse, Q₂.reverse, hrev hQ₁, hrev hQ₂,
    by simpa using hl₁, by simpa using hl₂, by simpa using hev, by simpa using hodd⟩

/-- Two nonadjacent vertices `s` and `t` of `G` are *odd-linked* in `G` if there exists an induced
path of `G` between `s` and `t` of odd length at least $5$. -/
def IsOddLinked (G : SimpleGraph V) (s t : V) : Prop :=
  s ≠ t ∧ ¬ G.Adj s t ∧
    ∃ Q : G.Walk s t, IsInducedPath Q ∧ 5 ≤ Q.length ∧ Odd Q.length

lemma isOddLinked_def (G : SimpleGraph V) (s t : V) :
    IsOddLinked G s t =
      (s ≠ t ∧ ¬ G.Adj s t ∧
        ∃ Q : G.Walk s t, IsInducedPath Q ∧ 5 ≤ Q.length ∧ Odd Q.length) := by rfl

@[simp, grind =]
lemma isOddLinked_iff {s t : V} :
    IsOddLinked G s t ↔
      s ≠ t ∧ ¬ G.Adj s t ∧
        ∃ Q : G.Walk s t, IsInducedPath Q ∧ 5 ≤ Q.length ∧ Odd Q.length := by rfl

/-- The graph $\mathcal{P}^0$ obtained from `SimpleGraph.petersenGraph` by deleting one spoke edge
`s((0, false), (0, true))`. -/
def petersenZero : SimpleGraph (Fin 5 × Bool) :=
  petersenGraph.deleteEdges {s(((0 : Fin 5), false), ((0 : Fin 5), true))}

lemma petersenZero_def :
    petersenZero =
      petersenGraph.deleteEdges {s(((0 : Fin 5), false), ((0 : Fin 5), true))} := by rfl

/-- The graph $\mathcal{P}^1$ obtained from `SimpleGraph.petersenGraph` by deleting one vertex
`((0 : Fin 5), true)`. -/
def petersenOne : SimpleGraph ({x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}) :=
  petersenGraph.induce ({((0 : Fin 5), true)} : Set (Fin 5 × Bool))ᶜ

lemma petersenOne_def :
    petersenOne =
      petersenGraph.induce ({((0 : Fin 5), true)} : Set (Fin 5 × Bool))ᶜ := by rfl

/-- The graph $\mathcal{P}^2$ obtained from `SimpleGraph.petersenGraph` by deleting the two adjacent
vertices `((0 : Fin 5), false)` and `((0 : Fin 5), true)`. -/
def petersenTwo :
    SimpleGraph ({x : Fin 5 × Bool |
      x ∉ ({((0 : Fin 5), false), ((0 : Fin 5), true)} : Set (Fin 5 × Bool))}) :=
  petersenGraph.induce ({((0 : Fin 5), false), ((0 : Fin 5), true)} : Set (Fin 5 × Bool))ᶜ

lemma petersenTwo_def :
    petersenTwo =
      petersenGraph.induce
        ({((0 : Fin 5), false), ((0 : Fin 5), true)} : Set (Fin 5 × Bool))ᶜ := by rfl

/-- An *$s$-$t$ jump* over a vertex set `C` (typically a $5$-hole) is an induced path `P` of `G`
from `s` to `t` with `s, t ∈ C` distinct and nonadjacent in `G`, and `interiorVerts P ⊆ Cᶜ`. -/
def IsSTJump (G : SimpleGraph V) (C : Set V) {s t : V} (P : G.Walk s t) : Prop :=
  s ∈ C ∧ t ∈ C ∧ s ≠ t ∧ ¬ G.Adj s t ∧ IsInducedPath P ∧ interiorVerts P ⊆ Cᶜ

lemma isSTJump_def (G : SimpleGraph V) (C : Set V) {s t : V} (P : G.Walk s t) :
    IsSTJump G C P =
      (s ∈ C ∧ t ∈ C ∧ s ≠ t ∧ ¬ G.Adj s t ∧ IsInducedPath P ∧ interiorVerts P ⊆ Cᶜ) := by rfl

@[simp, grind =]
lemma isSTJump_iff {C : Set V} {s t : V} {P : G.Walk s t} :
    IsSTJump G C P ↔
      s ∈ C ∧ t ∈ C ∧ s ≠ t ∧ ¬ G.Adj s t ∧ IsInducedPath P ∧ interiorVerts P ⊆ Cᶜ := by rfl

/-- `P` is a *jump* over `C` (synonym for `IsSTJump G C P` when the endpoints are implicit in the
walk type `G.Walk s t`). -/
abbrev IsJump (G : SimpleGraph V) (C : Set V) {s t : V} (P : G.Walk s t) : Prop :=
  IsSTJump G C P

/-- `P` is a *jump across `c`* over `C` if `P` is an $s$-$t$ jump over `C` and `c ∈ C` is adjacent
in `G` to both `s` and `t`. -/
def IsJumpAcross (G : SimpleGraph V) (C : Set V) (c : V) {s t : V} (P : G.Walk s t) : Prop :=
  IsSTJump G C P ∧ c ∈ C ∧ G.Adj c s ∧ G.Adj c t

lemma isJumpAcross_def (G : SimpleGraph V) (C : Set V) (c : V) {s t : V} (P : G.Walk s t) :
    IsJumpAcross G C c P = (IsSTJump G C P ∧ c ∈ C ∧ G.Adj c s ∧ G.Adj c t) := by rfl

@[simp, grind =]
lemma isJumpAcross_iff {C : Set V} {c s t : V} {P : G.Walk s t} :
    IsJumpAcross G C c P ↔ IsSTJump G C P ∧ c ∈ C ∧ G.Adj c s ∧ G.Adj c t := by rfl

/-- `P` is a *local jump* over `C` across `c` if `P` is a jump across `c` over `C` and no vertex of
`C \ {c, s, t}` has a neighbour in `interiorVerts P`. -/
def IsLocalJumpAcross (G : SimpleGraph V) (C : Set V) (c : V) {s t : V} (P : G.Walk s t) : Prop :=
  IsJumpAcross G C c P ∧
    ∀ ⦃w : V⦄, w ∈ C \ {c, s, t} → ∀ ⦃x : V⦄, x ∈ interiorVerts P → ¬ G.Adj w x

lemma isLocalJumpAcross_def (G : SimpleGraph V) (C : Set V) (c : V) {s t : V} (P : G.Walk s t) :
    IsLocalJumpAcross G C c P =
      (IsJumpAcross G C c P ∧
        ∀ ⦃w : V⦄, w ∈ C \ {c, s, t} → ∀ ⦃x : V⦄, x ∈ interiorVerts P → ¬ G.Adj w x) := by rfl

@[simp, grind =]
lemma isLocalJumpAcross_iff {C : Set V} {c s t : V} {P : G.Walk s t} :
    IsLocalJumpAcross G C c P ↔
      IsJumpAcross G C c P ∧
        ∀ ⦃w : V⦄, w ∈ C \ {c, s, t} → ∀ ⦃x : V⦄, x ∈ interiorVerts P → ¬ G.Adj w x := by rfl

/-- `P` is a *local jump* over `C` if `P` is a local jump across some `c ∈ C`. -/
def IsLocalJump (G : SimpleGraph V) (C : Set V) {s t : V} (P : G.Walk s t) : Prop :=
  ∃ c : V, IsLocalJumpAcross G C c P

lemma isLocalJump_def (G : SimpleGraph V) (C : Set V) {s t : V} (P : G.Walk s t) :
    IsLocalJump G C P = ∃ c : V, IsLocalJumpAcross G C c P := by rfl

@[simp, grind =]
lemma isLocalJump_iff {C : Set V} {s t : V} {P : G.Walk s t} :
    IsLocalJump G C P ↔ ∃ c : V, IsLocalJumpAcross G C c P := by rfl

/-- `P` is a *short jump* over `C` if `P` is a jump over `C` of length $3$. -/
def IsShortJump (G : SimpleGraph V) (C : Set V) {s t : V} (P : G.Walk s t) : Prop :=
  IsSTJump G C P ∧ P.length = 3

lemma isShortJump_def (G : SimpleGraph V) (C : Set V) {s t : V} (P : G.Walk s t) :
    IsShortJump G C P = (IsSTJump G C P ∧ P.length = 3) := by rfl

@[simp, grind =]
lemma isShortJump_iff {C : Set V} {s t : V} {P : G.Walk s t} :
    IsShortJump G C P ↔ IsSTJump G C P ∧ P.length = 3 := by rfl

/-- `P` is a *short jump across `c`* over `C` if `P` is a jump across `c` over `C` of length $3$. -/
def IsShortJumpAcross (G : SimpleGraph V) (C : Set V) (c : V) {s t : V} (P : G.Walk s t) : Prop :=
  IsJumpAcross G C c P ∧ P.length = 3

lemma isShortJumpAcross_def (G : SimpleGraph V) (C : Set V) (c : V) {s t : V} (P : G.Walk s t) :
    IsShortJumpAcross G C c P = (IsJumpAcross G C c P ∧ P.length = 3) := by rfl

@[simp, grind =]
lemma isShortJumpAcross_iff {C : Set V} {c s t : V} {P : G.Walk s t} :
    IsShortJumpAcross G C c P ↔ IsJumpAcross G C c P ∧ P.length = 3 := by rfl

end LinkageAndJumps

end Papers.arxiv_2201_11505
