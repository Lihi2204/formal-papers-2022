module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jia-Bao Liu, Yan Bao, and Wu-Ting Zheng, "Analyses of Some Structural Properties on a Class of
Hierarchical Scale-free Networks", arXiv:2203.12361 (v1, 2022), https://arxiv.org/abs/2203.12361v1,
DOI: 10.1142/S0218348X22501365. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Construction and Structural Invariants of Hierarchical Scale-Free Networks

This module formalizes the iterative construction of the hierarchical fractal scale-free network
$G_t^z$ on $3 z^t$ vertices introduced in Section 2 of Liu, Bao, and Zheng (`arXiv:2203.12361v1`),
establishes its coordinate adjacency characterization, block embeddings, vertex-role counts,
edge-count recurrence and closed form, and connectedness, and defines the general finite-graph
structural invariants studied across Section 3 (mean degree, edge density, total shortest-path
distance, and average path length).

## Main declarations

- `Papers.arxiv_2203_12361.HierarchicalNetVertex`: vertex type `(Fin t → Fin z) × Fin 3` of
  $G_t^z$, indexing each vertex by its hierarchical block address in `Fin t → Fin z` and triangle
  role in `Fin 3`.
- `Papers.arxiv_2203_12361.isHub`, `Papers.arxiv_2203_12361.isBottom`,
  `Papers.arxiv_2203_12361.isLargestHub`, `Papers.arxiv_2203_12361.largestHub`,
  `Papers.arxiv_2203_12361.isLastLayerBottom`: hub ($H_t^z$), bottom ($B_t^z$), largest-hub, and
  last-layer bottom vertex classifications.
- `Papers.arxiv_2203_12361.hierarchicalNetAdj`, `Papers.arxiv_2203_12361.hierarchicalNet`:
  recursive adjacency relation and canonical `SimpleGraph` structure for $G_t^z$.
- `Papers.arxiv_2203_12361.hierarchicalNet_adj_iff_exists_split`: non-recursive coordinate
  characterization of adjacency in $G_t^z$.
- `Papers.arxiv_2203_12361.hierarchicalBlockEmbed`,
  `Papers.arxiv_2203_12361.hierarchicalNetVertexSuccEquiv`,
  `Papers.arxiv_2203_12361.hierarchicalNetZeroIso`: constituent block graph embeddings, block
  decomposition equivalence, and base-triangle isomorphism $G_0^z \simeq K_3$.
- `Papers.arxiv_2203_12361.card_hierarchicalNetVertex`,
  `Papers.arxiv_2203_12361.card_isHub_hierarchicalNet`,
  `Papers.arxiv_2203_12361.card_isBottom_hierarchicalNet`,
  `Papers.arxiv_2203_12361.card_isLastLayerBottom_hierarchicalNet`,
  `Papers.arxiv_2203_12361.card_edgeFinset_hierarchicalNet_zero`,
  `Papers.arxiv_2203_12361.card_edgeFinset_hierarchicalNet_succ`,
  `Papers.arxiv_2203_12361.card_edgeFinset_hierarchicalNet`,
  `cast_card_edgeFinset_hierarchicalNet`: exact vertex and edge enumerations.
- `Papers.arxiv_2203_12361.connected_hierarchicalNet`: connectedness of $G_t^z$ for every $z > 0$
  and $t \ge 0$.
- `Papers.arxiv_2203_12361.graphMeanDegree`, `Papers.arxiv_2203_12361.graphEdgeDensity`,
  `Papers.arxiv_2203_12361.graphTotalDistance`, `Papers.arxiv_2203_12361.graphTotalDistanceNat`,
  `Papers.arxiv_2203_12361.graphAveragePathLength`: general structural functionals on finite simple
  graphs.

## Source correspondence

- Section 2 (`\label{sct2}`, Steps 1–3): `Papers.arxiv_2203_12361.HierarchicalNetVertex`,
  `Papers.arxiv_2203_12361.isHub`, `Papers.arxiv_2203_12361.isBottom`,
  `Papers.arxiv_2203_12361.isLargestHub`, `Papers.arxiv_2203_12361.largestHub`,
  `Papers.arxiv_2203_12361.isLastLayerBottom`, `Papers.arxiv_2203_12361.hierarchicalNetAdj`,
  `Papers.arxiv_2203_12361.hierarchicalNet`, `Papers.arxiv_2203_12361.hierarchicalBlockEmbed`,
  `Papers.arxiv_2203_12361.connected_hierarchicalNet`.
- Equation (1) (`\label{N}`): `Papers.arxiv_2203_12361.card_hierarchicalNetVertex`.
- Equation (2) (`\label{e1}`): `Papers.arxiv_2203_12361.card_edgeFinset_hierarchicalNet_succ`.
- Equation (3) (`\label{E}`): `Papers.arxiv_2203_12361.card_edgeFinset_hierarchicalNet`,
  `Papers.arxiv_2203_12361.cast_card_edgeFinset_hierarchicalNet`.
- Section 3.1 (`\label{sct3.1}`, `\label{km}`): `Papers.arxiv_2203_12361.graphMeanDegree`,
  `Papers.arxiv_2203_12361.graphMeanDegree_eq_sum_degrees_div`.
- Section 3.2 (`\label{sct3.2}`, `\label{rho}`): `Papers.arxiv_2203_12361.graphEdgeDensity`.
- Section 3.5 (`\label{sct3.5}`, `\label{da1}`, `\label{da2}`):
  `Papers.arxiv_2203_12361.graphTotalDistance`, `Papers.arxiv_2203_12361.graphTotalDistanceNat`,
  `Papers.arxiv_2203_12361.even_sum_dist`, `Papers.arxiv_2203_12361.graphTotalDistance_eq_natCast`,
  `Papers.arxiv_2203_12361.graphAveragePathLength`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2203_12361

open SimpleGraph

/-! ### Vertex Carrier and Role Classifications -/

/-- Vertex carrier `(Fin t → Fin z) × Fin 3` of the $t$-th generation hierarchical network with $z$
blocks per iteration: the first component records the length-$t$ hierarchical block address and the
second component records the vertex role inside its base triangle (`0` for the hub vertex and `1`,
`2` for the two bottom vertices). -/
abbrev HierarchicalNetVertex (z t : ℕ) : Type :=
  (Fin t → Fin z) × Fin 3

/-- Predicate selecting hub vertices of the hierarchical network, corresponding to triangle role
`0` in `Fin 3`. -/
def isHub {z t : ℕ} (u : HierarchicalNetVertex z t) : Prop :=
  u.2 = 0

/-- Decidability of `Papers.arxiv_2203_12361.isHub`. -/
instance instDecidablePredIsHub (z t : ℕ) :
    DecidablePred (@isHub z t) :=
  fun u ↦ inferInstanceAs (Decidable (u.2 = 0))

/-- Unfolding characterization of `Papers.arxiv_2203_12361.isHub`. -/
theorem isHub_def {z t : ℕ} (u : HierarchicalNetVertex z t) :
    isHub u ↔ u.2 = 0 :=
  Iff.rfl

/-- Simp characterization of `Papers.arxiv_2203_12361.isHub`. -/
@[simp, grind =]
theorem isHub_iff {z t : ℕ} (u : HierarchicalNetVertex z t) :
    isHub u ↔ u.2 = 0 :=
  Iff.rfl

/-- Predicate selecting bottom vertices of the hierarchical network, corresponding to nonzero
triangle roles in `Fin 3`. -/
def isBottom {z t : ℕ} (u : HierarchicalNetVertex z t) : Prop :=
  u.2 ≠ 0

/-- Decidability of `Papers.arxiv_2203_12361.isBottom`. -/
instance instDecidablePredIsBottom (z t : ℕ) :
    DecidablePred (@isBottom z t) :=
  fun u ↦ inferInstanceAs (Decidable (u.2 ≠ 0))

/-- Unfolding characterization of `Papers.arxiv_2203_12361.isBottom`. -/
theorem isBottom_def {z t : ℕ} (u : HierarchicalNetVertex z t) :
    isBottom u ↔ u.2 ≠ 0 :=
  Iff.rfl

/-- Simp characterization of `Papers.arxiv_2203_12361.isBottom`. -/
@[simp, grind =]
theorem isBottom_iff {z t : ℕ} (u : HierarchicalNetVertex z t) :
    isBottom u ↔ u.2 ≠ 0 :=
  Iff.rfl

/-- Negation of `Papers.arxiv_2203_12361.isHub` is `Papers.arxiv_2203_12361.isBottom`. -/
theorem not_isHub_iff_isBottom {z t : ℕ} (u : HierarchicalNetVertex z t) :
    ¬isHub u ↔ isBottom u :=
  Iff.rfl

/-- Negation of `Papers.arxiv_2203_12361.isBottom` is `Papers.arxiv_2203_12361.isHub`. -/
theorem not_isBottom_iff_isHub {z t : ℕ} (u : HierarchicalNetVertex z t) :
    ¬isBottom u ↔ isHub u :=
  not_not

/-- Predicate selecting the largest hub vertex of the hierarchical network, namely a hub vertex
whose block coordinates all have numerical value `0`. -/
def isLargestHub {z t : ℕ} (u : HierarchicalNetVertex z t) : Prop :=
  u.2 = 0 ∧ ∀ i : Fin t, (u.1 i).1 = 0

/-- Decidability of `Papers.arxiv_2203_12361.isLargestHub`. -/
instance instDecidablePredIsLargestHub (z t : ℕ) :
    DecidablePred (@isLargestHub z t) :=
  fun u ↦ inferInstanceAs (Decidable (u.2 = 0 ∧ ∀ i : Fin t, (u.1 i).1 = 0))

/-- Unfolding characterization of `Papers.arxiv_2203_12361.isLargestHub`. -/
theorem isLargestHub_def {z t : ℕ} (u : HierarchicalNetVertex z t) :
    isLargestHub u ↔ u.2 = 0 ∧ ∀ i : Fin t, (u.1 i).1 = 0 :=
  Iff.rfl

/-- Every vertex satisfying `Papers.arxiv_2203_12361.isLargestHub` is a hub vertex. -/
theorem isHub_of_isLargestHub {z t : ℕ} {u : HierarchicalNetVertex z t} (hu : isLargestHub u) :
    isHub u :=
  hu.1

/-- At generation `0`, `Papers.arxiv_2203_12361.isLargestHub` holds if and only if the triangle
role is `0`. -/
@[simp]
theorem isLargestHub_zero {z : ℕ} (u : HierarchicalNetVertex z 0) :
    isLargestHub u ↔ u.2 = 0 := by
  simp [isLargestHub]

/-- Recursive decomposition of `Papers.arxiv_2203_12361.isLargestHub` at generation `t + 1`. -/
theorem isLargestHub_succ {z t : ℕ} (u : HierarchicalNetVertex z (t + 1)) :
    isLargestHub u ↔ (u.1 0).1 = 0 ∧ isLargestHub (Fin.tail u.1, u.2) := by
  rw [isLargestHub_def, isLargestHub_def]
  constructor
  · rintro ⟨hu2, hall⟩
    exact ⟨hall 0, hu2, fun i ↦ hall i.succ⟩
  · rintro ⟨h0, hu2, htail⟩
    exact ⟨hu2, Fin.cases h0 htail⟩

/-- Simp decomposition of `Papers.arxiv_2203_12361.isLargestHub` after prepending a block
coordinate. -/
@[simp]
theorem isLargestHub_cons {z t : ℕ} (c : Fin z) (u : HierarchicalNetVertex z t) :
    isLargestHub (Fin.cons c u.1, u.2) ↔ c.1 = 0 ∧ isLargestHub u := by
  rw [isLargestHub_succ]
  simp

/-- The canonical largest hub vertex `(fun _ ↦ 0, 0)` of the hierarchical network when `z ≠ 0`. -/
def largestHub (z t : ℕ) [NeZero z] : HierarchicalNetVertex z t :=
  (fun _ ↦ 0, 0)

/-- Unfolding equation for `Papers.arxiv_2203_12361.largestHub`. -/
theorem largestHub_def (z t : ℕ) [NeZero z] :
    largestHub z t = (fun _ ↦ 0, 0) :=
  rfl

/-- First projection of `Papers.arxiv_2203_12361.largestHub` at any coordinate is `0`. -/
@[simp]
theorem largestHub_fst (z t : ℕ) [NeZero z] (i : Fin t) :
    (largestHub z t).1 i = 0 :=
  rfl

/-- Triangle-role projection of `Papers.arxiv_2203_12361.largestHub` is `0`. -/
@[simp]
theorem largestHub_snd (z t : ℕ) [NeZero z] :
    (largestHub z t).2 = 0 :=
  rfl

/-- When `z ≠ 0`, `Papers.arxiv_2203_12361.isLargestHub` characterizes
`Papers.arxiv_2203_12361.largestHub` uniquely. -/
theorem isLargestHub_iff_eq_largestHub {z t : ℕ} [NeZero z] (u : HierarchicalNetVertex z t) :
    isLargestHub u ↔ u = largestHub z t := by
  rw [isLargestHub_def, largestHub_def, Prod.ext_iff]
  constructor
  · rintro ⟨hu2, hall⟩
    refine ⟨funext fun i ↦ Fin.ext ?_, hu2⟩
    simpa using hall i
  · rintro ⟨hu1, hu2⟩
    refine ⟨hu2, fun i ↦ ?_⟩
    rw [congrFun hu1 i]
    exact Fin.val_zero z

/-- The vertex `Papers.arxiv_2203_12361.largestHub` satisfies
`Papers.arxiv_2203_12361.isLargestHub`. -/
@[simp]
theorem isLargestHub_largestHub (z t : ℕ) [NeZero z] :
    isLargestHub (largestHub z t) :=
  (isLargestHub_iff_eq_largestHub (largestHub z t)).mpr rfl

/-- Predicate selecting last-layer bottom vertices of the hierarchical network, namely bottom
vertices whose block coordinates are all nonzero (belonging to replicated blocks at every step). -/
def isLastLayerBottom {z t : ℕ} (u : HierarchicalNetVertex z t) : Prop :=
  u.2 ≠ 0 ∧ ∀ i : Fin t, (u.1 i).1 ≠ 0

/-- Decidability of `Papers.arxiv_2203_12361.isLastLayerBottom`. -/
instance instDecidablePredIsLastLayerBottom (z t : ℕ) :
    DecidablePred (@isLastLayerBottom z t) :=
  fun u ↦ inferInstanceAs (Decidable (u.2 ≠ 0 ∧ ∀ i : Fin t, (u.1 i).1 ≠ 0))

/-- Unfolding characterization of `Papers.arxiv_2203_12361.isLastLayerBottom`. -/
theorem isLastLayerBottom_def {z t : ℕ} (u : HierarchicalNetVertex z t) :
    isLastLayerBottom u ↔ u.2 ≠ 0 ∧ ∀ i : Fin t, (u.1 i).1 ≠ 0 :=
  Iff.rfl

/-- Every vertex satisfying `Papers.arxiv_2203_12361.isLastLayerBottom` is a bottom vertex. -/
theorem isBottom_of_isLastLayerBottom {z t : ℕ} {u : HierarchicalNetVertex z t}
    (hu : isLastLayerBottom u) : isBottom u :=
  hu.1

/-- No vertex can simultaneously satisfy `Papers.arxiv_2203_12361.isLastLayerBottom` and
`Papers.arxiv_2203_12361.isLargestHub`. -/
theorem not_isLargestHub_of_isLastLayerBottom {z t : ℕ} {u : HierarchicalNetVertex z t}
    (hu : isLastLayerBottom u) : ¬isLargestHub u :=
  fun h ↦ hu.1 h.1

/-- At generation `0`, `Papers.arxiv_2203_12361.isLastLayerBottom` holds if and only if the
triangle role is nonzero. -/
@[simp]
theorem isLastLayerBottom_zero {z : ℕ} (u : HierarchicalNetVertex z 0) :
    isLastLayerBottom u ↔ u.2 ≠ 0 := by
  simp [isLastLayerBottom]

/-- Recursive decomposition of `Papers.arxiv_2203_12361.isLastLayerBottom` at generation `t + 1`. -/
theorem isLastLayerBottom_succ {z t : ℕ} (u : HierarchicalNetVertex z (t + 1)) :
    isLastLayerBottom u ↔ (u.1 0).1 ≠ 0 ∧ isLastLayerBottom (Fin.tail u.1, u.2) := by
  rw [isLastLayerBottom_def, isLastLayerBottom_def]
  constructor
  · rintro ⟨hu2, hall⟩
    exact ⟨hall 0, hu2, fun i ↦ hall i.succ⟩
  · rintro ⟨h0, hu2, htail⟩
    exact ⟨hu2, Fin.cases h0 htail⟩

/-- Simp decomposition of `Papers.arxiv_2203_12361.isLastLayerBottom` after prepending a block
coordinate. -/
@[simp]
theorem isLastLayerBottom_cons {z t : ℕ} (c : Fin z) (u : HierarchicalNetVertex z t) :
    isLastLayerBottom (Fin.cons c u.1, u.2) ↔ c.1 ≠ 0 ∧ isLastLayerBottom u := by
  rw [isLastLayerBottom_succ]
  simp

/-! ### Recursive Adjacency Relation and Canonical Graph -/

/-- Recursive adjacency relation of the hierarchical fractal network $G_t^z$: at $t = 0$ the three
vertices form a triangle, and at step $t + 1$ each of the $z$ constituent blocks induces a copy of
$G_t^z$ while the largest hub of block `0` is joined to all last-layer bottom vertices of the
remaining $z - 1$ blocks. -/
def hierarchicalNetAdj (z : ℕ) :
    ∀ t : ℕ, HierarchicalNetVertex z t → HierarchicalNetVertex z t → Prop
  | 0, u, v => u.2 ≠ v.2
  | t + 1, u, v =>
    if u.1 0 = v.1 0 then
      hierarchicalNetAdj z t (Fin.tail u.1, u.2) (Fin.tail v.1, v.2)
    else
      ((u.1 0).1 = 0 ∧ isLargestHub (Fin.tail u.1, u.2) ∧
          isLastLayerBottom (Fin.tail v.1, v.2)) ∨
        ((v.1 0).1 = 0 ∧ isLargestHub (Fin.tail v.1, v.2) ∧
          isLastLayerBottom (Fin.tail u.1, u.2))

/-- Symmetry of `Papers.arxiv_2203_12361.hierarchicalNetAdj`. -/
theorem hierarchicalNetAdj_symm (z : ℕ) :
    ∀ t : ℕ, ∀ {u v : HierarchicalNetVertex z t},
      hierarchicalNetAdj z t u v → hierarchicalNetAdj z t v u
  | 0, _, _, huv => huv.symm
  | t + 1, u, v, huv => by
    simp only [hierarchicalNetAdj] at huv ⊢
    by_cases h0 : u.1 0 = v.1 0
    · simp only [h0, ↓reduceIte] at huv
      simp only [h0.symm, ↓reduceIte]
      exact hierarchicalNetAdj_symm z t huv
    · have h0' : v.1 0 ≠ u.1 0 := Ne.symm h0
      simp only [h0, ↓reduceIte] at huv
      simp only [h0', ↓reduceIte]
      exact huv.symm

/-- Irreflexivity of `Papers.arxiv_2203_12361.hierarchicalNetAdj`. -/
theorem hierarchicalNetAdj_irrefl (z : ℕ) :
    ∀ t : ℕ, ∀ u : HierarchicalNetVertex z t, ¬hierarchicalNetAdj z t u u
  | 0, u => irrefl u.2
  | t + 1, u => by
    simp only [hierarchicalNetAdj, ↓reduceIte]
    exact hierarchicalNetAdj_irrefl z t (Fin.tail u.1, u.2)

/-- The hierarchical scale-free network $G_t^z$ as a `SimpleGraph` on
`Papers.arxiv_2203_12361.HierarchicalNetVertex z t`. -/
def hierarchicalNet (z t : ℕ) : SimpleGraph (HierarchicalNetVertex z t) where
  Adj := hierarchicalNetAdj z t
  symm := ⟨fun _ _ h ↦ hierarchicalNetAdj_symm z t h⟩
  loopless := ⟨hierarchicalNetAdj_irrefl z t⟩

/-- Decidability of adjacency in `Papers.arxiv_2203_12361.hierarchicalNet`. -/
instance instDecidableRelHierarchicalNetAdj (z t : ℕ) :
    DecidableRel (hierarchicalNet z t).Adj :=
  match t with
  | 0 => fun u v ↦ inferInstanceAs (Decidable (u.2 ≠ v.2))
  | t + 1 => fun u v ↦
    @instDecidableIte (u.1 0 = v.1 0)
      ((hierarchicalNet z t).Adj (Fin.tail u.1, u.2) (Fin.tail v.1, v.2))
      (((u.1 0).1 = 0 ∧ isLargestHub (Fin.tail u.1, u.2) ∧
          isLastLayerBottom (Fin.tail v.1, v.2)) ∨
        ((v.1 0).1 = 0 ∧ isLargestHub (Fin.tail v.1, v.2) ∧
          isLastLayerBottom (Fin.tail u.1, u.2)))
      inferInstance
      (instDecidableRelHierarchicalNetAdj z t (Fin.tail u.1, u.2) (Fin.tail v.1, v.2))
      inferInstance

/-- Unfolding characterization of adjacency in `Papers.arxiv_2203_12361.hierarchicalNet` in terms
of `Papers.arxiv_2203_12361.hierarchicalNetAdj`. -/
theorem hierarchicalNet_adj_def (z t : ℕ) (u v : HierarchicalNetVertex z t) :
    (hierarchicalNet z t).Adj u v ↔ hierarchicalNetAdj z t u v :=
  Iff.rfl

/-- At generation `0`, two vertices of `Papers.arxiv_2203_12361.hierarchicalNet` are adjacent if
and only if they have distinct triangle roles. -/
@[simp, grind =]
theorem hierarchicalNet_adj_zero (z : ℕ) (u v : HierarchicalNetVertex z 0) :
    (hierarchicalNet z 0).Adj u v ↔ u.2 ≠ v.2 :=
  Iff.rfl

/-- At generation `t + 1`, adjacency in `Papers.arxiv_2203_12361.hierarchicalNet` splits into
intra-block adjacency when `u.1 0 = v.1 0` and hub-to-last-layer-bottom inter-block adjacency when
`u.1 0 ≠ v.1 0`. -/
@[simp]
theorem hierarchicalNet_adj_succ (z t : ℕ) (u v : HierarchicalNetVertex z (t + 1)) :
    (hierarchicalNet z (t + 1)).Adj u v ↔
      if u.1 0 = v.1 0 then
        (hierarchicalNet z t).Adj (Fin.tail u.1, u.2) (Fin.tail v.1, v.2)
      else
        ((u.1 0).1 = 0 ∧ isLargestHub (Fin.tail u.1, u.2) ∧
            isLastLayerBottom (Fin.tail v.1, v.2)) ∨
          ((v.1 0).1 = 0 ∧ isLargestHub (Fin.tail v.1, v.2) ∧
            isLastLayerBottom (Fin.tail u.1, u.2)) :=
  Iff.rfl

/-- Intra-block adjacency rule for `Papers.arxiv_2203_12361.hierarchicalNet` at generation `t + 1`
when two vertices share the same top-level block coordinate. -/
theorem hierarchicalNet_adj_succ_of_eq {z t : ℕ} {u v : HierarchicalNetVertex z (t + 1)}
    (h : u.1 0 = v.1 0) :
    (hierarchicalNet z (t + 1)).Adj u v ↔
      (hierarchicalNet z t).Adj (Fin.tail u.1, u.2) (Fin.tail v.1, v.2) := by
  simp [h]

/-- Inter-block adjacency rule for `Papers.arxiv_2203_12361.hierarchicalNet` at generation `t + 1`
when two vertices lie in distinct top-level blocks (`u.1 0 ≠ v.1 0`). -/
theorem hierarchicalNet_adj_succ_of_ne {z t : ℕ} {u v : HierarchicalNetVertex z (t + 1)}
    (h : u.1 0 ≠ v.1 0) :
    (hierarchicalNet z (t + 1)).Adj u v ↔
      ((u.1 0).1 = 0 ∧ isLargestHub (Fin.tail u.1, u.2) ∧
          isLastLayerBottom (Fin.tail v.1, v.2)) ∨
        ((v.1 0).1 = 0 ∧ isLargestHub (Fin.tail v.1, v.2) ∧
          isLastLayerBottom (Fin.tail u.1, u.2)) := by
  simp [h]

/-- Non-recursive coordinate characterization of adjacency in
`Papers.arxiv_2203_12361.hierarchicalNet`: two vertices `u` and `v` are adjacent if and only if
either they belong to the same base triangle with distinct roles (`u.1 = v.1 ∧ u.2 ≠ v.2`), or
their block addresses agree up to some split level `s : Fin t` and from `s` onward one vertex is
a hub with all-zero suffix coordinates while the other is a bottom vertex with all-nonzero suffix
coordinates. -/
theorem hierarchicalNet_adj_iff_exists_split {z t : ℕ} (u v : HierarchicalNetVertex z t) :
    (hierarchicalNet z t).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
        ∃ s : Fin t, (∀ j < s, u.1 j = v.1 j) ∧
          ((u.2 = 0 ∧ (∀ j ≥ s, (u.1 j).1 = 0) ∧ v.2 ≠ 0 ∧ ∀ j ≥ s, (v.1 j).1 ≠ 0) ∨
            (v.2 = 0 ∧ (∀ j ≥ s, (v.1 j).1 = 0) ∧ u.2 ≠ 0 ∧ ∀ j ≥ s, (u.1 j).1 ≠ 0)) := by
  induction t with
  | zero =>
    simp only [hierarchicalNet_adj_zero, IsEmpty.exists_iff, or_false]
    exact ⟨fun hne ↦ ⟨Subsingleton.elim u.1 v.1, hne⟩, fun ⟨_, hne⟩ ↦ hne⟩
  | succ t ih =>
    by_cases h0 : u.1 0 = v.1 0
    · rw [hierarchicalNet_adj_succ_of_eq h0, ih]
      have hfst : Fin.tail u.1 = Fin.tail v.1 ↔ u.1 = v.1 := by
        constructor
        · intro htail
          exact funext (Fin.cases h0 (congrFun htail))
        · intro heq
          rw [heq]
      refine or_congr ⟨fun ⟨ht, hne⟩ ↦ ⟨hfst.mp ht, hne⟩, fun ⟨heq, hne⟩ ↦ ⟨hfst.mpr heq, hne⟩⟩ ?_
      constructor
      · rintro ⟨s, hpre, hbody⟩
        refine ⟨s.succ, ?_, ?_⟩
        · refine Fin.cases (fun _ ↦ h0) fun j hj ↦ hpre j (Fin.succ_lt_succ_iff.mp hj)
        · rcases hbody with ⟨hu2, hu0, hv2, hv0⟩ | ⟨hv2, hv0, hu2, hu0⟩
          · left
            refine ⟨hu2, Fin.cases ?_ (fun j hj ↦ hu0 j (Fin.succ_le_succ_iff.mp hj)),
              hv2, Fin.cases ?_ (fun j hj ↦ hv0 j (Fin.succ_le_succ_iff.mp hj))⟩ <;>
              intro hle <;> exact absurd hle (Fin.not_le.mpr (Fin.succ_pos s))
          · right
            refine ⟨hv2, Fin.cases ?_ (fun j hj ↦ hv0 j (Fin.succ_le_succ_iff.mp hj)),
              hu2, Fin.cases ?_ (fun j hj ↦ hu0 j (Fin.succ_le_succ_iff.mp hj))⟩ <;>
              intro hle <;> exact absurd hle (Fin.not_le.mpr (Fin.succ_pos s))
      · rintro ⟨s, hpre, hbody⟩
        refine Fin.cases ?_ (fun s' ↦ ?_) s hpre hbody
        · intro _ hbody0
          rcases hbody0 with ⟨_, hu0, _, hv0⟩ | ⟨_, hv0, _, hu0⟩
          · exact False.elim (hv0 0 (Fin.zero_le 0) (h0 ▸ hu0 0 (Fin.zero_le 0)))
          · exact False.elim (hu0 0 (Fin.zero_le 0) (h0.symm ▸ hv0 0 (Fin.zero_le 0)))
        · intro hpre' hbody'
          refine ⟨s', fun j hj ↦ hpre' j.succ (Fin.succ_lt_succ_iff.mpr hj), ?_⟩
          rcases hbody' with ⟨hu2, hu0, hv2, hv0⟩ | ⟨hv2, hv0, hu2, hu0⟩
          · exact Or.inl ⟨hu2, fun j hj ↦ hu0 j.succ (Fin.succ_le_succ_iff.mpr hj),
              hv2, fun j hj ↦ hv0 j.succ (Fin.succ_le_succ_iff.mpr hj)⟩
          · exact Or.inr ⟨hv2, fun j hj ↦ hv0 j.succ (Fin.succ_le_succ_iff.mpr hj),
              hu2, fun j hj ↦ hu0 j.succ (Fin.succ_le_succ_iff.mpr hj)⟩
    · rw [hierarchicalNet_adj_succ_of_ne h0]
      have hnotfst : ¬(u.1 = v.1 ∧ u.2 ≠ v.2) := fun ⟨heq, _⟩ ↦ h0 (congrFun heq 0)
      rw [or_iff_right hnotfst]
      constructor
      · rintro (⟨hu0, hub, hbot⟩ | ⟨hv0, hub, hbot⟩)
        · rw [isLargestHub_def] at hub
          rw [isLastLayerBottom_def] at hbot
          have hv0_ne : (v.1 0).1 ≠ 0 := fun hv0' ↦ h0 (Fin.ext (hu0.trans hv0'.symm))
          refine ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), Or.inl ?_⟩
          exact ⟨hub.1, Fin.cases (fun _ ↦ hu0) (fun j _ ↦ hub.2 j),
            hbot.1, Fin.cases (fun _ ↦ hv0_ne) (fun j _ ↦ hbot.2 j)⟩
        · rw [isLargestHub_def] at hub
          rw [isLastLayerBottom_def] at hbot
          have hu0_ne : (u.1 0).1 ≠ 0 := fun hu0' ↦ h0 (Fin.ext (hu0'.trans hv0.symm))
          refine ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), Or.inr ?_⟩
          exact ⟨hub.1, Fin.cases (fun _ ↦ hv0) (fun j _ ↦ hub.2 j),
            hbot.1, Fin.cases (fun _ ↦ hu0_ne) (fun j _ ↦ hbot.2 j)⟩
      · rintro ⟨s, hpre, hbody⟩
        refine Fin.cases ?_ (fun s' ↦ ?_) s hpre hbody
        · intro _ hbody0
          rcases hbody0 with ⟨hu2, hu0, hv2, hv0⟩ | ⟨hv2, hv0, hu2, hu0⟩
          · left
            refine ⟨hu0 0 (Fin.zero_le 0), ?_, ?_⟩
            · exact ⟨hu2, fun i ↦ hu0 i.succ (Fin.zero_le i.succ)⟩
            · exact ⟨hv2, fun i ↦ hv0 i.succ (Fin.zero_le i.succ)⟩
          · right
            refine ⟨hv0 0 (Fin.zero_le 0), ?_, ?_⟩
            · exact ⟨hv2, fun i ↦ hv0 i.succ (Fin.zero_le i.succ)⟩
            · exact ⟨hu2, fun i ↦ hu0 i.succ (Fin.zero_le i.succ)⟩
        · intro hpre' _
          exact absurd (hpre' 0 (Fin.succ_pos s')) h0

/-- Any two vertices sharing the same block address and having distinct triangle roles are adjacent
in `Papers.arxiv_2203_12361.hierarchicalNet`. -/
theorem hierarchicalNet_adj_of_fst_eq {z t : ℕ} {u v : HierarchicalNetVertex z t}
    (h1 : u.1 = v.1) (h2 : u.2 ≠ v.2) :
    (hierarchicalNet z t).Adj u v :=
  (hierarchicalNet_adj_iff_exists_split u v).mpr (Or.inl ⟨h1, h2⟩)

/-! ### Block Embeddings and Decompositions -/

/-- Graph embedding of the $c$-th constituent block $G_t^z$ into $G_{t+1}^z$ via prepending block
index `c` to the hierarchical address (`fun u ↦ (Fin.cons c u.1, u.2)`). -/
def hierarchicalBlockEmbed (z t : ℕ) (c : Fin z) :
    hierarchicalNet z t ↪g hierarchicalNet z (t + 1) where
  toEmbedding :=
    ⟨fun u ↦ (Fin.cons c u.1, u.2), fun ⦃u v⦄ huv ↦ by
      injection huv with h1 h2
      exact Prod.ext (by simpa using congrArg Fin.tail h1) h2⟩
  map_rel_iff' := by
    intro u v
    change (hierarchicalNet z (t + 1)).Adj (Fin.cons c u.1, u.2) (Fin.cons c v.1, v.2) ↔
      (hierarchicalNet z t).Adj u v
    simp

/-- Unfolding formula for `Papers.arxiv_2203_12361.hierarchicalBlockEmbed` on vertices. -/
theorem hierarchicalBlockEmbed_def (z t : ℕ) (c : Fin z) (u : HierarchicalNetVertex z t) :
    hierarchicalBlockEmbed z t c u = (Fin.cons c u.1, u.2) :=
  rfl

/-- Simp evaluation of `Papers.arxiv_2203_12361.hierarchicalBlockEmbed` on a vertex. -/
@[simp, grind =]
theorem hierarchicalBlockEmbed_apply (z t : ℕ) (c : Fin z) (u : HierarchicalNetVertex z t) :
    hierarchicalBlockEmbed z t c u = (Fin.cons c u.1, u.2) :=
  rfl

/-- Inter-block adjacency criterion between images of distinct constituent block embeddings
`c ≠ d` in $G_{t+1}^z$. -/
theorem hierarchicalBlockEmbed_adj_iff_of_ne {z t : ℕ} {c d : Fin z} (hcd : c ≠ d)
    (u v : HierarchicalNetVertex z t) :
    (hierarchicalNet z (t + 1)).Adj
        (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v) ↔
      (c.1 = 0 ∧ isLargestHub u ∧ isLastLayerBottom v) ∨
        (d.1 = 0 ∧ isLargestHub v ∧ isLastLayerBottom u) := by
  simp [hcd]

/-- Equivalence decomposing `Papers.arxiv_2203_12361.HierarchicalNetVertex z (t + 1)` into the
top-level block index `Fin z` and the constituent vertex
`Papers.arxiv_2203_12361.HierarchicalNetVertex z t`. -/
def hierarchicalNetVertexSuccEquiv (z t : ℕ) :
    Fin z × HierarchicalNetVertex z t ≃ HierarchicalNetVertex z (t + 1) where
  toFun p := (Fin.cons p.1 p.2.1, p.2.2)
  invFun w := (w.1 0, (Fin.tail w.1, w.2))
  left_inv p := by ext <;> simp
  right_inv w := Prod.ext (Fin.cons_self_tail w.1) rfl

/-- Forward evaluation of `Papers.arxiv_2203_12361.hierarchicalNetVertexSuccEquiv`. -/
@[simp]
theorem hierarchicalNetVertexSuccEquiv_apply (z t : ℕ) (p : Fin z × HierarchicalNetVertex z t) :
    hierarchicalNetVertexSuccEquiv z t p = (Fin.cons p.1 p.2.1, p.2.2) :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2203_12361.hierarchicalNetVertexSuccEquiv`. -/
@[simp]
theorem hierarchicalNetVertexSuccEquiv_symm_apply (z t : ℕ)
    (w : HierarchicalNetVertex z (t + 1)) :
    (hierarchicalNetVertexSuccEquiv z t).symm w = (w.1 0, (Fin.tail w.1, w.2)) :=
  rfl

/-- Graph isomorphism identifying the base network $G_0^z$ with the complete graph $K_3$ on
`Fin 3`. -/
def hierarchicalNetZeroIso (z : ℕ) :
    hierarchicalNet z 0 ≃g completeGraph (Fin 3) where
  toFun u := u.2
  invFun r := (Fin.elim0, r)
  left_inv u := Prod.ext (Subsingleton.elim Fin.elim0 u.1) rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `Papers.arxiv_2203_12361.hierarchicalNetZeroIso`. -/
@[simp]
theorem hierarchicalNetZeroIso_apply (z : ℕ) (u : HierarchicalNetVertex z 0) :
    hierarchicalNetZeroIso z u = u.2 :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2203_12361.hierarchicalNetZeroIso`. -/
@[simp]
theorem hierarchicalNetZeroIso_symm_apply (z : ℕ) (r : Fin 3) :
    (hierarchicalNetZeroIso z).symm r = (Fin.elim0, r) :=
  rfl

/-! ### Vertex Counts, Edge Recurrence, Closed-Form Edge Count, and Connectivity -/

/-- Total vertex count of the hierarchical network: $|V(G_t^z)| = 3 z^t$. -/
theorem card_hierarchicalNetVertex (z t : ℕ) :
    Fintype.card (HierarchicalNetVertex z t) = 3 * z ^ t := by
  simp [HierarchicalNetVertex, mul_comm]

/-- Number of hub vertices in `Papers.arxiv_2203_12361.HierarchicalNetVertex z t` equals $z^t$. -/
theorem card_isHub_hierarchicalNet (z t : ℕ) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ isHub u) = z ^ t := by
  refine (Finset.card_bij (fun (f : Fin t → Fin z) _ ↦ (f, (0 : Fin 3)))
    (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ congrArg Prod.fst h)
    (fun ⟨f, r⟩ hr ↦ ⟨f, Finset.mem_univ f, by simp_all⟩)).symm.trans ?_
  simp

/-- Number of bottom vertices in `Papers.arxiv_2203_12361.HierarchicalNetVertex z t` equals
$2 z^t$. -/
theorem card_isBottom_hierarchicalNet (z t : ℕ) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ isBottom u) = 2 * z ^ t := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (HierarchicalNetVertex z t))) (p := isHub)
  have hneg :
      (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ ¬isHub u) =
        (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ isBottom u) := by
    ext u
    simp
  rw [hneg, card_isHub_hierarchicalNet, Finset.card_univ, card_hierarchicalNetVertex] at hpart
  omega

/-- For $z > 0$, there is a unique vertex satisfying `Papers.arxiv_2203_12361.isLargestHub` in
`Papers.arxiv_2203_12361.HierarchicalNetVertex z t`. -/
theorem card_isLargestHub_hierarchicalNet {z : ℕ} (hz : 0 < z) (t : ℕ) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ isLargestHub u) = 1 := by
  have hne : NeZero z := ⟨Nat.ne_of_gt hz⟩
  have hsing :
      (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ isLargestHub u) =
        {largestHub z t} := by
    ext u
    simp [isLargestHub_iff_eq_largestHub]
  rw [hsing, Finset.card_singleton]

/-- For $z > 0$, the number of last-layer bottom vertices in
`Papers.arxiv_2203_12361.HierarchicalNetVertex z t` equals $2 (z - 1)^t$. -/
theorem card_isLastLayerBottom_hierarchicalNet {z : ℕ} (hz : 0 < z) (t : ℕ) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ isLastLayerBottom u) =
      2 * (z - 1) ^ t := by
  induction t with
  | zero =>
    have h0 :
        (Finset.univ.filter fun u : HierarchicalNetVertex z 0 ↦ isLastLayerBottom u) =
          (Finset.univ.filter fun u : HierarchicalNetVertex z 0 ↦ isBottom u) := by
      ext u
      simp
    rw [h0, card_isBottom_hierarchicalNet]
    simp
  | succ t ih =>
    let z0 : Fin z := ⟨0, hz⟩
    have hbij :
        #(Finset.univ.filter fun u : HierarchicalNetVertex z (t + 1) ↦ isLastLayerBottom u) =
          #((Finset.univ.erase z0) ×ˢ
            (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ isLastLayerBottom u)) := by
      refine Finset.card_bij
        (fun w _ ↦ (w.1 0, (Fin.tail w.1, w.2)))
        (fun w hw ↦ ?_)
        (fun w₁ _ w₂ _ h ↦ ?_)
        (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isLastLayerBottom_succ] at hw
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_filter, true_and]
        exact ⟨fun h0 ↦ hw.1 (by simp [h0, z0]), hw.2⟩
      · have hsymm :
            (hierarchicalNetVertexSuccEquiv z t).symm w₁ =
              (hierarchicalNetVertexSuccEquiv z t).symm w₂ := h
        exact (hierarchicalNetVertexSuccEquiv z t).symm.injective hsymm
      · simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_filter, true_and] at hp
        refine ⟨hierarchicalNetVertexSuccEquiv z t p, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            hierarchicalNetVertexSuccEquiv_apply, isLastLayerBottom_cons]
          exact ⟨fun hc0 ↦ hp.1 (Fin.ext hc0), hp.2⟩
        · simp
    rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ z0),
      Finset.card_univ, Fintype.card_fin, ih, pow_succ]
    ring

/-- The initial network $G_0^z$ is a triangle and therefore has `3` edges. -/
@[simp]
theorem card_edgeFinset_hierarchicalNet_zero (z : ℕ) :
    #(hierarchicalNet z 0).edgeFinset = 3 := by
  rw [(hierarchicalNetZeroIso z).card_edgeFinset_eq,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- Iterative edge-count formula for the hierarchical network: for $z > 0$ and $t \in \mathbb{N}$,
$|E(G_{t+1}^z)| = z |E(G_t^z)| + 2 (z - 1)^{t + 1}$. -/
theorem card_edgeFinset_hierarchicalNet_succ {z : ℕ} (hz : 0 < z) (t : ℕ) :
    #(hierarchicalNet z (t + 1)).edgeFinset =
      z * #(hierarchicalNet z t).edgeFinset + 2 * (z - 1) ^ (t + 1) := by
  suffices h2 :
      2 * #(hierarchicalNet z (t + 1)).edgeFinset =
        2 * (z * #(hierarchicalNet z t).edgeFinset + 2 * (z - 1) ^ (t + 1)) by
    omega
  rw [SimpleGraph.two_mul_card_edgeFinset]
  let ePair :
      (Fin z × Fin z) × (HierarchicalNetVertex z t × HierarchicalNetVertex z t) ≃
        HierarchicalNetVertex z (t + 1) × HierarchicalNetVertex z (t + 1) :=
    (Equiv.prodProdProdComm (Fin z) (Fin z)
        (HierarchicalNetVertex z t) (HierarchicalNetVertex z t)).trans
      ((hierarchicalNetVertexSuccEquiv z t).prodCongr (hierarchicalNetVertexSuccEquiv z t))
  have hfiber :
      #(Finset.univ.filter fun x : HierarchicalNetVertex z (t + 1) ×
          HierarchicalNetVertex z (t + 1) ↦ (hierarchicalNet z (t + 1)).Adj x.1 x.2) =
        ∑ cd : Fin z × Fin z,
          #(Finset.univ.filter fun uv : HierarchicalNetVertex z t × HierarchicalNetVertex z t ↦
            (hierarchicalNet z (t + 1)).Adj
              (hierarchicalBlockEmbed z t cd.1 uv.1)
              (hierarchicalBlockEmbed z t cd.2 uv.2)) := by
    have hbij :
        #(Finset.univ.filter fun x : HierarchicalNetVertex z (t + 1) ×
            HierarchicalNetVertex z (t + 1) ↦ (hierarchicalNet z (t + 1)).Adj x.1 x.2) =
          #(Finset.univ.filter fun q : (Fin z × Fin z) ×
              (HierarchicalNetVertex z t × HierarchicalNetVertex z t) ↦
            (hierarchicalNet z (t + 1)).Adj
              (hierarchicalBlockEmbed z t q.1.1 q.2.1)
              (hierarchicalBlockEmbed z t q.1.2 q.2.2)) := by
      refine Finset.card_bij (fun x _ ↦ ePair.symm x) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ ePair.symm.injective h)
        (fun q hq ↦ ⟨ePair q, ?_, ePair.symm_apply_apply q⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simpa [ePair] using hx
      · simpa [ePair] using hq
    rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun cd _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  rw [hfiber]
  let z0 : Fin z := ⟨0, hz⟩
  let f : Fin z → Fin z → ℕ := fun c d ↦
    #(Finset.univ.filter fun uv : HierarchicalNetVertex z t × HierarchicalNetVertex z t ↦
      (hierarchicalNet z (t + 1)).Adj
        (hierarchicalBlockEmbed z t c uv.1)
        (hierarchicalBlockEmbed z t d uv.2))
  change (∑ cd : Fin z × Fin z, f cd.1 cd.2) = _
  rw [Fintype.sum_prod_type]
  have hdiag : ∀ c : Fin z, f c c = 2 * #(hierarchicalNet z t).edgeFinset := by
    intro c
    simp only [f, Embedding.map_adj_iff]
    exact (SimpleGraph.two_mul_card_edgeFinset (hierarchicalNet z t)).symm
  have hoff_z0_left : ∀ d : Fin z, d ≠ z0 → f z0 d = 2 * (z - 1) ^ t := by
    intro d hd
    have hzd : z0 ≠ d := hd.symm
    have hd0 : d.1 ≠ 0 := fun h ↦ hd (Fin.ext h)
    have hset :
        (Finset.univ.filter fun uv : HierarchicalNetVertex z t × HierarchicalNetVertex z t ↦
          (hierarchicalNet z (t + 1)).Adj
            (hierarchicalBlockEmbed z t z0 uv.1)
            (hierarchicalBlockEmbed z t d uv.2)) =
          (Finset.univ.filter (@isLargestHub z t)) ×ˢ
            (Finset.univ.filter (@isLastLayerBottom z t)) := by
      ext ⟨u, v⟩
      simp [hzd, z0, hd0]
    dsimp only [f]
    rw [hset, Finset.card_product, card_isLargestHub_hierarchicalNet hz t,
      card_isLastLayerBottom_hierarchicalNet hz t, one_mul]
  have hoff_z0_right : ∀ c : Fin z, c ≠ z0 → f c z0 = 2 * (z - 1) ^ t := by
    intro c hc
    have hc0 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h)
    have hset :
        (Finset.univ.filter fun uv : HierarchicalNetVertex z t × HierarchicalNetVertex z t ↦
          (hierarchicalNet z (t + 1)).Adj
            (hierarchicalBlockEmbed z t c uv.1)
            (hierarchicalBlockEmbed z t z0 uv.2)) =
          (Finset.univ.filter (@isLastLayerBottom z t)) ×ˢ
            (Finset.univ.filter (@isLargestHub z t)) := by
      ext ⟨u, v⟩
      simp [hc, z0, hc0, and_comm]
    dsimp only [f]
    rw [hset, Finset.card_product, card_isLastLayerBottom_hierarchicalNet hz t,
      card_isLargestHub_hierarchicalNet hz t, mul_one]
  have hoff_other : ∀ c d : Fin z, c ≠ d → c ≠ z0 → d ≠ z0 → f c d = 0 := by
    intro c d hcd hc hd
    have hc0 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h)
    have hd0 : d.1 ≠ 0 := fun h ↦ hd (Fin.ext h)
    dsimp only [f]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ _
    simp [hcd, hc0, hd0]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  have hrow_z0 :
      (∑ d : Fin z, f z0 d) =
        2 * #(hierarchicalNet z t).edgeFinset + (z - 1) * (2 * (z - 1) ^ t) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hdiag z0]
    have hconst :
        ∑ d ∈ Finset.univ.erase z0, f z0 d =
          ∑ _d ∈ Finset.univ.erase z0, 2 * (z - 1) ^ t :=
      Finset.sum_congr rfl fun d hd ↦ hoff_z0_left d (Finset.ne_of_mem_erase hd)
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrow_other :
      ∀ c ∈ Finset.univ.erase z0,
        (∑ d : Fin z, f c d) = 2 * #(hierarchicalNet z t).edgeFinset + 2 * (z - 1) ^ t := by
    intro c hc
    have hcz0 : c ≠ z0 := Finset.ne_of_mem_erase hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hdiag c]
    have hz0_mem : z0 ∈ Finset.univ.erase c :=
      Finset.mem_erase.mpr ⟨hcz0.symm, Finset.mem_univ z0⟩
    rw [← Finset.add_sum_erase _ _ hz0_mem, hoff_z0_right c hcz0]
    have hzero : ∑ d ∈ (Finset.univ.erase c).erase z0, f c d = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hdz0 : d ≠ z0 := Finset.ne_of_mem_erase hd
      have hdc : d ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
      exact hoff_other c d hdc.symm hcz0 hdz0
    rw [hzero, add_zero]
  rw [hrow_z0, Finset.sum_congr rfl hrow_other, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, pow_succ]
  have hz1 : 1 ≤ z := hz
  zify [hz1]
  ring

private theorem card_edgeFinset_hierarchicalNet_add_eq {z : ℕ} (hz : 0 < z) (t : ℕ) :
    #(hierarchicalNet z t).edgeFinset + 2 * (z - 1) ^ (t + 1) = (2 * z + 1) * z ^ t := by
  induction t with
  | zero =>
    rw [card_edgeFinset_hierarchicalNet_zero, zero_add, pow_one, pow_zero, mul_one]
    omega
  | succ t ih =>
    rw [card_edgeFinset_hierarchicalNet_succ hz t]
    have hz1 : 1 ≤ z := hz
    zify [hz1] at ih ⊢
    have hE :
        ((#(hierarchicalNet z t).edgeFinset : ℤ)) =
          (2 * (z : ℤ) + 1) * (z : ℤ) ^ t - 2 * ((z : ℤ) - 1) ^ (t + 1) := by
      linarith
    rw [hE]
    ring

/-- Closed-form edge count of the hierarchical network in `ℕ`: for $z > 2$ and all
$t \in \mathbb{N}$, $|E(G_t^z)| = (2 z + 1) z^t - 2 (z - 1)^{t + 1}$. -/
theorem card_edgeFinset_hierarchicalNet {z : ℕ} (hz : 2 < z) (t : ℕ) :
    #(hierarchicalNet z t).edgeFinset = (2 * z + 1) * z ^ t - 2 * (z - 1) ^ (t + 1) :=
  eq_tsub_of_add_eq (card_edgeFinset_hierarchicalNet_add_eq (Nat.zero_lt_of_lt hz) t)

/-- Closed-form edge count of the hierarchical network cast to `ℝ`: for $z > 2$ and all
$t \in \mathbb{N}$, $(|E(G_t^z)| : \mathbb{R}) = (2 z + 1) z^t - 2 (z - 1)^{t + 1}$. -/
theorem cast_card_edgeFinset_hierarchicalNet {z : ℕ} (hz : 2 < z) (t : ℕ) :
    (#(hierarchicalNet z t).edgeFinset : ℝ) =
      (2 * (z : ℝ) + 1) * (z : ℝ) ^ t - 2 * ((z : ℝ) - 1) ^ (t + 1) := by
  have hadd :=
    congrArg (Nat.cast : ℕ → ℝ) (card_edgeFinset_hierarchicalNet_add_eq (Nat.zero_lt_of_lt hz) t)
  have hz1 : 1 ≤ z := by omega
  push_cast [hz1] at hadd
  linarith

/-- For every positive block count $z > 0$ and iteration $t \in \mathbb{N}$, the hierarchical
network $G_t^z$ is connected. -/
theorem connected_hierarchicalNet {z : ℕ} (hz : 0 < z) (t : ℕ) :
    (hierarchicalNet z t).Connected := by
  let z0 : Fin z := ⟨0, hz⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  induction t with
  | zero =>
    refine ⟨(Fin.elim0, 0), fun w ↦ ?_⟩
    by_cases hw : w.2 = 0
    · have heq : (Fin.elim0, (0 : Fin 3)) = w :=
        Prod.ext (Subsingleton.elim _ _) hw.symm
      rw [heq]
    · exact Adj.reachable (by simpa using Ne.symm hw)
  | succ t ih =>
    have hne : NeZero z := ⟨Nat.ne_of_gt hz⟩
    obtain ⟨r0, hr0⟩ := ih
    have hreach_t : ∀ u v : HierarchicalNetVertex z t, (hierarchicalNet z t).Reachable u v :=
      fun u v ↦ (hr0 u).symm.trans (hr0 v)
    refine ⟨largestHub z (t + 1), fun w ↦ ?_⟩
    have hw_eq : w = hierarchicalBlockEmbed z t (w.1 0) (Fin.tail w.1, w.2) := by
      refine Prod.ext ?_ rfl
      exact (Fin.cons_self_tail w.1).symm
    have hroot_eq :
        largestHub z (t + 1) = hierarchicalBlockEmbed z t z0 (largestHub z t) := by
      refine Prod.ext (funext (Fin.cases ?_ fun _ ↦ rfl)) rfl
      exact Fin.ext (Fin.val_zero z)
    rw [hw_eq, hroot_eq]
    by_cases hc : w.1 0 = z0
    · rw [hc]
      exact (hreach_t (largestHub z t) (Fin.tail w.1, w.2)).map
        (hierarchicalBlockEmbed z t z0).toHom
    · let b : HierarchicalNetVertex z t := (fun _ ↦ w.1 0, 1)
      have hc0 : (w.1 0).1 ≠ 0 := fun h0 ↦ hc (Fin.ext h0)
      have hb_bot : isLastLayerBottom b := ⟨show (1 : Fin 3) ≠ 0 by decide, fun _ ↦ hc0⟩
      have hadj :
          (hierarchicalNet z (t + 1)).Adj
            (hierarchicalBlockEmbed z t z0 (largestHub z t))
            (hierarchicalBlockEmbed z t (w.1 0) b) := by
        rw [hierarchicalBlockEmbed_adj_iff_of_ne (Ne.symm hc)]
        exact Or.inl ⟨rfl, isLargestHub_largestHub z t, hb_bot⟩
      exact hadj.reachable.trans
        ((hreach_t b (Fin.tail w.1, w.2)).map (hierarchicalBlockEmbed z t (w.1 0)).toHom)

/-! ### General Finite-Graph Structural Functionals -/

section GraphInvariants

variable {V : Type*}

/-- Mean vertex degree $\langle k \rangle = 2 |E(G)| / |V(G)|$ of a finite simple graph `G`. -/
noncomputable def graphMeanDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ)

/-- Unfolding formula for `Papers.arxiv_2203_12361.graphMeanDegree`. -/
theorem graphMeanDegree_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    graphMeanDegree G = (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ) :=
  rfl

/-- By the handshaking lemma, `Papers.arxiv_2203_12361.graphMeanDegree` equals the arithmetic mean
of vertex degrees across `V`. -/
theorem graphMeanDegree_eq_sum_degrees_div (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    graphMeanDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
  have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [graphMeanDegree_def, hsum]

/-- Edge density $\rho(G) = \frac{2 |E(G)|}{|V(G)| (|V(G)| - 1)}$ of a finite simple graph `G`,
measuring the ratio of $|E(G)|$ to $\binom{|V(G)|}{2}$. -/
noncomputable def graphEdgeDensity (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  (2 * (#G.edgeFinset : ℝ)) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Unfolding formula for `Papers.arxiv_2203_12361.graphEdgeDensity`. -/
theorem graphEdgeDensity_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    graphEdgeDensity G =
      (2 * (#G.edgeFinset : ℝ)) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
  rfl

/-- Real-valued total shortest-path distance $D(G) = \frac{1}{2} \sum_{u, v \in V} d_G(u, v)$ over
unordered vertex pairs of a finite simple graph `G`. -/
noncomputable def graphTotalDistance (G : SimpleGraph V) [Fintype V] : ℝ :=
  (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) / 2

/-- Unfolding formula for `Papers.arxiv_2203_12361.graphTotalDistance`. -/
theorem graphTotalDistance_def (G : SimpleGraph V) [Fintype V] :
    graphTotalDistance G = (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) / 2 :=
  rfl

/-- Natural-number-valued total shortest-path distance
$D_{\mathbb{N}}(G) = \left(\sum_{u, v \in V} d_G(u, v)\right) / 2$ of a finite simple graph `G`. -/
noncomputable def graphTotalDistanceNat (G : SimpleGraph V) [Fintype V] : ℕ :=
  (∑ u : V, ∑ v : V, G.dist u v) / 2

/-- Unfolding formula for `Papers.arxiv_2203_12361.graphTotalDistanceNat`. -/
theorem graphTotalDistanceNat_def (G : SimpleGraph V) [Fintype V] :
    graphTotalDistanceNat G = (∑ u : V, ∑ v : V, G.dist u v) / 2 :=
  rfl

private theorem even_sum_fin_of_symm :
    ∀ {n : ℕ} (f : Fin n → Fin n → ℕ),
      (∀ i, f i i = 0) → (∀ i j, f i j = f j i) → Even (∑ i : Fin n, ∑ j : Fin n, f i j)
  | 0, _, _, _ => by simp
  | n + 1, f, hdiag, hsymm => by
    simp_rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib, hdiag 0, zero_add]
    have hswap : (∑ x : Fin n, f x.succ 0) = ∑ x : Fin n, f 0 x.succ :=
      Finset.sum_congr rfl fun x _ ↦ hsymm x.succ 0
    rw [hswap, ← add_assoc]
    exact Even.add ⟨∑ x : Fin n, f 0 x.succ, rfl⟩
      (even_sum_fin_of_symm (fun i j ↦ f i.succ j.succ)
        (fun i ↦ hdiag i.succ) (fun i j ↦ hsymm i.succ j.succ))

/-- The double sum $\sum_{u \in V} \sum_{v \in V} d_G(u, v)$ of graph distances over all ordered
pairs of vertices in a finite simple graph is always even. -/
theorem even_sum_dist (G : SimpleGraph V) [Fintype V] :
    Even (∑ u : V, ∑ v : V, G.dist u v) := by
  classical
  let e := (Fintype.equivFin V).symm
  have hsum :
      (∑ u : V, ∑ v : V, G.dist u v) =
        ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V), G.dist (e i) (e j) := by
    refine (Equiv.sum_comp e fun u ↦ ∑ v : V, G.dist u v).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ (Equiv.sum_comp e fun v ↦ G.dist (e i) v).symm
  rw [hsum]
  exact even_sum_fin_of_symm (fun i j ↦ G.dist (e i) (e j))
    (fun i ↦ G.dist_self) (fun i j ↦ G.dist_comm)

/-- Twice `Papers.arxiv_2203_12361.graphTotalDistanceNat` recovers the ordered double sum of graph
distances. -/
theorem two_mul_graphTotalDistanceNat (G : SimpleGraph V) [Fintype V] :
    2 * graphTotalDistanceNat G = ∑ u : V, ∑ v : V, G.dist u v := by
  obtain ⟨k, hk⟩ := even_sum_dist G
  rw [graphTotalDistanceNat_def, hk]
  omega

/-- The real-valued `Papers.arxiv_2203_12361.graphTotalDistance` coincides with the coercion of
`Papers.arxiv_2203_12361.graphTotalDistanceNat` to `ℝ`. -/
theorem graphTotalDistance_eq_natCast (G : SimpleGraph V) [Fintype V] :
    graphTotalDistance G = (graphTotalDistanceNat G : ℝ) := by
  have h2 : (2 : ℝ) * (graphTotalDistanceNat G : ℝ) = ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
    exact_mod_cast two_mul_graphTotalDistanceNat G
  rw [graphTotalDistance_def, ← h2]
  ring

/-- Average path length $\overline{D}(G) = \frac{D(G)}{|V(G)| (|V(G)| - 1) / 2}$ of a finite simple
graph `G`. -/
noncomputable def graphAveragePathLength (G : SimpleGraph V) [Fintype V] : ℝ :=
  graphTotalDistance G / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2)

/-- Unfolding formula for `Papers.arxiv_2203_12361.graphAveragePathLength`. -/
theorem graphAveragePathLength_def (G : SimpleGraph V) [Fintype V] :
    graphAveragePathLength G =
      graphTotalDistance G / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) :=
  rfl

/-- Expresses `Papers.arxiv_2203_12361.graphAveragePathLength` directly as the ordered double sum of
distances divided by $|V(G)| (|V(G)| - 1)$. -/
theorem graphAveragePathLength_eq_sum_dist_div (G : SimpleGraph V) [Fintype V] :
    graphAveragePathLength G =
      (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rw [graphAveragePathLength_def, graphTotalDistance_def]
  exact div_div_div_cancel_right₀ (two_ne_zero : (2 : ℝ) ≠ 0) _ _

end GraphInvariants

end Papers.arxiv_2203_12361
