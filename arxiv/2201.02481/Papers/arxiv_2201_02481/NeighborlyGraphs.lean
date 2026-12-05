module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Papers.arxiv_2201_02481.Defs

/-!
# Neighborly Graphs, Induced-Subgraph Bijection, and Partition Signatures

This module constructs the finite and infinite simple graphs $G_\lambda$ and $G_i^\infty$, the
induced-subgraph correspondence between neighborly partitions and finite induced subgraphs without
isolated vertices, and the neighborly signature $\delta(\lambda)$ from Section 1 and Section 2.1 of
Zahraa Mohsen and Hussein Mourtada, *Neighborly partitions and the numerators of Rogers-Ramanujan
identities* (`arXiv:2201.02481v1`).

## Main declarations

* `Papers.arxiv_2201_02481.PartVertex`, `Papers.arxiv_2201_02481.ambientNeighborlyGraph`,
  `Papers.arxiv_2201_02481.InfiniteGraphVertex`,
  `Papers.arxiv_2201_02481.infiniteNeighborlyGraph`,
  `Papers.arxiv_2201_02481.infiniteNeighborlyGraph_adj_explicit`: the infinite simple graph
  $G_i^\infty$ on $\{x_j, y_j : j \ge 3 - i\}$ and its explicit ladder edge characterization.
* `Papers.arxiv_2201_02481.partitionVertexFinset`, `Papers.arxiv_2201_02481.partitionGraph`,
  `Papers.arxiv_2201_02481.partitionGraphIsoInduced`,
  `Papers.arxiv_2201_02481.neighborlyInducedSubgraphEquiv`: the finite graph $G_\lambda$, its
  canonical isomorphism onto the induced subgraph of $G_i^\infty$, and the induced-subgraph
  bijection for $i \le 2$.
* `Papers.arxiv_2201_02481.neighborlySignature`,
  `Papers.arxiv_2201_02481.spanningNoIsolatedSubgraphEquiv`,
  `Papers.arxiv_2201_02481.neighborlySignature_eq_sum_edgePowerset`: the signature
  $\delta(\lambda) = \sum_H (-1)^{|E(H)|}$ over vertex-spanning subgraphs $H$ of $G_\lambda$
  without isolated vertices and its finite edge-subset expansion.

## Source correspondence

* Section 1, lines 92–93 and Definition 3 (`main.tex` lines 92–119):
  `Papers.arxiv_2201_02481.PartVertex`, `Papers.arxiv_2201_02481.partitionVertexFinset`,
  `Papers.arxiv_2201_02481.partitionGraph`, `Papers.arxiv_2201_02481.neighborlySignature`,
  `Papers.arxiv_2201_02481.neighborlySignature_eq_sum_edgePowerset`.
* Section 2.1 (`main.tex` lines 227–258): `Papers.arxiv_2201_02481.InfiniteGraphVertex`,
  `Papers.arxiv_2201_02481.infiniteNeighborlyGraph`,
  `Papers.arxiv_2201_02481.infiniteNeighborlyGraph_adj_explicit`,
  `Papers.arxiv_2201_02481.partitionGraphIsoInduced`,
  `Papers.arxiv_2201_02481.neighborlyInducedSubgraphEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02481

open SimpleGraph

/-! ### Ambient and infinite neighborly graphs -/

/-- Ambient vertex type $\{x_h, y_h : h \in \mathbb{N}\}$ indexing parts of multiplicity one (`x`)
and second copies of parts of multiplicity two (`y`). -/
inductive PartVertex : Type
  /-- Primary vertex $x_h$ associated with part value $h$. -/
  | x (h : ℕ) : PartVertex
  /-- Secondary vertex $y_h$ associated with a repeated part value $h$. -/
  | y (h : ℕ) : PartVertex
  deriving DecidableEq

/-- The underlying part value $h$ of a vertex $x_h$ or $y_h$. -/
@[expose]
def PartVertex.part : PartVertex → ℕ
  | .x h => h
  | .y h => h

@[simp, grind =]
theorem PartVertex.part_x (h : ℕ) : (PartVertex.x h).part = h := by rfl

@[simp, grind =]
theorem PartVertex.part_y (h : ℕ) : (PartVertex.y h).part = h := by rfl

/-- Equivalence between `PartVertex` and `ℕ ⊕ ℕ`. -/
def PartVertex.equivSum : PartVertex ≃ ℕ ⊕ ℕ where
  toFun
    | .x h => .inl h
    | .y h => .inr h
  invFun
    | .inl h => .x h
    | .inr h => .y h
  left_inv v := by cases v <;> rfl
  right_inv s := by cases s <;> rfl

/-- `PartVertex` is countable. -/
instance instCountablePartVertex : Countable PartVertex :=
  PartVertex.equivSum.injective.countable

/-- `PartVertex` is infinite. -/
instance instInfinitePartVertex : Infinite PartVertex :=
  Infinite.of_injective PartVertex.x fun _ _ h ↦ by injection h

/-- Adjacency relation on `PartVertex` with edges $\{x_h, x_{h+1}\}$ and $\{x_h, y_h\}$. -/
@[expose]
def AmbientNeighborlyAdj : PartVertex → PartVertex → Prop
  | .x h, .x k => k = h + 1 ∨ h = k + 1
  | .x h, .y k => h = k
  | .y h, .x k => h = k
  | .y _, .y _ => False

/-- Decidability of `AmbientNeighborlyAdj`. -/
instance instDecidableRelAmbientNeighborlyAdj : DecidableRel AmbientNeighborlyAdj
  | .x h, .x k => inferInstanceAs (Decidable (k = h + 1 ∨ h = k + 1))
  | .x h, .y k => inferInstanceAs (Decidable (h = k))
  | .y h, .x k => inferInstanceAs (Decidable (h = k))
  | .y _, .y _ => isFalse not_false

/-- The ambient simple graph on `PartVertex` with edges $\{x_h, x_{h+1}\}$ and $\{x_h, y_h\}$. -/
@[expose]
def ambientNeighborlyGraph : SimpleGraph PartVertex where
  Adj := AmbientNeighborlyAdj
  symm.symm u v huv := by cases u <;> cases v <;> first | exact huv.symm | exact huv
  loopless.irrefl v hv := by
    cases v with
    | x h => change h = h + 1 ∨ h = h + 1 at hv; omega
    | y _ => exact hv

/-- Decidability of adjacency in `ambientNeighborlyGraph`. -/
instance instDecidableRelAmbientNeighborlyGraphAdj : DecidableRel ambientNeighborlyGraph.Adj :=
  instDecidableRelAmbientNeighborlyAdj

@[simp, grind =]
theorem ambientNeighborlyGraph_adj_x_x {h k : ℕ} :
    ambientNeighborlyGraph.Adj (.x h) (.x k) ↔ k = h + 1 ∨ h = k + 1 := Iff.rfl

@[simp, grind =]
theorem ambientNeighborlyGraph_adj_x_y {h k : ℕ} :
    ambientNeighborlyGraph.Adj (.x h) (.y k) ↔ h = k := Iff.rfl

@[simp, grind =]
theorem ambientNeighborlyGraph_adj_y_x {h k : ℕ} :
    ambientNeighborlyGraph.Adj (.y h) (.x k) ↔ h = k := Iff.rfl

@[simp]
theorem ambientNeighborlyGraph_adj_y_y {h k : ℕ} :
    ¬ ambientNeighborlyGraph.Adj (.y h) (.y k) := not_false

/-- Explicit edge characterization of `ambientNeighborlyGraph`: edges are precisely
$\{x_h, x_{h+1}\}$ and $\{x_h, y_h\}$. -/
theorem ambientNeighborlyGraph_adj_iff {u v : PartVertex} :
    ambientNeighborlyGraph.Adj u v ↔
      ∃ h, (u = .x h ∧ v = .x (h + 1)) ∨ (u = .x (h + 1) ∧ v = .x h) ∨
        (u = .x h ∧ v = .y h) ∨ (u = .y h ∧ v = .x h) := by
  cases u with
  | x h =>
    cases v with
    | x k =>
      simp only [ambientNeighborlyGraph_adj_x_x, PartVertex.x.injEq, reduceCtorEq, and_false,
        false_and, or_self, or_false]
      refine ⟨fun hk ↦ ?_, fun ⟨_, hk⟩ ↦ ?_⟩
      · rcases hk with rfl | rfl
        · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨k, .inr ⟨rfl, rfl⟩⟩
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl rfl
        · exact .inr rfl
    | y k => simp [eq_comm]
  | y h =>
    cases v with
    | x k => simp [eq_comm]
    | y k => simp

/-- Vertex type $\{v \in \mathrm{PartVertex} : 3 - i \le \mathrm{part}(v)\}$ of $G_i^\infty$. -/
abbrev InfiniteGraphVertex (i : ℕ) : Type := {v : PartVertex // 3 - i ≤ v.part}

/-- The vertex $x_j$ in $V(G_i^\infty)$ for $j \ge 3 - i$. -/
@[expose]
def xVert (i j : ℕ) (hj : 3 - i ≤ j) : InfiniteGraphVertex i := ⟨.x j, hj⟩

/-- The vertex $y_j$ in $V(G_i^\infty)$ for $j \ge 3 - i$. -/
@[expose]
def yVert (i j : ℕ) (hj : 3 - i ≤ j) : InfiniteGraphVertex i := ⟨.y j, hj⟩

@[simp, grind =]
theorem xVert_val (i j : ℕ) (hj : 3 - i ≤ j) : (xVert i j hj).1 = .x j := by rfl

@[simp, grind =]
theorem yVert_val (i j : ℕ) (hj : 3 - i ≤ j) : (yVert i j hj).1 = .y j := by rfl

/-- `InfiniteGraphVertex i` is countable for every `i : ℕ`. -/
instance instCountableInfiniteGraphVertex (i : ℕ) : Countable (InfiniteGraphVertex i) :=
  inferInstance

/-- `InfiniteGraphVertex i` is infinite for every `i : ℕ`. -/
instance instInfiniteInfiniteGraphVertex (i : ℕ) : Infinite (InfiniteGraphVertex i) :=
  Infinite.of_injective (fun k : ℕ ↦ xVert i (k + (3 - i)) (Nat.le_add_left _ _)) fun _ _ h ↦ by
    have hv := congrArg (fun v : InfiniteGraphVertex i ↦ v.1.part) h
    simp only [xVert_val, PartVertex.part_x] at hv; omega

/-- The infinite simple graph $G_i^\infty$ on $\{x_j, y_j : j \ge 3 - i\}$ induced by
`ambientNeighborlyGraph`. -/
@[expose]
def infiniteNeighborlyGraph (i : ℕ) : SimpleGraph (InfiniteGraphVertex i) :=
  ambientNeighborlyGraph.induce {v : PartVertex | 3 - i ≤ v.part}

theorem infiniteNeighborlyGraph_def (i : ℕ) :
    infiniteNeighborlyGraph i =
      ambientNeighborlyGraph.induce {v : PartVertex | 3 - i ≤ v.part} := by rfl

/-- Decidability of adjacency in `infiniteNeighborlyGraph i`. -/
instance instDecidableRelInfiniteNeighborlyGraphAdj (i : ℕ) :
    DecidableRel (infiniteNeighborlyGraph i).Adj := fun u v ↦
  inferInstanceAs (Decidable (ambientNeighborlyGraph.Adj u.1 v.1))

@[simp, grind =]
theorem infiniteNeighborlyGraph_adj_iff {i : ℕ} {u v : InfiniteGraphVertex i} :
    (infiniteNeighborlyGraph i).Adj u v ↔ ambientNeighborlyGraph.Adj u.1 v.1 := Iff.rfl

/-- Explicit ladder description of the edges of $G_i^\infty$: two vertices in
`InfiniteGraphVertex i` are adjacent if and only if they form a horizontal step
$\{x_j, x_{j+1}\}$ or a vertical rung $\{x_j, y_j\}$ for some $j \ge 3 - i$. -/
theorem infiniteNeighborlyGraph_adj_explicit {i : ℕ} {u v : InfiniteGraphVertex i} :
    (infiniteNeighborlyGraph i).Adj u v ↔
      ∃ (j : ℕ) (hj : 3 - i ≤ j),
        (u = xVert i j hj ∧ v = xVert i (j + 1) (Nat.le_succ_of_le hj)) ∨
        (u = xVert i (j + 1) (Nat.le_succ_of_le hj) ∧ v = xVert i j hj) ∨
        (u = xVert i j hj ∧ v = yVert i j hj) ∨
        (u = yVert i j hj ∧ v = xVert i j hj) := by
  rw [infiniteNeighborlyGraph_adj_iff, ambientNeighborlyGraph_adj_iff]
  refine ⟨fun ⟨j, hj_cases⟩ ↦ ?_, fun ⟨j, hj, hj_cases⟩ ↦ ⟨j, ?_⟩⟩
  · rcases hj_cases with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hj : 3 - i ≤ j := by have := u.2; rw [hu, PartVertex.part_x] at this; exact this
      exact ⟨j, hj, .inl ⟨Subtype.ext hu, Subtype.ext hv⟩⟩
    · have hj : 3 - i ≤ j := by have := v.2; rw [hv, PartVertex.part_x] at this; exact this
      exact ⟨j, hj, .inr (.inl ⟨Subtype.ext hu, Subtype.ext hv⟩)⟩
    · have hj : 3 - i ≤ j := by have := u.2; rw [hu, PartVertex.part_x] at this; exact this
      exact ⟨j, hj, .inr (.inr (.inl ⟨Subtype.ext hu, Subtype.ext hv⟩))⟩
    · have hj : 3 - i ≤ j := by have := v.2; rw [hv, PartVertex.part_x] at this; exact this
      exact ⟨j, hj, .inr (.inr (.inr ⟨Subtype.ext hu, Subtype.ext hv⟩))⟩
  · rcases hj_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

/-! ### Associated partition graph, subgraph bijection, and signature -/

/-- The finite vertex set $V(G_p) = \{x_h : h \in p\} \cup \{y_h : \mathrm{count}_p(h) \ge 2\}$
associated with an integer partition `p`. -/
@[expose]
def partitionVertexFinset {n : ℕ} (p : n.Partition) : Finset PartVertex :=
  p.parts.toFinset.image PartVertex.x ∪
    (p.parts.toFinset.filter fun h ↦ 2 ≤ p.parts.count h).image PartVertex.y

theorem partitionVertexFinset_def {n : ℕ} (p : n.Partition) :
    partitionVertexFinset p =
      p.parts.toFinset.image PartVertex.x ∪
        (p.parts.toFinset.filter fun h ↦ 2 ≤ p.parts.count h).image PartVertex.y := by rfl

@[simp, grind =]
theorem x_mem_partitionVertexFinset {n : ℕ} {p : n.Partition} {h : ℕ} :
    PartVertex.x h ∈ partitionVertexFinset p ↔ h ∈ p.parts := by simp [partitionVertexFinset]

@[simp, grind =]
theorem y_mem_partitionVertexFinset {n : ℕ} {p : n.Partition} {h : ℕ} :
    PartVertex.y h ∈ partitionVertexFinset p ↔ 2 ≤ p.parts.count h := by
  simp only [partitionVertexFinset, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
    exists_false, Finset.mem_filter, Multiset.mem_toFinset, PartVertex.y.injEq,
    exists_eq_right, false_or]
  exact ⟨fun h2 ↦ h2.2, fun h2 ↦ ⟨Multiset.count_pos.mp (by omega), h2⟩⟩

/-- Explicit characterization of membership in `partitionVertexFinset p`. -/
theorem mem_partitionVertexFinset_iff {n : ℕ} {p : n.Partition} {v : PartVertex} :
    v ∈ partitionVertexFinset p ↔
      (∃ h ∈ p.parts, v = .x h) ∨ (∃ h, 2 ≤ p.parts.count h ∧ v = .y h) := by
  cases v <;> simp

/-- Every vertex in `partitionVertexFinset p` has part weight belonging to `p.parts`. -/
theorem part_mem_parts_of_mem_partitionVertexFinset {n : ℕ} {p : n.Partition} {v : PartVertex}
    (hv : v ∈ partitionVertexFinset p) : v.part ∈ p.parts := by
  cases v with
  | x _ => exact x_mem_partitionVertexFinset.mp hv
  | y _ => exact Multiset.count_pos.mp (lt_of_lt_of_le Nat.zero_lt_two
      (y_mem_partitionVertexFinset.mp hv))

@[simp, grind =]
theorem partitionVertexFinset_zero (p : (0 : ℕ).Partition) :
    partitionVertexFinset p = ∅ := by ext v; cases v <;> simp

/-- When every part of `p` has multiplicity at most `2`, `partitionVertexFinset p` has cardinality
equal to `partSize p`. -/
theorem card_partitionVertexFinset_of_count_le_two {n : ℕ} {p : n.Partition}
    (hc : ∀ a, p.parts.count a ≤ 2) : (partitionVertexFinset p).card = partSize p := by
  have hdisj : Disjoint (p.parts.toFinset.image PartVertex.x)
      ((p.parts.toFinset.filter fun h ↦ 2 ≤ p.parts.count h).image PartVertex.y) :=
    Finset.disjoint_left.mpr (by simp)
  rw [partitionVertexFinset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ fun _ _ h ↦ by injection h,
    Finset.card_image_of_injective _ fun _ _ h ↦ by injection h,
    partSize_def, ← Multiset.toFinset_sum_count_eq, Finset.card_filter, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hpos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
  have hle := hc a
  split_ifs <;> omega

/-- When every part of `p` has multiplicity at most `2`, the part weights over
`partitionVertexFinset p` sum to `n`. -/
theorem sum_part_partitionVertexFinset_of_count_le_two {n : ℕ} {p : n.Partition}
    (hc : ∀ a, p.parts.count a ≤ 2) : ∑ v ∈ partitionVertexFinset p, v.part = n := by
  have hdisj : Disjoint (p.parts.toFinset.image PartVertex.x)
      ((p.parts.toFinset.filter fun h ↦ 2 ≤ p.parts.count h).image PartVertex.y) :=
    Finset.disjoint_left.mpr (by simp)
  rw [partitionVertexFinset, Finset.sum_union hdisj,
    Finset.sum_image fun _ _ _ _ h ↦ by injection h,
    Finset.sum_image fun _ _ _ _ h ↦ by injection h, Finset.sum_filter]
  simp only [PartVertex.part_x, PartVertex.part_y, ← Finset.sum_add_distrib]
  calc
    ∑ x ∈ p.parts.toFinset, (x + if 2 ≤ p.parts.count x then x else 0)
      = ∑ x ∈ p.parts.toFinset, p.parts.count x • x := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hpos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
        have hle := hc a
        have h12 : p.parts.count a = 1 ∨ p.parts.count a = 2 := by omega
        rcases h12 with h1 | h2
        · simp [h1]
        · simp only [h2, Nat.le_refl, ↓reduceIte, smul_eq_mul]; omega
    _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
    _ = n := p.parts_sum

/-- The finite simple graph $G_p$ on `partitionVertexFinset p` induced by
`ambientNeighborlyGraph`. -/
@[expose]
def partitionGraph {n : ℕ} (p : n.Partition) : SimpleGraph (partitionVertexFinset p) :=
  ambientNeighborlyGraph.induce (partitionVertexFinset p : Set PartVertex)

theorem partitionGraph_def {n : ℕ} (p : n.Partition) :
    partitionGraph p =
      ambientNeighborlyGraph.induce (partitionVertexFinset p : Set PartVertex) := by rfl

/-- Decidability of adjacency in `partitionGraph p`. -/
instance instDecidableRelPartitionGraphAdj {n : ℕ} (p : n.Partition) :
    DecidableRel (partitionGraph p).Adj := fun u v ↦
  inferInstanceAs (Decidable (ambientNeighborlyGraph.Adj u.1 v.1))

@[simp, grind =]
theorem partitionGraph_adj_iff {n : ℕ} {p : n.Partition} {u v : partitionVertexFinset p} :
    (partitionGraph p).Adj u v ↔ ambientNeighborlyGraph.Adj u.1 v.1 := Iff.rfl

/-- For an `i`-neighborly partition `p`, the lifted vertex finset in `InfiniteGraphVertex i`. -/
def neighborlyVertexFinset (i : ℕ) {n : ℕ} (p : n.Partition) (_hp : IsNeighborly i p) :
    Finset (InfiniteGraphVertex i) :=
  let _inst : DecidablePred (fun v : PartVertex ↦ 3 - i ≤ v.part) := fun _ ↦ inferInstance
  (partitionVertexFinset p).subtype (fun v : PartVertex ↦ 3 - i ≤ v.part)

@[simp, grind =]
theorem mem_neighborlyVertexFinset {i n : ℕ} {p : n.Partition} {hp : IsNeighborly i p}
    {v : InfiniteGraphVertex i} :
    v ∈ neighborlyVertexFinset i p hp ↔ v.1 ∈ partitionVertexFinset p := by
  simp [neighborlyVertexFinset]

@[simp, grind =]
theorem sum_part_neighborlyVertexFinset {i n : ℕ} (p : n.Partition) (hp : IsNeighborly i p) :
    ∑ v ∈ neighborlyVertexFinset i p hp, v.1.part = n := by
  have hmap : (neighborlyVertexFinset i p hp).map (Function.Embedding.subtype _) =
      partitionVertexFinset p :=
    Finset.subtype_map_of_mem fun v hv ↦
      (isNeighborly_iff.mp hp).2.2 v.part (part_mem_parts_of_mem_partitionVertexFinset hv)
  calc
    ∑ v ∈ neighborlyVertexFinset i p hp, v.1.part
      = ∑ v ∈ (neighborlyVertexFinset i p hp).map (Function.Embedding.subtype _), v.part := by
        rw [Finset.sum_map]; rfl
    _ = ∑ v ∈ partitionVertexFinset p, v.part := by rw [hmap]
    _ = n := sum_part_partitionVertexFinset_of_count_le_two (isNeighborly_iff.mp hp).2.1

/-- Canonical graph isomorphism between $G_p$ and the subgraph of $G_i^\infty$ induced on
`neighborlyVertexFinset i p hp`. -/
def partitionGraphIsoInduced (i : ℕ) {n : ℕ} (p : n.Partition) (hp : IsNeighborly i p) :
    partitionGraph p ≃g
      (infiniteNeighborlyGraph i).induce
        (neighborlyVertexFinset i p hp : Set (InfiniteGraphVertex i)) where
  toFun v :=
    ⟨⟨v.1, (isNeighborly_iff.mp hp).2.2 v.1.part
      (part_mem_parts_of_mem_partitionVertexFinset v.2)⟩, mem_neighborlyVertexFinset.mpr v.2⟩
  invFun w := ⟨w.1.1, mem_neighborlyVertexFinset.mp w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Underlying ambient vertex of `partitionGraphIsoInduced i p hp v`. -/
@[grind =]
theorem partitionGraphIsoInduced_apply_val (i : ℕ) {n : ℕ} (p : n.Partition)
    (hp : IsNeighborly i p) (v : partitionVertexFinset p) :
    ((partitionGraphIsoInduced i p hp v : InfiniteGraphVertex i)).1 = v.1 := by rfl

/-- Every vertex of $G_p$ for an `i`-neighborly partition `p` has a neighbor in $G_p$. -/
theorem partitionGraph_exists_adj_of_isNeighborly {i n : ℕ} {p : n.Partition}
    (hp : IsNeighborly i p) (v : partitionVertexFinset p) :
    ∃ w : partitionVertexFinset p, (partitionGraph p).Adj v w := by
  rcases v with ⟨v, hv⟩; obtain ⟨hneigh, _, _⟩ := isNeighborly_iff.mp hp
  cases v with
  | x a =>
    rcases hneigh a (x_mem_partitionVertexFinset.mp hv) with h2 | ⟨b, hb, hba, hdist⟩
    · exact ⟨⟨.y a, y_mem_partitionVertexFinset.mpr h2⟩, by simp⟩
    · refine ⟨⟨.x b, x_mem_partitionVertexFinset.mpr hb⟩, ?_⟩
      simp only [partitionGraph_adj_iff, ambientNeighborlyGraph_adj_x_x]; omega
  | y a =>
    have h2 : 2 ≤ p.parts.count a := y_mem_partitionVertexFinset.mp hv
    exact ⟨⟨.x a, x_mem_partitionVertexFinset.mpr (Multiset.count_pos.mp (by omega))⟩, by simp⟩

/-- The induced subgraph of $G_i^\infty$ on `neighborlyVertexFinset i p hp` has no isolated
vertices. -/
theorem neighborlyVertexFinset_no_isolated {i n : ℕ} {p : n.Partition} (hp : IsNeighborly i p) :
    ∀ v ∈ neighborlyVertexFinset i p hp,
      ∃ w ∈ neighborlyVertexFinset i p hp, (infiniteNeighborlyGraph i).Adj v w := fun v hv ↦ by
  obtain ⟨w, hw⟩ := partitionGraph_exists_adj_of_isNeighborly hp
    ⟨v.1, mem_neighborlyVertexFinset.mp hv⟩
  exact ⟨⟨w.1, (isNeighborly_iff.mp hp).2.2 w.1.part
    (part_mem_parts_of_mem_partitionVertexFinset w.2)⟩, mem_neighborlyVertexFinset.mpr w.2, hw⟩

private lemma filter_part_sub_pair {i : ℕ} (V : Finset (InfiniteGraphVertex i)) (a : ℕ)
    (ha : 3 - i ≤ a) :
    (V.filter fun v : InfiniteGraphVertex i ↦ a = v.1.part) ⊆
      ({xVert i a ha, yVert i a ha} : Finset (InfiniteGraphVertex i)) := by
  rintro ⟨v, hv'⟩ hv; obtain ⟨_, hpart⟩ := Finset.mem_filter.mp hv
  cases v with
  | x _ => simp only [PartVertex.part_x] at hpart; subst hpart; simp [xVert]
  | y _ => simp only [PartVertex.part_y] at hpart; subst hpart; simp [yVert]

private lemma count_map_part_le_two {i : ℕ} (V : Finset (InfiniteGraphVertex i)) (a : ℕ) :
    (V.val.map fun v ↦ v.1.part).count a ≤ 2 := by
  by_cases ha : 3 - i ≤ a
  · rw [Multiset.count_map]
    exact (Finset.card_le_card (filter_part_sub_pair V a ha)).trans (Finset.card_insert_le _ _)
  · have hnot : a ∉ V.val.map fun v ↦ v.1.part := by
      simp only [Multiset.mem_map, not_exists, not_and]; rintro v _ rfl; exact ha v.2
    rw [Multiset.count_eq_zero.mpr hnot]; exact Nat.zero_le 2

private lemma xVert_mem_of_yVert_mem {i : ℕ} {V : Finset (InfiniteGraphVertex i)}
    (hV : ∀ v ∈ V, ∃ w ∈ V, (infiniteNeighborlyGraph i).Adj v w) {a : ℕ} {ha : 3 - i ≤ a}
    (hy : yVert i a ha ∈ V) : xVert i a ha ∈ V := by
  obtain ⟨⟨w, hw⟩, hwV, hadj⟩ := hV (yVert i a ha) hy
  cases w with
  | x _ =>
    simp only [infiniteNeighborlyGraph_adj_iff, yVert_val, ambientNeighborlyGraph_adj_y_x] at hadj
    subst hadj; exact hwV
  | y _ => simp at hadj

private lemma mem_iff_count_of_no_isolated {i : ℕ} {V : Finset (InfiniteGraphVertex i)}
    (hV : ∀ v ∈ V, ∃ w ∈ V, (infiniteNeighborlyGraph i).Adj v w) (a : ℕ) (ha : 3 - i ≤ a) :
    (xVert i a ha ∈ V ↔ a ∈ V.val.map fun v ↦ v.1.part) ∧
      (yVert i a ha ∈ V ↔ 2 ≤ (V.val.map fun v ↦ v.1.part).count a) := by
  have hne : xVert i a ha ≠ yVert i a ha := fun h ↦ by
    have := congrArg Subtype.val h; simp [xVert, yVert] at this
  have hcnt : (V.val.map fun v ↦ v.1.part).count a =
      (V.filter fun v : InfiniteGraphVertex i ↦ a = v.1.part).card := by
    rw [Multiset.count_map]; rfl
  refine ⟨⟨fun hx ↦ Multiset.mem_map.mpr ⟨xVert i a ha, hx, rfl⟩, ?_⟩,
    ⟨fun hy ↦ ?_, fun h2 ↦ ?_⟩⟩
  · simp only [Multiset.mem_map, Finset.mem_val]; rintro ⟨⟨v, hv'⟩, hvV, rfl⟩
    cases v with
    | x _ => exact hvV
    | y _ => exact xVert_mem_of_yVert_mem hV hvV
  · have hx := xVert_mem_of_yVert_mem hV hy
    rw [hcnt, ← Finset.card_pair hne]; refine Finset.card_le_card fun u hu ↦ ?_
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simp [hx]
    · rw [Finset.mem_singleton.mp hu']; simp [hy]
  · by_contra hy
    have hsub1 : (V.filter fun v : InfiniteGraphVertex i ↦ a = v.1.part) ⊆ {xVert i a ha} := by
      intro u hu; have hu2 := filter_part_sub_pair V a ha hu
      simp only [Finset.mem_filter] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu2 ⊢
      exact hu2.resolve_right fun huy ↦ hy (huy ▸ hu.1)
    have hle1 : (V.filter fun v : InfiniteGraphVertex i ↦ a = v.1.part).card ≤ 1 :=
      (Finset.card_le_card hsub1).trans (by simp)
    omega

private lemma sigma_neighborly_ext {i : ℕ}
    {q₁ q₂ : (n : ℕ) × {p : n.Partition // IsNeighborly i p}}
    (hparts : q₁.2.1.parts = q₂.2.1.parts) : q₁ = q₂ := by
  rcases q₁ with ⟨n₁, p₁, hp₁⟩; rcases q₂ with ⟨n₂, p₂, hp₂⟩
  have hn : n₁ = n₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, hparts]
  subst hn; congr 1; exact Subtype.ext (Nat.Partition.ext hparts)

/-- Bijection between pairs `(n, p)` with `p ∈ N_i(n)` (including `n = 0`, for `i ≤ 2`) and finite
vertex subsets of $G_i^\infty$ whose induced subgraph has no isolated vertices. -/
def neighborlyInducedSubgraphEquiv {i : ℕ} (hi : i ≤ 2) :
    ((n : ℕ) × {p : n.Partition // IsNeighborly i p}) ≃
      {V : Finset (InfiniteGraphVertex i) //
        ∀ v ∈ V, ∃ w ∈ V, (infiniteNeighborlyGraph i).Adj v w} where
  toFun q := ⟨neighborlyVertexFinset i q.2.1 q.2.2, neighborlyVertexFinset_no_isolated q.2.2⟩
  invFun V :=
    ⟨(V.1.val.map fun v ↦ v.1.part).sum,
      ⟨{ parts := V.1.val.map fun v ↦ v.1.part
         parts_pos := fun ha ↦ by
           obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha; have := v.2; omega
         parts_sum := rfl },
        by
          rw [isNeighborly_iff]
          refine ⟨fun a ha ↦ ?_, count_map_part_le_two V.1, fun a ha ↦ ?_⟩
          · have ha3 : 3 - i ≤ a := by obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha; exact v.2
            obtain ⟨⟨w, hw3⟩, hwV, hadj⟩ := V.2 (xVert i a ha3)
              ((mem_iff_count_of_no_isolated V.2 a ha3).1.mpr ha)
            cases w with
            | x b =>
              simp only [infiniteNeighborlyGraph_adj_iff, xVert_val,
                ambientNeighborlyGraph_adj_x_x] at hadj
              exact .inr ⟨b, Multiset.mem_map.mpr ⟨⟨.x b, hw3⟩, hwV, rfl⟩, by omega, by omega⟩
            | y b =>
              simp only [infiniteNeighborlyGraph_adj_iff, xVert_val,
                ambientNeighborlyGraph_adj_x_y] at hadj
              subst hadj; exact .inl ((mem_iff_count_of_no_isolated V.2 a ha3).2.mp hwV)
          · obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha; exact v.2⟩⟩
  left_inv := by
    rintro ⟨n, p, hp⟩; apply sigma_neighborly_ext; dsimp only; ext a
    by_cases ha : 3 - i ≤ a
    · obtain ⟨hx_iff, hy_iff⟩ :=
        mem_iff_count_of_no_isolated (neighborlyVertexFinset_no_isolated hp) a ha
      simp only [mem_neighborlyVertexFinset, xVert_val, x_mem_partitionVertexFinset,
        yVert_val, y_mem_partitionVertexFinset] at hx_iff hy_iff
      have hle1 := count_map_part_le_two (neighborlyVertexFinset i p hp) a
      have hle2 := (isNeighborly_iff.mp hp).2.1 a
      rw [Multiset.count_pos.symm, Multiset.count_pos.symm] at hx_iff; omega
    · have hnot1 : a ∉ (neighborlyVertexFinset i p hp).val.map fun v ↦ v.1.part := by
        simp only [Multiset.mem_map, not_exists, not_and]; rintro v _ rfl; exact ha v.2
      have hnot2 : a ∉ p.parts := fun hap ↦ ha ((isNeighborly_iff.mp hp).2.2 a hap)
      rw [Multiset.count_eq_zero.mpr hnot1, Multiset.count_eq_zero.mpr hnot2]
  right_inv := by
    rintro ⟨V, hV⟩; ext ⟨v, hv3⟩; simp only [mem_neighborlyVertexFinset]
    cases v with
    | x a => exact x_mem_partitionVertexFinset.trans (mem_iff_count_of_no_isolated hV a hv3).1.symm
    | y a => exact y_mem_partitionVertexFinset.trans (mem_iff_count_of_no_isolated hV a hv3).2.symm

@[simp, grind =]
theorem neighborlyInducedSubgraphEquiv_apply_val {i : ℕ} (hi : i ≤ 2)
    (q : (n : ℕ) × {p : n.Partition // IsNeighborly i p}) :
    (neighborlyInducedSubgraphEquiv hi q).1 = neighborlyVertexFinset i q.2.1 q.2.2 := by rfl

@[simp, grind =]
theorem neighborlyInducedSubgraphEquiv_symm_fst {i : ℕ} (hi : i ≤ 2)
    (V : {V : Finset (InfiniteGraphVertex i) //
      ∀ v ∈ V, ∃ w ∈ V, (infiniteNeighborlyGraph i).Adj v w}) :
    ((neighborlyInducedSubgraphEquiv hi).symm V).1 = ∑ v ∈ V.1, v.1.part := by rfl

/-! ### Partition signature and spanning subgraph equivalences -/

/-- The signature $\delta(p) = \sum_H (-1)^{|E(H)|}$ of a partition `p`, summed over all
vertex-spanning subgraphs `H` of `partitionGraph p` without isolated vertices. -/
noncomputable def neighborlySignature {n : ℕ} (p : n.Partition) : ℤ :=
  ∑ᶠ H : {H : (partitionGraph p).Subgraph //
    H.IsSpanning ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w}, (-1 : ℤ) ^ H.1.edgeSet.ncard

theorem neighborlySignature_def {n : ℕ} (p : n.Partition) :
    neighborlySignature p =
      ∑ᶠ H : {H : (partitionGraph p).Subgraph //
        H.IsSpanning ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w}, (-1 : ℤ) ^ H.1.edgeSet.ncard := by rfl

/-- Bijection between vertex-spanning subgraphs `H : G.Subgraph` without isolated vertices and
simple graphs `H' ≤ G` without isolated vertices, preserving edge sets. -/
def spanningNoIsolatedSubgraphEquiv {W : Type*} (G : SimpleGraph W) :
    {H : G.Subgraph // H.IsSpanning ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w} ≃
      {H' : SimpleGraph W // H' ≤ G ∧ ∀ v, ∃ w, H'.Adj v w} where
  toFun H := ⟨H.1.spanningCoe, H.1.spanningCoe_le, fun v ↦ H.2.2 v (H.2.1 v)⟩
  invFun H' := ⟨G.toSubgraph H'.1 H'.2.1, fun _ ↦ Set.mem_univ _, fun v _ ↦ H'.2.2 v⟩
  left_inv H := by
    apply Subtype.ext; ext v w
    · exact ⟨fun _ ↦ H.2.1 v, fun _ ↦ Set.mem_univ _⟩
    · rfl
  right_inv _ := by apply Subtype.ext; ext; rfl

@[simp, grind =]
theorem spanningNoIsolatedSubgraphEquiv_edgeSet {W : Type*} (G : SimpleGraph W)
    (H : {H : G.Subgraph // H.IsSpanning ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w}) :
    (spanningNoIsolatedSubgraphEquiv G H).1.edgeSet = H.1.edgeSet := by rfl

/-- Equivalence of `neighborlySignature` with summing over simple subgraphs
`H ≤ partitionGraph p` without isolated vertices (`finsum` form). -/
theorem neighborlySignature_eq_finsum_spanning {n : ℕ} (p : n.Partition) :
    neighborlySignature p =
      ∑ᶠ H : {H : SimpleGraph (partitionVertexFinset p) //
        H ≤ partitionGraph p ∧ ∀ v, ∃ w, H.Adj v w}, (-1 : ℤ) ^ H.1.edgeSet.ncard := by
  rw [neighborlySignature, ← finsum_comp_equiv (spanningNoIsolatedSubgraphEquiv (partitionGraph p))]
  rfl

/-- Equivalence of `neighborlySignature` with a `Finset` sum over `{H : SimpleGraph _ // ...}` when
a `Fintype` instance is provided. -/
theorem neighborlySignature_eq_sum_spanning {n : ℕ} (p : n.Partition)
    [Fintype {H : SimpleGraph (partitionVertexFinset p) //
      H ≤ partitionGraph p ∧ ∀ v, ∃ w, H.Adj v w}] :
    neighborlySignature p =
      ∑ H : {H : SimpleGraph (partitionVertexFinset p) //
        H ≤ partitionGraph p ∧ ∀ v, ∃ w, H.Adj v w}, (-1 : ℤ) ^ H.1.edgeSet.ncard := by
  rw [neighborlySignature_eq_finsum_spanning, finsum_eq_sum_of_fintype]

/-- Computable formula for `neighborlySignature` as a sum over edge subsets of `partitionGraph p`
covering all vertices of `partitionVertexFinset p`. -/
theorem neighborlySignature_eq_sum_edgePowerset {n : ℕ} (p : n.Partition) :
    neighborlySignature p =
      ∑ E ∈ (partitionGraph p).edgeFinset.powerset.filter
          (fun E ↦ ∀ v : partitionVertexFinset p, ∃ e ∈ E, v ∈ e),
        (-1 : ℤ) ^ E.card := by
  classical
  rw [neighborlySignature_eq_finsum_spanning, finsum_eq_sum_of_fintype]
  let S := (partitionGraph p).edgeFinset.powerset.filter
    fun E ↦ ∀ v : partitionVertexFinset p, ∃ e ∈ E, v ∈ e
  refine Finset.sum_bij (s := Finset.univ) (t := S) (fun H _ ↦ H.1.edgeFinset) ?_ ?_ ?_ ?_
  · rintro ⟨H, hHG, hHiso⟩ _
    simp only [S, Finset.mem_filter, Finset.mem_powerset, SimpleGraph.edgeFinset_subset_edgeFinset]
    exact ⟨hHG, fun v ↦ let ⟨w, hvw⟩ := hHiso v
      ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr hvw, Sym2.mem_mk_left v w⟩⟩
  · rintro ⟨H₁, _, _⟩ _ ⟨H₂, _, _⟩ _ h12; exact Subtype.ext (SimpleGraph.edgeFinset_inj.mp h12)
  · intro E hE; simp only [S, Finset.mem_filter, Finset.mem_powerset] at hE
    let H : SimpleGraph (partitionVertexFinset p) := SimpleGraph.fromEdgeSet (E : Set _)
    have hHE : H.edgeSet = (E : Set _) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
      exact Set.disjoint_left.mpr fun _ he ↦
        (partitionGraph p).not_isDiag_of_mem_edgeFinset (hE.1 he)
    have hHG : H ≤ partitionGraph p := fun u w huw ↦ by
      have he : s(u, w) ∈ (E : Set _) := by rw [← hHE]; exact huw
      exact SimpleGraph.mem_edgeFinset.mp (hE.1 he)
    have hHiso : ∀ v : partitionVertexFinset p, ∃ w, H.Adj v w := fun v ↦ by
      obtain ⟨e, heE, hve⟩ := hE.2 v; induction e using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := by rw [← SimpleGraph.mem_edgeSet, hHE]; exact heE
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨b, hab⟩
      · exact ⟨a, hab.symm⟩
    refine ⟨⟨H, hHG, hHiso⟩, Finset.mem_univ _, ?_⟩; ext e; simp [hHE]
  · rintro ⟨H, _, _⟩ _; rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]

@[simp, grind =]
theorem neighborlySignature_zero (p : (0 : ℕ).Partition) : neighborlySignature p = 1 := by
  rw [neighborlySignature_eq_sum_edgePowerset]
  have hempty : (partitionGraph p).edgeFinset = ∅ := by
    ext e; induction e using Sym2.ind with | _ v _ => exact False.elim (by simpa using v.2)
  have hfilt : ((∅ : Finset (Sym2 (partitionVertexFinset p))).powerset.filter
      fun E ↦ ∀ v : partitionVertexFinset p, ∃ e ∈ E, v ∈ e) = {∅} := by
    ext E
    simp only [Finset.powerset_empty, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro _ ⟨v, hv⟩; simp at hv
  rw [hempty, hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero]

/-- The empty partition of `0` has neighborly signature `1`. -/
theorem neighborlySignature_default_zero :
    neighborlySignature (default : (0 : ℕ).Partition) = 1 := neighborlySignature_zero default

end Papers.arxiv_2201_02481

end
