module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinliang Liu, Bo Xu, Shuhao Cao, Lei Zhang,
   "Mitigating spectral bias for the multiscale operator learning", arXiv:2210.10890 (v1),
   https://arxiv.org/abs/2210.10890v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2210_10890.Defs

/-!
# Quadtree Hierarchy, Descendant Partitions, and Local Window Neighborhoods

This module formalizes the hierarchical tree partitioning, 2D quadtree spatial coordinates,
and local window neighborhoods from Sections 2.1.1, 2.3.1, 2.3.2, 2.3.4, and 2.4 of Xinliang Liu,
Bo Xu, Shuhao Cao, and Lei Zhang, *"Mitigating spectral bias for the multiscale operator
learning"* (`arXiv:2210.10890v1`):

1. **Child and descendant tree partitions (`Sections 2.1.1, 2.3.1, 2.3.4`)**:
   - Bijection `childIndexEquiv : TreeIndex b m × Fin b ≃ TreeIndex b (m + 1)`.
   - Pairwise disjointness and full coverage of `childSet` (`pairwiseDisjoint_childSet`,
     `biUnion_childSet`, `sum_childSet`).
   - Pairwise disjointness, full coverage, recursive decomposition, and exact cardinality
     `(descendantSet hmk i).card = b ^ (k - m)` of level-`k` descendant clusters
     (`pairwiseDisjoint_descendantSet`, `biUnion_descendantSet`, `descendantSet_succ`,
     `card_descendantSet`).
2. **2D Morton / quadtree spatial bijection (`Section 2.1.1`, Figure 2)**:
   - Explicit bijection `quadtreeToGrid2D (m : ℕ) : TreeIndex 4 m ≃ Fin (2 ^ m) × Fin (2 ^ m)`
     mapping level-`m` quadtree indices to `(row, col)` grid coordinates in `{0, ..., 2^m - 1}²`
     (matching Figure 2: child slots `0, 1, 2, 3` map to `(0, 0), (0, 1), (1, 0), (1, 1)`),
     and dyadic sub-block characterization of `descendantSet` (`quadtreeToGrid2D_descendantSet`).
3. **Local window neighborhoods (`Section 2.3.2`, `Section 2.4`, Table 1)**:
   - Symmetric `(2 * rad + 1) × (2 * rad + 1)` spatial window balls and neighbor sets on
     `Fin N × Fin N` (`gridWindowBall`, `gridWindowNeighbors`) and on quadtree tokens
     (`quadtreeWindowBall`, `quadtreeWindowNeighbors`), with uniform cardinality bound
     `≤ (2 * rad + 1) ^ 2` (`≤ 9` for the paper's `3 × 3` windows `rad = 1`), and concrete
     configurations `paperQuadtreeConfig` and `paperDefaultHanoConfig` (`r = 5`, `b = 4`,
     channels `{32, 32, 32, 32, 32}`, `3 × 3` windows).

## Source correspondence

- Section 2.1.1 (`v2_jcp.tex`, lines 287--298, Figure 2): `quadtreeToGrid2D`,
  `quadtreeToGrid2D_childIndex`, `quadtreeToGrid2D_descendantSet`.
- Section 2.3.1 (`v2_jcp.tex`, lines 386--396) & Section 2.3.4 (`v2_jcp.tex`, lines 600--614):
  `childIndexEquiv`, `pairwiseDisjoint_childSet`, `biUnion_childSet`, `sum_childSet`,
  `pairwiseDisjoint_descendantSet`, `biUnion_descendantSet`, `card_descendantSet`.
- Section 2.3.2 (`v2_jcp.tex`, lines 400--406) & Section 2.4 (`v2_jcp.tex`, lines 641--675,
  Table 1): `gridWindowBall`, `gridWindowNeighbors`, `quadtreeWindowBall`,
  `quadtreeWindowNeighbors`, `card_quadtreeWindowBall_three_le`, `paperQuadtreeConfig`,
  `paperDefaultHanoConfig`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10890

section ChildAndDescendantPartitions

/-- Equivalence decomposing `TreeIndex b (m + 1)` into parent index and child slot. -/
def childIndexEquiv (b m : ℕ) : TreeIndex b m × Fin b ≃ TreeIndex b (m + 1) where
  toFun p := childIndex p.1 p.2
  invFun j := (parentIndex j, childSlot j)
  left_inv p := Prod.ext (parentIndex_childIndex p.1 p.2) (childSlot_childIndex p.1 p.2)
  right_inv j := childIndex_parentIndex_childSlot j

/-- Distinct nodes at level `m` have disjoint child sets at level `m + 1`. -/
theorem pairwiseDisjoint_childSet (b m : ℕ) :
    (Set.univ : Set (TreeIndex b m)).PairwiseDisjoint childSet := by
  intro i₁ _ i₂ _ hne
  change Disjoint (childSet i₁) (childSet i₂)
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_childSet_iff] at hj₁ hj₂
  exact hne (hj₁.symm.trans hj₂)

/-- The child sets of all level-`m` nodes partition `ℐ^{(m + 1)}`. -/
theorem biUnion_childSet (b m : ℕ) :
    Finset.univ.biUnion childSet = (Finset.univ : Finset (TreeIndex b (m + 1))) := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_childSet_iff, iff_true]
  exact ⟨parentIndex j, rfl⟩

/-- Summation over `ℐ^{(m + 1)}` splits into an outer sum over `i ∈ ℐ^{(m)}` and an inner sum
over `j ∈ childSet i`. -/
theorem sum_childSet {b m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : TreeIndex b (m + 1) → M) :
    (∑ i : TreeIndex b m, ∑ j ∈ childSet i, f j) = ∑ j : TreeIndex b (m + 1), f j := by
  rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦
    pairwiseDisjoint_childSet b m (Set.mem_univ i₁) (Set.mem_univ i₂) hne)]
  rw [biUnion_childSet]

/-- Summation over `childSet i` reindexes bijectively to `s : Fin b`. -/
theorem sum_childSet_eq_sum_fin {b m : ℕ} {M : Type*} [AddCommMonoid M]
    (i : TreeIndex b m) (f : TreeIndex b (m + 1) → M) :
    (∑ j ∈ childSet i, f j) = ∑ s : Fin b, f (childIndex i s) := by
  rw [childSet_def, Finset.sum_image]
  intro s₁ _ s₂ _ h
  simpa only [childSlot_childIndex] using congrArg childSlot h

/-- Distinct nodes at level `m` have disjoint descendant clusters at any finer level `k ≥ m`. -/
theorem pairwiseDisjoint_descendantSet {b m k : ℕ} (hmk : m ≤ k) :
    (Set.univ : Set (TreeIndex b m)).PairwiseDisjoint (descendantSet hmk) := by
  intro i₁ _ i₂ _ hne
  change Disjoint (descendantSet hmk i₁) (descendantSet hmk i₂)
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_descendantSet_iff] at hj₁ hj₂
  exact hne (hj₁.symm.trans hj₂)

/-- The descendant clusters of all level-`m` nodes partition `ℐ^{(k)}` for any `k ≥ m`. -/
theorem biUnion_descendantSet {b m k : ℕ} (hmk : m ≤ k) :
    Finset.univ.biUnion (descendantSet hmk) = (Finset.univ : Finset (TreeIndex b k)) := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_descendantSet_iff, iff_true]
  exact ⟨ancestorAt hmk j, rfl⟩

/-- Summation over `ℐ^{(k)}` splits into an outer sum over coarse clusters `i ∈ ℐ^{(m)}`
and an inner sum over descendants `j ∈ descendantSet hmk i`. -/
theorem sum_descendantSet {b m k : ℕ} (hmk : m ≤ k) {M : Type*} [AddCommMonoid M]
    (f : TreeIndex b k → M) :
    (∑ i : TreeIndex b m, ∑ j ∈ descendantSet hmk i, f j) = ∑ j : TreeIndex b k, f j := by
  rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦
    pairwiseDisjoint_descendantSet hmk (Set.mem_univ i₁) (Set.mem_univ i₂) hne)]
  rw [biUnion_descendantSet]

/-- Level-`(k + 1)` descendants of `i` are the disjoint union of the child sets of level-`k`
descendants of `i`. -/
theorem descendantSet_succ {b m k : ℕ} (hmk : m ≤ k) (i : TreeIndex b m) :
    descendantSet (Nat.le_succ_of_le hmk) i = (descendantSet hmk i).biUnion childSet := by
  ext x
  simp only [mem_descendantSet_iff, Finset.mem_biUnion, mem_childSet_iff]
  constructor
  · intro hx
    refine ⟨parentIndex x, ?_, rfl⟩
    have hx' := hx
    rw [← childIndex_parentIndex_childSlot x, ancestorAt_childIndex] at hx'
    exact hx'
  · rintro ⟨j, hj, rfl⟩
    rw [← childIndex_parentIndex_childSlot x, ancestorAt_childIndex]
    exact hj

/-- Each level-`m` node has exactly `b ^ (k - m)` descendants at level `k ≥ m`. -/
@[simp]
theorem card_descendantSet {b m k : ℕ} (hmk : m ≤ k) (i : TreeIndex b m) :
    (descendantSet hmk i).card = b ^ (k - m) := by
  induction k, hmk using Nat.le_induction with
  | base =>
      simp
  | succ k hmk ih =>
      rw [descendantSet_succ hmk i, Finset.card_biUnion]
      · simp only [card_childSet, Finset.sum_const, smul_eq_mul, ih]
        rw [Nat.succ_sub hmk, pow_succ]
      · intro j₁ _ j₂ _ hne
        exact pairwiseDisjoint_childSet b k (Set.mem_univ j₁) (Set.mem_univ j₂) hne

end ChildAndDescendantPartitions

section QuadtreeSpatialBijection

/-- Forward 2D Morton / quadtree coordinate map `TreeIndex 4 m → Fin (2 ^ m) × Fin (2 ^ m)`
matching Figure 2: child slots `0, 1, 2, 3` subdivide a cell into top-left
`(0, 0)`, top-right `(0, 1)`, bottom-left `(1, 0)`, and bottom-right `(1, 1)`. -/
def quadtreeToCoords : ∀ m : ℕ, TreeIndex 4 m → Fin (2 ^ m) × Fin (2 ^ m)
  | 0 => fun _ ↦ (⟨0, by decide⟩, ⟨0, by decide⟩)
  | m + 1 => fun j ↦
      let p := quadtreeToCoords m (parentIndex j)
      let s := childSlot j
      (⟨2 * p.1.val + s.val / 2, by have hp := p.1.isLt; have hs := s.isLt; omega⟩,
       ⟨2 * p.2.val + s.val % 2, by have hp := p.2.isLt; have hs := s.isLt; omega⟩)

/-- Inverse 2D quadtree coordinate map `Fin (2 ^ m) × Fin (2 ^ m) → TreeIndex 4 m`. -/
def coordsToQuadtree : ∀ m : ℕ, Fin (2 ^ m) × Fin (2 ^ m) → TreeIndex 4 m
  | 0 => fun _ k ↦ Fin.elim0 k
  | m + 1 => fun p ↦
      let r' : Fin (2 ^ m) := ⟨p.1.val / 2, by have hr := p.1.isLt; omega⟩
      let c' : Fin (2 ^ m) := ⟨p.2.val / 2, by have hc := p.2.isLt; omega⟩
      let s : Fin 4 := ⟨2 * (p.1.val % 2) + p.2.val % 2, by omega⟩
      childIndex (coordsToQuadtree m (r', c')) s

/-- `coordsToQuadtree` is a left inverse to `quadtreeToCoords`. -/
theorem coordsToQuadtree_quadtreeToCoords (m : ℕ) (j : TreeIndex 4 m) :
    coordsToQuadtree m (quadtreeToCoords m j) = j := by
  induction m with
  | zero =>
      ext k
      exact Fin.elim0 k
  | succ m ih =>
      simp only [quadtreeToCoords, coordsToQuadtree]
      set p := quadtreeToCoords m (parentIndex j)
      set s := childSlot j
      have hr : (⟨(2 * p.1.val + s.val / 2) / 2, by omega⟩ : Fin (2 ^ m)) = p.1 := by
        apply Fin.ext
        dsimp only
        have hs := s.isLt
        omega
      have hc : (⟨(2 * p.2.val + s.val % 2) / 2, by omega⟩ : Fin (2 ^ m)) = p.2 := by
        apply Fin.ext
        dsimp only
        have hs := s.isLt
        omega
      have hs_eq :
          (⟨2 * ((2 * p.1.val + s.val / 2) % 2) + (2 * p.2.val + s.val % 2) % 2,
            by omega⟩ : Fin 4) = s := by
        apply Fin.ext
        dsimp only
        have hs := s.isLt
        omega
      rw [hr, hc, hs_eq]
      change childIndex (coordsToQuadtree m (quadtreeToCoords m (parentIndex j))) (childSlot j) = j
      rw [ih (parentIndex j), childIndex_parentIndex_childSlot]

/-- `quadtreeToCoords` is a left inverse to `coordsToQuadtree`. -/
theorem quadtreeToCoords_coordsToQuadtree (m : ℕ) (p : Fin (2 ^ m) × Fin (2 ^ m)) :
    quadtreeToCoords m (coordsToQuadtree m p) = p := by
  induction m with
  | zero =>
      rcases p with ⟨r, c⟩
      ext
      · have hr := r.isLt; omega
      · have hc := c.isLt; omega
  | succ m ih =>
      rcases p with ⟨r, c⟩
      simp only [coordsToQuadtree, quadtreeToCoords, parentIndex_childIndex, childSlot_childIndex,
        ih]
      ext <;> dsimp <;> omega

/-- Explicit bijection `TreeIndex 4 m ≃ Fin (2 ^ m) × Fin (2 ^ m)` identifying level-`m` quadtree
tokens with `2^m × 2^m` 2D grid coordinates (`v2_jcp.tex` Section 2.1.1, Figure 2). -/
def quadtreeToGrid2D (m : ℕ) : TreeIndex 4 m ≃ Fin (2 ^ m) × Fin (2 ^ m) where
  toFun := quadtreeToCoords m
  invFun := coordsToQuadtree m
  left_inv := coordsToQuadtree_quadtreeToCoords m
  right_inv := quadtreeToCoords_coordsToQuadtree m

/-- Refining a quadtree node `i` by child slot `s ∈ Fin 4` subdivides its 2D cell into the
corresponding `2 × 2` subcell. -/
theorem quadtreeToGrid2D_childIndex (m : ℕ) (i : TreeIndex 4 m) (s : Fin 4) :
    quadtreeToGrid2D (m + 1) (childIndex i s) =
      (⟨2 * (quadtreeToGrid2D m i).1.val + s.val / 2,
          by have hp := (quadtreeToGrid2D m i).1.isLt; omega⟩,
       ⟨2 * (quadtreeToGrid2D m i).2.val + s.val % 2,
          by have hp := (quadtreeToGrid2D m i).2.isLt; omega⟩) := by
  simp only [quadtreeToGrid2D, Equiv.coe_fn_mk, quadtreeToCoords, parentIndex_childIndex,
    childSlot_childIndex]

/-- **Dyadic block characterization of quadtree descendants**: for `m ≤ k`, a level-`k` token
`j` belongs to `descendantSet hmk i` if and only if its `2^k × 2^k` coordinates lie in the
`2^(k - m) × 2^(k - m)` dyadic sub-square indexed by `quadtreeToGrid2D m i`. -/
theorem quadtreeToGrid2D_descendantSet {m k : ℕ} (hmk : m ≤ k) (i : TreeIndex 4 m)
    (j : TreeIndex 4 k) :
    j ∈ descendantSet hmk i ↔
      (quadtreeToGrid2D k j).1.val / 2 ^ (k - m) = (quadtreeToGrid2D m i).1.val ∧
      (quadtreeToGrid2D k j).2.val / 2 ^ (k - m) = (quadtreeToGrid2D m i).2.val := by
  induction k, hmk using Nat.le_induction with
  | base =>
      simp only [Nat.sub_self, pow_zero, Nat.div_one, descendantSet_refl, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        exact (quadtreeToGrid2D m).injective (Prod.ext (Fin.ext h1) (Fin.ext h2))
  | succ k hmk ih =>
      rw [← childIndex_parentIndex_childSlot j]
      set j₀ := parentIndex j
      set s := childSlot j
      have hdesc :
          childIndex j₀ s ∈ descendantSet (Nat.le_succ_of_le hmk) i ↔
            j₀ ∈ descendantSet hmk i := by
        rw [mem_descendantSet_iff, mem_descendantSet_iff, ancestorAt_childIndex]
      rw [hdesc, ih j₀, quadtreeToGrid2D_childIndex]
      have hs := s.isLt
      have hpow : 2 ^ (k + 1 - m) = 2 ^ (k - m) * 2 := by
        rw [Nat.succ_sub hmk, pow_succ]
      have hdiv1 :
          (2 * (quadtreeToGrid2D k j₀).1.val + s.val / 2) / 2 ^ (k + 1 - m) =
            (quadtreeToGrid2D k j₀).1.val / 2 ^ (k - m) := by
        rw [hpow, mul_comm (2 ^ (k - m)) 2, ← Nat.div_div_eq_div_mul]
        congr 1
        omega
      have hdiv2 :
          (2 * (quadtreeToGrid2D k j₀).2.val + s.val % 2) / 2 ^ (k + 1 - m) =
            (quadtreeToGrid2D k j₀).2.val / 2 ^ (k - m) := by
        rw [hpow, mul_comm (2 ^ (k - m)) 2, ← Nat.div_div_eq_div_mul]
        congr 1
        omega
      rw [hdiv1, hdiv2]

end QuadtreeSpatialBijection

section WindowNeighborhoods

/-- Closed Chebyshev ball of radius `rad` around `p = (r, c)` on an `N × N` grid (a
`(2 * rad + 1) × (2 * rad + 1)` window, truncated at grid boundaries). -/
def gridWindowBall (N rad : ℕ) (p : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun q ↦
    q.1.val ≤ p.1.val + rad ∧ p.1.val ≤ q.1.val + rad ∧
    q.2.val ≤ p.2.val + rad ∧ p.2.val ≤ q.2.val + rad

/-- Punctured Chebyshev window neighborhood `𝒩(p)` around `p` on an `N × N` grid (excluding `p`,
so `gridWindowNeighbors N rad p ∪ {p} = gridWindowBall N rad p`). -/
def gridWindowNeighbors (N rad : ℕ) (p : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  (gridWindowBall N rad p).erase p

/-- Every grid token belongs to its own window ball. -/
@[simp]
theorem mem_gridWindowBall_self (N rad : ℕ) (p : Fin N × Fin N) :
    p ∈ gridWindowBall N rad p := by
  simp only [gridWindowBall, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Adjoining `p` to `gridWindowNeighbors N rad p` recovers `gridWindowBall N rad p`. -/
@[simp]
theorem gridWindowNeighbors_union_self (N rad : ℕ) (p : Fin N × Fin N) :
    gridWindowNeighbors N rad p ∪ {p} = gridWindowBall N rad p := by
  rw [gridWindowNeighbors, Finset.union_comm, Finset.singleton_union,
    Finset.insert_erase (mem_gridWindowBall_self N rad p)]

/-- The grid window ball relation is symmetric. -/
theorem gridWindowBall_symm (N rad : ℕ) (p q : Fin N × Fin N) :
    q ∈ gridWindowBall N rad p ↔ p ∈ gridWindowBall N rad q := by
  simp only [gridWindowBall, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- The punctured grid window neighbor relation is symmetric. -/
theorem gridWindowNeighbors_symm (N rad : ℕ) (p q : Fin N × Fin N) :
    q ∈ gridWindowNeighbors N rad p ↔ p ∈ gridWindowNeighbors N rad q := by
  simp only [gridWindowNeighbors, Finset.mem_erase, gridWindowBall_symm]
  tauto

/-- **Uniform window cardinality bound on 2D grids**: for any grid size `N` and window radius
`rad`, every window ball `gridWindowBall N rad p` contains at most `(2 * rad + 1) ^ 2` tokens. -/
theorem card_gridWindowBall_le (N rad : ℕ) (p : Fin N × Fin N) :
    (gridWindowBall N rad p).card ≤ (2 * rad + 1) ^ 2 := by
  let f : Fin N × Fin N → Fin (2 * rad + 1) × Fin (2 * rad + 1) := fun q ↦
    (⟨(q.1.val + rad - p.1.val) % (2 * rad + 1), Nat.mod_lt _ (by omega)⟩,
     ⟨(q.2.val + rad - p.2.val) % (2 * rad + 1), Nat.mod_lt _ (by omega)⟩)
  have hinj : Set.InjOn f (gridWindowBall N rad p) := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_coe, gridWindowBall, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq₁ hq₂
    have h1 : (q₁.1.val + rad - p.1.val) % (2 * rad + 1) =
        (q₂.1.val + rad - p.1.val) % (2 * rad + 1) :=
      congrArg (fun x ↦ x.1.val) heq
    have h2 : (q₁.2.val + rad - p.2.val) % (2 * rad + 1) =
        (q₂.2.val + rad - p.2.val) % (2 * rad + 1) :=
      congrArg (fun x ↦ x.2.val) heq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1 h2
    ext <;> omega
  have hle := Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [Fintype.card_prod, Fintype.card_fin, sq] using hle

/-- Closed `(2 * rad + 1) × (2 * rad + 1)` spatial window ball around a level-`m` quadtree token
`i ∈ ℐ^{(m)}`. -/
def quadtreeWindowBall (m rad : ℕ) (i : TreeIndex 4 m) : Finset (TreeIndex 4 m) :=
  (gridWindowBall (2 ^ m) rad (quadtreeToGrid2D m i)).map (quadtreeToGrid2D m).symm.toEmbedding

/-- Punctured spatial window neighborhood `𝒩^{(m)}(i)` around a level-`m` quadtree token
`i ∈ ℐ^{(m)}` (`v2_jcp.tex` Section 2.3.2, line 405). -/
def quadtreeWindowNeighbors (m rad : ℕ) (i : TreeIndex 4 m) : Finset (TreeIndex 4 m) :=
  (quadtreeWindowBall m rad i).erase i

/-- Every level-`m` quadtree token belongs to its own window ball. -/
@[simp]
theorem mem_quadtreeWindowBall_self (m rad : ℕ) (i : TreeIndex 4 m) :
    i ∈ quadtreeWindowBall m rad i := by
  simp [quadtreeWindowBall]

/-- Adjoining `i` to `quadtreeWindowNeighbors m rad i` recovers `quadtreeWindowBall m rad i`. -/
@[simp]
theorem quadtreeWindowNeighbors_union_self (m rad : ℕ) (i : TreeIndex 4 m) :
    quadtreeWindowNeighbors m rad i ∪ {i} = quadtreeWindowBall m rad i := by
  rw [quadtreeWindowNeighbors, Finset.union_comm, Finset.singleton_union,
    Finset.insert_erase (mem_quadtreeWindowBall_self m rad i)]

/-- The quadtree window ball relation is symmetric (`j ∈ ball i ↔ i ∈ ball j`). -/
theorem quadtreeWindowBall_symm (m rad : ℕ) (i j : TreeIndex 4 m) :
    j ∈ quadtreeWindowBall m rad i ↔ i ∈ quadtreeWindowBall m rad j := by
  simp only [quadtreeWindowBall, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨quadtreeToGrid2D m i, ?_, (quadtreeToGrid2D m).symm_apply_apply i⟩
    simpa [Equiv.apply_symm_apply, gridWindowBall_symm] using hq
  · rintro ⟨q, hq, rfl⟩
    refine ⟨quadtreeToGrid2D m j, ?_, (quadtreeToGrid2D m).symm_apply_apply j⟩
    simpa [Equiv.apply_symm_apply, gridWindowBall_symm] using hq

/-- The quadtree punctured window neighbor relation is symmetric
(`j ∈ 𝒩^{(m)}(i) ↔ i ∈ 𝒩^{(m)}(j)`). -/
theorem quadtreeWindowNeighbors_symm (m rad : ℕ) (i j : TreeIndex 4 m) :
    j ∈ quadtreeWindowNeighbors m rad i ↔ i ∈ quadtreeWindowNeighbors m rad j := by
  simp only [quadtreeWindowNeighbors, Finset.mem_erase, quadtreeWindowBall_symm]
  tauto

/-- **Uniform cardinality bound for quadtree window balls**:
`|(𝒩^{(m)}(i) ∪ {i})| ≤ (2 * rad + 1) ^ 2` for every level `m` and token `i ∈ ℐ^{(m)}`. -/
theorem card_quadtreeWindowBall_le (m rad : ℕ) (i : TreeIndex 4 m) :
    (quadtreeWindowBall m rad i).card ≤ (2 * rad + 1) ^ 2 := by
  rw [quadtreeWindowBall, Finset.card_map]
  exact card_gridWindowBall_le (2 ^ m) rad (quadtreeToGrid2D m i)

/-- **Cardinality bound for `3 × 3` quadtree windows (`rad = 1`, `v2_jcp.tex` Table 1)**:
every `3 × 3` window `𝒩^{(m)}(i) ∪ {i}` has cardinality at most `9`. -/
theorem card_quadtreeWindowBall_three_le (m : ℕ) (i : TreeIndex 4 m) :
    (quadtreeWindowBall m 1 i).card ≤ 9 := by
  simpa using card_quadtreeWindowBall_le m 1 i

/-- At the coarsest `2 × 2` quadtree level (`m = 1`, Figure 2), every `3 × 3` window ball
(`rad = 1`) covers the entire level `Finset.univ`. -/
theorem quadtreeWindowBall_one_eq_univ (i : TreeIndex 4 1) :
    quadtreeWindowBall 1 1 i = Finset.univ := by
  ext j
  simp only [quadtreeWindowBall, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_univ,
    iff_true]
  refine ⟨quadtreeToGrid2D 1 j, ?_, (quadtreeToGrid2D 1).symm_apply_apply j⟩
  simp only [gridWindowBall, Finset.mem_filter, Finset.mem_univ, true_and]
  have hi1 := (quadtreeToGrid2D 1 i).1.isLt
  have hi2 := (quadtreeToGrid2D 1 i).2.isLt
  have hj1 := (quadtreeToGrid2D 1 j).1.isLt
  have hj2 := (quadtreeToGrid2D 1 j).2.isLt
  omega

/-- At the coarsest `2 × 2` quadtree level (`m = 1`), adjoining `i` to
`quadtreeWindowNeighbors 1 1 i` yields all of `Finset.univ` (global all-to-all attention). -/
theorem quadtreeWindowNeighbors_union_self_one (i : TreeIndex 4 1) :
    quadtreeWindowNeighbors 1 1 i ∪ {i} = Finset.univ := by
  rw [quadtreeWindowNeighbors_union_self, quadtreeWindowBall_one_eq_univ]

/-- Non-overlapping `P × P` 2D patch partition equivalence
`(Fin n × Fin n) × (Fin P × Fin P) ≃ Fin (P * n) × Fin (P * n)` (`v2_jcp.tex` Section 2.4,
Table 1: patch size `P = 4`, padding `0`). -/
def patchIndexEquiv (P n : ℕ) : (Fin n × Fin n) × (Fin P × Fin P) ≃ Fin (P * n) × Fin (P * n) where
  toFun p :=
    (⟨P * p.1.1.val + p.2.1.val, by
        have hp := p.1.1.isLt; have hd := p.2.1.isLt; nlinarith⟩,
     ⟨P * p.1.2.val + p.2.2.val, by
        have hp := p.1.2.isLt; have hd := p.2.2.isLt; nlinarith⟩)
  invFun q :=
    have hP : 0 < P := Nat.pos_of_ne_zero fun h0 ↦ by
      have hlt := q.1.isLt
      simp [h0] at hlt
    ((⟨q.1.val / P, (Nat.div_lt_iff_lt_mul hP).mpr (by have := q.1.isLt; simp [mul_comm])⟩,
      ⟨q.2.val / P, (Nat.div_lt_iff_lt_mul hP).mpr (by have := q.2.isLt; simp [mul_comm])⟩),
     (⟨q.1.val % P, Nat.mod_lt _ hP⟩,
      ⟨q.2.val % P, Nat.mod_lt _ hP⟩))
  left_inv p := by
    rcases p with ⟨⟨r, c⟩, ⟨dr, dc⟩⟩
    have hP : 0 < P := by have := dr.isLt; omega
    have hdr := dr.isLt
    have hdc := dc.isLt
    ext
    · dsimp
      rw [Nat.mul_add_div hP, Nat.div_eq_of_lt hdr, add_zero]
    · dsimp
      rw [Nat.mul_add_div hP, Nat.div_eq_of_lt hdc, add_zero]
    · dsimp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hdr]
    · dsimp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hdc]
  right_inv q := by
    rcases q with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    ext
    · dsimp
      exact Nat.div_add_mod r P
    · dsimp
      exact Nat.div_add_mod c P

/-- Linear patch-embedding layer (`v2_jcp.tex` Section 2.4, line 637 & Table 1) mapping a
`(P * n) × (P * n)` input field with `C_in` channels to `n × n` tokens in `ℝ^{C_out}`. -/
def patchEmbed2D (P n C_in C_out : ℕ)
    (W : Matrix (Fin C_out) ((Fin P × Fin P) × Fin C_in) ℝ) (b : Fin C_out → ℝ)
    (u : Fin (P * n) × Fin (P * n) → Fin C_in → ℝ) :
    Fin n × Fin n → Fin C_out → ℝ :=
  fun idx ↦ Matrix.mulVec W (fun q ↦ u (patchIndexEquiv P n (idx, q.1)) q.2) + b

/-- 2D quadtree `HierarchyConfig` with `depth = depthPred + 1` levels, branching factor `4`,
levelwise channel schedule `channels`, and `(2 * rad + 1) × (2 * rad + 1)` spatial window
neighborhoods `quadtreeWindowNeighbors`. -/
def paperQuadtreeConfig (depthPred rad : ℕ)
    (channels : Fin (depthPred + 1) → ℕ) : HierarchyConfig where
  depthPred := depthPred
  branching := 4
  branching_pos := by decide
  channels := channels
  neighbors := fun l i ↦ quadtreeWindowNeighbors (l.val + 1) rad i

/-- Default HANO hyperparameter configuration from `v2_jcp.tex` Section 2.4 (lines 641--675,
Table 1): `5` levels (`depthPred = 4`), quadtree down-sampling ratio `4`, feature dimension `32`
at every level, and `3 × 3` attention windows (`rad = 1`). -/
def paperDefaultHanoConfig : HierarchyConfig :=
  paperQuadtreeConfig 4 1 (fun _ ↦ 32)

end WindowNeighborhoods

end Papers.arxiv_2210_10890
