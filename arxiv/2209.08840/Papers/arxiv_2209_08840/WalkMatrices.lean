module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Jokić and Piet Van Mieghem, "Number of paths in a graph",
   arXiv:2209.08840 (v1), https://arxiv.org/abs/2209.08840.
   Copyright (c) 2022 Ivan Jokić and Piet Van Mieghem, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Walk Matrices and Path Matrices

Formalization of Sections 2 and 2.1 of Ivan Jokić and Piet Van Mieghem,
*Number of paths in a graph* (`arXiv:2209.08840v1`).

## Main declarations

- **Vector and degree primitives**:
  `Papers.arxiv_2209_08840.allOnesVec`, `Papers.arxiv_2209_08840.allOnesVec_def`,
  `Papers.arxiv_2209_08840.allOnesVec_apply`, `Papers.arxiv_2209_08840.basisVec`,
  `Papers.arxiv_2209_08840.basisVec_def`, `Papers.arxiv_2209_08840.basisVec_apply`,
  `Papers.arxiv_2209_08840.degreeVec`, `Papers.arxiv_2209_08840.degreeVec_def`,
  `Papers.arxiv_2209_08840.degreeVec_apply`,
  `Papers.arxiv_2209_08840.degreeVec_eq_sum_adjMatrix`,
  `Papers.arxiv_2209_08840.degMatrix_eq_diagonal_degreeVec`,
  `Papers.arxiv_2209_08840.adjMatrix_mulVec_allOnesVec`,
  `Papers.arxiv_2209_08840.diagonal_adjMatrix_mulVec_allOnesVec`.
- **Walk-set matrices, counting filters, and adjacency powers**:
  `Papers.arxiv_2209_08840.walkSetMatrix`, `Papers.arxiv_2209_08840.walkSetMatrix_def`,
  `Papers.arxiv_2209_08840.walkSetMatrix_apply`,
  `Papers.arxiv_2209_08840.walkSetMatrix_union_of_disjoint`,
  `Papers.arxiv_2209_08840.walkSetMatrix_sdiff`,
  `Papers.arxiv_2209_08840.walkSetMatrix_sub`,
  `Papers.arxiv_2209_08840.walkSetMatrix_biUnion_of_pairwiseDisjoint`,
  `Papers.arxiv_2209_08840.walkSetMatrix_transpose`,
  `Papers.arxiv_2209_08840.walkCountMatrix`,
  `Papers.arxiv_2209_08840.walkCountMatrix_def`,
  `Papers.arxiv_2209_08840.walkCountMatrix_apply`,
  `Papers.arxiv_2209_08840.card_finsetWalkLength_eq_adjMatrix_pow`,
  `Papers.arxiv_2209_08840.walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow`,
  `Papers.arxiv_2209_08840.adjMatrix_pow_split`.
- **Path finsets and path matrices**:
  `Papers.arxiv_2209_08840.pathFinset`, `Papers.arxiv_2209_08840.pathFinset_def`,
  `Papers.arxiv_2209_08840.mem_pathFinset_iff`,
  `Papers.arxiv_2209_08840.mem_pathFinset_iff_getVert_inj`,
  `Papers.arxiv_2209_08840.pathFinset_subset_finsetWalkLength`,
  `Papers.arxiv_2209_08840.pathMatrix`, `Papers.arxiv_2209_08840.pathMatrix_def`,
  `Papers.arxiv_2209_08840.pathMatrix_apply`,
  `Papers.arxiv_2209_08840.pathMatrix_apply_eq_card`,
  `Papers.arxiv_2209_08840.pathMatrix_zero`,
  `Papers.arxiv_2209_08840.pathMatrix_transpose`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Sections 2 and 2.1:
- : `allOnesVec`, `basisVec`, `degreeVec`,
  `degreeVec_eq_sum_adjMatrix`, `degMatrix_eq_diagonal_degreeVec` (with Mathlib's
  `SimpleGraph.degMatrix`), `adjMatrix_mulVec_allOnesVec`,
  `diagonal_adjMatrix_mulVec_allOnesVec`.
- , : `walkSetMatrix`, `walkCountMatrix`,
  `card_finsetWalkLength_eq_adjMatrix_pow`,
  `walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow`.
- : `adjMatrix_pow_split`.
- , : `pathFinset`,
  `mem_pathFinset_iff_getVert_inj`, `pathFinset_subset_finsetWalkLength`, `pathMatrix`,
  `pathMatrix_apply_eq_card`, `pathMatrix_zero`, `pathMatrix_transpose`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### 1. Vector and Degree Primitives -/

section VectorAndDegree

/-- The all-ones vector of length `|V|` with entries in `R`. -/
@[expose] def allOnesVec (V R : Type*) [One R] : V → R :=
  Function.const V 1

/-- Definitional unfolding of `allOnesVec`. -/
theorem allOnesVec_def (V R : Type*) [One R] :
    allOnesVec V R = Function.const V 1 := rfl

/-- Entrywise evaluation of `allOnesVec`. -/
@[simp, grind =]
theorem allOnesVec_apply (V R : Type*) [One R] (v : V) :
    allOnesVec V R v = 1 := rfl

/-- The standard `i`-th coordinate basis vector on `V` with entries in `R`. -/
@[expose] def basisVec {V : Type*} (R : Type*) [DecidableEq V] [Zero R] [One R] (i : V) : V → R :=
  Pi.single i 1

/-- Definitional unfolding of `basisVec`. -/
theorem basisVec_def {V : Type*} (R : Type*) [DecidableEq V] [Zero R] [One R] (i : V) :
    basisVec R i = Pi.single i 1 := rfl

/-- Entrywise evaluation of `basisVec`. -/
@[simp, grind =]
theorem basisVec_apply {V : Type*} (R : Type*) [DecidableEq V] [Zero R] [One R] (i j : V) :
    basisVec R i j = if j = i then 1 else 0 := by
  simp [basisVec_def, Pi.single_apply]

/-- The degree vector of a finite simple graph `G` with entries cast into `R`. -/
def degreeVec {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableRel G.Adj]
    [NatCast R] : V → R :=
  fun v ↦ (G.degree v : R)

/-- Definitional unfolding of `degreeVec`. -/
theorem degreeVec_def {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableRel G.Adj]
    [NatCast R] :
    degreeVec G R = fun v ↦ (G.degree v : R) := by
  ext v
  simp only [degreeVec]

/-- Entrywise evaluation of `degreeVec`. -/
@[simp, grind =]
theorem degreeVec_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableRel G.Adj] [NatCast R] (v : V) :
    degreeVec G R v = (G.degree v : R) := by
  simp only [degreeVec]

/-- Each entry `degreeVec G R i` equals the row sum `∑ j : V, G.adjMatrix R i j`. -/
theorem degreeVec_eq_sum_adjMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableRel G.Adj] [AddCommMonoidWithOne R] (i : V) :
    degreeVec G R i = ∑ j : V, G.adjMatrix R i j := by
  rw [degreeVec_apply, G.degree_eq_sum_if_adj]
  rfl

/-- Mathlib's degree matrix `G.degMatrix R` equals `Matrix.diagonal (degreeVec G R)`. -/
theorem degMatrix_eq_diagonal_degreeVec {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] :
    G.degMatrix R = Matrix.diagonal (degreeVec G R) := by
  congr 1

/-- Multiplying the adjacency matrix `G.adjMatrix R` on the right by the all-ones vector
`allOnesVec V R` produces the degree vector `degreeVec G R`. -/
theorem adjMatrix_mulVec_allOnesVec {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableRel G.Adj] [NonAssocSemiring R] :
    G.adjMatrix R *ᵥ allOnesVec V R = degreeVec G R := by
  ext v
  simp [allOnesVec_def, degreeVec_apply]

/-- Taking the diagonal matrix of `G.adjMatrix R *ᵥ allOnesVec V R` recovers `G.degMatrix R`. -/
theorem diagonal_adjMatrix_mulVec_allOnesVec {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [NonAssocSemiring R] :
    Matrix.diagonal (G.adjMatrix R *ᵥ allOnesVec V R) = G.degMatrix R := by
  rw [adjMatrix_mulVec_allOnesVec, degMatrix_eq_diagonal_degreeVec]

end VectorAndDegree

/-! ### 2. Walk-Set Matrices, Walk Counting Filters, and Adjacency Powers -/

section WalkSetMatrices

/-- The matrix whose `(u, v)` entry is the cardinality of the walk finset `S u v` cast into `R`. -/
def walkSetMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [NatCast R]
    (S : ∀ u v : V, Finset (G.Walk u v)) : Matrix V V R :=
  Matrix.of fun u v ↦ ((S u v).card : R)

/-- Definitional unfolding of `walkSetMatrix`. -/
theorem walkSetMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [NatCast R]
    (S : ∀ u v : V, Finset (G.Walk u v)) :
    walkSetMatrix G R S = Matrix.of fun u v ↦ ((S u v).card : R) := by
  simp only [walkSetMatrix]

/-- Entrywise evaluation of `walkSetMatrix`. -/
@[simp, grind =]
theorem walkSetMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [NatCast R]
    (S : ∀ u v : V, Finset (G.Walk u v)) (u v : V) :
    walkSetMatrix G R S u v = ((S u v).card : R) := by
  simp only [walkSetMatrix, Matrix.of_apply]

/-- For entrywise disjoint walk-set families `S` and `T`, the walk-set matrix of the union
equals the sum of the individual walk-set matrices. -/
theorem walkSetMatrix_union_of_disjoint {V : Type*} (G : SimpleGraph V) (R : Type*)
    [DecidableEq V] [AddMonoidWithOne R] {S T : ∀ u v : V, Finset (G.Walk u v)}
    (hdisj : ∀ u v : V, Disjoint (S u v) (T u v)) :
    walkSetMatrix G R (fun u v ↦ S u v ∪ T u v) = walkSetMatrix G R S + walkSetMatrix G R T := by
  ext u v
  simp only [walkSetMatrix_apply, Matrix.add_apply]
  rw [Finset.card_union_of_disjoint (hdisj u v), Nat.cast_add]

/-- For arbitrary walk-set families `S` and `T` over a ring `R`, the walk-set matrix of
`S u v \ T u v` equals the walk-set matrix of `S` minus that of `S u v ∩ T u v`. -/
theorem walkSetMatrix_sdiff {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V] [Ring R]
    (S T : ∀ u v : V, Finset (G.Walk u v)) :
    walkSetMatrix G R (fun u v ↦ S u v \ T u v) =
      walkSetMatrix G R S - walkSetMatrix G R (fun u v ↦ S u v ∩ T u v) := by
  ext u v
  simp only [walkSetMatrix_apply, Matrix.sub_apply]
  rw [Finset.card_sdiff, Finset.inter_comm,
    Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]

/-- When `T u v ⊆ S u v` for all vertices `u` and `v`, the difference of the walk-set matrices
equals the walk-set matrix of the set difference `S u v \ T u v`. -/
theorem walkSetMatrix_sub {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V] [Ring R]
    {S T : ∀ u v : V, Finset (G.Walk u v)} (hsub : ∀ u v : V, T u v ⊆ S u v) :
    walkSetMatrix G R S - walkSetMatrix G R T = walkSetMatrix G R (fun u v ↦ S u v \ T u v) := by
  ext u v
  simp only [Matrix.sub_apply, walkSetMatrix_apply]
  rw [Finset.card_sdiff_of_subset (hsub u v), Nat.cast_sub (Finset.card_le_card (hsub u v))]

/-- For an indexed family of entrywise pairwise disjoint walk finsets over `s : Finset ι`, the
walk-set matrix of the `biUnion` equals the sum of the walk-set matrices. -/
theorem walkSetMatrix_biUnion_of_pairwiseDisjoint {V ι : Type*} (G : SimpleGraph V) (R : Type*)
    [DecidableEq V] [AddCommMonoidWithOne R] (s : Finset ι)
    (F : ι → ∀ u v : V, Finset (G.Walk u v))
    (hdisj : ∀ u v : V, (s : Set ι).PairwiseDisjoint (fun i ↦ F i u v)) :
    walkSetMatrix G R (fun u v ↦ s.biUnion (fun i ↦ F i u v)) =
      ∑ i ∈ s, walkSetMatrix G R (F i) := by
  ext u v
  simp only [walkSetMatrix_apply, Matrix.sum_apply]
  rw [Finset.card_biUnion (hdisj u v), Nat.cast_sum]

/-- Transposing a walk-set matrix corresponds to mapping every walk finset via `Walk.reverse`. -/
theorem walkSetMatrix_transpose {V : Type*} (G : SimpleGraph V) (R : Type*) [NatCast R]
    (S : ∀ u v : V, Finset (G.Walk u v)) :
    (walkSetMatrix G R S)ᵀ =
      walkSetMatrix G R (fun u v ↦ (S v u).map ⟨Walk.reverse, Walk.reverse_injective⟩) := by
  ext u v
  simp [walkSetMatrix_apply, Finset.card_map]

/-- The matrix counting length-`k` walks satisfying a predicate `P` between each pair of
vertices in a finite simple graph `G`. -/
noncomputable def walkCountMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ)
    (P : ∀ {u v : V}, G.Walk u v → Prop) : Matrix V V R := by
  classical
  exact walkSetMatrix G R fun u v ↦ (G.finsetWalkLength k u v).filter fun w ↦ P w

/-- Definitional unfolding of `walkCountMatrix`. -/
theorem walkCountMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ)
    (P : ∀ {u v : V}, G.Walk u v → Prop) [∀ u v, DecidablePred (P (u := u) (v := v))] :
    walkCountMatrix G R k P =
      walkSetMatrix G R fun u v ↦ (G.finsetWalkLength k u v).filter fun w ↦ P w := by
  classical
  simp only [walkCountMatrix]

/-- Entrywise evaluation of `walkCountMatrix`. -/
@[simp, grind =]
theorem walkCountMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ)
    (P : ∀ {u v : V}, G.Walk u v → Prop) (u v : V) [DecidablePred (P (u := u) (v := v))] :
    walkCountMatrix G R k P u v =
      (((G.finsetWalkLength k u v).filter fun w ↦ P w).card : R) := by
  classical
  simp only [walkCountMatrix, walkSetMatrix_apply]
  congr!

/-- Each entry `(i, j)` of `G.adjMatrix R ^ k` equals the cardinality of
`G.finsetWalkLength k i j` cast into `R`. -/
theorem card_finsetWalkLength_eq_adjMatrix_pow {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) (i j : V) :
    ((G.finsetWalkLength k i j).card : R) = (G.adjMatrix R ^ k) i j := by
  rw [adjMatrix_pow_apply_eq_card_walk, card_set_walk_length_eq]

/-- The walk-set matrix of all walks of length `k` equals `G.adjMatrix R ^ k`. -/
theorem walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    walkSetMatrix G R (G.finsetWalkLength k) = G.adjMatrix R ^ k := by
  ext i j
  rw [walkSetMatrix_apply, card_finsetWalkLength_eq_adjMatrix_pow]

/-- Splitting the `k`-th power of the adjacency matrix at any `p ≤ k` into sub-walk matrix
products `A ^ (k - p) * A ^ p` and `A ^ p * A ^ (k - p)`. -/
theorem adjMatrix_pow_split {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Semiring R] {k p : ℕ} (hp : p ≤ k) :
    G.adjMatrix R ^ k = G.adjMatrix R ^ (k - p) * G.adjMatrix R ^ p ∧
      G.adjMatrix R ^ k = G.adjMatrix R ^ p * G.adjMatrix R ^ (k - p) := by
  refine ⟨?_, ?_⟩
  · rw [← pow_add, Nat.sub_add_cancel hp]
  · rw [← pow_add, Nat.add_sub_cancel' hp]

end WalkSetMatrices

/-! ### 3. Path Finsets and the Path Matrix -/

section PathMatrices

/-- The finset of simple paths of length `k` from `u` to `v` in a finite simple graph `G`. -/
def pathFinset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (u v : V) : Finset (G.Walk u v) :=
  {w ∈ G.finsetWalkLength k u v | w.IsPath}

/-- Definitional unfolding of `pathFinset`. -/
theorem pathFinset_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    pathFinset G k u v = {w ∈ G.finsetWalkLength k u v | w.IsPath} := by
  simp only [pathFinset]

/-- Membership characterization for `pathFinset`. -/
@[simp, grind =]
theorem mem_pathFinset_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {u v : V} {w : G.Walk u v} :
    w ∈ pathFinset G k u v ↔ w.IsPath ∧ w.length = k := by
  simp [pathFinset_def, mem_finsetWalkLength_iff, and_comm]

/-- Vertex-sequence injectivity characterization of `pathFinset`: a walk `w` belongs to
`pathFinset G k u v` if and only if `w.length = k` and `i ↦ w.getVert i` is injective on
`Fin (k + 1)`. -/
theorem mem_pathFinset_iff_getVert_inj {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {u v : V} {w : G.Walk u v} :
    w ∈ pathFinset G k u v ↔
      w.length = k ∧ Function.Injective fun i : Fin (k + 1) ↦ w.getVert i := by
  rw [mem_pathFinset_iff, and_comm]
  refine and_congr_right fun hlen ↦ ?_
  rw [Walk.isPath_iff_injective_get_support]
  refine ⟨fun hinj i j hij ↦ ?_, fun hinj i j hij ↦ ?_⟩
  · have hi : i.1 < w.support.length := by rw [Walk.length_support, hlen]; exact i.2
    have hj : j.1 < w.support.length := by rw [Walk.length_support, hlen]; exact j.2
    have hget : w.support.get ⟨i.1, hi⟩ = w.support.get ⟨j.1, hj⟩ := by
      simp only [List.get_eq_getElem]
      rw [← Walk.getVert_eq_support_getElem w (by omega),
        ← Walk.getVert_eq_support_getElem w (by omega)]
      exact hij
    have heq : (⟨i.1, hi⟩ : Fin w.support.length) = ⟨j.1, hj⟩ := hinj hget
    exact Fin.ext (Fin.mk.inj heq)
  · have hi : i.1 < k + 1 := by rw [← hlen, ← Walk.length_support]; exact i.2
    have hj : j.1 < k + 1 := by rw [← hlen, ← Walk.length_support]; exact j.2
    have hget :
        w.getVert ((⟨i.1, hi⟩ : Fin (k + 1)) : ℕ) =
          w.getVert ((⟨j.1, hj⟩ : Fin (k + 1)) : ℕ) := by
      rw [Walk.getVert_eq_support_getElem w (by omega),
        Walk.getVert_eq_support_getElem w (by omega)]
      simpa only [List.get_eq_getElem] using hij
    have heq : (⟨i.1, hi⟩ : Fin (k + 1)) = ⟨j.1, hj⟩ := hinj hget
    exact Fin.ext (Fin.mk.inj heq)

/-- Every simple path of length `k` from `u` to `v` is a walk of length `k` from `u` to `v`. -/
theorem pathFinset_subset_finsetWalkLength {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    pathFinset G k u v ⊆ G.finsetWalkLength k u v := by
  rw [pathFinset_def]
  exact Finset.filter_subset _ _

/-- The path matrix of length `k` over `R`, whose `(u, v)` entry counts the simple paths of
length `k` from `u` to `v`. -/
def pathMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NatCast R] (k : ℕ) : Matrix V V R :=
  walkSetMatrix G R (pathFinset G k)

/-- Definitional unfolding of `pathMatrix`. -/
theorem pathMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NatCast R] (k : ℕ) :
    pathMatrix G R k = walkSetMatrix G R (pathFinset G k) := by
  simp only [pathMatrix]

/-- Entrywise evaluation of `pathMatrix`. -/
@[simp, grind =]
theorem pathMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NatCast R] (k : ℕ) (u v : V) :
    pathMatrix G R k u v = ((pathFinset G k u v).card : R) := by
  rw [pathMatrix_def, walkSetMatrix_apply]

/-- Entrywise cardinality formula for `pathMatrix` in terms of `Fintype.card`. -/
theorem pathMatrix_apply_eq_card {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ) (u v : V) :
    pathMatrix G R k u v = (Fintype.card {w : G.Walk u v | w.IsPath ∧ w.length = k} : R) := by
  rw [pathMatrix_apply]
  congr 1
  exact (Fintype.card_ofFinset (pathFinset G k u v) fun w ↦ mem_pathFinset_iff G).symm

/-- The length-`0` path matrix equals the identity matrix. -/
@[simp]
theorem pathMatrix_zero {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [AddMonoidWithOne R] :
    pathMatrix G R 0 = 1 := by
  ext u v
  rw [pathMatrix_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    have hset : pathFinset G 0 u u = {Walk.nil} := by
      ext w
      simp [Walk.length_eq_zero_iff]
    simp [hset]
  · have hset : pathFinset G 0 u v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_pathFinset_iff] at hw
      exact huv (Walk.eq_of_length_eq_zero hw.2)
    simp [hset, huv]

/-- For every length `k`, the path matrix `pathMatrix G R k` is symmetric. -/
@[simp]
theorem pathMatrix_transpose {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ) :
    (pathMatrix G R k)ᵀ = pathMatrix G R k := by
  rw [pathMatrix_def, walkSetMatrix_transpose]
  congr 1
  ext u v w
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_pathFinset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w', ⟨hp, hl⟩, rfl⟩
    exact ⟨hp.reverse, by simpa using hl⟩
  · intro ⟨hp, hl⟩
    refine ⟨w.reverse, ⟨hp.reverse, by simpa using hl⟩, Walk.reverse_reverse w⟩

end PathMatrices

end Papers.arxiv_2209_08840
