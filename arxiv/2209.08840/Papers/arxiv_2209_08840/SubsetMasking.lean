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

public import Papers.arxiv_2209_08840.WalkMatrices

/-!
# Vertex-Subset Masking and Induced-Walk Bridge

Formalization of the vertex-subset masking primitives and induced-walk adjacency power bridge used
in Sections 4 and 5 of Ivan Jokić and Piet Van Mieghem, *Number of paths in a graph*
(`arXiv:2209.08840v1`).

## Main declarations

- **Vertex-subset indicator vectors**:
  `Papers.arxiv_2209_08840.subsetMaskVec`, `Papers.arxiv_2209_08840.subsetMaskVec_def`,
  `Papers.arxiv_2209_08840.subsetMaskVec_apply`, `Papers.arxiv_2209_08840.subsetMaskVec_univ`,
  `Papers.arxiv_2209_08840.subsetMaskVec_singleton`,
  `Papers.arxiv_2209_08840.subsetMaskVec_sdiff`,
  `Papers.arxiv_2209_08840.subsetMaskVec_compl_singleton`,
  `Papers.arxiv_2209_08840.subsetMaskVec_eq_sum_basisVec`.
- **Vertex-subset masked adjacency matrices**:
  `Papers.arxiv_2209_08840.inducedAdjMatrix`,
  `Papers.arxiv_2209_08840.inducedAdjMatrix_def`,
  `Papers.arxiv_2209_08840.inducedAdjMatrix_apply`,
  `Papers.arxiv_2209_08840.inducedAdjMatrix_eq_diagonal_mul`,
  `Papers.arxiv_2209_08840.inducedAdjMatrix_eq_zero_of_card_le_one`,
  `Papers.arxiv_2209_08840.inducedAdjMatrix_pow_eq_zero_of_card_le_one`.
- **Subset-restricted walk finsets and walk-set matrices**:
  `Papers.arxiv_2209_08840.subsetWalkFinset`,
  `Papers.arxiv_2209_08840.subsetWalkFinset_def`,
  `Papers.arxiv_2209_08840.mem_subsetWalkFinset_iff`,
  `Papers.arxiv_2209_08840.walkSetMatrix_subsetWalkFinset_zero`,
  `Papers.arxiv_2209_08840.walkSetMatrix_subsetWalkFinset_eq_pow`,
  `Papers.arxiv_2209_08840.walkSetMatrix_subsetWalkFinset_transpose`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Sections 4 and 5:
- Section 4 and Section 5:
  `subsetMaskVec`, `inducedAdjMatrix`, `subsetWalkFinset`,
  `walkSetMatrix_subsetWalkFinset_zero`, `walkSetMatrix_subsetWalkFinset_eq_pow`,
  `walkSetMatrix_subsetWalkFinset_transpose`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### 1. Vertex-Subset Indicator Vectors -/

section SubsetMaskVec

/-- The `{0, 1}`-valued indicator vector on `V` supported on a vertex finset `S`. -/
def subsetMaskVec {V : Type*} (S : Finset V) (R : Type*) [DecidableEq V] [Zero R] [One R] :
    V → R :=
  fun v ↦ if v ∈ S then 1 else 0

/-- Definitional unfolding of `subsetMaskVec`. -/
theorem subsetMaskVec_def {V : Type*} (S : Finset V) (R : Type*) [DecidableEq V] [Zero R]
    [One R] :
    subsetMaskVec S R = fun v ↦ if v ∈ S then 1 else 0 := by
  ext v
  simp only [subsetMaskVec]

/-- Entrywise evaluation of `subsetMaskVec`. -/
@[simp, grind =]
theorem subsetMaskVec_apply {V : Type*} (S : Finset V) (R : Type*) [DecidableEq V] [Zero R]
    [One R] (v : V) :
    subsetMaskVec S R v = if v ∈ S then 1 else 0 := by
  simp only [subsetMaskVec]

/-- On `Finset.univ`, `subsetMaskVec` equals `allOnesVec`. -/
theorem subsetMaskVec_univ {V : Type*} (R : Type*) [Fintype V] [DecidableEq V] [Zero R]
    [One R] :
    subsetMaskVec (Finset.univ : Finset V) R = allOnesVec V R := by
  ext v
  simp [subsetMaskVec_apply, allOnesVec_apply]

/-- On a singleton `{m}`, `subsetMaskVec` equals `basisVec`. -/
theorem subsetMaskVec_singleton {V : Type*} (R : Type*) [DecidableEq V] [Zero R] [One R]
    (m : V) :
    subsetMaskVec ({m} : Finset V) R = basisVec R m := by
  ext v
  simp [subsetMaskVec_apply, basisVec_apply]

/-- When `J ⊆ S`, the mask vector of `S \ J` equals `subsetMaskVec S R - subsetMaskVec J R`. -/
theorem subsetMaskVec_sdiff {V : Type*} (R : Type*) [DecidableEq V] [AddGroupWithOne R]
    {S J : Finset V} (hJS : J ⊆ S) :
    subsetMaskVec (S \ J) R = subsetMaskVec S R - subsetMaskVec J R := by
  ext v
  simp only [Pi.sub_apply, subsetMaskVec_apply, Finset.mem_sdiff]
  by_cases hvS : v ∈ S <;> by_cases hvJ : v ∈ J
  · simp [hvS, hvJ]
  · simp [hvS, hvJ]
  · exact absurd (hJS hvJ) hvS
  · simp [hvS, hvJ]

/-- The mask vector of `{m}ᶜ` equals `allOnesVec V R - basisVec R m`. -/
theorem subsetMaskVec_compl_singleton {V : Type*} (R : Type*) [Fintype V] [DecidableEq V]
    [AddGroupWithOne R] (m : V) :
    subsetMaskVec ({m}ᶜ : Finset V) R = allOnesVec V R - basisVec R m := by
  rw [Finset.compl_eq_univ_sdiff, subsetMaskVec_sdiff R (Finset.subset_univ {m}),
    subsetMaskVec_univ, subsetMaskVec_singleton]

/-- Every subset mask vector decomposes as the sum of coordinate basis vectors over `S`. -/
theorem subsetMaskVec_eq_sum_basisVec {V : Type*} (S : Finset V) (R : Type*) [DecidableEq V]
    [AddCommMonoidWithOne R] :
    subsetMaskVec S R = ∑ v ∈ S, basisVec R v := by
  ext x
  simp only [subsetMaskVec_apply, Finset.sum_apply, basisVec_apply]
  by_cases hx : x ∈ S <;> simp [Finset.sum_ite_eq, hx]

end SubsetMaskVec

/-! ### 2. Vertex-Subset Masked Adjacency Matrices -/

section InducedAdjMatrix

/-- The adjacency matrix of `G` masked to vertices in `S`. -/
def inducedAdjMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (S : Finset V) : Matrix V V R :=
  Matrix.vecMulVec (subsetMaskVec S R) (subsetMaskVec S R) ⊙ G.adjMatrix R

/-- Definitional unfolding of `inducedAdjMatrix`. -/
theorem inducedAdjMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (S : Finset V) :
    inducedAdjMatrix G R S =
      Matrix.vecMulVec (subsetMaskVec S R) (subsetMaskVec S R) ⊙ G.adjMatrix R := by
  simp only [inducedAdjMatrix]

/-- Entrywise evaluation of `inducedAdjMatrix`. -/
@[simp, grind =]
theorem inducedAdjMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (S : Finset V) (u v : V) :
    inducedAdjMatrix G R S u v = if u ∈ S ∧ v ∈ S ∧ G.Adj u v then 1 else 0 := by
  simp only [inducedAdjMatrix_def, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
    subsetMaskVec_apply, adjMatrix_apply]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hadj : G.Adj u v <;>
    simp [hu, hv, hadj]

/-- The masked adjacency matrix `inducedAdjMatrix G R S` equals left and right multiplication
of `G.adjMatrix R` by `Matrix.diagonal (subsetMaskVec S R)`. -/
theorem inducedAdjMatrix_eq_diagonal_mul {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NonAssocSemiring R] (S : Finset V) :
    inducedAdjMatrix G R S =
      Matrix.diagonal (subsetMaskVec S R) * G.adjMatrix R *
        Matrix.diagonal (subsetMaskVec S R) := by
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, inducedAdjMatrix_apply, subsetMaskVec_apply,
    adjMatrix_apply]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hadj : G.Adj u v <;>
    simp [hu, hv, hadj]

/-- When `S` has at most one vertex, `inducedAdjMatrix G R S` is zero because `G` is loopless. -/
theorem inducedAdjMatrix_eq_zero_of_card_le_one {V : Type*} (G : SimpleGraph V) (R : Type*)
    [DecidableEq V] [DecidableRel G.Adj] [MulZeroOneClass R] {S : Finset V} (hS : S.card ≤ 1) :
    inducedAdjMatrix G R S = 0 := by
  ext u v
  rw [inducedAdjMatrix_apply, Matrix.zero_apply]
  split_ifs with h
  · exact absurd (Finset.card_le_one.mp hS u h.1 v h.2.1) h.2.2.ne
  · rfl

/-- When `1 ≤ k` and `S.card ≤ 1`, `inducedAdjMatrix G R S ^ k = 0`. -/
theorem inducedAdjMatrix_pow_eq_zero_of_card_le_one {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hk : 1 ≤ k)
    {S : Finset V} (hS : S.card ≤ 1) :
    inducedAdjMatrix G R S ^ k = 0 := by
  rw [inducedAdjMatrix_eq_zero_of_card_le_one G R hS, zero_pow (by omega)]

end InducedAdjMatrix

/-! ### 3. Subset-Restricted Walk Finsets and Adjacency Powers -/

section SubsetWalkFinset

/-- The finset of length-`k` walks from `u` to `v` whose support is contained in `S`. -/
def subsetWalkFinset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (S : Finset V) (u v : V) : Finset (G.Walk u v) :=
  {w ∈ G.finsetWalkLength k u v | ∀ x ∈ w.support, x ∈ S}

/-- Definitional unfolding of `subsetWalkFinset`. -/
theorem subsetWalkFinset_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (S : Finset V) (u v : V) :
    subsetWalkFinset G k S u v =
      {w ∈ G.finsetWalkLength k u v | ∀ x ∈ w.support, x ∈ S} := by
  simp only [subsetWalkFinset]

/-- Membership characterization for `subsetWalkFinset`. -/
@[simp, grind =]
theorem mem_subsetWalkFinset_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {S : Finset V} {u v : V} {w : G.Walk u v} :
    w ∈ subsetWalkFinset G k S u v ↔ w.length = k ∧ ∀ x ∈ w.support, x ∈ S := by
  simp [subsetWalkFinset_def, mem_finsetWalkLength_iff]

/-- For length `0`, the walk-set matrix of `subsetWalkFinset G 0 S` is the diagonal matrix with
entries `subsetMaskVec S R`. -/
theorem walkSetMatrix_subsetWalkFinset_zero {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] (S : Finset V) :
    walkSetMatrix G R (subsetWalkFinset G 0 S) = Matrix.diagonal (subsetMaskVec S R) := by
  ext u v
  rw [walkSetMatrix_apply, Matrix.diagonal_apply, subsetMaskVec_apply]
  by_cases huv : u = v
  · subst huv
    by_cases hu : u ∈ S
    · have hset : subsetWalkFinset G 0 S u u = {Walk.nil} := by
        ext w
        cases w <;> simp [hu]
      simp [hset, hu]
    · have hset : subsetWalkFinset G 0 S u u = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
          hu ((mem_subsetWalkFinset_iff G).mp hw |>.2 u w.start_mem_support)
      simp [hset, hu]
  · have hset : subsetWalkFinset G 0 S u v = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        huv (Walk.eq_of_length_eq_zero ((mem_subsetWalkFinset_iff G).mp hw).1)
    simp [hset, huv]

private lemma card_subsetWalkFinset_succ {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (S : Finset V) (u v : V) :
    (subsetWalkFinset G (k + 1) S u v).card =
      if u ∈ S then ∑ z ∈ G.neighborFinset u, (subsetWalkFinset G k S z v).card else 0 := by
  by_cases hu : u ∈ S
  · simp only [hu, ↓reduceIte]
    let T : Finset (Σ z : V, G.Walk z v) :=
      (G.neighborFinset u).sigma fun z ↦ subsetWalkFinset G k S z v
    have hcardT : T.card = ∑ z ∈ G.neighborFinset u, (subsetWalkFinset G k S z v).card :=
      Finset.card_sigma ..
    rw [← hcardT]
    refine (Finset.card_bij
      (fun t ht ↦ Walk.cons ((G.mem_neighborFinset u t.1).mp (Finset.mem_sigma.mp ht).1) t.2)
      ?_ ?_ ?_).symm
    · rintro ⟨z, w'⟩ ht
      simp only [Finset.mem_sigma, mem_neighborFinset, mem_subsetWalkFinset_iff] at ht
      rw [mem_subsetWalkFinset_iff]
      refine ⟨by simp [ht.2.1], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp (Walk.support_cons _ w' ▸ hx) with rfl | hx'
      · exact hu
      · exact ht.2.2 x hx'
    · rintro ⟨z₁, w₁⟩ _ ⟨z₂, w₂⟩ _ hcons
      simp only [Walk.cons.injEq] at hcons
      rcases hcons with ⟨rfl, hheq⟩
      rw [heq_iff_eq.mp hheq]
    · intro w hw
      rw [mem_subsetWalkFinset_iff] at hw
      cases w with
      | nil => simp at hw
      | cons hadj w' =>
        refine ⟨⟨_, w'⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, mem_neighborFinset, mem_subsetWalkFinset_iff]
        exact ⟨hadj, by simpa using hw.1, fun x hx ↦ hw.2 x (by simp [hx])⟩
  · simp only [hu, ↓reduceIte]
    have hset : subsetWalkFinset G (k + 1) S u v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact hu ((mem_subsetWalkFinset_iff G).mp hw |>.2 u w.start_mem_support)
    simp [hset]

private lemma walkSetMatrix_subsetWalkFinset_succ {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) (S : Finset V) :
    walkSetMatrix G R (subsetWalkFinset G (k + 1) S) =
      inducedAdjMatrix G R S * walkSetMatrix G R (subsetWalkFinset G k S) := by
  ext u v
  rw [walkSetMatrix_apply, card_subsetWalkFinset_succ, Matrix.mul_apply]
  have hterm (z : V) :
      inducedAdjMatrix G R S u z * walkSetMatrix G R (subsetWalkFinset G k S) z v =
        if u ∈ S ∧ G.Adj u z then ((subsetWalkFinset G k S z v).card : R) else 0 := by
    rw [inducedAdjMatrix_apply, walkSetMatrix_apply]
    by_cases hz : z ∈ S
    · by_cases hu : u ∈ S <;> by_cases hadj : G.Adj u z <;> simp [hu, hz, hadj]
    · have hempty : subsetWalkFinset G k S z v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact hz ((mem_subsetWalkFinset_iff G).mp hw |>.2 z w.start_mem_support)
      simp [hempty]
  simp_rw [hterm]
  by_cases hu : u ∈ S
  · simp only [hu, true_and, ↓reduceIte, Nat.cast_sum]
    rw [← Finset.sum_filter (p := fun z ↦ G.Adj u z)]
    have hfilt : Finset.univ.filter (fun z ↦ G.Adj u z) = G.neighborFinset u := by
      ext z
      simp [mem_neighborFinset]
    rw [hfilt]
  · simp [hu]

/-- For every `k ≥ 1`, the walk-set matrix of walks of length `k` supported on `S` equals the
`k`-th power of `inducedAdjMatrix G R S`. -/
theorem walkSetMatrix_subsetWalkFinset_eq_pow {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hk : 1 ≤ k)
    (S : Finset V) :
    walkSetMatrix G R (subsetWalkFinset G k S) = inducedAdjMatrix G R S ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [walkSetMatrix_subsetWalkFinset_succ, walkSetMatrix_subsetWalkFinset_zero, pow_one]
    ext u v
    rw [Matrix.mul_diagonal, inducedAdjMatrix_apply, subsetMaskVec_apply]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hadj : G.Adj u v <;>
      simp [hu, hv, hadj]
  | succ k _ ih => rw [walkSetMatrix_subsetWalkFinset_succ, ih, pow_succ']

/-- For every length `k` and vertex subset `S`, `walkSetMatrix G R (subsetWalkFinset G k S)` is
symmetric. -/
@[simp]
theorem walkSetMatrix_subsetWalkFinset_transpose {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ) (S : Finset V) :
    (walkSetMatrix G R (subsetWalkFinset G k S))ᵀ =
      walkSetMatrix G R (subsetWalkFinset G k S) := by
  rw [walkSetMatrix_transpose]
  congr 1
  ext u v w
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_subsetWalkFinset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w', ⟨hl, hs⟩, rfl⟩
    exact ⟨by simpa using hl, fun x hx ↦ hs x (List.mem_reverse.mp (Walk.support_reverse w' ▸ hx))⟩
  · intro ⟨hl, hs⟩
    refine ⟨w.reverse, ⟨by simpa using hl, fun x hx ↦ ?_⟩, Walk.reverse_reverse w⟩
    exact hs x (List.mem_reverse.mp (Walk.support_reverse w ▸ hx))

end SubsetWalkFinset

end Papers.arxiv_2209_08840
