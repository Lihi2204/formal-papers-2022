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

public import Papers.arxiv_2209_08840.SubsetMasking

/-!
# Single-Visit Walks and Labeled-Sequence Path Matrix Formulas

Formalization of Sections 4 and 4.1 of Ivan Jokić and Piet Van Mieghem,
*Number of paths in a graph* (`arXiv:2209.08840v1`).

## Main declarations

- **Single-visit walk sets and matrix decomposition (Section 4)**:
  `Papers.arxiv_2209_08840.singleVisitWalkFinset`,
  `Papers.arxiv_2209_08840.singleVisitWalkFinset_def`,
  `Papers.arxiv_2209_08840.mem_singleVisitWalkFinset_iff`,
  `Papers.arxiv_2209_08840.singleVisitWalkMatrix`,
  `Papers.arxiv_2209_08840.singleVisitWalkMatrix_def`,
  `Papers.arxiv_2209_08840.singleVisitWalkMatrix_apply`,
  `Papers.arxiv_2209_08840.outEdgeMatrix`,
  `Papers.arxiv_2209_08840.outEdgeMatrix_def`,
  `Papers.arxiv_2209_08840.outEdgeMatrix_apply`,
  `Papers.arxiv_2209_08840.inEdgeMatrix`,
  `Papers.arxiv_2209_08840.inEdgeMatrix_def`,
  `Papers.arxiv_2209_08840.inEdgeMatrix_apply`,
  `Papers.arxiv_2209_08840.avoidAdjMatrix`,
  `Papers.arxiv_2209_08840.avoidAdjMatrix_def`,
  `Papers.arxiv_2209_08840.avoidAdjMatrix_apply`,
  `Papers.arxiv_2209_08840.avoidAdjMatrix_eq_vecMulVec`,
  `Papers.arxiv_2209_08840.inEdgeMatrix_mul_avoidAdjMatrix_pow_eq_zero`,
  `Papers.arxiv_2209_08840.avoidAdjMatrix_pow_mul_outEdgeMatrix_eq_zero`,
  `Papers.arxiv_2209_08840.singleVisitWalkMatrix_eq`.
- **Path characterization and labeled-sequence path formula (Section 4.1)**:
  `Papers.arxiv_2209_08840.mem_pathFinset_iff_exists_singleVisit`,
  `Papers.arxiv_2209_08840.seqEdgeProd`,
  `Papers.arxiv_2209_08840.seqEdgeProd_def`,
  `Papers.arxiv_2209_08840.seqEdgeProd_apply`,
  `Papers.arxiv_2209_08840.pathMatrix_eq_sum_embedding_seqEdgeProd`,
  `Papers.arxiv_2209_08840.adjMatrix_pow_eq_sum_seqEdgeProd`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Sections 4 and 4.1:
- Section 4:
  `singleVisitWalkFinset`, `singleVisitWalkMatrix`, `outEdgeMatrix`, `inEdgeMatrix`,
  `avoidAdjMatrix`, `avoidAdjMatrix_eq_vecMulVec`,
  `inEdgeMatrix_mul_avoidAdjMatrix_pow_eq_zero`,
  `avoidAdjMatrix_pow_mul_outEdgeMatrix_eq_zero`, and the repaired formula
  `singleVisitWalkMatrix_eq` (verified on `pathGraph 3` in `ErrataCounterexamples.lean`).
- Section 4.1:
  (`mem_pathFinset_iff_exists_singleVisit`); ,
   (`seqEdgeProd`, `pathMatrix_eq_sum_embedding_seqEdgeProd`,
  `adjMatrix_pow_eq_sum_seqEdgeProd`, with counterexample verified on `pathGraph 3` in
  `ErrataCounterexamples.lean`).

## Formalization Notes

- Section 4: the middle term omits the outgoing factor
  `(e_i u^T) ∘ A` and uses exponent `k - m` instead of `k - m - 1` (vanishing for
  `1 ≤ m < k`), while the third term writes `(e_i u^T) ∘ A` for `(u e_i^T) ∘ A` (vanishing for
  `k ≥ 2`). Both are verified on `pathGraph 3` (`k = 2`) in `ErrataCounterexamples.lean`, and
  `singleVisitWalkMatrix_eq` repairs `1 ≤ k`.
- Section 4.1: the unguarded sum over all
  `(i₀, ..., iₖ) ∈ {1, ..., N}^{k+1}` equals `A^k` rather than `P_k` for `1 ≤ k`
  (`adjMatrix_pow_eq_sum_seqEdgeProd`, verified on `pathGraph 3` at `k = 2` in
  `ErrataCounterexamples.lean`).
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### 1. Walks Traversing a Node Exactly Once (Section 4) -/

section SingleVisitWalks

/-- The finset of length-`k` walks from `u` to `v` that visit vertex `m` exactly once. -/
def singleVisitWalkFinset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (m u v : V) : Finset (G.Walk u v) :=
  {w ∈ G.finsetWalkLength k u v | w.support.count m = 1}

/-- Definitional unfolding of `singleVisitWalkFinset`. -/
theorem singleVisitWalkFinset_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (m u v : V) :
    singleVisitWalkFinset G k m u v =
      {w ∈ G.finsetWalkLength k u v | w.support.count m = 1} := by
  simp only [singleVisitWalkFinset]

/-- Membership characterization for `singleVisitWalkFinset`. -/
@[simp, grind =]
theorem mem_singleVisitWalkFinset_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {m u v : V} {w : G.Walk u v} :
    w ∈ singleVisitWalkFinset G k m u v ↔ w.length = k ∧ w.support.count m = 1 := by
  simp [singleVisitWalkFinset_def, mem_finsetWalkLength_iff]

/-- The walk matrix counting length-`k` walks visiting vertex `m` exactly once. -/
def singleVisitWalkMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NatCast R] (k : ℕ) (m : V) : Matrix V V R :=
  walkSetMatrix G R (singleVisitWalkFinset G k m)

/-- Definitional unfolding of `singleVisitWalkMatrix`. -/
theorem singleVisitWalkMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ) (m : V) :
    singleVisitWalkMatrix G R k m = walkSetMatrix G R (singleVisitWalkFinset G k m) := by
  simp only [singleVisitWalkMatrix]

/-- Entrywise evaluation of `singleVisitWalkMatrix`. -/
@[simp, grind =]
theorem singleVisitWalkMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k : ℕ) (m u v : V) :
    singleVisitWalkMatrix G R k m u v = ((singleVisitWalkFinset G k m u v).card : R) := by
  rw [singleVisitWalkMatrix_def, walkSetMatrix_apply]

/-- The adjacency matrix restricted to edges leaving vertex `m`: `(e_m · u^T) ⊙ A`. -/
def outEdgeMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (m : V) : Matrix V V R :=
  Matrix.vecMulVec (basisVec R m) (allOnesVec V R) ⊙ G.adjMatrix R

/-- Definitional unfolding of `outEdgeMatrix`. -/
theorem outEdgeMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (m : V) :
    outEdgeMatrix G R m =
      Matrix.vecMulVec (basisVec R m) (allOnesVec V R) ⊙ G.adjMatrix R := by
  simp only [outEdgeMatrix]

/-- Entrywise evaluation of `outEdgeMatrix`. -/
@[simp, grind =]
theorem outEdgeMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (m u v : V) :
    outEdgeMatrix G R m u v = if u = m ∧ G.Adj m v then 1 else 0 := by
  simp only [outEdgeMatrix_def, Matrix.hadamard_apply, Matrix.vecMulVec_apply, basisVec_apply,
    allOnesVec_apply, adjMatrix_apply]
  by_cases hu : u = m
  · subst hu; by_cases hadj : G.Adj u v <;> simp [hadj]
  · simp [hu]

/-- The adjacency matrix restricted to edges entering vertex `m`: `(u · e_m^T) ⊙ A`. -/
def inEdgeMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (m : V) : Matrix V V R :=
  Matrix.vecMulVec (allOnesVec V R) (basisVec R m) ⊙ G.adjMatrix R

/-- Definitional unfolding of `inEdgeMatrix`. -/
theorem inEdgeMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (m : V) :
    inEdgeMatrix G R m =
      Matrix.vecMulVec (allOnesVec V R) (basisVec R m) ⊙ G.adjMatrix R := by
  simp only [inEdgeMatrix]

/-- Entrywise evaluation of `inEdgeMatrix`. -/
@[simp, grind =]
theorem inEdgeMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (m u v : V) :
    inEdgeMatrix G R m u v = if v = m ∧ G.Adj u m then 1 else 0 := by
  simp only [inEdgeMatrix_def, Matrix.hadamard_apply, Matrix.vecMulVec_apply, allOnesVec_apply,
    basisVec_apply, adjMatrix_apply]
  by_cases hv : v = m
  · subst hv; by_cases hadj : G.Adj u v <;> simp [hadj]
  · simp [hv]

/-- The adjacency matrix restricted to `{m}ᶜ`, deleting all edges incident to `m`. -/
def avoidAdjMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (m : V) : Matrix V V R :=
  inducedAdjMatrix G R {m}ᶜ

/-- Definitional unfolding of `avoidAdjMatrix`. -/
theorem avoidAdjMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (m : V) :
    avoidAdjMatrix G R m = inducedAdjMatrix G R {m}ᶜ := by
  simp only [avoidAdjMatrix]

/-- Entrywise evaluation of `avoidAdjMatrix`. -/
@[simp, grind =]
theorem avoidAdjMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [MulZeroOneClass R] (m u v : V) :
    avoidAdjMatrix G R m u v = if u ≠ m ∧ v ≠ m ∧ G.Adj u v then 1 else 0 := by
  simp [avoidAdjMatrix_def, inducedAdjMatrix_apply]

/-- Rank-one Hadamard form of `avoidAdjMatrix`:
`((u - e_m) · (u - e_m)^T) ⊙ A`. -/
theorem avoidAdjMatrix_eq_vecMulVec {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NonAssocRing R] (m : V) :
    avoidAdjMatrix G R m =
      Matrix.vecMulVec (allOnesVec V R - basisVec R m) (allOnesVec V R - basisVec R m) ⊙
        G.adjMatrix R := by
  rw [avoidAdjMatrix_def, inducedAdjMatrix_def, subsetMaskVec_compl_singleton]

/-- For every `r ≥ 1`, `inEdgeMatrix G R m * avoidAdjMatrix G R m ^ r = 0`, since every edge
entering `m` ends at `m` while `avoidAdjMatrix G R m` vanishes on row `m`. -/
theorem inEdgeMatrix_mul_avoidAdjMatrix_pow_eq_zero {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {r : ℕ} (hr : 1 ≤ r) (m : V) :
    inEdgeMatrix G R m * avoidAdjMatrix G R m ^ r = 0 := by
  have h1 : inEdgeMatrix G R m * avoidAdjMatrix G R m = 0 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [inEdgeMatrix_apply, avoidAdjMatrix_apply]
    by_cases hz : z = m <;> simp [hz]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [pow_succ', ← mul_assoc, h1, zero_mul]

/-- For every `r ≥ 1`, `avoidAdjMatrix G R m ^ r * outEdgeMatrix G R m = 0`, since
`avoidAdjMatrix G R m` vanishes on column `m` while every edge leaving `m` starts at `m`. -/
theorem avoidAdjMatrix_pow_mul_outEdgeMatrix_eq_zero {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {r : ℕ} (hr : 1 ≤ r) (m : V) :
    avoidAdjMatrix G R m ^ r * outEdgeMatrix G R m = 0 := by
  have h1 : avoidAdjMatrix G R m * outEdgeMatrix G R m = 0 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [avoidAdjMatrix_apply, outEdgeMatrix_apply]
    by_cases hz : z = m <;> simp [hz]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [pow_succ, mul_assoc, h1, mul_zero]

private def singleVisitAtPosFinset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (m : V) (p : ℕ) (u v : V) : Finset (G.Walk u v) :=
  {w ∈ G.finsetWalkLength k u v | w.getVert p = m ∧ ∀ i ≤ k, i ≠ p → w.getVert i ≠ m}

private lemma mem_singleVisitAtPosFinset_iff {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {m : V} {p : ℕ} {u v : V} {w : G.Walk u v} :
    w ∈ singleVisitAtPosFinset G k m p u v ↔
      w.length = k ∧ w.getVert p = m ∧ ∀ i ≤ k, i ≠ p → w.getVert i ≠ m := by
  simp [singleVisitAtPosFinset, mem_finsetWalkLength_iff]

private lemma list_count_map_eq_card_filter {α β : Type*} [DecidableEq α] [DecidableEq β]
    {L : List α} (hL : L.Nodup) (f : α → β) (m : β) :
    (L.map f).count m = (L.toFinset.filter fun i ↦ f i = m).card := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.count_cons, List.toFinset_cons, Finset.filter_insert]
    by_cases hfa : f a = m
    · simp only [hfa, beq_self_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [hL.1]), ih hL.2]
    · simp [hfa, ih hL.2]

private lemma support_count_eq_card_filter_getVert {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u v : V} {w : G.Walk u v} {k : ℕ} (hk : w.length = k) (m : V) :
    w.support.count m = ((Finset.range (k + 1)).filter fun i ↦ w.getVert i = m).card := by
  have hsupp : w.support = (List.range (k + 1)).map w.getVert := by
    apply List.ext_getElem (by simp [Walk.length_support, hk])
    intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]
    exact (w.getVert_eq_support_getElem (by rw [Walk.length_support, hk] at hi1; omega)).symm
  rw [hsupp, list_count_map_eq_card_filter List.nodup_range]
  congr 1; ext i; simp

private lemma singleVisitWalkFinset_eq_biUnion {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (m u v : V) :
    singleVisitWalkFinset G k m u v =
      (Finset.range (k + 1)).biUnion fun p ↦ singleVisitAtPosFinset G k m p u v := by
  ext w
  simp only [mem_singleVisitWalkFinset_iff, Finset.mem_biUnion, Finset.mem_range,
    mem_singleVisitAtPosFinset_iff]
  refine ⟨fun ⟨hl, hc⟩ ↦ ?_, ?_⟩
  · rw [support_count_eq_card_filter_getVert hl, Finset.card_eq_one] at hc
    obtain ⟨p, hp⟩ := hc
    have hp_mem : p ∈ (Finset.range (k + 1)).filter fun i ↦ w.getVert i = m :=
      hp ▸ Finset.mem_singleton_self p
    simp only [Finset.mem_filter, Finset.mem_range] at hp_mem
    refine ⟨p, hp_mem.1, hl, hp_mem.2, fun i hi hne hEq ↦ ?_⟩
    have hi_mem : i ∈ (Finset.range (k + 1)).filter fun j ↦ w.getVert j = m := by
      simp [Nat.lt_succ_of_le hi, hEq]
    exact hne (Finset.mem_singleton.mp (hp ▸ hi_mem))
  · rintro ⟨p, hp, hl, hpm, hother⟩
    refine ⟨hl, ?_⟩
    rw [support_count_eq_card_filter_getVert hl, Finset.card_eq_one]
    refine ⟨p, ?_⟩
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨hi, hi_eq⟩ ↦ ?_, fun hi ↦ hi ▸ ⟨hp, hpm⟩⟩
    by_contra hne
    exact hother i (Nat.lt_succ_iff.mp hi) hne hi_eq

private lemma pairwiseDisjoint_singleVisitAtPosFinset {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (m u v : V) :
    ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun p ↦ singleVisitAtPosFinset G k m p u v := by
  intro p _ q hq hpq
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hwp hwq
  rw [mem_singleVisitAtPosFinset_iff] at hwp hwq
  exact hwp.2.2 q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) hpq.symm hwq.2.1

private lemma outEdgeMatrix_mul_subsetWalkFinset_compl {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (r : ℕ) (m : V) :
    outEdgeMatrix G R m * walkSetMatrix G R (subsetWalkFinset G r {m}ᶜ) =
      outEdgeMatrix G R m * avoidAdjMatrix G R m ^ r := by
  rcases r with _ | r
  · rw [walkSetMatrix_subsetWalkFinset_zero, pow_zero, Matrix.mul_one]
    ext u v
    rw [Matrix.mul_diagonal, outEdgeMatrix_apply, subsetMaskVec_apply]
    by_cases hv : v = m
    · subst hv; by_cases hu : u = v <;> simp [hu]
    · simp [hv]
  · rw [walkSetMatrix_subsetWalkFinset_eq_pow G R (Nat.succ_pos r) {m}ᶜ, avoidAdjMatrix_def]

private lemma avoidAdjMatrix_pow_mul_inEdgeMatrix {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (r : ℕ) (m : V) :
    walkSetMatrix G R (subsetWalkFinset G r {m}ᶜ) * inEdgeMatrix G R m =
      avoidAdjMatrix G R m ^ r * inEdgeMatrix G R m := by
  rcases r with _ | r
  · rw [walkSetMatrix_subsetWalkFinset_zero, pow_zero, Matrix.one_mul]
    ext u v
    rw [Matrix.diagonal_mul, inEdgeMatrix_apply, subsetMaskVec_apply]
    by_cases hu : u = m
    · subst hu; by_cases hv : v = u <;> simp [hv]
    · simp [hu]
  · rw [walkSetMatrix_subsetWalkFinset_eq_pow G R (Nat.succ_pos r) {m}ᶜ, avoidAdjMatrix_def]

private lemma walkSetMatrix_singleVisitAtPos_zero {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hk : 1 ≤ k) (m : V) :
    walkSetMatrix G R (singleVisitAtPosFinset G k m 0) =
      outEdgeMatrix G R m * avoidAdjMatrix G R m ^ (k - 1) := by
  rw [← outEdgeMatrix_mul_subsetWalkFinset_compl]
  ext u v
  rw [walkSetMatrix_apply, Matrix.mul_apply]
  have hterm (z : V) :
      outEdgeMatrix G R m u z * walkSetMatrix G R (subsetWalkFinset G (k - 1) {m}ᶜ) z v =
        if u = m ∧ G.Adj m z then ((subsetWalkFinset G (k - 1) {m}ᶜ z v).card : R) else 0 := by
    rw [outEdgeMatrix_apply, walkSetMatrix_apply]; split_ifs <;> simp
  simp_rw [hterm]
  by_cases hum : u = m
  · subst hum
    simp only [true_and, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z ↦ G.Adj u z) = G.neighborFinset u := by
      ext z; simp [mem_neighborFinset]
    rw [hfilt, ← Nat.cast_sum]
    congr 1
    let T : Finset (Σ z : V, G.Walk z v) :=
      (G.neighborFinset u).sigma fun z ↦ subsetWalkFinset G (k - 1) {u}ᶜ z v
    have hcardT : T.card =
        ∑ z ∈ G.neighborFinset u, (subsetWalkFinset G (k - 1) {u}ᶜ z v).card :=
      Finset.card_sigma ..
    rw [← hcardT]
    refine (Finset.card_bij
      (fun t ht ↦ Walk.cons ((G.mem_neighborFinset u t.1).mp (Finset.mem_sigma.mp ht).1) t.2)
      ?_ ?_ ?_).symm
    · rintro ⟨z, w'⟩ ht
      simp only [Finset.mem_sigma, mem_neighborFinset, mem_subsetWalkFinset_iff,
        Finset.mem_compl, Finset.mem_singleton] at ht
      rw [mem_singleVisitAtPosFinset_iff]
      refine ⟨by simp [ht.2.1]; omega, rfl, fun i _ hne ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [Walk.getVert_cons_succ]
      exact ht.2.2 _ (Walk.getVert_mem_support w' j)
    · rintro ⟨z₁, w₁⟩ _ ⟨z₂, w₂⟩ _ hcons
      simp only [Walk.cons.injEq] at hcons
      rcases hcons with ⟨rfl, hheq⟩; rw [heq_iff_eq.mp hheq]
    · intro w hw
      rw [mem_singleVisitAtPosFinset_iff] at hw
      cases w with
      | nil => simp at hw; omega
      | cons hadj w' =>
        refine ⟨⟨_, w'⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, mem_neighborFinset, mem_subsetWalkFinset_iff,
          Finset.mem_compl, Finset.mem_singleton]
        refine ⟨hadj, by simp at hw; omega, fun x hx hxu ↦ ?_⟩
        subst hxu
        obtain ⟨j, hj_le, hj_eq⟩ := List.mem_iff_getElem.mp hx
        have hj_le' : j ≤ w'.length := by rw [Walk.length_support] at hj_le; omega
        have hvert := (w'.getVert_eq_support_getElem hj_le').symm ▸ hj_eq
        have hlen : w'.length + 1 = k := by simpa using hw.1
        exact hw.2.2 (j + 1) (by omega) (Nat.succ_ne_zero j) (by simpa using hvert)
  · have hempty : singleVisitAtPosFinset G k m 0 u v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun w hw ↦ hum (Walk.getVert_zero w ▸ (mem_singleVisitAtPosFinset_iff G).mp hw |>.2.1)
    simp [hempty, hum]

private lemma walkSetMatrix_singleVisitAtPos_last {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hk : 1 ≤ k) (m : V) :
    walkSetMatrix G R (singleVisitAtPosFinset G k m k) =
      avoidAdjMatrix G R m ^ (k - 1) * inEdgeMatrix G R m := by
  rw [← avoidAdjMatrix_pow_mul_inEdgeMatrix]
  have hrev (u v : V) :
      (singleVisitAtPosFinset G k m k u v).card = (singleVisitAtPosFinset G k m 0 v u).card := by
    refine Finset.card_bij (fun w _ ↦ w.reverse) ?_ (fun _ _ _ _ h ↦ Walk.reverse_injective h) ?_
    · intro w hw
      rw [mem_singleVisitAtPosFinset_iff] at hw ⊢
      exact ⟨by simp [hw.1], by rw [Walk.getVert_reverse, hw.1, Nat.sub_zero]; exact hw.2.1,
        fun i _ hne ↦ by
          rw [Walk.getVert_reverse, hw.1]; exact hw.2.2 (k - i) (Nat.sub_le k i) (by omega)⟩
    · intro w hw
      rw [mem_singleVisitAtPosFinset_iff] at hw
      refine ⟨w.reverse, ?_, Walk.reverse_reverse w⟩
      rw [mem_singleVisitAtPosFinset_iff]
      exact ⟨by simp [hw.1], by rw [Walk.getVert_reverse, hw.1, Nat.sub_self]; exact hw.2.1,
        fun i _ hne ↦ by
          rw [Walk.getVert_reverse, hw.1]; exact hw.2.2 (k - i) (Nat.sub_le k i) (by omega)⟩
  ext u v
  rw [walkSetMatrix_apply, hrev u v]
  have h0 := congrFun (congrFun (walkSetMatrix_singleVisitAtPos_zero G R hk m) v) u
  rw [walkSetMatrix_apply, ← outEdgeMatrix_mul_subsetWalkFinset_compl] at h0
  rw [h0, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hsymm :=
    congrFun (congrFun (walkSetMatrix_subsetWalkFinset_transpose G R (k - 1) {m}ᶜ) z) u
  rw [Matrix.transpose_apply] at hsymm
  rw [outEdgeMatrix_apply, inEdgeMatrix_apply, hsymm]
  by_cases hv : v = m
  · by_cases hadj : G.Adj m z
    · simp [hv, hadj, hadj.symm]
    · simp [hv, hadj, show ¬ G.Adj z m from fun h ↦ hadj h.symm]
  · simp [hv]

private lemma walkSetMatrix_singleVisitAtPos_mid {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k p : ℕ} (hp1 : 1 ≤ p)
    (hpk : p < k) (m : V) :
    walkSetMatrix G R (singleVisitAtPosFinset G k m p) =
      avoidAdjMatrix G R m ^ (p - 1) * inEdgeMatrix G R m * outEdgeMatrix G R m *
        avoidAdjMatrix G R m ^ (k - p - 1) := by
  rw [mul_assoc (avoidAdjMatrix G R m ^ (p - 1) * inEdgeMatrix G R m),
    ← walkSetMatrix_singleVisitAtPos_last G R hp1 m,
    ← walkSetMatrix_singleVisitAtPos_zero G R (Nat.sub_pos_of_lt hpk) m]
  ext u v
  rw [walkSetMatrix_apply, Matrix.mul_apply]
  have honly : ∀ z : V, z ≠ m →
      walkSetMatrix G R (singleVisitAtPosFinset G p m p) u z *
        walkSetMatrix G R (singleVisitAtPosFinset G (k - p) m 0) z v = 0 := fun z hzm ↦ by
    have hempty : singleVisitAtPosFinset G p m p u z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun w hw ↦ hzm ((((mem_singleVisitAtPosFinset_iff G).mp hw).1 ▸
        Walk.getVert_length w).symm.trans ((mem_singleVisitAtPosFinset_iff G).mp hw).2.1)
    simp [walkSetMatrix_apply, hempty]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m) (fun z _ hzm ↦ honly z hzm)]
  simp only [walkSetMatrix_apply, ← Nat.cast_mul]
  congr 1; rw [← Finset.card_product]
  refine (Finset.card_bij (fun (t : G.Walk u m × G.Walk m v) _ ↦ t.1.append t.2)
    ?_ ?_ ?_).symm
  · rintro ⟨w₁, w₂⟩ ht
    rw [Finset.mem_product, mem_singleVisitAtPosFinset_iff, mem_singleVisitAtPosFinset_iff] at ht
    rcases ht with ⟨⟨hl1, hm1, ho1⟩, ⟨hl2, _, ho2⟩⟩
    rw [mem_singleVisitAtPosFinset_iff]
    refine ⟨by simp [hl1, hl2]; omega, ?_, fun i hi hne ↦ ?_⟩
    · rw [Walk.getVert_append', hl1]; simpa using hm1
    · rw [Walk.getVert_append']
      split_ifs with hle
      · exact ho1 i (hl1 ▸ hle) hne
      · rw [hl1] at hle ⊢; exact ho2 (i - p) (by omega) (by omega)
  · rintro ⟨w₁, w₂⟩ ht₁ ⟨w₁', w₂'⟩ ht₂ happ
    rw [Finset.mem_product, mem_singleVisitAtPosFinset_iff,
      mem_singleVisitAtPosFinset_iff] at ht₁ ht₂
    have hdarts := congrArg Walk.darts happ
    simp only [Walk.darts_append] at hdarts
    obtain ⟨h1, h2⟩ := List.append_inj hdarts (by simp [ht₁.1.1, ht₂.1.1])
    exact Prod.ext (Walk.darts_injective h1) (Walk.darts_injective h2)
  · intro w hw
    rw [mem_singleVisitAtPosFinset_iff] at hw
    rcases hw with ⟨hl, hm, ho⟩
    refine ⟨⟨(w.take p).copy rfl hm, (w.drop p).copy hm rfl⟩, ?_, by simp⟩
    rw [Finset.mem_product, mem_singleVisitAtPosFinset_iff, mem_singleVisitAtPosFinset_iff]
    refine ⟨⟨by simp [hl, hpk.le], by simp [hm], fun i hi hne ↦ ?_⟩,
      ⟨by simp [hl], by simp, fun j hj hne ↦ ?_⟩⟩
    · simpa [Walk.take_getVert, Nat.min_eq_right hi] using ho i (hi.trans hpk.le) hne
    · simpa using ho (p + j) (by omega) (by omega)

/-- Matrix formula for length-`k` (`1 ≤ k`) walks visiting `m` exactly once, summing over visit
indices `0`, `1 ≤ p < k`, and `k` via `outEdgeMatrix`, `inEdgeMatrix`, and `avoidAdjMatrix`. -/
theorem singleVisitWalkMatrix_eq {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hk : 1 ≤ k) (m : V) :
    singleVisitWalkMatrix G R k m =
      outEdgeMatrix G R m * avoidAdjMatrix G R m ^ (k - 1) +
        (∑ p ∈ Finset.Ico 1 k,
          avoidAdjMatrix G R m ^ (p - 1) * inEdgeMatrix G R m * outEdgeMatrix G R m *
            avoidAdjMatrix G R m ^ (k - p - 1)) +
        avoidAdjMatrix G R m ^ (k - 1) * inEdgeMatrix G R m := by
  rw [singleVisitWalkMatrix_def]
  have hbi : singleVisitWalkFinset G k m =
      fun u v ↦ (Finset.range (k + 1)).biUnion fun p ↦ singleVisitAtPosFinset G k m p u v := by
    ext u v w; rw [singleVisitWalkFinset_eq_biUnion]
  rw [hbi, walkSetMatrix_biUnion_of_pairwiseDisjoint G R (Finset.range (k + 1)) _
    (fun u v ↦ pairwiseDisjoint_singleVisitAtPosFinset G k m u v)]
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk,
    walkSetMatrix_singleVisitAtPos_zero G R hk m, walkSetMatrix_singleVisitAtPos_last G R hk m]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  exact walkSetMatrix_singleVisitAtPos_mid G R (Finset.mem_Ico.mp hp).1 (Finset.mem_Ico.mp hp).2 m

end SingleVisitWalks

/-! ### 2. Path Characterization and Labeled-Sequence Path Matrix Formula (Section 4.1) -/

section LabeledSequencePaths

/-- A walk `w` lies in `pathFinset G k u v` iff there is an injective vertex sequence
`f : Fin (k + 1) ↪ V` each of whose vertices is visited by `w` exactly once. -/
theorem mem_pathFinset_iff_exists_singleVisit {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {u v : V} {w : G.Walk u v} :
    w ∈ pathFinset G k u v ↔
      ∃ f : Fin (k + 1) ↪ V, ∀ z : Fin (k + 1), w ∈ singleVisitWalkFinset G k (f z) u v := by
  rw [mem_pathFinset_iff]
  constructor
  · rintro ⟨hp, hl⟩
    have hlen : w.support.length = k + 1 := by rw [Walk.length_support, hl]
    let f : Fin (k + 1) ↪ V :=
      { toFun := fun z ↦ w.support.get (z.cast hlen.symm)
        inj' := fun z₁ z₂ h ↦ by
          have h' := (Walk.isPath_iff_injective_get_support w).mp hp h
          exact Fin.ext (by simpa using congrArg Fin.val h') }
    refine ⟨f, fun z ↦ ?_⟩
    rw [mem_singleVisitWalkFinset_iff]
    exact ⟨hl, List.count_eq_one_of_mem hp.support_nodup (List.get_mem w.support _)⟩
  · rintro ⟨f, hf⟩
    have hl : w.length = k := ((mem_singleVisitWalkFinset_iff G).mp (hf 0)).1
    refine ⟨Walk.IsPath.mk' ?_, hl⟩
    have hsub : Finset.univ.image f ⊆ w.support.toFinset := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      rw [List.mem_toFinset, ← List.count_pos_iff]
      have hc := ((mem_singleVisitWalkFinset_iff G).mp (hf z)).2
      omega
    have hcard : k + 1 ≤ w.support.toFinset.card := by
      simpa [Finset.card_image_of_injective _ f.injective] using Finset.card_le_card hsub
    have hlen : w.support.length = k + 1 := by rw [Walk.length_support, hl]
    have hcard' : w.support.length ≤ w.support.toFinset.card := hlen ▸ hcard
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    simpa using le_antisymm (List.toFinset_card_le w.support) hcard'

/-- The ordered matrix product `∏ z : Fin k, ((e_{f z} · e_{f (z+1)}^T) ⊙ A)` along a vertex
sequence `f : Fin (k + 1) → V`. -/
def seqEdgeProd {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Semiring R] {k : ℕ} (f : Fin (k + 1) → V) : Matrix V V R :=
  ((List.finRange k).map fun z ↦
    Matrix.vecMulVec (basisVec R (f z.castSucc)) (basisVec R (f z.succ)) ⊙ G.adjMatrix R).prod

/-- Definitional unfolding of `seqEdgeProd`. -/
theorem seqEdgeProd_def {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Semiring R] {k : ℕ} (f : Fin (k + 1) → V) :
    seqEdgeProd G R f =
      ((List.finRange k).map fun z ↦
        Matrix.vecMulVec (basisVec R (f z.castSucc)) (basisVec R (f z.succ)) ⊙
          G.adjMatrix R).prod := by
  simp only [seqEdgeProd]

private lemma edgeStep_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [MulZeroOneClass R] (a b u v : V) :
    (Matrix.vecMulVec (basisVec R a) (basisVec R b) ⊙ G.adjMatrix R) u v =
      if u = a ∧ v = b ∧ G.Adj a b then 1 else 0 := by
  simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply, basisVec_apply, adjMatrix_apply]
  by_cases hu : u = a <;> by_cases hv : v = b
  · subst hu hv; by_cases hadj : G.Adj u v <;> simp [hadj]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

private lemma edgeStep_mul_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (a b : V) (M : Matrix V V R) (u v : V) :
    ((Matrix.vecMulVec (basisVec R a) (basisVec R b) ⊙ G.adjMatrix R) * M) u v =
      if u = a ∧ G.Adj a b then M b v else 0 := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single_of_mem b (Finset.mem_univ b)
      (fun z _ hzb ↦ by rw [edgeStep_apply]; simp [hzb]),
    edgeStep_apply]
  by_cases hu : u = a <;> by_cases hadj : G.Adj a b <;> simp [hu, hadj]

private lemma seqEdgeProd_apply_aux {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] :
    ∀ (n : ℕ) (f : Fin (n + 2) → V) (u v : V),
      seqEdgeProd G R f u v =
        if u = f 0 ∧ v = f (Fin.last (n + 1)) ∧ ∀ z : Fin (n + 1), G.Adj (f z.castSucc) (f z.succ)
        then 1 else 0
  | 0, f, u, v => by
    have hr1 : List.finRange 1 = [0] := rfl
    rw [seqEdgeProd_def, hr1, List.map_singleton, List.prod_singleton, edgeStep_apply]
    simp [Fin.forall_fin_one, show (Fin.last 1 : Fin 2) = 1 from rfl]
  | n + 1, f, u, v => by
    have hsucc : seqEdgeProd G R f =
        (Matrix.vecMulVec (basisVec R (f 0)) (basisVec R (f 1)) ⊙ G.adjMatrix R) *
          seqEdgeProd G R (f ∘ Fin.succ) := by
      rw [seqEdgeProd_def, seqEdgeProd_def, List.finRange_succ, List.map_cons, List.prod_cons,
        List.map_map]
      rfl
    rw [hsucc, edgeStep_mul_apply, seqEdgeProd_apply_aux G R n (f ∘ Fin.succ)]
    have hlast : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.succ_last (n + 1)
    by_cases hu : u = f 0 <;> by_cases hv : v = f (Fin.last (n + 2)) <;>
      by_cases hadj : G.Adj (f 0) (f 1) <;>
      simp [hu, hv, hadj, Fin.forall_fin_succ, hlast]

/-- Entrywise characterization of `seqEdgeProd` for `k ≥ 1`. -/
@[simp, grind =]
theorem seqEdgeProd_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hk : 1 ≤ k) (f : Fin (k + 1) → V) (u v : V) :
    seqEdgeProd G R f u v =
      if u = f 0 ∧ v = f (Fin.last k) ∧ ∀ z : Fin k, G.Adj (f z.castSucc) (f z.succ)
      then 1 else 0 := by
  rcases k with _ | n
  · omega
  · exact seqEdgeProd_apply_aux G R n f u v

private def walkOfSeq {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (f : Fin (k + 1) → V), (∀ z : Fin k, G.Adj (f z.castSucc) (f z.succ)) →
      G.Walk (f 0) (f (Fin.last k))
  | 0, _, _ => Walk.nil
  | n + 1, f, h =>
    Walk.cons (show G.Adj (f 0) (f 1) from h 0)
      ((walkOfSeq (f ∘ Fin.succ) fun z ↦ h z.succ).copy
        (congrArg f Fin.succ_zero_eq_one) (congrArg f (Fin.succ_last n)))

private lemma length_walkOfSeq {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (f : Fin (k + 1) → V) (h : ∀ z : Fin k, G.Adj (f z.castSucc) (f z.succ)),
      (walkOfSeq f h).length = k
  | 0, _, _ => rfl
  | _ + 1, f, h => by rw [walkOfSeq, Walk.length_cons, Walk.length_copy, length_walkOfSeq]

private lemma getVert_walkOfSeq {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (f : Fin (k + 1) → V) (h : ∀ z : Fin k, G.Adj (f z.castSucc) (f z.succ))
      (i : Fin (k + 1)), (walkOfSeq f h).getVert i = f i
  | 0, f, _, i => by simp [walkOfSeq, Fin.eq_zero i]
  | _ + 1, f, h, i => by
    refine Fin.cases (by simp [walkOfSeq]) (fun j ↦ ?_) i
    rw [Fin.val_succ, walkOfSeq, Walk.getVert_cons_succ, Walk.getVert_copy, getVert_walkOfSeq]
    rfl

private lemma walkOfSeq_getVert_eq {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (w : G.Walk u v) (hl : w.length = k) :
    have hf : ∀ z : Fin k, G.Adj (w.getVert z.castSucc) (w.getVert z.succ) := fun z ↦
      w.adj_getVert_succ (hl ▸ z.isLt)
    (walkOfSeq (fun i : Fin (k + 1) ↦ w.getVert i) hf).copy
      (show w.getVert ((0 : Fin (k + 1)) : ℕ) = u from Walk.getVert_zero w)
      (show w.getVert ((Fin.last k : Fin (k + 1)) : ℕ) = v from hl ▸ Walk.getVert_length w) =
      w := by
  intro hf
  apply Walk.ext_getVert_le_length (by rw [Walk.length_copy, length_walkOfSeq, hl])
  intro i hi
  rw [Walk.length_copy, length_walkOfSeq] at hi
  rw [Walk.getVert_copy]
  exact getVert_walkOfSeq (fun i : Fin (k + 1) ↦ w.getVert i) hf ⟨i, Nat.lt_succ_of_le hi⟩

private lemma walkOfSeq_support_get {V : Type*} {G : SimpleGraph V} {k : ℕ} (f : Fin (k + 1) → V)
    (h : ∀ z : Fin k, G.Adj (f z.castSucc) (f z.succ)) (a : Fin (walkOfSeq f h).support.length) :
    (walkOfSeq f h).support.get a = f ⟨a, by
      have hlt := a.isLt; simp only [Walk.length_support, length_walkOfSeq] at hlt; exact hlt⟩ := by
  have ha_le : (a : ℕ) ≤ k := by
    have hlt := a.isLt; simp only [Walk.length_support, length_walkOfSeq] at hlt; omega
  simpa [List.get_eq_getElem] using
    ((walkOfSeq f h).getVert_eq_support_getElem
      (by rw [length_walkOfSeq]; exact ha_le)).symm.trans
      (getVert_walkOfSeq f h ⟨a, Nat.lt_succ_of_le ha_le⟩)

/-- For every `1 ≤ k`, summing `seqEdgeProd G R f` over all injective vertex sequences
`f : Fin (k + 1) ↪ V` yields the path matrix `pathMatrix G R k`. -/
theorem pathMatrix_eq_sum_embedding_seqEdgeProd {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hk : 1 ≤ k) :
    pathMatrix G R k = ∑ f : Fin (k + 1) ↪ V, seqEdgeProd G R f := by
  ext u v
  rw [pathMatrix_apply, Matrix.sum_apply]
  simp_rw [seqEdgeProd_apply G R hk, Finset.sum_boole]
  congr 1
  refine (Finset.card_bij
    (fun (f : Fin (k + 1) ↪ V) hf ↦
      let hf' := (Finset.mem_filter.mp hf).2
      (walkOfSeq f hf'.2.2).copy hf'.1.symm hf'.2.1.symm) ?_ ?_ ?_).symm
  · intro f hf
    obtain ⟨_, _, hadj⟩ := (Finset.mem_filter.mp hf).2
    rw [mem_pathFinset_iff]
    refine ⟨?_, by rw [Walk.length_copy, length_walkOfSeq]⟩
    rw [Walk.isPath_copy, Walk.isPath_iff_injective_get_support]
    intro a b hab
    have hinj := f.injective ((walkOfSeq_support_get f hadj a).symm.trans
      (hab.trans (walkOfSeq_support_get f hadj b)))
    exact Fin.ext (by simpa using congrArg Fin.val hinj)
  · intro f₁ _ f₂ _ heq
    ext i
    simpa [Walk.getVert_copy, getVert_walkOfSeq] using congrArg (Walk.getVert · i) heq
  · intro w hw
    obtain ⟨hp, hl⟩ := (mem_pathFinset_iff G).mp hw
    have hlen : w.support.length = k + 1 := by rw [Walk.length_support, hl]
    let f : Fin (k + 1) ↪ V :=
      { toFun := fun i ↦ w.getVert i
        inj' := fun i j hij ↦ by
          have hi_eq : w.support.get (i.cast hlen.symm) = w.getVert i := by
            simpa [List.get_eq_getElem] using (w.getVert_eq_support_getElem (by omega)).symm
          have hj_eq : w.support.get (j.cast hlen.symm) = w.getVert j := by
            simpa [List.get_eq_getElem] using (w.getVert_eq_support_getElem (by omega)).symm
          have hfin := (Walk.isPath_iff_injective_get_support w).mp hp
            (hi_eq.trans (hij.trans hj_eq.symm))
          exact Fin.ext (by simpa using congrArg Fin.val hfin) }
    refine ⟨f, ?_, walkOfSeq_getVert_eq w hl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(Walk.getVert_zero w).symm, (hl ▸ Walk.getVert_length w).symm,
      fun z ↦ w.adj_getVert_succ (hl ▸ z.isLt)⟩

/-- For every `k ≥ 1`, summing `seqEdgeProd G R f` over all (not necessarily injective) vertex
sequences `f : Fin (k + 1) → V` yields `G.adjMatrix R ^ k`. -/
theorem adjMatrix_pow_eq_sum_seqEdgeProd {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hk : 1 ≤ k) :
    G.adjMatrix R ^ k = ∑ f : Fin (k + 1) → V, seqEdgeProd G R f := by
  rw [← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow]
  ext u v
  rw [walkSetMatrix_apply, Matrix.sum_apply]
  simp_rw [seqEdgeProd_apply G R hk, Finset.sum_boole]
  congr 1
  refine (Finset.card_bij
    (fun (f : Fin (k + 1) → V) hf ↦
      let hf' := (Finset.mem_filter.mp hf).2
      (walkOfSeq f hf'.2.2).copy hf'.1.symm hf'.2.1.symm) ?_ ?_ ?_).symm
  · intro f _
    rw [mem_finsetWalkLength_iff, Walk.length_copy, length_walkOfSeq]
  · intro f₁ _ f₂ _ heq
    ext i
    simpa [Walk.getVert_copy, getVert_walkOfSeq] using congrArg (Walk.getVert · i) heq
  · intro w hw
    rw [mem_finsetWalkLength_iff] at hw
    let f : Fin (k + 1) → V := fun i ↦ w.getVert i
    refine ⟨f, ?_, walkOfSeq_getVert_eq w hw⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(Walk.getVert_zero w).symm, (hw ▸ Walk.getVert_length w).symm,
      fun z ↦ w.adj_getVert_succ (hw ▸ z.isLt)⟩

end LabeledSequencePaths

end Papers.arxiv_2209_08840
