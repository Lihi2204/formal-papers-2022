module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninh Pham, Tao Liu, "Falconn++: A
   Locality-sensitive Filtering Approach for Approximate Nearest Neighbor Search",
   arXiv:2206.01382, https://arxiv.org/abs/2206.01382. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01382.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sort

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Practical Implementation, Algorithm 1, Centering, and Scaling (`arXiv:2206.01382`)

This module formalizes the mathematical properties of Section 3.4 and Algorithm 1
(`alg:FalconnMultiProbe`) of *Falconn++*:

* **Centering heuristic (Section 3.4, lines 681–689)**: shifting a dataset `X` by its empirical
  mean `c = n⁻¹ • ∑ i, X i` zeroes the sample mean (`sum_centered_eq_zero`) and preserves all
  inner-product comparisons and maximum inner product argmaxes (`argmax_inner_centered_iff`).
* **Cross-polytope bucket counts (Section 4, line 738)**: `l` concatenated cross-polytope hashes
  with `D` random vectors yield `(2 * D) ^ l` buckets, and `l = 2` yields `4 * D ^ 2` buckets
  (`card_crossPolytopeBuckets_two`).
* **Multi-probe indexing & bucket scaling (Algorithm 1, lines 604–661, 798)**: assigning each of
  `n` points to `iProbes` buckets yields total entry count `n * iProbes`
  (`sum_card_bucketMembers_eq`), average bucket size `n * iProbes / (4 * D ^ 2)` for `l = 2`
  (`avg_bucketSize_two_hashes`), and total scaled size `α * n` when each bucket of size `B` is
  scaled to `α * B / iProbes` (`sum_scaled_bucketSize_eq`).
* **Top-`m` projection filtering & limit scaling (Algorithm 1 Line 6 & Section 3.4, line 694)**:
  keeping the `m` points in a bucket with largest absolute projection score preserves membership,
  retains `min m B` points, keeps every retained score at least every discarded score
  (`topKFilter_ge_discarded`), and with limit scaling `max k m₀` retains at least `min k B` points.
-/

public section

namespace Papers.arxiv_2206_01382

open scoped RealInnerProductSpace BigOperators

/-! ### Section 3.4 (1): Centering the Data Points -/

section Centering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Empirical center (sample mean) `c = (|ι| : ℝ)⁻¹ • ∑ i, X i` of a finite dataset `X`
(Section 3.4, line 686). -/
noncomputable def datasetCenter {ι : Type*} [Fintype ι] (X : ι → E) : E :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, X i

/-- Centered point `x' = x - c` (Section 3.4, line 686). -/
def centerPoint (c x : E) : E :=
  x - c

/-- Inner product shifts by the constant `-⟪c, q⟫` under centering. -/
theorem inner_centerPoint_eq (c x q : E) :
    ⟪centerPoint c x, q⟫ = ⟪x, q⟫ - ⟪c, q⟫ := by
  rw [centerPoint, inner_sub_left]

/-- Centering preserves pairwise inner-product ordering for every query `q`. -/
theorem inner_centerPoint_le_iff (c x y q : E) :
    ⟪centerPoint c x, q⟫ ≤ ⟪centerPoint c y, q⟫ ↔ ⟪x, q⟫ ≤ ⟪y, q⟫ := by
  rw [inner_centerPoint_eq, inner_centerPoint_eq, sub_le_sub_iff_right]

/-- **Section 3.4 (line 688)**: centering preserves the inner-product argmax:
`argmax_{x ∈ S} ⟪x, q⟫ = argmax_{x ∈ S} ⟪x - c, q⟫`. -/
theorem argmax_inner_centered_iff {S : Set E} (c p q : E) :
    (∀ x ∈ S, ⟪x, q⟫ ≤ ⟪p, q⟫) ↔ (∀ x ∈ S, ⟪centerPoint c x, q⟫ ≤ ⟪centerPoint c p, q⟫) := by
  simp only [inner_centerPoint_le_iff]

/-- The centered points `x_i - c` of a nonempty finite dataset sum to `0`. -/
theorem sum_centered_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → E) :
    ∑ i : ι, centerPoint (datasetCenter X) (X i) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [centerPoint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, datasetCenter]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

end Centering

/-! ### Algorithm 1: Multi-Probe Indexing, Bucket Counts, and Scaling -/

section MultiProbeIndexing

/-- `l` concatenated cross-polytope LSH functions with `D` random vectors produce `(2 * D) ^ l`
buckets (Section 4). -/
theorem card_crossPolytopeBuckets (l D : ℕ) :
    Fintype.card (Fin l → Fin D × Bool) = (2 * D) ^ l := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin,
    mul_comm]

/-- With `l = 2` concatenated cross-polytope LSH functions and `D` random vectors, a hash table has
`4 * D ^ 2` buckets (Section 4, lines 738 and 796). -/
theorem card_crossPolytopeBuckets_two (D : ℕ) :
    Fintype.card (Fin 2 → Fin D × Bool) = 4 * D ^ 2 := by
  rw [card_crossPolytopeBuckets]
  ring

/-- The bucket members assigned to bucket `b` under a multi-probe indexing map
`probes : ι → Finset β` (Algorithm 1, Lines 2–5). -/
def bucketMembers {ι β : Type*} [Fintype ι] [DecidableEq β] (probes : ι → Finset β) (b : β) :
    Finset ι :=
  Finset.univ.filter fun i ↦ b ∈ probes i

/-- **Algorithm 1 total entry invariant (lines 633 & 798)**: if each of `n = |ι|` points is
inserted into `iProbes` buckets, then the sum of all bucket sizes equals `n * iProbes`. -/
theorem sum_card_bucketMembers_eq {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (probes : ι → Finset β) {iProbes : ℕ} (hcard : ∀ i : ι, (probes i).card = iProbes) :
    ∑ b : β, (bucketMembers probes b).card = Fintype.card ι * iProbes := by
  have hswap : ∑ b : β, (bucketMembers probes b).card = ∑ i : ι, (probes i).card := by
    simp only [bucketMembers, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hswap]
  simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Section 4 (line 798) & Appendix C (line 1018)**: with `l = 2` cross-polytope LSH functions
(`4 * D ^ 2` buckets) and `iProbes` indexing probes per point, the average bucket size is
`n * iProbes / (4 * D ^ 2)`. -/
theorem avg_bucketSize_two_hashes {ι : Type*} [Fintype ι] {D iProbes : ℕ}
    (probes : ι → Finset (Fin 2 → Fin D × Bool))
    (hcard : ∀ i : ι, (probes i).card = iProbes) :
    (∑ b : Fin 2 → Fin D × Bool, ((bucketMembers probes b).card : ℝ)) /
        (Fintype.card (Fin 2 → Fin D × Bool) : ℝ) =
      (Fintype.card ι : ℝ) * (iProbes : ℝ) / (4 * (D : ℝ) ^ 2) := by
  have hsum : (∑ b : Fin 2 → Fin D × Bool, ((bucketMembers probes b).card : ℝ)) =
      (Fintype.card ι : ℝ) * (iProbes : ℝ) := by
    exact_mod_cast sum_card_bucketMembers_eq probes hcard
  have hbuckets : (Fintype.card (Fin 2 → Fin D × Bool) : ℝ) = 4 * (D : ℝ) ^ 2 := by
    exact_mod_cast card_crossPolytopeBuckets_two D
  rw [hsum, hbuckets]

/-- **Algorithm 1 Line 6 & Section 3.4 (lines 606 & 640)**: scaling each bucket of size `B` to
`α * B / iProbes` entries keeps the total table size equal to `α * n` (for `0 < iProbes`). -/
theorem sum_scaled_bucketSize_eq {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (probes : ι → Finset β) {iProbes : ℕ} (hi : 0 < iProbes)
    (hcard : ∀ i : ι, (probes i).card = iProbes) (α : ℝ) :
    ∑ b : β, α * ((bucketMembers probes b).card : ℝ) / (iProbes : ℝ) =
      α * (Fintype.card ι : ℝ) := by
  have hi_ne : (iProbes : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hi.ne'
  have hsum : (∑ b : β, ((bucketMembers probes b).card : ℝ)) =
      (Fintype.card ι : ℝ) * (iProbes : ℝ) := by
    exact_mod_cast sum_card_bucketMembers_eq probes hcard
  calc ∑ b : β, α * ((bucketMembers probes b).card : ℝ) / (iProbes : ℝ)
      = (α / (iProbes : ℝ)) * ∑ b : β, ((bucketMembers probes b).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
    _ = (α / (iProbes : ℝ)) * ((Fintype.card ι : ℝ) * (iProbes : ℝ)) := by rw [hsum]
    _ = α * (Fintype.card ι : ℝ) := by field_simp [hi_ne]

/-- **Algorithm 1 Line 6 (top-`m` bucket filter)**: sort a bucket's list of elements in descending
order of a real projection score `score` and keep the top `m` entries. -/
noncomputable def topKFilter {α : Type*} (score : α → ℝ) (m : ℕ) (bucket : List α) : List α :=
  (bucket.mergeSort (fun x y ↦ decide (score y ≤ score x))).take m

/-- Every element kept by `topKFilter` belonged to the original bucket. -/
theorem topKFilter_subset {α : Type*} (score : α → ℝ) (m : ℕ) (bucket : List α) :
    ∀ x ∈ topKFilter score m bucket, x ∈ bucket := by
  intro x hx
  have hmem : x ∈ bucket.mergeSort (fun a b ↦ decide (score b ≤ score a)) :=
    List.mem_of_mem_take hx
  exact (List.Perm.mem_iff (List.mergeSort_perm bucket _)).1 hmem

/-- The number of elements kept by `topKFilter` is `min m bucket.length`. -/
theorem length_topKFilter {α : Type*} (score : α → ℝ) (m : ℕ) (bucket : List α) :
    (topKFilter score m bucket).length = min m bucket.length := by
  rw [topKFilter, List.length_take, List.length_mergeSort]

/-- **Top-`m` optimality of Algorithm 1 Line 6**: every kept point in `topKFilter score m bucket`
has score at least that of every discarded point in `drop m` of the sorted bucket. -/
theorem topKFilter_ge_discarded {α : Type*} (score : α → ℝ) (m : ℕ) (bucket : List α) :
    ∀ x ∈ topKFilter score m bucket,
      ∀ y ∈ (bucket.mergeSort (fun a b ↦ decide (score b ≤ score a))).drop m,
        score y ≤ score x := by
  set L := bucket.mergeSort (fun a b ↦ decide (score b ≤ score a))
  have hsorted : L.Pairwise (fun a b ↦ decide (score b ≤ score a) = true) :=
    List.pairwise_mergeSort (le := fun a b ↦ decide (score b ≤ score a))
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact hbc.trans hab)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (score b) (score a)) bucket
  intro x hx y hy
  have hx' : x ∈ L.take m := hx
  rw [← List.take_append_drop m L] at hsorted
  have hrel := (List.pairwise_append.1 hsorted).2.2 x hx' y hy
  simpa only [decide_eq_true_eq] using hrel

/-- **Section 3.4 (2) Limit scaling (line 694)**: keeping `max k m₀` elements in a bucket of size
`B` guarantees at least `min k B` retained candidates (and all `B` candidates whenever `B ≤ k`). -/
theorem length_topKFilter_limitScaling {α : Type*} (score : α → ℝ) (k m₀ : ℕ) (bucket : List α) :
    min k bucket.length ≤ (topKFilter score (max k m₀) bucket).length ∧
      min m₀ bucket.length ≤ (topKFilter score (max k m₀) bucket).length := by
  rw [length_topKFilter]
  exact ⟨min_le_min_right _ (le_max_left k m₀), min_le_min_right _ (le_max_right k m₀)⟩

end MultiProbeIndexing

end Papers.arxiv_2206_01382

end
