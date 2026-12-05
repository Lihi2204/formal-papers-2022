module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, "Determinants from
   homomorphisms", arXiv:2204.10718 (v1), https://arxiv.org/abs/2204.10718. Original paper
   copyright (c) 2022 Radu Curticapean, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2204_10718.CycleCovers
public import Papers.arxiv_2204_10718.QuiverHom

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Partition-Trace Determinant Formula via Kronecker Blow-Ups

This module formalizes the combinatorial derivation of the partition-trace determinant formula in
standard Lean axioms for Radu Curticapean, *Determinants from homomorphisms*
(`arXiv:2204.10718v1`, Sections 1 and 2.2–2.3):

1. **Cycle and cycle-cover homomorphism counts**:
   for `1 ≤ ℓ`, `digraphHomCount (cycleDigraph ℓ) A = Matrix.trace (A ^ ℓ)`, and for any partition
   `p : Nat.Partition k`, `digraphHomCount (cycleCoverDigraph p) A` factors over `Finset.Icc 1 k`
   (and `Finset.Icc 1 n` when `k ≤ n`) as `∏ ℓ, (Matrix.trace (A ^ ℓ)) ^ (p.parts.count ℓ)`.
2. **Subgraph-to-embedding division via automorphisms**:
   `digraphEmbCount (cycleCoverDigraph p) A = (autCount (cycleCoverDigraph p) : R) * subCount p A`
   over any commutative semiring, yielding `subCount p A = embCount / autCount` over `[Field K]
   [CharZero K]` and `[CommRing R] [Algebra ℚ R]`.
3. **Partial determinants as homomorphism linear combinations**:
   `exists_principalMinorSum_eq_homCount_add_lowerOrder` and
   `exists_partialDet_eq_homCount_add_lowerOrder` express `A.principalMinorSum k` and
   `partialDet k A` as the cycle-cover homomorphism sum plus lower-order multigraph homomorphism
   terms with strictly fewer than `k` vertices.
4. **Kronecker blow-ups, polynomial coefficient comparison, and the partition-trace formula**:
   `principalMinorSum_kroneckerBlowup` and `partialDet_kroneckerBlowup` prove
   `det_n(A ⊗ J_t) = t ^ n * det_n(A)`; polynomial vanishing on `ℕ` over `[CommRing R]
   [Algebra ℚ R]` eliminates all lower-order homomorphism terms, yielding
   `det_eq_sum_partition_homCount` and the main partition-trace determinant formula
   `det_eq_sum_partition_trace_pow`.
5. **General matrix-functional theorem and permanent sharpness witness**:
   `matrixFunctional_eq_sum_homCount` establishes the homomorphism representation for any
   reindexing-invariant matrix functional whose `n`-partial sums expand in `n`-vertex embeddings
   and that vanishes on matrices with two equal rows, instantiated on `Matrix.det`, together with
   an explicit `2 × 2` sharpness witness showing `Matrix.permanent` satisfies embedding expansion
   and reindexing invariance yet violates equal-row vanishing and the homomorphism identity
   (`2 ≠ 4`).

## Main declarations

* `Papers.arxiv_2204_10718.digraphHomCount_cycleDigraph`,
  `Papers.arxiv_2204_10718.digraphHomCount_cycleCoverDigraph`,
  `Papers.arxiv_2204_10718.digraphHomCount_cycleCoverDigraph_of_le`
* `Papers.arxiv_2204_10718.digraphEmbCount_cycleCoverDigraph_eq_autCount_mul_subCount`,
  `Papers.arxiv_2204_10718.subCount_eq_embCount_div_autCount`
* `Papers.arxiv_2204_10718.exists_principalMinorSum_eq_homCount_add_lowerOrder`,
  `Papers.arxiv_2204_10718.exists_partialDet_eq_homCount_add_lowerOrder`
* `Papers.arxiv_2204_10718.principalMinorSum_kroneckerBlowup`,
  `Papers.arxiv_2204_10718.partialDet_kroneckerBlowup`,
  `Papers.arxiv_2204_10718.principalMinorSum_kroneckerBlowup_eq_lifted_homCount`
* `Papers.arxiv_2204_10718.eq_zero_of_sum_natCast_pow_mul_eq_zero`,
  `Papers.arxiv_2204_10718.det_eq_sum_partition_homCount`,
  `Papers.arxiv_2204_10718.det_eq_sum_partition_trace_pow`,
  `Papers.arxiv_2204_10718.det_eq_sum_partition_neg_one_pow_trace_pow`
* `Papers.arxiv_2204_10718.matrixFunctional_eq_sum_homCount`,
  `Papers.arxiv_2204_10718.det_eq_sum_partition_homCount_of_matrixFunctional`,
  `Papers.arxiv_2204_10718.permanent_sharpness_witness`

## Source correspondence

* Section 2.2 (`\hom(C_\ell \to A) = \mathrm{tr}(A^\ell)`, `\label{eq: hom-cc}`,
  `\label{eq: sub-emb-aut}`, `\label{cor: det-hom}`, `\label{eq: det-hom}`):
  `digraphHomCount_cycleDigraph`, `digraphHomCount_cycleCoverDigraph`,
  `digraphHomCount_cycleCoverDigraph_of_le`,
  `digraphEmbCount_cycleCoverDigraph_eq_autCount_mul_subCount`,
  `subCount_eq_embCount_div_autCount`, `exists_principalMinorSum_eq_homCount_add_lowerOrder`,
  `exists_partialDet_eq_homCount_add_lowerOrder`.
* Section 2.3 (`\label{eq: lifted-det-hom}`, `\label{claim: det-blowup}`,
  `\label{eq: det-to-hom}`):
  `principalMinorSum_kroneckerBlowup`, `partialDet_kroneckerBlowup`,
  `principalMinorSum_kroneckerBlowup_eq_lifted_homCount`, `eq_zero_of_sum_natCast_pow_mul_eq_zero`,
  `det_eq_sum_partition_homCount`.
* Section 1 (`\label{eq: det-partsum}`) and Section 2.3 general functional remark:
  `det_eq_sum_partition_trace_pow`, `det_eq_sum_partition_neg_one_pow_trace_pow`,
  `matrixFunctional_eq_sum_homCount`, `det_eq_sum_partition_homCount_of_matrixFunctional`,
  `permanent_sharpness_witness`.
-/

public section

namespace Papers.arxiv_2204_10718

/-! ### 1. Cycle and Cycle-Cover Homomorphism Counts -/

section CycleHomCounts

private def finSnocEquiv (ι : Type*) (m : ℕ) : (Fin m → ι) × ι ≃ (Fin (m + 1) → ι) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last m))
  left_inv p := by ext i <;> simp
  right_inv f := Fin.snoc_init_self f

private def finConsEquiv (ι : Type*) (m : ℕ) : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv p := Prod.ext rfl (by ext i; simp)
  right_inv f := by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

private lemma pow_succ_apply_eq_sum_fin {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι ι R) :
    ∀ (m : ℕ) (x y : ι),
      (A ^ (m + 1)) x y =
        ∑ v : Fin m → ι,
          (∏ j : Fin m, A ((Fin.cons x v : Fin (m + 1) → ι) j.castSucc)
            ((Fin.cons x v : Fin (m + 1) → ι) j.succ)) *
          A ((Fin.cons x v : Fin (m + 1) → ι) (Fin.last m)) y
  | 0, x, y => by
    simp only [zero_add, pow_one, Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_zero,
      one_mul, Fin.last_zero, Fin.cons_zero]
  | m + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [pow_succ_apply_eq_sum_fin A m x, Finset.sum_mul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finSnocEquiv ι m) _ _ fun ⟨v, z⟩ ↦ ?_
    let f : Fin (m + 2) → ι := Fin.cons x (Fin.snoc v z)
    have hf : f = Fin.snoc (Fin.cons x v : Fin (m + 1) → ι) z :=
      Fin.cons_snoc_eq_snoc_cons x v z
    change ((∏ j : Fin m, A ((Fin.cons x v : Fin (m + 1) → ι) j.castSucc)
          ((Fin.cons x v : Fin (m + 1) → ι) j.succ)) *
        A ((Fin.cons x v : Fin (m + 1) → ι) (Fin.last m)) z) * A z y =
      (∏ j : Fin (m + 1), A (f j.castSucc) (f j.succ)) * A (f (Fin.last (m + 1))) y
    rw [hf, Fin.prod_univ_castSucc]
    simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last]

private lemma cycleNext_castSucc {m : ℕ} (j : Fin m) :
    cycleNext (j.castSucc : Fin (m + 1)) = j.succ := by
  apply Fin.ext
  rw [val_cycleNext]
  change (j.val + 1) % (m + 1) = j.val + 1
  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)

private lemma cycleNext_last (m : ℕ) :
    cycleNext (Fin.last m : Fin (m + 1)) = 0 := by
  apply Fin.ext
  rw [val_cycleNext]
  change (m + 1) % (m + 1) = 0
  exact Nat.mod_self (m + 1)

/-- For `1 ≤ ℓ`, the weighted homomorphism count from the directed `ℓ`-cycle `cycleDigraph ℓ`
into a square matrix `A` equals `Matrix.trace (A ^ ℓ)`. -/
theorem digraphHomCount_cycleDigraph {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (A : Matrix ι ι R) :
    digraphHomCount (cycleDigraph ℓ) A = Matrix.trace (A ^ ℓ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [digraphHomCount_of_functional (g := cycleNext)
    (fun _ _ ↦ cycleDigraph_adj_iff_eq_cycleNext)]
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, pow_succ_apply_eq_sum_fin A m]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (finConsEquiv ι m) _ _ fun ⟨x, v⟩ ↦ ?_).symm
  let f : Fin (m + 1) → ι := Fin.cons x v
  change (∏ j : Fin m, A (f j.castSucc) (f j.succ)) * A (f (Fin.last m)) x =
    ∏ i : Fin (m + 1), A (f i) (f (cycleNext i))
  rw [Fin.prod_univ_castSucc]
  simp_rw [cycleNext_castSucc, cycleNext_last]
  rfl

private def cycleCoverDigraphIsoSigma {k : ℕ} (p : Nat.Partition k) :
    (cycleCoverDigraph p).Iso
      (sigmaDigraph fun idx : Fin p.parts.toList.length ↦ cycleDigraph (p.parts.toList[idx.val]))
    where
  toEquiv := Equiv.refl _
  map_rel_iff' := cycleCoverDigraph_adj_sigma_iff.symm

/-- The weighted homomorphism count from `cycleCoverDigraph p` into `A` factors as the product of
power traces `∏ ℓ ∈ Finset.Icc 1 k, (Matrix.trace (A ^ ℓ)) ^ (p.parts.count ℓ)`. -/
theorem digraphHomCount_cycleCoverDigraph {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] {k : ℕ} (p : Nat.Partition k) (A : Matrix ι ι R) :
    digraphHomCount (cycleCoverDigraph p) A =
      ∏ ℓ ∈ Finset.Icc 1 k, (Matrix.trace (A ^ ℓ)) ^ (p.parts.count ℓ) := by
  rw [digraphHomCount_congr_iso (cycleCoverDigraphIsoSigma p) A, digraphHomCount_sigma]
  have hterm :
      (∏ idx : Fin p.parts.toList.length,
          digraphHomCount (cycleDigraph (p.parts.toList[idx.val])) A) =
        ∏ idx : Fin p.parts.toList.length, Matrix.trace (A ^ p.parts.toList[idx.val]) :=
    Finset.prod_congr rfl fun idx _ ↦
      digraphHomCount_cycleDigraph (one_le_getElem_parts_toList p idx) A
  rw [hterm]
  exact prod_parts_toList_eq_prod_Icc p (fun ℓ ↦ Matrix.trace (A ^ ℓ))

/-- Variant of `digraphHomCount_cycleCoverDigraph` indexed over `Finset.Icc 1 n` when `k ≤ n`. -/
theorem digraphHomCount_cycleCoverDigraph_of_le {R : Type*} [CommSemiring R] {k n : ℕ}
    (hkn : k ≤ n) (p : Nat.Partition k) (A : Matrix (Fin n) (Fin n) R) :
    digraphHomCount (cycleCoverDigraph p) A =
      ∏ ℓ ∈ Finset.Icc 1 n, (Matrix.trace (A ^ ℓ)) ^ (p.parts.count ℓ) := by
  rw [digraphHomCount_cycleCoverDigraph p A]
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hkn) fun ℓ hℓn hℓk ↦ ?_
  have hgt : k < ℓ := by
    rcases Finset.mem_Icc.mp hℓn with ⟨h1, _⟩
    by_contra hle
    exact hℓk (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
  have hnot : ℓ ∉ p.parts := fun hm ↦ by have := Nat.Partition.le_of_mem_parts hm; omega
  rw [Multiset.count_eq_zero_of_notMem hnot, pow_zero]

end CycleHomCounts

/-! ### 2. Subgraph vs. Embedding Counts via Automorphisms -/

section SubgraphEmbeddingBridge

/-- Over any commutative semiring `R`, the embedding count from `cycleCoverDigraph p` into `A`
equals `autCount (cycleCoverDigraph p) * subCount p A`. -/
theorem digraphEmbCount_cycleCoverDigraph_eq_autCount_mul_subCount {R : Type*} [CommSemiring R]
    {n k : ℕ} (p : Nat.Partition k) (A : Matrix (Fin n) (Fin n) R) :
    digraphEmbCount (cycleCoverDigraph p) A =
      (autCount (cycleCoverDigraph p) : R) * subCount p A := by
  rw [digraphEmbCount_of_functional (g := cycleCoverNext p)
    (fun _ _ ↦ cycleCoverDigraph_adj_iff)]
  simp_rw [← prod_edges_inducedCycleCover p _ A]
  let t : Finset (PartialCycleCover n k) := Finset.univ.filter (fun C ↦ C.format = p)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := t) (g := inducedCycleCover p)
    (fun f _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, format_inducedCycleCover p f⟩)]
  rw [subCount_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hsum :
      (∑ f ∈ Finset.univ.filter (fun f : CycleCoverVertex p ↪ Fin n ↦ inducedCycleCover p f = C),
          ∏ e ∈ (inducedCycleCover p f).edges, A e.1 e.2) =
        ∑ _ ∈ Finset.univ.filter (fun f : CycleCoverVertex p ↪ Fin n ↦ inducedCycleCover p f = C),
          ∏ e ∈ C.edges, A e.1 e.2 :=
    Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul,
    card_fiber_inducedCycleCover p C (Finset.mem_filter.mp hC).2]

/-- Over any `ℚ`-algebra `R`, `subCount p A` equals `(autCount (cycleCoverDigraph p) : ℚ)⁻¹` times
`digraphEmbCount (cycleCoverDigraph p) A`. -/
theorem subCount_eq_rat_inv_autCount_mul_embCount {R : Type*} [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (p : Nat.Partition k) (A : Matrix (Fin n) (Fin n) R) :
    subCount p A =
      algebraMap ℚ R ((autCount (cycleCoverDigraph p) : ℚ)⁻¹) *
        digraphEmbCount (cycleCoverDigraph p) A := by
  have hpos : (autCount (cycleCoverDigraph p) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (autCount_pos (cycleCoverDigraph p)).ne'
  rw [digraphEmbCount_cycleCoverDigraph_eq_autCount_mul_subCount, ← mul_assoc]
  have hcast : (autCount (cycleCoverDigraph p) : R) =
      algebraMap ℚ R (autCount (cycleCoverDigraph p) : ℚ) := by simp
  rw [hcast, ← map_mul, inv_mul_cancel₀ hpos, map_one, one_mul]

/-- Over any field `K` of characteristic zero, `subCount p A` equals the embedding count from
`cycleCoverDigraph p` divided by `autCount (cycleCoverDigraph p)`. -/
theorem subCount_eq_embCount_div_autCount {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (p : Nat.Partition k) (A : Matrix (Fin n) (Fin n) K) :
    subCount p A =
      digraphEmbCount (cycleCoverDigraph p) A / (autCount (cycleCoverDigraph p) : K) := by
  have hpos : (autCount (cycleCoverDigraph p) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (autCount_pos (cycleCoverDigraph p)).ne'
  rw [digraphEmbCount_cycleCoverDigraph_eq_autCount_mul_subCount, mul_div_cancel_left₀ _ hpos]

end SubgraphEmbeddingBridge

/-! ### 3. Partial Determinants as Homomorphism Linear Combinations -/

section PartialDetHomExpansion

private lemma quiverHomCount_reindex (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    (e : ι ≃ κ) (A : Matrix ι ι R) :
    quiverHomCount V (Matrix.reindex e e A) = quiverHomCount V A := by
  rw [quiverHomCount_def, quiverHomCount_def]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) e.symm) _ _ fun f ↦ ?_
  refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun v _ ↦
    Finset.prod_congr rfl fun _ _ ↦ ?_
  simp [Matrix.reindex_apply, Equiv.arrowCongr]

private lemma quiverEmbCount_reindex (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    (e : ι ≃ κ) (A : Matrix ι ι R) :
    quiverEmbCount V (Matrix.reindex e e A) = quiverEmbCount V A := by
  rw [quiverEmbCount_def, quiverEmbCount_def]
  refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl V) e.symm) _ _ fun f ↦ ?_
  refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun v _ ↦
    Finset.prod_congr rfl fun _ _ ↦ ?_
  simp [Matrix.reindex_apply, Equiv.embeddingCongr]

/-- Reindexing rows and columns by the same equivalence preserves `digraphHomCount`. -/
theorem digraphHomCount_reindex {V ι κ R : Type*} [Fintype V] [Fintype ι] [Fintype κ]
    [CommSemiring R] (P : Digraph V) (e : ι ≃ κ) (A : Matrix ι ι R) :
    digraphHomCount P (Matrix.reindex e e A) = digraphHomCount P A :=
  quiverHomCount_reindex (DigraphQuiver P) e A

/-- Reindexing rows and columns by the same equivalence preserves `digraphEmbCount`. -/
theorem digraphEmbCount_reindex {V ι κ R : Type*} [Fintype V] [Fintype ι] [Fintype κ]
    [CommSemiring R] (P : Digraph V) (e : ι ≃ κ) (A : Matrix ι ι R) :
    digraphEmbCount P (Matrix.reindex e e A) = digraphEmbCount P A :=
  quiverEmbCount_reindex (DigraphQuiver P) e A

/-- Reindexing rows and columns by the same equivalence preserves `DiMultigraph.homCount`. -/
theorem diMultigraph_homCount_reindex (F : DiMultigraph) {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] (e : ι ≃ κ) (A : Matrix ι ι R) :
    F.homCount (Matrix.reindex e e A) = F.homCount A := by
  induction F using Quotient.inductionOn with
  | h x =>
    change quiverHomCount (DiMultigraph.MatrixQuiver x.2) (Matrix.reindex e e A) =
      quiverHomCount (DiMultigraph.MatrixQuiver x.2) A
    exact quiverHomCount_reindex (DiMultigraph.MatrixQuiver x.2) e A

/-- Reindexing rows and columns by the same equivalence preserves `DiMultigraph.embCount`. -/
theorem diMultigraph_embCount_reindex (F : DiMultigraph) {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] (e : ι ≃ κ) (A : Matrix ι ι R) :
    F.embCount (Matrix.reindex e e A) = F.embCount A := by
  induction F using Quotient.inductionOn with
  | h x =>
    change quiverEmbCount (DiMultigraph.MatrixQuiver x.2) (Matrix.reindex e e A) =
      quiverEmbCount (DiMultigraph.MatrixQuiver x.2) A
    exact quiverEmbCount_reindex (DiMultigraph.MatrixQuiver x.2) e A

/-- Expansion of `partialDet k A` over any `ℚ`-algebra `R` in terms of embedding counts from
canonical cycle-cover digraphs. -/
theorem partialDet_eq_sum_partition_embCount_algebra {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    partialDet k A =
      ∑ p : Nat.Partition k,
        algebraMap ℚ R ((cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ)) *
          digraphEmbCount (cycleCoverDigraph p) A := by
  rw [partialDet_eq_sum_partition_subCount]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [subCount_eq_rat_inv_autCount_mul_embCount, zsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [div_eq_mul_inv, map_mul]
  congr 1
  simp

/-- Expansion of `partialDet k A` over a field `K` of characteristic zero in terms of embedding
counts from canonical cycle-cover digraphs. -/
theorem partialDet_eq_sum_partition_embCount {K : Type*} [Field K] [CharZero K] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    partialDet k A =
      ∑ p : Nat.Partition k,
        (cycleCoverSign p : K) / (autCount (cycleCoverDigraph p) : K) *
          digraphEmbCount (cycleCoverDigraph p) A := by
  rw [partialDet_eq_sum_partition_embCount_algebra]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [map_div₀]

/-- Unconditional expansion of `A.principalMinorSum k` on any finite index type `ι` and
`ℚ`-algebra `R` in terms of embedding counts from canonical `k`-partial cycle covers. -/
theorem principalMinorSum_eq_sum_partition_embCount {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (k : ℕ) (A : Matrix ι ι R) :
    A.principalMinorSum k =
      ∑ p : Nat.Partition k,
        algebraMap ℚ R ((cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ)) *
          digraphEmbCount (cycleCoverDigraph p) A := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← Matrix.principalMinorSum_reindex e A k, ← partialDet_eq_principalMinorSum,
    partialDet_eq_sum_partition_embCount_algebra]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [digraphEmbCount_reindex]

private noncomputable def evalHomRat {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
    (A : Matrix ι ι R) : (DiMultigraph →₀ ℚ) →+ R :=
  Finsupp.liftAddHom fun F : DiMultigraph ↦
    { toFun := fun c : ℚ ↦ algebraMap ℚ R c * F.homCount A
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [add_mul] }

private lemma evalHomRat_apply {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
    (A : Matrix ι ι R) (μ : DiMultigraph →₀ ℚ) :
    evalHomRat A μ = μ.sum (fun F c ↦ algebraMap ℚ R c * F.homCount A) := rfl

private lemma evalHomRat_mapRange_mul {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
    (A : Matrix ι ι R) (q : ℚ) (β : DiMultigraph →₀ ℤ) :
    evalHomRat A (β.mapRange (fun c : ℤ ↦ q * (c : ℚ)) (by simp)) =
      algebraMap ℚ R q * β.sum (fun F c ↦ c • F.homCount A) := by
  rw [evalHomRat_apply, Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_mul, mul_assoc, zsmul_eq_mul]
  congr 1
  simp

/-- Every `k`-principal minor sum decomposes universally over all finite index types `ι` and
`ℚ`-algebras `R` into the cycle-cover homomorphism sum plus finitely many lower-order multigraph
homomorphism terms with strictly fewer than `k` vertices (and nonempty when `1 ≤ k`). -/
theorem exists_principalMinorSum_eq_homCount_add_lowerOrder (k : ℕ) :
    ∃ α : DiMultigraph →₀ ℚ,
      (∀ F ∈ α.support, F.vertexCard < k ∧ (1 ≤ k → 1 ≤ F.vertexCard)) ∧
      ∀ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
        (A : Matrix ι ι R),
        A.principalMinorSum k =
          (∑ p : Nat.Partition k,
            algebraMap ℚ R ((cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ)) *
              digraphHomCount (cycleCoverDigraph p) A) +
            α.sum (fun F c ↦ algebraMap ℚ R c * F.homCount A) := by
  classical
  let H : Nat.Partition k → DiMultigraph := fun p ↦ DiMultigraph.ofDigraph (cycleCoverDigraph p)
  have hcard : ∀ p : Nat.Partition k, (H p).vertexCard = k := fun p ↦ by
    simpa [H] using card_cycleCoverVertex p
  choose β hβ_supp hβ_eq using
    fun p : Nat.Partition k ↦ exists_embCount_eq_homCount_add_lowerOrder (H p)
  let q : Nat.Partition k → ℚ :=
    fun p ↦ (cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ)
  let γ : Nat.Partition k → (DiMultigraph →₀ ℚ) :=
    fun p ↦ (β p).mapRange (fun c : ℤ ↦ q p * (c : ℚ)) (by simp)
  let α : DiMultigraph →₀ ℚ := ∑ p : Nat.Partition k, γ p
  refine ⟨α, ?_, ?_⟩
  · intro F hF
    have hαne : (∑ p : Nat.Partition k, γ p F) ≠ 0 := by
      rw [← Finset.sum_apply']
      exact Finsupp.mem_support_iff.mp hF
    obtain ⟨p, -, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hαne
    have hβne : (β p) F ≠ 0 := by
      intro hz
      apply hpne
      change q p * (((β p) F : ℤ) : ℚ) = 0
      rw [hz, Int.cast_zero, mul_zero]
    have hbound := hβ_supp p F (Finsupp.mem_support_iff.mpr hβne)
    rwa [hcard p] at hbound
  · intro ι R _ _ _ _ A
    rw [principalMinorSum_eq_sum_partition_embCount]
    have hemb : ∀ p : Nat.Partition k,
        digraphEmbCount (cycleCoverDigraph p) A =
          digraphHomCount (cycleCoverDigraph p) A + (β p).sum (fun F c ↦ c • F.homCount A) := by
      intro p
      have h := hβ_eq p A
      simpa [H] using h
    simp_rw [hemb, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← evalHomRat_apply A α, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (evalHomRat_mapRange_mul A (q p) (β p)).symm

/-- Homomorphism-plus-lower-order expansion of `partialDet k A` over any field `K` of
characteristic zero. -/
theorem exists_partialDet_eq_homCount_add_lowerOrder (n k : ℕ) :
    ∃ α : DiMultigraph →₀ ℚ,
      (∀ F ∈ α.support, F.vertexCard < k) ∧
      ∀ {K : Type*} [Field K] [CharZero K] (A : Matrix (Fin n) (Fin n) K),
        partialDet k A =
          (∑ p : Nat.Partition k,
            (cycleCoverSign p : K) / (autCount (cycleCoverDigraph p) : K) *
              digraphHomCount (cycleCoverDigraph p) A) +
            α.sum (fun F c ↦ (c : K) * F.homCount A) := by
  obtain ⟨α, hsupp, heq⟩ := exists_principalMinorSum_eq_homCount_add_lowerOrder k
  refine ⟨α, fun F hF ↦ (hsupp F hF).1, fun {K} _ _ A ↦ ?_⟩
  rw [partialDet_eq_principalMinorSum, heq A]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [map_div₀]

end PartialDetHomExpansion

/-! ### 4. Kronecker Blow-Up of Partial Determinants -/

section KroneckerPartialDet

private lemma card_powersetCard_injOn_fst (n t : ℕ) :
    (((Finset.univ : Finset (Fin n × Fin t)).powersetCard n).filter
        (fun S : Finset (Fin n × Fin t) ↦
          Set.InjOn Prod.fst (S : Set (Fin n × Fin t)))).card = t ^ n := by
  classical
  let mkS : (Fin n → Fin t) → Finset (Fin n × Fin t) := fun g ↦
    Finset.univ.map ⟨fun i ↦ (i, g i), fun _ _ h ↦ congrArg Prod.fst h⟩
  have hmem : ∀ g ∈ (Finset.univ : Finset (Fin n → Fin t)),
      mkS g ∈ ((Finset.univ : Finset (Fin n × Fin t)).powersetCard n).filter
        (fun S : Finset (Fin n × Fin t) ↦ Set.InjOn Prod.fst (S : Set (Fin n × Fin t))) :=
    fun g _ ↦ by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · simp [mkS]
      · intro x hx y hy hxy
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
        have hij : i = j := hxy
        subst hij
        rfl
  have hinj : ∀ g₁ ∈ (Finset.univ : Finset (Fin n → Fin t)),
      ∀ g₂ ∈ (Finset.univ : Finset (Fin n → Fin t)), mkS g₁ = mkS g₂ → g₁ = g₂ := by
    intro g₁ _ g₂ _ heq
    funext i
    have hi : (i, g₁ i) ∈ mkS g₂ := by
      rw [← heq]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases Finset.mem_map.mp hi with ⟨j, _, hj⟩
    change (j, g₂ j) = (i, g₁ i) at hj
    have hij : j = i := congrArg Prod.fst hj
    subst hij
    exact (congrArg Prod.snd hj).symm
  have hsurj : ∀ S ∈ ((Finset.univ : Finset (Fin n × Fin t)).powersetCard n).filter
        (fun S : Finset (Fin n × Fin t) ↦ Set.InjOn Prod.fst (S : Set (Fin n × Fin t))),
      ∃ g, ∃ (_ : g ∈ (Finset.univ : Finset (Fin n → Fin t))), mkS g = S := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSc, hSinj⟩
    have hcard : S.card = n := (Finset.mem_powersetCard.mp hSc).2
    have himg : S.image Prod.fst = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hSinj, hcard, Fintype.card_fin]
    have hex : ∀ i : Fin n, ∃ b : Fin t, (i, b) ∈ S := fun i ↦ by
      have hi : i ∈ S.image Prod.fst := himg ▸ Finset.mem_univ i
      rcases Finset.mem_image.mp hi with ⟨⟨i', b⟩, hib, hi'⟩
      dsimp at hi'
      subst hi'
      exact ⟨b, hib⟩
    let g : Fin n → Fin t := fun i ↦ Classical.choose (hex i)
    refine ⟨g, Finset.mem_univ g, ?_⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact Classical.choose_spec (hex i)
    · rw [hcard]
      simp [mkS]
  have hbij := Finset.card_bij (fun g _ ↦ mkS g) hmem hinj hsurj
  have hfun : (Finset.univ : Finset (Fin n → Fin t)).card = t ^ n := by
    rw [Finset.card_univ]
    convert (Fintype.card_fun (α := Fin n) (β := Fin t)) <;> exact (Fintype.card_fin _).symm
  rw [← hbij, hfun]

private lemma equiv_of_injOn_fst {n t : ℕ} {S : Finset (Fin n × Fin t)}
    (hcard : S.card = n) (hinj : Set.InjOn Prod.fst (S : Set (Fin n × Fin t))) :
    Function.Bijective (fun s : S ↦ s.1.1) := by
  refine (Fintype.bijective_iff_injective_and_card (fun s : S ↦ s.1.1)).mpr ⟨?_, ?_⟩
  · intro s₁ s₂ h
    exact Subtype.ext (hinj s₁.2 s₂.2 h)
  · rw [Fintype.card_coe, hcard, Fintype.card_fin]

/-- Under Kronecker blow-up with the `t × t` all-ones matrix, the `n`-th principal minor sum of
an `n × n` matrix scales by `t ^ n`. -/
theorem principalMinorSum_kroneckerBlowup {R : Type*} [CommRing R] {n : ℕ} (t : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    (kroneckerBlowup t A).principalMinorSum n = (t : R) ^ n * A.principalMinorSum n := by
  classical
  rw [Matrix.principalMinorSum_def]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin n × Fin t)).powersetCard n)
    (fun S : Finset (Fin n × Fin t) ↦ Set.InjOn Prod.fst (S : Set (Fin n × Fin t)))]
  have hzero :
      ∑ S ∈ ((Finset.univ : Finset (Fin n × Fin t)).powersetCard n).filter
          (fun S : Finset (Fin n × Fin t) ↦ ¬ Set.InjOn Prod.fst (S : Set (Fin n × Fin t))),
        (kroneckerBlowup t A).principalMinor S = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hnot : ¬ Set.InjOn Prod.fst (S : Set (Fin n × Fin t)) := (Finset.mem_filter.mp hS).2
    have hex : ∃ x ∈ S, ∃ y ∈ S, x.1 = y.1 ∧ x ≠ y := by
      by_contra h
      push Not at h
      exact hnot fun x hx y hy hxy ↦ h x hx y hy hxy
    rcases hex with ⟨x, hx, y, hy, hfst, hne⟩
    rw [Matrix.principalMinor_def]
    refine Matrix.det_zero_of_row_eq (i := ⟨x, hx⟩) (j := ⟨y, hy⟩)
      (fun hxy ↦ hne (Subtype.ext_iff.mp hxy)) ?_
    ext j
    simp [Matrix.submatrix_apply, hfst]
  have hconst :
      ∑ S ∈ ((Finset.univ : Finset (Fin n × Fin t)).powersetCard n).filter
          (fun S : Finset (Fin n × Fin t) ↦ Set.InjOn Prod.fst (S : Set (Fin n × Fin t))),
        (kroneckerBlowup t A).principalMinor S =
      ∑ _ ∈ ((Finset.univ : Finset (Fin n × Fin t)).powersetCard n).filter
          (fun S : Finset (Fin n × Fin t) ↦ Set.InjOn Prod.fst (S : Set (Fin n × Fin t))),
        A.principalMinorSum n := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rcases Finset.mem_filter.mp hS with ⟨hSc, hSinj⟩
    let eS : S ≃ Fin n :=
      Equiv.ofBijective (fun s : S ↦ s.1.1)
        (equiv_of_injOn_fst (Finset.mem_powersetCard.mp hSc).2 hSinj)
    rw [Matrix.principalMinor_def]
    have hmat :
        (kroneckerBlowup t A).submatrix (Subtype.val : S → Fin n × Fin t) Subtype.val =
          A.submatrix eS eS := by
      ext r c
      simp [eS]
    rw [hmat, Matrix.det_submatrix_equiv_self eS A, ← A.principalMinorSum_card, Fintype.card_fin]
  rw [hzero, add_zero, hconst, Finset.sum_const, card_powersetCard_injOn_fst, nsmul_eq_mul,
    Nat.cast_pow]

/-- Partial-determinant form of `principalMinorSum_kroneckerBlowup` reindexed to `Fin (n * t)`. -/
theorem partialDet_kroneckerBlowup {R : Type*} [CommRing R] {n : ℕ} (t : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    partialDet n ((kroneckerBlowup t A).reindex finProdFinEquiv finProdFinEquiv) =
      (t : R) ^ n * partialDet n A := by
  rw [partialDet_eq_principalMinorSum, Matrix.principalMinorSum_reindex,
    principalMinorSum_kroneckerBlowup, ← partialDet_eq_principalMinorSum]

/-- Lifting the homomorphism-plus-lower-order expansion of `principalMinorSum` along a Kronecker
blow-up `kroneckerBlowup t A` for an explicit lower-order coefficient family `α`. -/
theorem principalMinorSum_kroneckerBlowup_eq_lifted_homCount_of {n : ℕ}
    {R : Type*} [CommRing R] [Algebra ℚ R] (α : DiMultigraph →₀ ℚ)
    (hα : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι R),
      B.principalMinorSum n =
        (∑ p : Nat.Partition n,
          algebraMap ℚ R ((cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ)) *
            digraphHomCount (cycleCoverDigraph p) B) +
          α.sum (fun F c ↦ algebraMap ℚ R c * F.homCount B))
    (t : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    (kroneckerBlowup t A).principalMinorSum n =
      (t : R) ^ n *
        (∑ p : Nat.Partition n,
          algebraMap ℚ R ((cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ)) *
            digraphHomCount (cycleCoverDigraph p) A) +
      α.sum (fun F c ↦ (t : R) ^ F.vertexCard * (algebraMap ℚ R c * F.homCount A)) := by
  rw [hα (kroneckerBlowup t A)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [digraphHomCount_kroneckerBlowup, card_cycleCoverVertex]
    ring
  · refine Finset.sum_congr rfl fun F _ ↦ ?_
    dsimp only
    rw [DiMultigraph.homCount_kroneckerBlowup]
    ring

/-- Polynomial lift of the `n`-th principal minor sum of `kroneckerBlowup t A` into powers of `t`
with lower-order multigraph terms of degree strictly less than `n`. -/
theorem principalMinorSum_kroneckerBlowup_eq_lifted_homCount {n : ℕ} :
    ∃ α : DiMultigraph →₀ ℚ,
      (∀ F ∈ α.support, F.vertexCard < n ∧ (1 ≤ n → 1 ≤ F.vertexCard)) ∧
      ∀ {R : Type*} [CommRing R] [Algebra ℚ R] (t : ℕ) (A : Matrix (Fin n) (Fin n) R),
        (kroneckerBlowup t A).principalMinorSum n =
          (t : R) ^ n *
            (∑ p : Nat.Partition n,
              algebraMap ℚ R ((cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ)) *
                digraphHomCount (cycleCoverDigraph p) A) +
          α.sum (fun F c ↦ (t : R) ^ F.vertexCard * (algebraMap ℚ R c * F.homCount A)) := by
  obtain ⟨α, hsupp, heq⟩ := exists_principalMinorSum_eq_homCount_add_lowerOrder n
  exact ⟨α, hsupp, fun t A ↦
    principalMinorSum_kroneckerBlowup_eq_lifted_homCount_of α (fun B ↦ heq B) t A⟩

end KroneckerPartialDet

/-! ### 5. Polynomial Coefficient Comparison and Partition-Trace Determinant Formula -/

section PolynomialAndMainFormula

/-- Over any `ℚ`-algebra `R`, a polynomial `∑ d ≤ N, c d * t ^ d` that vanishes at every natural
number `t : ℕ` has all coefficients `c d = 0` for `d ≤ N`. -/
theorem eq_zero_of_sum_natCast_pow_mul_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R] :
    ∀ {N : ℕ} {c : ℕ → R},
      (∀ t : ℕ, ∑ d ∈ Finset.range (N + 1), (t : R) ^ d * c d = 0) →
      ∀ d ≤ N, c d = 0
  | 0, c, h, d, hd => by
    have h0 := h 0
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, pow_zero, one_mul] at h0
    have hd0 : d = 0 := by omega
    subst hd0
    exact h0
  | M + 1, c, h, d, hd => by
    have h0 := h 0
    rw [Finset.sum_range_succ'] at h0
    have hz : (∑ i ∈ Finset.range (M + 1), ((0 : ℕ) : R) ^ (i + 1) * c (i + 1)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hz, zero_add, Nat.cast_zero, pow_zero, one_mul] at h0
    have hshift : ∀ s : ℕ, ∑ i ∈ Finset.range (M + 1), ((s : R) + 1) ^ i * c (i + 1) = 0 := by
      intro s
      have hs := h (s + 1)
      rw [Finset.sum_range_succ', h0, mul_zero, add_zero] at hs
      have hfac :
          (∑ i ∈ Finset.range (M + 1), ((s + 1 : ℕ) : R) ^ (i + 1) * c (i + 1)) =
            ((s + 1 : ℕ) : R) *
              ∑ i ∈ Finset.range (M + 1), ((s + 1 : ℕ) : R) ^ i * c (i + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ', mul_assoc]
      rw [hfac] at hs
      have hne : ((s + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
      have hinv : algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * ((s + 1 : ℕ) : R) = 1 := by
        have hcast : ((s + 1 : ℕ) : R) = algebraMap ℚ R ((s + 1 : ℕ) : ℚ) := by simp
        rw [hcast, ← map_mul, inv_mul_cancel₀ hne, map_one]
      have hmul := congrArg (algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * ·) hs
      rw [← mul_assoc, hinv, one_mul, mul_zero] at hmul
      simpa [Nat.cast_add, Nat.cast_one] using hmul
    let Q : Polynomial R :=
      ∑ i ∈ Finset.range (M + 1), Polynomial.C (c (i + 1)) * (Polynomial.X + 1) ^ i
    have hdeg : Q.natDegree ≤ M := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hx1 : (Polynomial.X + (1 : Polynomial R)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by
          have hX : (Polynomial.X : Polynomial R).natDegree ≤ 1 := Polynomial.natDegree_X_le
          have h1 : (1 : Polynomial R).natDegree = 0 := Polynomial.natDegree_one
          omega)
      exact (Nat.mul_le_mul_left i hx1).trans (by simpa using hiM)
    have hQ_sum : Q = ∑ i ∈ Finset.range (M + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
      simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
        Q.as_sum_range' (M + 1) (Nat.lt_succ_of_le hdeg)
    have hQ_eval : ∀ s : ℕ, ∑ i ∈ Finset.range (M + 1), (s : R) ^ i * Q.coeff i = 0 := by
      intro s
      have h1 : Q.eval (s : R) = 0 := by
        dsimp [Q]
        rw [Polynomial.eval_finsetSum]
        simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, mul_comm (c _)]
        exact hshift s
      have h2 : Q.eval (s : R) = ∑ i ∈ Finset.range (M + 1), (s : R) ^ i * Q.coeff i := by
        conv_lhs => rw [hQ_sum]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, mul_comm (Q.coeff i)]
      exact h2.symm.trans h1
    have hQ_coeff : ∀ i ≤ M, Q.coeff i = 0 :=
      eq_zero_of_sum_natCast_pow_mul_eq_zero hQ_eval
    have hQ_zero : Q = 0 := by
      rw [hQ_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hQ_coeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), map_zero, zero_mul]
    have hcomp : Q.comp (Polynomial.X - 1) =
        ∑ i ∈ Finset.range (M + 1), Polynomial.C (c (i + 1)) * Polynomial.X ^ i := by
      dsimp [Q]
      rw [Polynomial.comp, Polynomial.eval₂_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_add,
        Polynomial.eval₂_X, Polynomial.eval₂_one, sub_add_cancel]
    have hcomp0 : (∑ i ∈ Finset.range (M + 1), Polynomial.C (c (i + 1)) * Polynomial.X ^ i) = 0 :=
      by rw [← hcomp, hQ_zero, Polynomial.zero_comp]
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · exact h0
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
      have hjM : j ≤ M := Nat.le_of_succ_le_succ hd
      have hcj := congrArg (fun P : Polynomial R ↦ P.coeff j) hcomp0
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcj
      rw [Finset.sum_eq_single j] at hcj
      · simpa using hcj
      · intro i _ hij
        simp [hij.symm]
      · intro hj_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjM)) hj_not

/-- Over any `ℚ`-algebra `R`, `A.det` equals the cycle-cover homomorphism combination without
lower-order terms. -/
theorem det_eq_sum_partition_homCount_algebra {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.det =
      ∑ p : Nat.Partition n,
        algebraMap ℚ R ((cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ)) *
          digraphHomCount (cycleCoverDigraph p) A := by
  classical
  obtain ⟨α, hα_supp, hα_eq⟩ := principalMinorSum_kroneckerBlowup_eq_lifted_homCount (n := n)
  let L : R := ∑ p : Nat.Partition n,
    algebraMap ℚ R ((cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ)) *
      digraphHomCount (cycleCoverDigraph p) A
  let c : ℕ → R := fun d ↦
    if d = n then L - A.det
    else ∑ F ∈ α.support with F.vertexCard = d, algebraMap ℚ R (α F) * F.homCount A
  have hvanish : ∀ t : ℕ, ∑ d ∈ Finset.range (n + 1), (t : R) ^ d * c d = 0 := by
    intro t
    rw [Finset.sum_range_succ]
    have hcn : c n = L - A.det := by simp [c]
    have hlower :
        (∑ d ∈ Finset.range n, (t : R) ^ d * c d) =
          α.sum (fun F q ↦ (t : R) ^ F.vertexCard * (algebraMap ℚ R q * F.homCount A)) := by
      have hterm :
          (∑ d ∈ Finset.range n, (t : R) ^ d * c d) =
            ∑ d ∈ Finset.range n, ∑ F ∈ α.support with F.vertexCard = d,
              (t : R) ^ F.vertexCard * (algebraMap ℚ R (α F) * F.homCount A) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hne : d ≠ n := (Finset.mem_range.mp hd).ne
        simp only [c, hne, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        rw [(Finset.mem_filter.mp hF).2]
      rw [hterm]
      rw [Finset.sum_fiberwise_of_maps_to (s := α.support) (t := Finset.range n)
        (g := DiMultigraph.vertexCard)
        (fun F hF ↦ Finset.mem_range.mpr (hα_supp F hF).1)]
      rfl
    rw [hcn, hlower]
    have h1 := principalMinorSum_kroneckerBlowup t A
    have h2 := hα_eq t A
    have hcard : A.principalMinorSum n = A.det := by simpa using A.principalMinorSum_card
    rw [hcard] at h1
    change (kroneckerBlowup t A).principalMinorSum n = (t : R) ^ n * L + _ at h2
    calc (α.sum fun F q ↦ (t : R) ^ F.vertexCard * (algebraMap ℚ R q * F.homCount A)) +
          (t : R) ^ n * (L - A.det)
        = ((t : R) ^ n * L +
            α.sum fun F q ↦ (t : R) ^ F.vertexCard * (algebraMap ℚ R q * F.homCount A)) -
          (t : R) ^ n * A.det := by ring
      _ = (kroneckerBlowup t A).principalMinorSum n -
          (kroneckerBlowup t A).principalMinorSum n := by rw [← h2, ← h1]
      _ = 0 := sub_self _
  have hcn0 : c n = 0 := eq_zero_of_sum_natCast_pow_mul_eq_zero hvanish n (le_refl n)
  have hL : L - A.det = 0 := by simpa [c] using hcn0
  exact (sub_eq_zero.mp hL).symm

/-- Over any field `K` of characteristic zero, `A.det` equals the cycle-cover homomorphism
combination `∑ p : Nat.Partition n, sgn(C_p) / aut(C_p) * hom(C_p → A)`. -/
theorem det_eq_sum_partition_homCount {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.det =
      ∑ p : Nat.Partition n,
        (cycleCoverSign p : K) / (autCount (cycleCoverDigraph p) : K) *
          digraphHomCount (cycleCoverDigraph p) A := by
  rw [det_eq_sum_partition_homCount_algebra]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [map_div₀]

/-- Partition-trace determinant formula over any `ℚ`-algebra `R`. -/
theorem det_eq_sum_partition_trace_pow_algebra {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.det = (-1 : R) ^ n * ∑ p : Nat.Partition n, (-1 : R) ^ p.parts.card *
      ∏ ℓ ∈ Finset.Icc 1 n,
        algebraMap ℚ R ((((p.parts.count ℓ).factorial * ℓ ^ (p.parts.count ℓ) : ℕ) : ℚ)⁻¹) *
          (Matrix.trace (A ^ ℓ)) ^ (p.parts.count ℓ) := by
  rw [det_eq_sum_partition_homCount_algebra, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [cycleCoverSign_def, autCount_cycleCoverDigraph_of_le (le_refl n) p,
    digraphHomCount_cycleCoverDigraph_of_le (le_refl n) p A]
  rw [div_eq_mul_inv, map_mul]
  have hsgn : algebraMap ℚ R (((-1 : ℤ) ^ (n + p.parts.card) : ℤ) : ℚ) =
      (-1 : R) ^ n * (-1 : R) ^ p.parts.card := by
    simp [pow_add]
  have haut :
      algebraMap ℚ R (((∏ ℓ ∈ Finset.Icc 1 n,
          (p.parts.count ℓ).factorial * ℓ ^ (p.parts.count ℓ) : ℕ) : ℚ)⁻¹) =
        ∏ ℓ ∈ Finset.Icc 1 n,
          algebraMap ℚ R ((((p.parts.count ℓ).factorial * ℓ ^ (p.parts.count ℓ) : ℕ) : ℚ)⁻¹) := by
    rw [Nat.cast_prod, ← Finset.prod_inv_distrib, map_prod]
  rw [hsgn, haut, mul_assoc ((-1 : R) ^ n * (-1 : R) ^ p.parts.card),
    ← Finset.prod_mul_distrib, mul_assoc ((-1 : R) ^ n)]

/-- **Main partition-trace determinant formula**: for any `n × n` matrix `A` over a field `K` of
characteristic zero,
`det(A) = (-1)^n ∑_{p ⊢ n} (-1)^{|p|} ∏_{ℓ=1}^n tr(A^ℓ)^{s_ℓ(p)} / (s_ℓ(p)! · ℓ^{s_ℓ(p)})`. -/
theorem det_eq_sum_partition_trace_pow {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.det = (-1 : K) ^ n * ∑ p : Nat.Partition n, (-1 : K) ^ p.parts.card *
      ∏ ℓ ∈ Finset.Icc 1 n,
        (Matrix.trace (A ^ ℓ)) ^ (p.parts.count ℓ) /
          (((p.parts.count ℓ).factorial * ℓ ^ (p.parts.count ℓ) : ℕ) : K) := by
  rw [det_eq_sum_partition_trace_pow_algebra]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  simp [div_eq_mul_inv, mul_comm]

/-- Combined-sign variant of the partition-trace determinant formula with `(-1) ^ (n + |p|)` inside
the sum over `p : Nat.Partition n`. -/
theorem det_eq_sum_partition_neg_one_pow_trace_pow {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.det = ∑ p : Nat.Partition n, (-1 : K) ^ (n + p.parts.card) *
      ∏ ℓ ∈ Finset.Icc 1 n,
        (Matrix.trace (A ^ ℓ)) ^ (p.parts.count ℓ) /
          (((p.parts.count ℓ).factorial * ℓ ^ (p.parts.count ℓ) : ℕ) : K) := by
  rw [det_eq_sum_partition_trace_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pow_add, mul_assoc]

end PolynomialAndMainFormula

/-! ### 6. General Matrix Functional Theorem and Permanent Sharpness Witness -/

section MatrixFunctionalAndSharpness

private lemma matrixFunctional_kroneckerBlowup {K : Type*} [Field K] {n : ℕ}
    (Φ : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι K → K)
    (h_reindex : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (e : ι ≃ κ) (B : Matrix κ κ K), Φ (B.submatrix e e) = Φ B)
    (h_eq_rows : ∀ (B : Matrix (Fin n) (Fin n) K) {i j : Fin n},
      i ≠ j → B i = B j → Φ B = 0)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    (∑ S ∈ (Finset.univ : Finset (Fin n × Fin t)).powersetCard n,
      Φ ((kroneckerBlowup t A).submatrix (Subtype.val : S → Fin n × Fin t) Subtype.val)) =
      (t : K) ^ n * Φ A := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin n × Fin t)).powersetCard n)
    (fun S : Finset (Fin n × Fin t) ↦ Set.InjOn Prod.fst (S : Set (Fin n × Fin t)))]
  have hzero :
      ∑ S ∈ ((Finset.univ : Finset (Fin n × Fin t)).powersetCard n).filter
          (fun S : Finset (Fin n × Fin t) ↦ ¬ Set.InjOn Prod.fst (S : Set (Fin n × Fin t))),
        Φ ((kroneckerBlowup t A).submatrix (Subtype.val : S → Fin n × Fin t) Subtype.val) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rcases Finset.mem_filter.mp hS with ⟨hSc, hnot⟩
    have hcard : S.card = n := (Finset.mem_powersetCard.mp hSc).2
    have hex : ∃ x ∈ S, ∃ y ∈ S, x.1 = y.1 ∧ x ≠ y := by
      by_contra h
      push Not at h
      exact hnot fun x hx y hy hxy ↦ h x hx y hy hxy
    rcases hex with ⟨x, hx, y, hy, hfst, hne⟩
    let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    have hre := h_reindex e
      ((kroneckerBlowup t A).submatrix (Subtype.val : S → Fin n × Fin t) Subtype.val)
    rw [← hre]
    refine h_eq_rows _ (i := e.symm ⟨x, hx⟩) (j := e.symm ⟨y, hy⟩)
      (fun hxy ↦ hne (Subtype.ext_iff.mp (e.symm.injective hxy))) ?_
    ext j
    simp [Matrix.submatrix_apply, hfst]
  have hconst :
      ∑ S ∈ ((Finset.univ : Finset (Fin n × Fin t)).powersetCard n).filter
          (fun S : Finset (Fin n × Fin t) ↦ Set.InjOn Prod.fst (S : Set (Fin n × Fin t))),
        Φ ((kroneckerBlowup t A).submatrix (Subtype.val : S → Fin n × Fin t) Subtype.val) =
      ∑ _ ∈ ((Finset.univ : Finset (Fin n × Fin t)).powersetCard n).filter
          (fun S : Finset (Fin n × Fin t) ↦ Set.InjOn Prod.fst (S : Set (Fin n × Fin t))),
        Φ A := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rcases Finset.mem_filter.mp hS with ⟨hSc, hSinj⟩
    let eS : S ≃ Fin n :=
      Equiv.ofBijective (fun s : S ↦ s.1.1)
        (equiv_of_injOn_fst (Finset.mem_powersetCard.mp hSc).2 hSinj)
    have hmat :
        (kroneckerBlowup t A).submatrix (Subtype.val : S → Fin n × Fin t) Subtype.val =
          A.submatrix eS eS := by
      ext r c
      simp [eS]
    rw [hmat, h_reindex eS A]
  rw [hzero, add_zero, hconst, Finset.sum_const, card_powersetCard_injOn_fst, nsmul_eq_mul,
    Nat.cast_pow]

private lemma sum_powersetCard_reindex_finProd {K : Type*} [Field K] {n t : ℕ}
    (Φ : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι K → K)
    (h_reindex : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (e : ι ≃ κ) (B : Matrix κ κ K), Φ (B.submatrix e e) = Φ B)
    (M : Matrix (Fin n × Fin t) (Fin n × Fin t) K) :
    (∑ T ∈ (Finset.univ : Finset (Fin (n * t))).powersetCard n,
      Φ ((M.reindex finProdFinEquiv finProdFinEquiv).submatrix
        (Subtype.val : T → Fin (n * t)) Subtype.val)) =
    ∑ S ∈ (Finset.univ : Finset (Fin n × Fin t)).powersetCard n,
      Φ (M.submatrix (Subtype.val : S → Fin n × Fin t) Subtype.val) := by
  classical
  refine Finset.sum_bij (fun T _ ↦ T.map finProdFinEquiv.symm.toEmbedding)
    (fun T hT ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_map, (Finset.mem_powersetCard.mp hT).2]⟩)
    (fun _ _ _ _ h ↦ Finset.map_inj.mp h)
    (fun S hS ↦ ⟨S.map finProdFinEquiv.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp hS).2]⟩,
      by ext x; simp⟩)
    (fun T _ ↦ ?_)
  let e : (T.map finProdFinEquiv.symm.toEmbedding : Finset (Fin n × Fin t)) ≃ T :=
    { toFun := fun x ↦ ⟨finProdFinEquiv x.1, by
        rcases Finset.mem_map.mp x.2 with ⟨y, hy, hyx⟩
        dsimp at hyx
        rwa [← hyx, Equiv.apply_symm_apply]⟩
      invFun := fun y ↦ ⟨finProdFinEquiv.symm y.1,
        Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (finProdFinEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (finProdFinEquiv.apply_symm_apply y.1) }
  rw [← h_reindex e]
  congr 1
  ext r c
  simp [e, Matrix.reindex_apply]

/-- **General matrix-functional theorem**: any reindexing-invariant matrix functional `Φ` whose
`n`-partial minor sums expand in `n`-vertex multigraph embeddings across all finite dimensions and
that vanishes on `n × n` matrices with two equal rows equals the corresponding homomorphism
combination on all `n × n` matrices. -/
theorem matrixFunctional_eq_sum_homCount {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (Φ : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι K → K)
    (γ : DiMultigraph →₀ ℚ)
    (hγ : ∀ H ∈ γ.support, H.vertexCard = n)
    (h_reindex : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (e : ι ≃ κ) (B : Matrix κ κ K), Φ (B.submatrix e e) = Φ B)
    (h_emb : ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) K),
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
        Φ (B.submatrix (Subtype.val : S → Fin m) Subtype.val)) =
        γ.sum (fun H c ↦ (c : K) * H.embCount B))
    (h_eq_rows : ∀ (B : Matrix (Fin n) (Fin n) K) {i j : Fin n},
      i ≠ j → B i = B j → Φ B = 0)
    (A : Matrix (Fin n) (Fin n) K) :
    Φ A = γ.sum (fun H c ↦ (c : K) * H.homCount A) := by
  classical
  choose β hβ_supp hβ_eq using fun H : DiMultigraph ↦ exists_embCount_eq_homCount_add_lowerOrder H
  let α : DiMultigraph →₀ ℚ :=
    ∑ H ∈ γ.support, (β H).mapRange (fun d : ℤ ↦ γ H * (d : ℚ)) (by simp)
  have hα_supp : ∀ F ∈ α.support, F.vertexCard < n := by
    intro F hF
    have hne : (∑ H ∈ γ.support, ((β H).mapRange (fun d : ℤ ↦ γ H * (d : ℚ)) (by simp)) F) ≠ 0 := by
      rw [← Finset.sum_apply']
      exact Finsupp.mem_support_iff.mp hF
    obtain ⟨H, hH, hHF⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hβne : (β H) F ≠ 0 := by
      intro hz
      apply hHF
      change γ H * (((β H) F : ℤ) : ℚ) = 0
      rw [hz, Int.cast_zero, mul_zero]
    have hlt := (hβ_supp H F (Finsupp.mem_support_iff.mpr hβne)).1
    rwa [hγ H hH] at hlt
  have h_lift : ∀ t : ℕ,
      (t : K) ^ n * Φ A =
        (t : K) ^ n * γ.sum (fun H c ↦ (c : K) * H.homCount A) +
          α.sum (fun F d ↦ (t : K) ^ F.vertexCard * ((d : K) * F.homCount A)) := by
    intro t
    let B : Matrix (Fin (n * t)) (Fin (n * t)) K :=
      (kroneckerBlowup t A).reindex finProdFinEquiv finProdFinEquiv
    have h1 := matrixFunctional_kroneckerBlowup Φ h_reindex h_eq_rows t A
    have h2 := sum_powersetCard_reindex_finProd Φ h_reindex (kroneckerBlowup t A)
    have h3 := h_emb (n * t) B
    rw [← h1, ← h2, h3]
    have hsum_emb :
        γ.sum (fun H c ↦ (c : K) * H.embCount B) =
          γ.sum (fun H c ↦ (c : K) * H.homCount B) +
            ∑ H ∈ γ.support, (γ H : K) * (β H).sum (fun F d ↦ d • F.homCount B) := by
      rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [hβ_eq H B, mul_add]
    have hhom_B :
        γ.sum (fun H c ↦ (c : K) * H.homCount B) =
          (t : K) ^ n * γ.sum (fun H c ↦ (c : K) * H.homCount A) := by
      rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H hH ↦ ?_
      change (γ H : K) *
          H.homCount ((kroneckerBlowup t A).reindex finProdFinEquiv finProdFinEquiv) = _
      rw [diMultigraph_homCount_reindex, DiMultigraph.homCount_kroneckerBlowup, hγ H hH]
      ring
    have hlow_B :
        (∑ H ∈ γ.support, (γ H : K) * (β H).sum (fun F d ↦ d • F.homCount B)) =
          α.sum (fun F d ↦ (t : K) ^ F.vertexCard * ((d : K) * F.homCount A)) := by
      have heval_eq :
          (∑ H ∈ γ.support, (γ H : K) * (β H).sum (fun F d ↦ d • F.homCount B)) =
            evalHomRat B α := by
        dsimp [α]
        rw [map_sum]
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        exact (evalHomRat_mapRange_mul B (γ H) (β H)).symm
      rw [heval_eq, evalHomRat_apply]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      change algebraMap ℚ K (α F) *
          F.homCount ((kroneckerBlowup t A).reindex finProdFinEquiv finProdFinEquiv) = _
      rw [diMultigraph_homCount_reindex, DiMultigraph.homCount_kroneckerBlowup]
      change (α F : K) * ((t : K) ^ F.vertexCard * F.homCount A) = _
      ring
    rw [hsum_emb, hhom_B, hlow_B]
  let L : K := γ.sum (fun H c ↦ (c : K) * H.homCount A)
  let c : ℕ → K := fun d ↦
    if d = n then L - Φ A
    else ∑ F ∈ α.support with F.vertexCard = d, (α F : K) * F.homCount A
  have hvanish : ∀ t : ℕ, ∑ d ∈ Finset.range (n + 1), (t : K) ^ d * c d = 0 := by
    intro t
    rw [Finset.sum_range_succ]
    have hcn : c n = L - Φ A := by simp [c]
    have hlower :
        (∑ d ∈ Finset.range n, (t : K) ^ d * c d) =
          α.sum (fun F q ↦ (t : K) ^ F.vertexCard * ((q : K) * F.homCount A)) := by
      have hterm :
          (∑ d ∈ Finset.range n, (t : K) ^ d * c d) =
            ∑ d ∈ Finset.range n, ∑ F ∈ α.support with F.vertexCard = d,
              (t : K) ^ F.vertexCard * ((α F : K) * F.homCount A) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hne : d ≠ n := (Finset.mem_range.mp hd).ne
        simp only [c, hne, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        rw [(Finset.mem_filter.mp hF).2]
      rw [hterm]
      rw [Finset.sum_fiberwise_of_maps_to (s := α.support) (t := Finset.range n)
        (g := DiMultigraph.vertexCard)
        (fun F hF ↦ Finset.mem_range.mpr (hα_supp F hF))]
      rfl
    rw [hcn, hlower]
    have ht := h_lift t
    calc (α.sum fun F q ↦ (t : K) ^ F.vertexCard * ((q : K) * F.homCount A)) +
          (t : K) ^ n * (L - Φ A)
        = ((t : K) ^ n * L +
            α.sum fun F q ↦ (t : K) ^ F.vertexCard * ((q : K) * F.homCount A)) -
          (t : K) ^ n * Φ A := by ring
      _ = 0 := by rw [← ht, sub_self]
  have hcn0 : c n = 0 := eq_zero_of_sum_natCast_pow_mul_eq_zero hvanish n (le_refl n)
  have hL : L - Φ A = 0 := by simpa [c] using hcn0
  exact (sub_eq_zero.mp hL).symm

private noncomputable def evalFinsuppEmb {m : ℕ} {K : Type*} [Field K] [CharZero K]
    (B : Matrix (Fin m) (Fin m) K) : (DiMultigraph →₀ ℚ) →+ K :=
  Finsupp.liftAddHom fun H : DiMultigraph ↦
    { toFun := fun c : ℚ ↦ (c : K) * H.embCount B
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [add_mul] }

private noncomputable def evalFinsuppHom {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin n) (Fin n) K) : (DiMultigraph →₀ ℚ) →+ K :=
  Finsupp.liftAddHom fun H : DiMultigraph ↦
    { toFun := fun c : ℚ ↦ (c : K) * H.homCount A
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [add_mul] }

/-- Instantiation of `matrixFunctional_eq_sum_homCount` on `Matrix.det`. -/
theorem det_eq_sum_partition_homCount_of_matrixFunctional {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    A.det =
      ∑ p : Nat.Partition n,
        (cycleCoverSign p : K) / (autCount (cycleCoverDigraph p) : K) *
          digraphHomCount (cycleCoverDigraph p) A := by
  classical
  let γ : DiMultigraph →₀ ℚ :=
    ∑ p : Nat.Partition n,
      Finsupp.single (DiMultigraph.ofDigraph (cycleCoverDigraph p))
        ((cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ))
  have hγ : ∀ H ∈ γ.support, H.vertexCard = n := by
    intro H hH
    have hne :
        (∑ p : Nat.Partition n,
          (Finsupp.single (DiMultigraph.ofDigraph (cycleCoverDigraph p))
            ((cycleCoverSign p : ℚ) / (autCount (cycleCoverDigraph p) : ℚ))) H) ≠ 0 := by
      rw [← Finset.sum_apply']
      exact Finsupp.mem_support_iff.mp hH
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hEq : DiMultigraph.ofDigraph (cycleCoverDigraph p) = H := by
      by_contra hne'
      exact hp (Finsupp.single_eq_of_ne (fun h ↦ hne' h.symm))
    rw [← hEq, DiMultigraph.vertexCard_ofDigraph, card_cycleCoverVertex]
  have hdet :=
    matrixFunctional_eq_sum_homCount (K := K) (n := n)
      (fun {ι} _ _ M ↦ M.det) γ hγ
      (fun e B ↦ Matrix.det_submatrix_equiv_self e B)
      (fun m B ↦ by
        have hpm := principalMinorSum_eq_sum_partition_embCount (ι := Fin m) n B
        change ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
            (B.submatrix (Subtype.val : S → Fin m) Subtype.val).det =
          evalFinsuppEmb B γ
        have hlhs :
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
              (B.submatrix (Subtype.val : S → Fin m) Subtype.val).det =
            B.principalMinorSum n := by
          rw [Matrix.principalMinorSum_def]
          exact Finset.sum_congr rfl fun S _ ↦ (Matrix.principalMinor_def B S).symm
        rw [hlhs, hpm, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [evalFinsuppEmb, map_div₀])
      (fun B _ _ hij hrows ↦ Matrix.det_zero_of_row_eq hij hrows)
      A
  rw [hdet]
  change evalFinsuppHom A γ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [evalFinsuppHom]

/-- Simultaneous row/column equivalence reindexing preserves `Matrix.permanent`. -/
theorem permanent_submatrix_equiv_self {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [CommSemiring R] (e : ι ≃ κ) (B : Matrix κ κ R) :
    (B.submatrix e e).permanent = B.permanent := by
  rw [Matrix.permanent, Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦ ?_
  refine (Fintype.prod_equiv e _ _ fun i ↦ ?_)
  simp [Equiv.permCongr_apply, Matrix.submatrix_apply]

/-- Over any `ℚ`-algebra `R`, the `n`-partial permanent sum of an `m × m` matrix equals the
unsigned cycle-cover embedding sum `∑ p : Nat.Partition n, aut(C_p)⁻¹ * emb(C_p → B)`. -/
theorem sum_powersetCard_permanent_eq_sum_partition_embCount_algebra {R : Type*} [CommRing R]
    [Algebra ℚ R] (n m : ℕ) (B : Matrix (Fin m) (Fin m) R) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
      (B.submatrix (Subtype.val : S → Fin m) Subtype.val).permanent) =
      ∑ p : Nat.Partition n,
        algebraMap ℚ R ((autCount (cycleCoverDigraph p) : ℚ)⁻¹) *
          digraphEmbCount (cycleCoverDigraph p) B := by
  have h1 :
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
        (B.submatrix (Subtype.val : S → Fin m) Subtype.val).permanent) =
      ∑ C : PartialCycleCover m n, ∏ e ∈ C.edges, B e.1 e.2 := by
    rw [← (partialCycleCoverEquivSigmaPerm m n).symm.sum_comp, Fintype.sum_sigma]
    have hpow :
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
          (B.submatrix (Subtype.val : S → Fin m) Subtype.val).permanent) =
        ∑ S : {S : Finset (Fin m) // S.card = n},
          (B.submatrix (Subtype.val : S.1 → Fin m) Subtype.val).permanent :=
      Finset.sum_bij (fun S hS ↦ ⟨S, Finset.mem_powersetCard_univ.mp hS⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun S _ ↦ ⟨S.1, Finset.mem_powersetCard_univ.mpr S.2, rfl⟩) (fun _ _ ↦ rfl)
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [partialCycleCoverEquivSigmaPerm_symm_edges, Finset.prod_map]
    rfl
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := PartialCycleCover.format)
    (t := (Finset.univ : Finset (Nat.Partition n))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← subCount_def, subCount_eq_rat_inv_autCount_mul_embCount]

/-- Over a field `K` of characteristic zero, the `n`-partial permanent sum of an `m × m` matrix
equals `∑ p : Nat.Partition n, (1 / aut(C_p)) * emb(C_p → B)`. -/
theorem sum_powersetCard_permanent_eq_sum_partition_embCount {K : Type*} [Field K] [CharZero K]
    (n m : ℕ) (B : Matrix (Fin m) (Fin m) K) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
      (B.submatrix (Subtype.val : S → Fin m) Subtype.val).permanent) =
      ∑ p : Nat.Partition n,
        (1 : K) / (autCount (cycleCoverDigraph p) : K) *
          digraphEmbCount (cycleCoverDigraph p) B := by
  rw [sum_powersetCard_permanent_eq_sum_partition_embCount_algebra]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [div_eq_mul_inv]

/-- For an `n × n` matrix `B` over a field `K` of characteristic zero, `B.permanent` equals the
cycle-cover embedding sum `∑ p : Nat.Partition n, (1 / aut(C_p)) * emb(C_p → B)`. -/
theorem permanent_eq_sum_partition_embCount {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) :
    B.permanent =
      ∑ p : Nat.Partition n,
        (1 : K) / (autCount (cycleCoverDigraph p) : K) *
          digraphEmbCount (cycleCoverDigraph p) B := by
  have h := sum_powersetCard_permanent_eq_sum_partition_embCount n n B
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa [Finset.card_univ] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hpow, Finset.sum_singleton] at h
  let he : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub :
      B.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin n)) → Fin n) Subtype.val =
        B.submatrix he he := by
    ext r c
    rfl
  rwa [hsub, permanent_submatrix_equiv_self he B] at h

/-- Specialization of `permanent_eq_sum_partition_embCount` to `2 × 2` matrices. -/
theorem permanent_fin_two_eq_sum_partition_embCount {K : Type*} [Field K] [CharZero K]
    (B : Matrix (Fin 2) (Fin 2) K) :
    B.permanent =
      ∑ p : Nat.Partition 2,
        (1 : K) / (autCount (cycleCoverDigraph p) : K) *
          digraphEmbCount (cycleCoverDigraph p) B :=
  permanent_eq_sum_partition_embCount B

private def partTwoSingle : Nat.Partition 2 := Nat.Partition.indiscrete 2

private def partTwoOnes : Nat.Partition 2 := Nat.Partition.ofSums 2 {1, 1} rfl

private lemma partTwo_ne : partTwoSingle ≠ partTwoOnes := by
  intro h
  have hmem : (2 : ℕ) ∈ partTwoSingle.parts := by simp [partTwoSingle]
  rw [h] at hmem
  simp [partTwoOnes, Nat.Partition.ofSums] at hmem

private lemma univ_partition_two :
    (Finset.univ : Finset (Nat.Partition 2)) = {partTwoSingle, partTwoOnes} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h2 : (2 : ℕ) ∈ p.parts
  · left
    apply Nat.Partition.ext
    have hsum_erase : (p.parts.erase 2).sum = 0 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
      rw [Multiset.sum_cons, p.parts_sum] at hs
      omega
    have herase0 : p.parts.erase 2 = 0 :=
      Multiset.eq_zero_of_forall_notMem fun x hx ↦
        (p.parts_pos (p.parts.erase_subset 2 hx)).ne'
          (Multiset.sum_eq_zero_iff.mp hsum_erase x hx)
    have hp : p.parts = {2} := by
      rw [← Multiset.cons_erase h2, herase0]
      rfl
    simpa [partTwoSingle] using hp
  · right
    apply Nat.Partition.ext
    have h1 : ∀ x ∈ p.parts, x = 1 := fun x hx ↦ by
      have hpos := p.parts_pos hx
      have hle := Nat.Partition.le_of_mem_parts hx
      have hne2 : x ≠ 2 := fun hx2 ↦ h2 (hx2 ▸ hx)
      omega
    have hrep : p.parts = Multiset.replicate p.parts.card 1 := Multiset.eq_replicate_card.mpr h1
    have hcard : p.parts.card = 2 := by
      have hs := congrArg Multiset.sum hrep
      rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      exact hs.symm
    have hp : p.parts = {1, 1} := by
      rw [hrep, hcard]
      rfl
    have hpO : partTwoOnes.parts = {1, 1} := by
      simp [partTwoOnes, Nat.Partition.ofSums]
    exact hp.trans hpO.symm

/-- The permanent of the `2 × 2` all-ones matrix over `ℚ` equals `2`, while its two rows are
identical. -/
theorem permanent_allOnesMatrix_two :
    (allOnesMatrix 2 ℚ).permanent = 2 ∧
      (0 : Fin 2) ≠ 1 ∧ allOnesMatrix 2 ℚ 0 = allOnesMatrix 2 ℚ 1 := by
  refine ⟨?_, Fin.zero_ne_one, by ext j; simp⟩
  have h1 : (allOnesMatrix 2 ℚ).permanent = ∑ _ : Equiv.Perm (Fin 2), (1 : ℚ) := by
    rw [Matrix.permanent]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [allOnesMatrix_apply]
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

/-- Evaluating the partition-homomorphism formula without signs on `allOnesMatrix 2 ℚ` yields
`4`. -/
theorem sum_partition_homCount_allOnesMatrix_two :
    (∑ p : Nat.Partition 2,
      (1 : ℚ) / (autCount (cycleCoverDigraph p) : ℚ) *
        digraphHomCount (cycleCoverDigraph p) (allOnesMatrix 2 ℚ)) = 4 := by
  have htr1 : Matrix.trace (allOnesMatrix 2 ℚ ^ 1) = 2 := by
    rw [pow_one, Matrix.trace_fin_two]
    norm_num [allOnesMatrix_apply]
  have htr2 : Matrix.trace (allOnesMatrix 2 ℚ ^ 2) = 4 := by
    rw [sq, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [allOnesMatrix_apply]
  have hsum :
      (∑ p : Nat.Partition 2,
        (1 : ℚ) / (autCount (cycleCoverDigraph p) : ℚ) *
          digraphHomCount (cycleCoverDigraph p) (allOnesMatrix 2 ℚ)) =
      (1 : ℚ) / (autCount (cycleCoverDigraph partTwoSingle) : ℚ) *
          digraphHomCount (cycleCoverDigraph partTwoSingle) (allOnesMatrix 2 ℚ) +
        (1 : ℚ) / (autCount (cycleCoverDigraph partTwoOnes) : ℚ) *
          digraphHomCount (cycleCoverDigraph partTwoOnes) (allOnesMatrix 2 ℚ) := by
    rw [univ_partition_two, Finset.sum_pair partTwo_ne]
  rw [hsum]
  have hc1S : partTwoSingle.parts.count 1 = 0 := by
    have : partTwoSingle.parts = {2} := by simp [partTwoSingle]
    rw [this]; decide
  have hc2S : partTwoSingle.parts.count 2 = 1 := by
    have : partTwoSingle.parts = {2} := by simp [partTwoSingle]
    rw [this]; decide
  have hc1O : partTwoOnes.parts.count 1 = 2 := by
    have : partTwoOnes.parts = {1, 1} := by simp [partTwoOnes, Nat.Partition.ofSums]
    rw [this]; decide
  have hc2O : partTwoOnes.parts.count 2 = 0 := by
    have : partTwoOnes.parts = {1, 1} := by simp [partTwoOnes, Nat.Partition.ofSums]
    rw [this]; decide
  rw [autCount_cycleCoverDigraph, autCount_cycleCoverDigraph,
    digraphHomCount_cycleCoverDigraph, digraphHomCount_cycleCoverDigraph]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [hIcc, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), hc1S, hc2S, hc1O, hc2O, htr1, htr2]
  norm_num

/-- **Sharpness witness for equal-row vanishing**: on `2 × 2` matrices over `ℚ`,
`Matrix.permanent` satisfies reindexing invariance and the `2`-partial embedding expansion for a
coefficient vector `γ` supported on `2`-vertex multigraphs, yet `allOnesMatrix 2 ℚ` has two equal
rows with nonzero permanent (`2 ≠ 0`) and fails the homomorphism-only formula (`2 ≠ 4`). -/
theorem permanent_sharpness_witness :
    ∃ γ : DiMultigraph →₀ ℚ,
      (∀ H ∈ γ.support, H.vertexCard = 2) ∧
      (∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        (e : ι ≃ κ) (B : Matrix κ κ ℚ), (B.submatrix e e).permanent = B.permanent) ∧
      (∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℚ),
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
          (B.submatrix (Subtype.val : S → Fin m) Subtype.val).permanent) =
          γ.sum (fun H c ↦ c * H.embCount B)) ∧
      ((0 : Fin 2) ≠ 1 ∧ allOnesMatrix 2 ℚ 0 = allOnesMatrix 2 ℚ 1 ∧
        (allOnesMatrix 2 ℚ).permanent ≠ 0) ∧
      (allOnesMatrix 2 ℚ).permanent ≠ γ.sum (fun H c ↦ c * H.homCount (allOnesMatrix 2 ℚ)) := by
  classical
  let γ : DiMultigraph →₀ ℚ :=
    ∑ p : Nat.Partition 2,
      Finsupp.single (DiMultigraph.ofDigraph (cycleCoverDigraph p))
        ((autCount (cycleCoverDigraph p) : ℚ)⁻¹)
  have hγ : ∀ H ∈ γ.support, H.vertexCard = 2 := by
    intro H hH
    have hne :
        (∑ p : Nat.Partition 2,
          (Finsupp.single (DiMultigraph.ofDigraph (cycleCoverDigraph p))
            ((autCount (cycleCoverDigraph p) : ℚ)⁻¹)) H) ≠ 0 := by
      rw [← Finset.sum_apply']
      exact Finsupp.mem_support_iff.mp hH
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hEq : DiMultigraph.ofDigraph (cycleCoverDigraph p) = H := by
      by_contra hne'
      exact hp (Finsupp.single_eq_of_ne (fun h ↦ hne' h.symm))
    rw [← hEq, DiMultigraph.vertexCard_ofDigraph, card_cycleCoverVertex]
  refine ⟨γ, hγ, fun e B ↦ permanent_submatrix_equiv_self e B, fun m B ↦ ?_, ?_, ?_⟩
  · rw [sum_powersetCard_permanent_eq_sum_partition_embCount]
    change _ = evalFinsuppEmb B γ
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [evalFinsuppEmb, div_eq_mul_inv]
  · obtain ⟨hperm, h01, hrows⟩ := permanent_allOnesMatrix_two
    exact ⟨h01, hrows, by rw [hperm]; norm_num⟩
  · have hhom :
        γ.sum (fun H c ↦ c * H.homCount (allOnesMatrix 2 ℚ)) = 4 := by
      change evalFinsuppHom (allOnesMatrix 2 ℚ) γ = 4
      rw [map_sum, ← sum_partition_homCount_allOnesMatrix_two]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [evalFinsuppHom, div_eq_mul_inv]
    rw [permanent_allOnesMatrix_two.1, hhom]
    norm_num

end MatrixFunctionalAndSharpness

end Papers.arxiv_2204_10718
