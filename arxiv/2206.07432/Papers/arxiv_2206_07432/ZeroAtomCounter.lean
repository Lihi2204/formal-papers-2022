module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wnuk, "A Short Note on Compact
   Embeddings of Reproducing Kernel Hilbert Spaces in $L^2$ and Infinite-variate Function
   Approximation", arXiv:2206.07432, https://arxiv.org/abs/2206.07432. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07432.AnovaWitnessHelpers

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2206_07432.CompactEmbedding
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Infinite-Variate Zero-Atom Counterexample Lemmas for Section 2

Properties of the infinite-variate RKHS `InfiniteVariateSpace` and restricted $L^2$ domain
`Lp ℝ 2 (infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma zeroAtomMeasure)`
used in `refutation_infDimThm_without_fullMeasure` (`Papers.arxiv_2206_07432.AnovaWitnesses`).

## Main declarations

* `separableSpace_infiniteVariate_zeroAtomCounter`,
  `not_finiteDimensional_infiniteVariate_zeroAtomCounter`
* `measurable_zeroAtomCounter_diag`, `zeroAtomCounter_memLp`
* `separableSpace_l2_domain_zeroAtomCounter`, `not_finiteDimensional_l2_domain_zeroAtomCounter`,
  `not_finiteDimensional_range_rkhsToL2CLM_zeroAtomCounter`
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07432

open Bornology ContinuousLinearMap Filter MeasureTheory RKHS Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology lp Papers.arxiv_2206_07432

section ZeroAtomCounter

private lemma infiniteKernel_zeroAtomCounter_trunc_tendsto
    (x : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) :
    Tendsto
      (fun N : ℕ ↦
        RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
          zeroAtomCounterGamma)
          ⟨fun n ↦ if n ≤ N then x.1 n else 0,
            mem_infiniteDomain_zeroAtomCounter_of_finitelySupported
              ⟨N + 1, fun n hn ↦ by simp [show ¬ n ≤ N by omega]⟩⟩ 1)
      atTop
      (𝓝 (RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
        zeroAtomCounterGamma) x 1)) := by
  let H_γ :=
    InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace)) zeroAtomCounterGamma
  let trunc : ℕ → infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma := fun N ↦
    ⟨fun n ↦ if n ≤ N then x.1 n else 0,
      mem_infiniteDomain_zeroAtomCounter_of_finitelySupported
        ⟨N + 1, fun n hn ↦ by simp [show ¬ n ≤ N by omega]⟩⟩
  let term : ℕ → ℝ := fun k ↦
    zeroAtomCounterGamma (enumEquivActiveZeroAtom k).1 *
      subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1 x.1 x.1
  have hsumm : Summable term :=
    enumEquivActiveZeroAtom.summable_iff.mpr (mem_infiniteDomain_iff.mp x.2)
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦
    mul_nonneg (mem_activeSubsets_iff.mp (enumEquivActiveZeroAtom k).2).le
      (posSemidef_subsetKernel (posSemidef_scalarKernel (H := ZeroAtomSpace)) _).diag_nonneg
  have hnorm_sq : ∀ N : ℕ,
      ‖RKHS.kerFun H_γ x 1 - RKHS.kerFun H_γ (trunc N) 1‖ ^ 2 =
        ∑' k : ℕ,
          if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then (0 : ℝ) else
            term k := by
    intro N
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_kerFun_one, inner_kerFun_one, inner_kerFun_one, inner_kerFun_one,
      kerFun_one_apply, kerFun_one_apply, kerFun_one_apply, kerFun_one_apply,
      scalarKernel_infiniteVariateSpace, scalarKernel_infiniteVariateSpace,
      scalarKernel_infiniteVariateSpace, scalarKernel_infiniteVariateSpace]
    simp_rw [infiniteKernel_def, ← enumEquivActiveZeroAtom.tsum_eq]
    have hK_eq : ∀ k : ℕ,
        subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1
            (trunc N).1 x.1 =
          if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then
            subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1 x.1 x.1
          else 0 := by
      intro k
      by_cases hu : (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1)
      · simp only [hu, ↓reduceIte, subsetKernel_def]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hu hj))
        simp [trunc, hj_le]
      · simp only [hu, ↓reduceIte, subsetKernel_def]
        rw [Finset.not_subset] at hu
        obtain ⟨j, hj_u, hj_not⟩ := hu
        have hj_gt : ¬ j ≤ N := fun hle ↦ hj_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        refine Finset.prod_eq_zero hj_u ?_
        simp [trunc, hj_gt]
    have hK_diag : ∀ k : ℕ,
        subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1
            (trunc N).1 (trunc N).1 =
          if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then
            subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1 x.1 x.1
          else 0 := by
      intro k
      by_cases hu : (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1)
      · simp only [hu, ↓reduceIte, subsetKernel_def]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hu hj))
        simp [trunc, hj_le]
      · simp only [hu, ↓reduceIte, subsetKernel_def]
        rw [Finset.not_subset] at hu
        obtain ⟨j, hj_u, hj_not⟩ := hu
        have hj_gt : ¬ j ≤ N := fun hle ↦ hj_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        refine Finset.prod_eq_zero hj_u ?_
        simp [trunc, hj_gt]
    have hsym : ∀ k : ℕ,
        subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1
            x.1 (trunc N).1 =
          subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1
            (trunc N).1 x.1 := fun k ↦
      subsetKernel_symm (posSemidef_scalarKernel (H := ZeroAtomSpace)) _ x.1 (trunc N).1
    have hsum1 : Summable (fun k : ℕ ↦
        if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then term k else 0) :=
      hsumm.of_nonneg_of_le
        (fun k ↦ by
          by_cases hk : (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1)
          · simp [hk, hterm_nonneg k]
          · simp [hk])
        (fun k ↦ by
          by_cases hk : (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1)
          · simp [hk]
          · simp [hk, hterm_nonneg k])
    have heq_sub :
        (∑' k : ℕ, term k) -
          (∑' k : ℕ,
            if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then term k else 0) =
          ∑' k : ℕ,
            if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then (0 : ℝ) else
              term k := by
      rw [← hsumm.tsum_sub hsum1]
      refine tsum_congr fun k ↦ ?_
      split_ifs <;> ring
    have hmid1 :
        (∑' k : ℕ,
          zeroAtomCounterGamma (enumEquivActiveZeroAtom k).1 *
            subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1
              x.1 (trunc N).1) =
          ∑' k : ℕ,
            if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then term k else 0 := by
      refine tsum_congr fun k ↦ ?_
      rw [hsym, hK_eq]
      split_ifs <;> simp [term]
    have hmid2 :
        (∑' k : ℕ,
          zeroAtomCounterGamma (enumEquivActiveZeroAtom k).1 *
            subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1
              (trunc N).1 x.1) =
          ∑' k : ℕ,
            if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then term k else 0 := by
      refine tsum_congr fun k ↦ ?_
      rw [hK_eq]
      split_ifs <;> simp [term]
    have hmid3 :
        (∑' k : ℕ,
          zeroAtomCounterGamma (enumEquivActiveZeroAtom k).1 *
            subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1
              (trunc N).1 (trunc N).1) =
          ∑' k : ℕ,
            if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then term k else 0 := by
      refine tsum_congr fun k ↦ ?_
      rw [hK_diag]
      split_ifs <;> simp [term]
    rw [hmid1, hmid2, hmid3]
    change (∑' k, term k) - _ - (_ - _) = _
    linarith [heq_sub]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend_nat := (Metric.tendsto_atTop.mp hsumm.hasSum.tendsto_sum_nat) (ε ^ 2)
    (sq_pos_of_pos hε)
  obtain ⟨K₀, hK₀⟩ := htend_nat
  let N₀ : ℕ := (Finset.range K₀).sup fun k ↦ (zeroAtomCounterEnum k).sup id
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  let headTerm : ℕ → ℝ := fun k ↦ if k < K₀ then term k else 0
  have hhead_summ : Summable headTerm :=
    summable_of_ne_finset_zero (s := Finset.range K₀) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [headTerm, show ¬ k < K₀ by omega]
  have hhead_sum : ∑' k : ℕ, headTerm k = ∑ k ∈ Finset.range K₀, term k := by
    rw [tsum_eq_sum (s := Finset.range K₀) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [headTerm, show ¬ k < K₀ by omega]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [headTerm, Finset.mem_range.mp hk]
  have htail_sub : (∑' k : ℕ, (term k - headTerm k)) =
      (∑' k : ℕ, term k) - ∑ k ∈ Finset.range K₀, term k := by
    rw [hsumm.tsum_sub hhead_summ, hhead_sum]
  have hK₀_dist := hK₀ K₀ le_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
    rw [← htail_sub]
    refine tsum_nonneg fun k ↦ ?_
    by_cases hk : k < K₀
    · simp [headTerm, hk]
    · simp [headTerm, hk, hterm_nonneg k])] at hK₀_dist
  have hN_sub : ∀ k < K₀, (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) := by
    intro k hk j hj
    rw [enumEquivActiveZeroAtom_apply] at hj
    have hj1 : j ≤ (zeroAtomCounterEnum k).sup id := Finset.le_sup (f := id) hj
    have hj2 : (zeroAtomCounterEnum k).sup id ≤ N₀ :=
      Finset.le_sup (f := fun m : ℕ ↦ (zeroAtomCounterEnum m).sup id) (Finset.mem_range.mpr hk)
    exact Finset.mem_range.mpr (by omega)
  have htail_summ : Summable (fun k : ℕ ↦
      if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then (0 : ℝ) else term k) :=
    hsumm.of_nonneg_of_le
      (fun k ↦ by
        by_cases hk : (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1)
        · simp [hk]
        · simp [hk, hterm_nonneg k])
      (fun k ↦ by
        by_cases hk : (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1)
        · simp [hk, hterm_nonneg k]
        · simp [hk])
  have htail_le :
      (∑' k : ℕ,
        if (enumEquivActiveZeroAtom k).1 ⊆ Finset.range (N + 1) then (0 : ℝ) else term k) ≤
        ∑' k : ℕ, (term k - headTerm k) := by
    refine htail_summ.tsum_le_tsum (fun k ↦ ?_) (hsumm.sub hhead_summ)
    by_cases hk : k < K₀
    · simp [headTerm, hk, hN_sub k hk]
    · simp only [headTerm, hk, ↓reduceIte, sub_zero]
      split_ifs
      · exact hterm_nonneg k
      · exact le_rfl
  have hsq_lt : ‖RKHS.kerFun H_γ x 1 - RKHS.kerFun H_γ (trunc N) 1‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq N]
    linarith [htail_le, htail_sub, hK₀_dist]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt

/-- `InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace)) zeroAtomCounterGamma`
is separable. -/
theorem separableSpace_infiniteVariate_zeroAtomCounter :
    SeparableSpace
      (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
        zeroAtomCounterGamma) := by
  let H_γ :=
    InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace)) zeroAtomCounterGamma
  let FinSupp : Set (ℕ → ℕ) :=
    ⋃ N : ℕ, range fun f : Fin (N + 1) → ℕ ↦ fun n ↦ if h : n ≤ N then f ⟨n, by omega⟩ else 0
  have hFinSupp_count : FinSupp.Countable := countable_iUnion fun _ ↦ countable_range _
  let S : Set H_γ :=
    {v : H_γ | ∃ y : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma,
      y.1 ∈ FinSupp ∧ v = RKHS.kerFun H_γ y 1}
  have hS_count : S.Countable := by
    let FinSub : Set (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) :=
      Subtype.val ⁻¹' FinSupp
    have hFinSub_count : FinSub.Countable := hFinSupp_count.preimage Subtype.val_injective
    have hS_eq : S = (fun y : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma ↦
        RKHS.kerFun H_γ y 1) '' FinSub := by
      ext v
      simp [S, FinSub, eq_comm]
    rw [hS_eq]
    exact hFinSub_count.image _
  let M : Submodule ℝ H_γ := (Submodule.span ℝ S).topologicalClosure
  have hker_mem : ∀ x : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma,
      RKHS.kerFun H_γ x 1 ∈ M := by
    intro x
    refine isClosed_closure.mem_of_tendsto (infiniteKernel_zeroAtomCounter_trunc_tendsto x)
      (Eventually.of_forall fun N ↦
        Submodule.le_topologicalClosure _ (Submodule.subset_span ?_))
    refine ⟨⟨fun n ↦ if n ≤ N then x.1 n else 0,
      mem_infiniteDomain_zeroAtomCounter_of_finitelySupported
        ⟨N + 1, fun n hn ↦ by simp [show ¬ n ≤ N by omega]⟩⟩, ?_, rfl⟩
    refine mem_iUnion.mpr ⟨N, ⟨fun i ↦ x.1 i.1, ?_⟩⟩
    ext n
    by_cases hn : n ≤ N
    · simp [hn]
    · simp [hn]
  have hM_top : M = ⊤ := by
    rw [eq_top_iff, ← RKHS.kerFun_dense (H := H_γ)]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) isClosed_closure
    rintro _ ⟨x, c, rfl⟩
    have hc : RKHS.kerFun H_γ x c = c • RKHS.kerFun H_γ x 1 := by
      simpa using (RKHS.kerFun H_γ x).map_smul c (1 : ℝ)
    rw [hc]
    exact M.smul_mem c (hker_mem x)
  have hspan_sep : IsSeparable (Submodule.span ℝ S : Set H_γ) := hS_count.isSeparable.span
  have hdense_span : Dense (Submodule.span ℝ S : Set H_γ) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hM_top
  exact hdense_span.isSeparable_iff.mp hspan_sep

/-- `InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace)) zeroAtomCounterGamma`
is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_infiniteVariate_zeroAtomCounter :
    ¬ FiniteDimensional ℝ
      (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
        zeroAtomCounterGamma) := by
  let H_γ :=
    InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace)) zeroAtomCounterGamma
  let x : ℕ → infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma := fun n ↦
    ⟨fun m ↦ if m = n + 1 then 1 else 0,
      mem_infiniteDomain_zeroAtomCounter_of_zero (by simp)⟩
  let v : ℕ → H_γ := fun n ↦ RKHS.kerFun H_γ (x n) 1
  refine not_finiteDimensional_of_orthogonal_nonzero v (fun n h0 ↦ ?_) (fun {m n} hmn ↦ ?_)
  · have hval : v n (x n) = (1 / 2 : ℝ) ^ (n + 1) := by
      dsimp only [v]
      rw [kerFun_one_apply, scalarKernel_infiniteVariateSpace, infiniteKernel_def,
        ← enumEquivActiveZeroAtom.tsum_eq, tsum_eq_single (2 * n + 1) fun k hk ↦ ?_]
      · rw [enumEquivActiveZeroAtom_apply, zeroAtomCounterEnum_two_mul_add_one,
          zeroAtomCounterGamma_singleton_succ, subsetKernel_def, Finset.prod_singleton,
          scalarKernel_zeroAtomSpace, zeroAtomKernel_self]
        simp [x]
      · rw [enumEquivActiveZeroAtom_apply]
        by_cases hkmod : k % 2 = 0
        · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hkmod
          rw [zeroAtomCounterEnum_two_mul, zeroAtomCounterGamma_pair_zero_succ, one_mul,
            subsetKernel_def, Finset.prod_pair (by omega), scalarKernel_zeroAtomSpace,
            zeroAtomKernel_self]
          simp [x]
        · have hkdiv : k = 2 * (k / 2) + 1 := by omega
          rw [hkdiv, zeroAtomCounterEnum_two_mul_add_one, zeroAtomCounterGamma_singleton_succ,
            subsetKernel_def, Finset.prod_singleton, scalarKernel_zeroAtomSpace,
            zeroAtomKernel_self]
          have hne : k / 2 ≠ n := fun h ↦ hk (by omega)
          simp [x, hne]
    rw [h0, RKHS.coe_zero, Pi.zero_apply] at hval
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith
  · dsimp only [v]
    rw [inner_kerFun_one, kerFun_one_apply, scalarKernel_infiniteVariateSpace, infiniteKernel_def,
      ← enumEquivActiveZeroAtom.tsum_eq]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rw [enumEquivActiveZeroAtom_apply]
    by_cases hkmod : k % 2 = 0
    · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hkmod
      rw [zeroAtomCounterEnum_two_mul, zeroAtomCounterGamma_pair_zero_succ, one_mul,
        subsetKernel_def, Finset.prod_pair (by omega), scalarKernel_zeroAtomSpace]
      simp [x]
    · have hkdiv : k = 2 * (k / 2) + 1 := by omega
      rw [hkdiv, zeroAtomCounterEnum_two_mul_add_one, zeroAtomCounterGamma_singleton_succ,
        subsetKernel_def, Finset.prod_singleton, scalarKernel_zeroAtomSpace]
      by_cases hj : k / 2 = n
      · have hxm : (x m).1 (k / 2 + 1) = 0 := by simp [x, hj, Ne.symm hmn]
        simp [hxm]
      · have hxn : (x n).1 (k / 2 + 1) = 0 := by simp [x, hj]
        simp [hxn]

private lemma measurable_zeroAtomCounter_kerFun
    (x : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) :
    Measurable
      (⇑(RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
        zeroAtomCounterGamma) x 1)) := by
  have hfun :
      (⇑(RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
        zeroAtomCounterGamma) x 1) :
        infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma → ℝ) =
        fun z ↦ ∑' k : ℕ, zeroAtomCounterGamma (enumEquivActiveZeroAtom k).1 *
          subsetKernel (scalarKernel ZeroAtomSpace)
            (enumEquivActiveZeroAtom k).1 z.1 x.1 := by
    ext z
    rw [kerFun_one_apply, scalarKernel_infiniteVariateSpace, infiniteKernel_def,
      ← enumEquivActiveZeroAtom.tsum_eq]
  rw [hfun]
  refine measurable_of_tendsto_metrizable
    (f := fun N z ↦ ∑ k ∈ Finset.range N,
      zeroAtomCounterGamma (enumEquivActiveZeroAtom k).1 *
        subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1 z.1 x.1)
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦ ?_) ?_
  · refine Measurable.const_mul ?_ _
    simp_rw [subsetKernel_def]
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    have hk : Measurable (fun n : ℕ ↦ scalarKernel ZeroAtomSpace n (x.1 j)) :=
      measurable_from_top
    exact hk.comp ((measurable_pi_apply j).comp measurable_subtype_coe)
  · rw [tendsto_pi_nhds]
    intro z
    have hsumm := (summable_infiniteKernel_term (posSemidef_scalarKernel (H := ZeroAtomSpace))
      zeroAtomCounterGamma z x)
    rw [← enumEquivActiveZeroAtom.summable_iff] at hsumm
    exact hsumm.hasSum.tendsto_sum_nat

private lemma measurable_zeroAtomCounter_mem
    (f : InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
      zeroAtomCounterGamma) :
    Measurable (⇑f) := by
  let H_γ :=
    InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace)) zeroAtomCounterGamma
  let S : Set H_γ :=
    {v | ∃ (x : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) (c : ℝ),
      RKHS.kerFun H_γ x c = v}
  have hdense : Dense (Submodule.span ℝ S : Set H_γ) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (RKHS.kerFun_dense (H := H_γ))
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp (hdense f)
  have hseq_meas : ∀ n : ℕ, Measurable (⇑(seq n)) := by
    intro n
    refine Submodule.span_induction (p := fun (v : H_γ) _ ↦ Measurable (⇑v)) ?_ ?_ ?_ ?_
      (hseq_mem n)
    · rintro v ⟨x, c, rfl⟩
      have hc : RKHS.kerFun H_γ x c = c • RKHS.kerFun H_γ x 1 := by
        simpa using (RKHS.kerFun H_γ x).map_smul c (1 : ℝ)
      rw [hc, RKHS.coe_smul]
      exact (measurable_zeroAtomCounter_kerFun x).const_smul c
    · rw [RKHS.coe_zero]
      exact measurable_zero
    · intro u v _ _ hu hv
      rw [RKHS.coe_add]
      exact hu.add hv
    · intro a u _ hu
      rw [RKHS.coe_smul]
      exact hu.const_smul a
  refine measurable_of_tendsto_metrizable hseq_meas ?_
  rw [tendsto_pi_nhds]
  intro z
  have heval : Continuous (fun g : H_γ ↦ g z) := by
    have heq : (fun g : H_γ ↦ g z) = fun g : H_γ ↦ ⟪g, RKHS.kerFun H_γ z 1⟫_ℝ :=
      funext fun g ↦ (inner_kerFun_one g z).symm
    rw [heq]
    exact continuous_id.inner continuous_const
  exact (heval.tendsto f).comp hseq_tend

/-- Diagonal measurability of `scalarKernel` on the zero-atom counterexample space. -/
theorem measurable_zeroAtomCounter_diag :
    Measurable
      (fun z : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma ↦
        scalarKernel
          (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
            zeroAtomCounterGamma) z z) := by
  have hfun :
      (fun z : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma ↦
        scalarKernel
          (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
            zeroAtomCounterGamma) z z) =
        fun z ↦ ∑' k : ℕ, zeroAtomCounterGamma (enumEquivActiveZeroAtom k).1 *
          subsetKernel (scalarKernel ZeroAtomSpace)
            (enumEquivActiveZeroAtom k).1 z.1 z.1 := by
    ext z
    rw [scalarKernel_infiniteVariateSpace, infiniteKernel_def,
      ← enumEquivActiveZeroAtom.tsum_eq]
  rw [hfun]
  refine measurable_of_tendsto_metrizable
    (f := fun N z ↦ ∑ k ∈ Finset.range N,
      zeroAtomCounterGamma (enumEquivActiveZeroAtom k).1 *
        subsetKernel (scalarKernel ZeroAtomSpace) (enumEquivActiveZeroAtom k).1 z.1 z.1)
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦ ?_) ?_
  · refine Measurable.const_mul ?_ _
    simp_rw [subsetKernel_def]
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    have hdiag : Measurable (fun n : ℕ ↦ scalarKernel ZeroAtomSpace n n) := measurable_from_top
    exact hdiag.comp ((measurable_pi_apply j).comp measurable_subtype_coe)
  · rw [tendsto_pi_nhds]
    intro z
    have hsumm := (summable_infiniteKernel_term (posSemidef_scalarKernel (H := ZeroAtomSpace))
      zeroAtomCounterGamma z z)
    rw [← enumEquivActiveZeroAtom.summable_iff] at hsumm
    exact hsumm.hasSum.tendsto_sum_nat

/-- Every function in `InfiniteVariateSpace ... zeroAtomCounterGamma` belongs to
`MemLp · 2 (infiniteDomainMeasure ... zeroAtomCounterGamma zeroAtomMeasure)`. -/
theorem zeroAtomCounter_memLp
    (f : InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
      zeroAtomCounterGamma) :
    MemLp (⇑f) 2
      (infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
        zeroAtomMeasure) := by
  let μX :=
    infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma zeroAtomMeasure
  have : IsFiniteMeasure μX :=
    isFiniteMeasure_infiniteDomainMeasure_discrete (scalarKernel ZeroAtomSpace)
      posSemidef_scalarKernel zeroAtomCounterGamma
  refine MemLp.of_bound (measurable_zeroAtomCounter_mem f).aestronglyMeasurable ‖f‖ ?_
  filter_upwards [ae_zero_coord0_zeroAtomCounter] with z hz0
  rw [Real.norm_eq_abs, ← inner_kerFun_one f z]
  have hker_norm :
      ‖RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
        zeroAtomCounterGamma) z 1‖ ≤ 1 := by
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_kerFun_one_sq, one_pow]
    exact scalarKernel_zeroAtomCounter_le_one_of_zero hz0
  calc
    |⟪f, RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
        zeroAtomCounterGamma) z 1⟫_ℝ|
      ≤ ‖f‖ * ‖RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
          zeroAtomCounterGamma) z 1‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hker_norm (norm_nonneg _)
    _ = ‖f‖ := mul_one _

/-- `Lp ℝ 2 (infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
zeroAtomMeasure)` is separable. -/
theorem separableSpace_l2_domain_zeroAtomCounter :
    SeparableSpace
      (Lp ℝ 2
        (infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
          zeroAtomMeasure)) := by
  have :
      IsFiniteMeasure
        (infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
          zeroAtomMeasure) :=
    isFiniteMeasure_infiniteDomainMeasure_discrete (scalarKernel ZeroAtomSpace)
      posSemidef_scalarKernel zeroAtomCounterGamma
  exact separableSpace_lp_two_subtype_pi
    (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) _

/-- `Lp ℝ 2 (infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
zeroAtomMeasure)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_l2_domain_zeroAtomCounter :
    ¬ FiniteDimensional ℝ
      (Lp ℝ 2
        (infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
          zeroAtomMeasure)) := by
  let μX :=
    infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma zeroAtomMeasure
  let S : ℕ → Set (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) :=
    fun n ↦ {z | z.1 0 = 0 ∧ z.1 1 = n}
  have h0 : Measurable fun z : infiniteDomain (scalarKernel ZeroAtomSpace)
      zeroAtomCounterGamma ↦ z.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have h1 : Measurable fun z : infiniteDomain (scalarKernel ZeroAtomSpace)
      zeroAtomCounterGamma ↦ z.1 1 :=
    (measurable_pi_apply 1).comp measurable_subtype_coe
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    (h0 (MeasurableSet.singleton 0)).inter (h1 (MeasurableSet.singleton n))
  have hS_disj : ∀ {m n : ℕ}, m ≠ n → Disjoint (S m) (S n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro z hzm hzn
    dsimp only [S] at hzm hzn
    exact hmn (hzm.2.symm.trans hzn.2)
  have hS_pos : ∀ n : ℕ, 0 < μX (S n) := by
    intro n
    have hX_meas :
        MeasurableSet (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) :=
      measurableSet_infiniteDomain (posSemidef_scalarKernel (H := ZeroAtomSpace))
        Measurable.of_discrete zeroAtomCounterGamma
    dsimp only [μX]
    rw [infiniteDomainMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hX_meas.subtype_image ht) _ (hS_meas n)]
    have himg : Subtype.val '' S n =
        (({0, 1} : Finset ℕ) : Set ℕ).pi (fun k ↦ if k = 0 then {0} else {n}) := by
      ext z
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩ k hk
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hk
        rcases hk with rfl | rfl
        · simp [hx.1]
        · simp [hx.2]
      · have hz0 : z 0 = 0 := by simpa using hz 0 (by simp)
        have hz1 : z 1 = n := by simpa using hz 1 (by simp)
        refine ⟨⟨z, mem_infiniteDomain_zeroAtomCounter_of_zero hz0⟩, ⟨hz0, hz1⟩, rfl⟩
    rw [himg, infiniteProductMeasure_def,
      Measure.infinitePi_pi (fun _ : ℕ ↦ zeroAtomMeasure)
        (fun k _ ↦ by split_ifs <;> exact MeasurableSet.singleton _),
      Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, zeroAtomMeasure_singleton]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (zeroAtomWeight_pos 0)).ne'
      (ENNReal.ofReal_pos.mpr (zeroAtomWeight_pos n)).ne'
  have : IsFiniteMeasure μX :=
    isFiniteMeasure_infiniteDomainMeasure_discrete (scalarKernel ZeroAtomSpace)
      posSemidef_scalarKernel zeroAtomCounterGamma
  exact not_finiteDimensional_lp_of_disjoint μX S hS_meas hS_disj hS_pos
    (fun n ↦ measure_ne_top μX (S n))

/-- The range of `rkhsToL2CLM zeroAtomCounter_memLp` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_range_rkhsToL2CLM_zeroAtomCounter :
    ¬ FiniteDimensional ℝ
      (LinearMap.range (rkhsToL2CLM zeroAtomCounter_memLp).toLinearMap) := by
  let H_γ :=
    InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace)) zeroAtomCounterGamma
  let μX :=
    infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma zeroAtomMeasure
  let x : ℕ → infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma := fun n ↦
    ⟨fun m ↦ if m = n + 1 then 1 else 0,
      mem_infiniteDomain_zeroAtomCounter_of_zero (by simp)⟩
  let f : ℕ → H_γ := fun n ↦ RKHS.kerFun H_γ (x n) 1
  let v : ℕ → LinearMap.range (rkhsToL2CLM zeroAtomCounter_memLp).toLinearMap := fun n ↦
    ⟨rkhsToL2CLM zeroAtomCounter_memLp (f n), ⟨f n, rfl⟩⟩
  have hf_formula : ∀ (n : ℕ) (z : infiniteDomain (scalarKernel ZeroAtomSpace)
      zeroAtomCounterGamma),
      z.1 0 = 0 → f n z = (1 / 2 : ℝ) ^ (n + 1) * zeroAtomKernel 1 (z.1 (n + 1)) := by
    intro n z hz0
    dsimp only [f]
    rw [kerFun_one_apply, scalarKernel_infiniteVariateSpace, infiniteKernel_def,
      ← enumEquivActiveZeroAtom.tsum_eq, tsum_eq_single (2 * n + 1) fun k hk ↦ ?_]
    · rw [enumEquivActiveZeroAtom_apply, zeroAtomCounterEnum_two_mul_add_one,
        zeroAtomCounterGamma_singleton_succ, subsetKernel_def, Finset.prod_singleton,
        scalarKernel_zeroAtomSpace, zeroAtomKernel_symm]
      simp [x]
    · rw [enumEquivActiveZeroAtom_apply]
      by_cases hkmod : k % 2 = 0
      · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hkmod
        rw [zeroAtomCounterEnum_two_mul, zeroAtomCounterGamma_pair_zero_succ, one_mul,
          subsetKernel_def, Finset.prod_pair (by omega), scalarKernel_zeroAtomSpace, hz0]
        simp
      · have hkdiv : k = 2 * (k / 2) + 1 := by omega
        rw [hkdiv, zeroAtomCounterEnum_two_mul_add_one, zeroAtomCounterGamma_singleton_succ,
          subsetKernel_def, Finset.prod_singleton, scalarKernel_zeroAtomSpace]
        have hne : k / 2 ≠ n := fun h ↦ hk (by omega)
        simp [x, hne]
  refine not_finiteDimensional_of_orthogonal_nonzero v (fun n h0 ↦ ?_) (fun {m n} hmn ↦ ?_)
  · have hS0 : rkhsToL2CLM zeroAtomCounter_memLp (f n) = 0 := congrArg Subtype.val h0
    have hae := coeFn_rkhsToL2CLM zeroAtomCounter_memLp (f n)
    rw [hS0] at hae
    have hae0 : (⇑(f n) : _ → ℝ) =ᵐ[μX] 0 :=
      hae.symm.trans (Lp.coeFn_zero ℝ 2 μX)
    let E : Set (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) :=
      {z | z.1 0 = 0 ∧ z.1 (n + 1) = 1}
    have h0_meas : Measurable fun z : infiniteDomain (scalarKernel ZeroAtomSpace)
        zeroAtomCounterGamma ↦ z.1 0 :=
      (measurable_pi_apply 0).comp measurable_subtype_coe
    have h1_meas : Measurable fun z : infiniteDomain (scalarKernel ZeroAtomSpace)
        zeroAtomCounterGamma ↦ z.1 (n + 1) :=
      (measurable_pi_apply (n + 1)).comp measurable_subtype_coe
    have hE_meas : MeasurableSet E :=
      (h0_meas (MeasurableSet.singleton 0)).inter (h1_meas (MeasurableSet.singleton 1))
    have hE_pos : 0 < μX E := by
      have hX_meas :
          MeasurableSet (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) :=
        measurableSet_infiniteDomain (posSemidef_scalarKernel (H := ZeroAtomSpace))
          Measurable.of_discrete zeroAtomCounterGamma
      dsimp only [μX]
      rw [infiniteDomainMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
        (fun t ht ↦ hX_meas.subtype_image ht) _ hE_meas]
      have himg : Subtype.val '' E =
          (({0, n + 1} : Finset ℕ) : Set ℕ).pi (fun k ↦ if k = 0 then {0} else {1}) := by
        ext z
        refine ⟨?_, fun hz ↦ ?_⟩
        · rintro ⟨w, hw, rfl⟩ k hk
          simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hk
          rcases hk with rfl | rfl
          · simp [hw.1]
          · simp [hw.2]
        · have hz0 : z 0 = 0 := by simpa using hz 0 (by simp)
          have hzn : z (n + 1) = 1 := by
            simpa [show n + 1 ≠ 0 by omega] using hz (n + 1) (by simp)
          refine ⟨⟨z, mem_infiniteDomain_zeroAtomCounter_of_zero hz0⟩, ⟨hz0, hzn⟩, rfl⟩
      rw [himg, infiniteProductMeasure_def,
        Measure.infinitePi_pi (fun _ : ℕ ↦ zeroAtomMeasure)
          (fun k _ ↦ by split_ifs <;> exact MeasurableSet.singleton _),
        Finset.prod_pair (by omega)]
      simp only [↓reduceIte, show n + 1 ≠ 0 by omega, zeroAtomMeasure_singleton]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (zeroAtomWeight_pos 0)).ne'
        (ENNReal.ofReal_pos.mpr (zeroAtomWeight_pos 1)).ne'
    have hE_sub : E ⊆ {z | f n z ≠ 0} := by
      intro z hz
      rw [mem_ofPred_eq, hf_formula n z hz.1, hz.2, zeroAtomKernel_self]
      simp only [Nat.one_ne_zero, ↓reduceIte, mul_one]
      positivity
    have hnull : μX E = 0 := measure_mono_null hE_sub (ae_iff.mp hae0)
    exact hE_pos.ne' hnull
  · change ⟪rkhsToL2CLM zeroAtomCounter_memLp (f m),
        rkhsToL2CLM zeroAtomCounter_memLp (f n)⟫_ℝ = 0
    rw [L2.inner_def]
    have hX_meas :
        MeasurableSet (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) :=
      measurableSet_infiniteDomain (posSemidef_scalarKernel (H := ZeroAtomSpace))
        Measurable.of_discrete zeroAtomCounterGamma
    have hae_X :
        (fun z : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma ↦
          ⟪rkhsToL2CLM zeroAtomCounter_memLp (f m) z,
            rkhsToL2CLM zeroAtomCounter_memLp (f n) z⟫_ℝ) =ᵐ[μX]
          fun z ↦ (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n + 1) *
            ((if z.1 0 = 0 then (1 : ℝ) else 0) * zeroAtomKernel 1 (z.1 (m + 1)) *
              zeroAtomKernel 1 (z.1 (n + 1))) := by
      filter_upwards [coeFn_rkhsToL2CLM zeroAtomCounter_memLp (f m),
        coeFn_rkhsToL2CLM zeroAtomCounter_memLp (f n),
        ae_zero_coord0_zeroAtomCounter] with z hzm hzn hz0
      rw [hzm, hzn, RCLike.inner_apply, conj_trivial, hf_formula m z hz0, hf_formula n z hz0, hz0]
      simp only [↓reduceIte, one_mul]
      ring
    rw [integral_congr_ae hae_X]
    let g_ext : (ℕ → ℕ) → ℝ := fun z ↦
      (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n + 1) *
        ((if z 0 = 0 then (1 : ℝ) else 0) * zeroAtomKernel 1 (z (m + 1)) *
          zeroAtomKernel 1 (z (n + 1)))
    have hmap_val :
        (∫ z : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma, g_ext z.1 ∂μX) =
          ∫ z : ℕ → ℕ, g_ext z ∂(infiniteProductMeasure zeroAtomMeasure) := by
      have hg_meas : Measurable g_ext := by
        refine Measurable.const_mul ?_ _
        refine (Measurable.mul ?_ ?_).mul ?_
        · exact (measurable_from_top : Measurable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0)).comp
            (measurable_pi_apply 0)
        · exact (measurable_from_top : Measurable (fun k : ℕ ↦ zeroAtomKernel 1 k)).comp
            (measurable_pi_apply (m + 1))
        · exact (measurable_from_top : Measurable (fun k : ℕ ↦ zeroAtomKernel 1 k)).comp
            (measurable_pi_apply (n + 1))
      have hX_ae_prod :
          ∀ᵐ z ∂(infiniteProductMeasure zeroAtomMeasure),
            z ∈ infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma →
              z ∈ {w : ℕ → ℕ | w 0 = 0} := by
        have hnull_diff :
            infiniteProductMeasure zeroAtomMeasure
              (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma ∩
                {w : ℕ → ℕ | w 0 ≠ 0}) = 0 :=
          measure_mono_null
            (fun x ⟨hxX, hx0⟩ ↦ (mem_infiniteDomain_zeroAtomCounter_sub x hxX).resolve_left hx0)
            infiniteProductMeasure_finitelySupported_eq_zero
        have hae_not : ∀ᵐ z ∂(infiniteProductMeasure zeroAtomMeasure),
            ¬ (z ∈ infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma ∧
              z 0 ≠ 0) := by
          rw [ae_iff]
          convert hnull_diff using 2
          ext x
          simp [not_and]
        filter_upwards [hae_not] with z hz hzX
        by_contra hz0
        exact hz ⟨hzX, hz0⟩
      have hset_eq :
          (∫ z : infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma,
              g_ext z.1 ∂μX) =
            ∫ z in infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma, g_ext z
              ∂(infiniteProductMeasure zeroAtomMeasure) := by
        have hmap_eq : Measure.map Subtype.val μX =
            (infiniteProductMeasure zeroAtomMeasure).restrict
              (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) := by
          refine Measure.ext fun s hs ↦ ?_
          rw [Measure.map_apply measurable_subtype_coe hs, Measure.restrict_apply hs]
          dsimp only [μX]
          rw [infiniteDomainMeasure_def, Measure.comap_preimage Subtype.val
            (infiniteProductMeasure zeroAtomMeasure) Subtype.val_injective
            measurable_subtype_coe (fun _ ht ↦ (hX_meas.subtype_image ht).nullMeasurableSet) hs,
            Subtype.range_coe]
        rw [← integral_map measurable_subtype_coe.aemeasurable hg_meas.aestronglyMeasurable,
          hmap_eq]
      have hset_zero :
          (∫ z in infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma, g_ext z
              ∂(infiniteProductMeasure zeroAtomMeasure)) =
            ∫ z : ℕ → ℕ, g_ext z ∂(infiniteProductMeasure zeroAtomMeasure) := by
        have hae_ind :
            (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma).indicator g_ext
              =ᵐ[infiniteProductMeasure zeroAtomMeasure] g_ext := by
          filter_upwards [hX_ae_prod] with z hz
          by_cases hzX : z ∈ infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
          · rw [Set.indicator_of_mem hzX]
          · have hz0 : z 0 ≠ 0 := fun h0 ↦ hzX (mem_infiniteDomain_zeroAtomCounter_of_zero h0)
            rw [Set.indicator_of_notMem hzX]
            simp [g_ext, hz0]
        rw [← integral_indicator hX_meas, integral_congr_ae hae_ind]
      exact hset_eq.trans hset_zero
    rw [hmap_val]
    let I : Finset ℕ := {0, m + 1, n + 1}
    let j₀ : I := ⟨m + 1, by simp [I]⟩
    have mp1 : MeasurePreserving I.restrict (infiniteProductMeasure zeroAtomMeasure)
        (Measure.pi fun _ : I ↦ zeroAtomMeasure) := by
      rw [infiniteProductMeasure_def]
      exact ⟨I.measurable_restrict, Measure.infinitePi_map_restrict (fun _ : ℕ ↦ zeroAtomMeasure)⟩
    let mp2 := TauCeti.measurePreserving_piSplitAt (fun _ : I ↦ zeroAtomMeasure) j₀
    let Φ : (ℕ → ℕ) → ℕ × ({i : I // i ≠ j₀} → ℕ) :=
      (Equiv.piSplitAt j₀ fun _ : I ↦ ℕ) ∘ I.restrict
    have hmp : MeasurePreserving Φ (infiniteProductMeasure zeroAtomMeasure)
        (zeroAtomMeasure.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ zeroAtomMeasure)) :=
      mp2.comp mp1
    let g_rest : ({i : I // i ≠ j₀} → ℕ) → ℝ := fun w ↦
      (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n + 1) *
        ((if w ⟨⟨0, by simp [I]⟩, fun h ↦ by simp [j₀] at h⟩ = 0 then (1 : ℝ) else 0) *
          zeroAtomKernel 1
            (w ⟨⟨n + 1, by simp [I]⟩, fun h ↦ hmn (by simp [j₀] at h; omega)⟩))
    have hfactor : ∀ z : ℕ → ℕ, g_ext z = zeroAtomKernel 1 (z (m + 1)) * g_rest (Φ z).2 := by
      intro z
      dsimp only [g_ext, g_rest, Φ, Function.comp_apply]
      unfold Equiv.piSplitAt
      simp only [Equiv.coe_fn_mk, Finset.restrict]
      ring
    simp_rw [hfactor]
    have hcomp_eq :
        (fun z : ℕ → ℕ ↦ zeroAtomKernel 1 (z (m + 1)) * g_rest (Φ z).2) =
          fun z : ℕ → ℕ ↦ zeroAtomKernel 1 (Φ z).1 * g_rest (Φ z).2 := by
      ext z
      dsimp only [Φ]
      unfold Equiv.piSplitAt
      simp [j₀, Finset.restrict]
    have hg_rest_meas : Measurable g_rest := by
      refine Measurable.const_mul ?_ _
      refine Measurable.mul ?_ ?_
      · exact (measurable_from_top : Measurable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0)).comp
          (measurable_pi_apply _)
      · exact (measurable_from_top : Measurable (fun k : ℕ ↦ zeroAtomKernel 1 k)).comp
          (measurable_pi_apply _)
    have hint_prod_meas :
        AEStronglyMeasurable
          (fun p : ℕ × ({i : I // i ≠ j₀} → ℕ) ↦ zeroAtomKernel 1 p.1 * g_rest p.2)
          (zeroAtomMeasure.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ zeroAtomMeasure)) :=
      (Measurable.mul
        (f := fun p : ℕ × ({i : I // i ≠ j₀} → ℕ) ↦ zeroAtomKernel 1 p.1)
        (g := fun p : ℕ × ({i : I // i ≠ j₀} → ℕ) ↦ g_rest p.2)
        ((measurable_from_top : Measurable (fun k : ℕ ↦ zeroAtomKernel 1 k)).comp
          measurable_fst)
        (hg_rest_meas.comp measurable_snd)).aestronglyMeasurable
    have hint_map_eq :
        (∫ z : ℕ → ℕ, zeroAtomKernel 1 (Φ z).1 * g_rest (Φ z).2
          ∂(infiniteProductMeasure zeroAtomMeasure)) =
          ∫ p : ℕ × ({i : I // i ≠ j₀} → ℕ), zeroAtomKernel 1 p.1 * g_rest p.2
            ∂(zeroAtomMeasure.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ zeroAtomMeasure)) := by
      have hmap_int := (integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hint_prod_meas)).symm
      simpa only [hmp.map_eq] using hmap_int
    rw [hcomp_eq, hint_map_eq,
      integral_prod_mul (f := fun t : ℕ ↦ zeroAtomKernel 1 t) (g := g_rest)]
    have hzero_int : (∫ t : ℕ, zeroAtomKernel 1 t ∂zeroAtomMeasure) = 0 := by
      have hA := (isAnovaKernel_iff_forall_scalarKernel_integral_eq_zero zeroAtom_memLp).mp
        isAnovaKernel_zeroAtom 1
      simpa only [scalarKernel_zeroAtomSpace] using hA
    rw [hzero_int, zero_mul]

end ZeroAtomCounter

end Papers.arxiv_2206_07432

end
