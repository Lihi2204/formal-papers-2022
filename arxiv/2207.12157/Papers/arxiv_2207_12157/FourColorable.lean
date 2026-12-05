module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Results on the small quasi-kernel conjecture",
   arXiv:2207.12157, https://arxiv.org/abs/2207.12157, DOI:
   https://doi.org/10.1016/j.disc.2023.113435. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12157.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Section 3: Kernel-Perfect Partitions and 4-Colorable Digraphs (`arxiv-2207.12157`)

This module formalizes Section 3 (and the corresponding Section 1 corollary) of
Ai–Gerke–Gutin–Yeo–Zhou, *Results on the small quasi-kernel conjecture* (`arXiv:2207.12157v1`),
strictly inside `namespace Papers.arxiv_2207_12157`:

1. **Two-step neighborhood kernel lemma (`lem2`)**: if a finite loopless sink-free digraph `D`
   has a quasi-kernel `Q` whose strict second in-neighborhood `D[N⁻⁻(Q)]` admits a kernel, then
   `D` has a small quasi-kernel (`exists_small_quasiKernel_of_twoStep_has_kernel`,
   `hasSmallQuasiKernel_of_twoStep_has_kernel`), proved via a stronger localized induction helper
   `lem2_general` assuming sink-freeness only on `Q \ matchingHeadSet M`.
2. **Kostochka–Luo–Shan kernel-perfect partition theorem (`thm6`)**: if `V(D) \ N⁻[S]` (where
   `S` is the set of sinks of `D`) partitions into two kernel-perfect sets `V₁` and `V₂`, then `D`
   admits a quasi-kernel `Q` satisfying `2 * Q.ncard + (D.openInNeighborSet S).ncard ≤
   Nat.card V + S.ncard` (`exists_quasiKernel_card_bound_of_kernelPerfect_partition` and real-valued
   corollary `exists_quasiKernel_card_bound_of_kernelPerfect_partition_real`).
3. **4-colorable digraph corollaries**: every finite loopless 4-colorable digraph satisfies the
   Kostochka–Luo–Shan bound (`exists_quasiKernel_card_bound_of_four_colorable`), and when
   sink-free admits a small quasi-kernel (`exists_small_quasiKernel_of_four_colorable` and
   `hasSmallQuasiKernel_of_four_colorable`).

## Main declarations

- `exists_small_quasiKernel_of_twoStep_has_kernel`, `hasSmallQuasiKernel_of_twoStep_has_kernel`
- `exists_quasiKernel_card_bound_of_kernelPerfect_partition`,
  `exists_quasiKernel_card_bound_of_kernelPerfect_partition_real`
- `exists_quasiKernel_card_bound_of_four_colorable`,
  `exists_small_quasiKernel_of_four_colorable`, `hasSmallQuasiKernel_of_four_colorable`

## Source correspondence

- `main.tex` (`arXiv:2207.12157v1`):
  - Section 1 (`main.tex:55`): 4-colorable digraphs satisfy the small quasi-kernel conjecture.
  - Section 3 (`main.tex:307-333`): Lemma `\ref{lem2}` (`main.tex:310-318`), Theorem `\ref{thm6}`
    (`main.tex:323-333`, Kostochka–Luo–Shan).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12157

open Finset Function

section TwoStepKernelLemma

private theorem openInNeighborSet_sdiff_singleton_eq {V : Type*} {D : Digraph V} {Q : Set V}
    {M : Set (V × V)} (hQ : D.IsQuasiKernel Q)
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M)
    {v : V} (hv : v ∈ Q \ matchingHeadSet M) :
    D.openInNeighborSet (Q \ {v}) = D.openInNeighborSet Q := by
  have hM₁Q : matchingHeadSet M ⊆ Q := matchingHeadSet_subset hM.prop
  have hN_eq : D.openInNeighborSet (matchingHeadSet M) = D.openInNeighborSet Q :=
    openInNeighborSet_matchingHeadSet_eq hQ.isIndepSet hM
  ext u
  rw [Digraph.mem_openInNeighborSet_iff, Digraph.mem_openInNeighborSet_iff]
  constructor
  · rintro ⟨huQ', q, hqQ', huq⟩
    refine ⟨fun huQ ↦ ?_, q, hqQ'.1, huq⟩
    have huv : u = v := by_contra fun hne ↦ huQ' ⟨huQ, hne⟩
    exact hQ.isIndepSet huQ hqQ'.1 huq
  · rintro ⟨huQ, q, hqQ, huq⟩
    have huN : u ∈ D.openInNeighborSet Q :=
      Digraph.mem_openInNeighborSet_iff.mpr ⟨huQ, q, hqQ, huq⟩
    rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at huN
    obtain ⟨_, m, hm, hum⟩ := huN
    refine ⟨fun huQ' ↦ huQ huQ'.1, m, ⟨hM₁Q hm, fun hmv ↦ hv.2 (hmv ▸ hm)⟩, hum⟩

private theorem isQuasiKernel_sdiff_singleton_of_not_adj_twoStep {V : Type*} {D : Digraph V}
    {Q : Set V} {M : Set (V × V)} (hQ : D.IsQuasiKernel Q)
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M)
    {v : V} (hv : v ∈ Q \ matchingHeadSet M) (hv_ns : ¬ D.IsSink v)
    (hv_no : ∀ w ∈ D.twoStepInNeighborSet Q, ¬ D.Adj v w) :
    D.IsQuasiKernel (Q \ {v}) := by
  have hM₁Q : matchingHeadSet M ⊆ Q := matchingHeadSet_subset hM.prop
  have hN_eq : D.openInNeighborSet (matchingHeadSet M) = D.openInNeighborSet Q :=
    openInNeighborSet_matchingHeadSet_eq hQ.isIndepSet hM
  have hN'_eq : D.openInNeighborSet (Q \ {v}) = D.openInNeighborSet Q :=
    openInNeighborSet_sdiff_singleton_eq hQ hM hv
  rw [Digraph.isSink_iff] at hv_ns
  push Not at hv_ns
  obtain ⟨n, hvn⟩ := hv_ns
  have hn_mem := hQ.union_eq_univ ▸ Set.mem_univ n
  have hnN : n ∈ D.openInNeighborSet Q := by
    rcases hn_mem with (hnQ | hnN) | hnN2
    · exact (hQ.isIndepSet hv.1 hnQ hvn).elim
    · exact hnN
    · exact (hv_no n hnN2 hvn).elim
  rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at hnN
  obtain ⟨_, m, hm, hnm⟩ := hnN
  have hmQ' : m ∈ Q \ {v} := ⟨hM₁Q hm, fun hmv ↦ hv.2 (hmv ▸ hm)⟩
  rw [Digraph.isQuasiKernel_iff_forall]
  refine ⟨hQ.isIndepSet.mono Set.sdiff_subset, fun u ↦ ?_⟩
  rcases (Digraph.isQuasiKernel_iff_forall.mp hQ).2 u with
    huQ | ⟨q, hqQ, huq⟩ | ⟨w, huw, q, hqQ, hwq⟩
  · by_cases huv : u = v
    · exact .inr (.inr ⟨n, huv ▸ hvn, m, hmQ', hnm⟩)
    · exact .inl ⟨huQ, huv⟩
  · have huN : u ∈ D.openInNeighborSet Q :=
      Digraph.mem_openInNeighborSet_iff.mpr ⟨fun huQ ↦ hQ.isIndepSet huQ hqQ huq, q, hqQ, huq⟩
    rw [← hN'_eq, Digraph.mem_openInNeighborSet_iff] at huN
    obtain ⟨_, q', hq'Q, huq'⟩ := huN
    exact .inr (.inl ⟨q', hq'Q, huq'⟩)
  · by_cases hwQ : w ∈ Q
    · have huN : u ∈ D.openInNeighborSet Q :=
        Digraph.mem_openInNeighborSet_iff.mpr ⟨fun huQ ↦ hQ.isIndepSet huQ hwQ huw, w, hwQ, huw⟩
      rw [← hN'_eq, Digraph.mem_openInNeighborSet_iff] at huN
      obtain ⟨_, q', hq'Q, huq'⟩ := huN
      exact .inr (.inl ⟨q', hq'Q, huq'⟩)
    · have hwN : w ∈ D.openInNeighborSet Q :=
        Digraph.mem_openInNeighborSet_iff.mpr ⟨hwQ, q, hqQ, hwq⟩
      rw [← hN'_eq, Digraph.mem_openInNeighborSet_iff] at hwN
      obtain ⟨_, q', hq'Q, hwq'⟩ := hwN
      exact .inr (.inr ⟨w, huw, q', hq'Q, hwq'⟩)

private theorem twoStepInNeighborSet_sdiff_singleton_eq {V : Type*} {D : Digraph V}
    {Q : Set V} {M : Set (V × V)} (hQ : D.IsQuasiKernel Q)
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M)
    {v : V} (hv : v ∈ Q \ matchingHeadSet M) (hv_ns : ¬ D.IsSink v)
    (hv_no : ∀ w ∈ D.twoStepInNeighborSet Q, ¬ D.Adj v w) :
    D.twoStepInNeighborSet (Q \ {v}) = insert v (D.twoStepInNeighborSet Q) := by
  have hN'_eq : D.openInNeighborSet (Q \ {v}) = D.openInNeighborSet Q :=
    openInNeighborSet_sdiff_singleton_eq hQ hM hv
  rw [Digraph.isSink_iff] at hv_ns
  push Not at hv_ns
  obtain ⟨n, hvn⟩ := hv_ns
  have hn_mem := hQ.union_eq_univ ▸ Set.mem_univ n
  have hnN : n ∈ D.openInNeighborSet Q := by
    rcases hn_mem with (hnQ | hnN) | hnN2
    · exact (hQ.isIndepSet hv.1 hnQ hvn).elim
    · exact hnN
    · exact (hv_no n hnN2 hvn).elim
  ext u
  rw [Digraph.mem_twoStepInNeighborSet_iff, Set.mem_insert_iff,
    Digraph.mem_twoStepInNeighborSet_iff]
  simp only [Digraph.closedInNeighborSet_def, Set.mem_union, hN'_eq, not_or]
  constructor
  · rintro ⟨⟨huQ', huN⟩, w, hwN, huw⟩
    by_cases huv : u = v
    · exact .inl huv
    · refine .inr ⟨⟨fun huQ ↦ huQ' ⟨huQ, huv⟩, huN⟩, w, hwN, huw⟩
  · rintro (rfl | ⟨⟨huQ, huN⟩, w, hwN, huw⟩)
    · refine ⟨⟨fun hvQ' ↦ hvQ'.2 rfl, fun hvN ↦ hvN.1 hv.1⟩, n, hnN, hvn⟩
    · refine ⟨⟨fun huQ' ↦ huQ huQ'.1, huN⟩, w, hwN, huw⟩

private theorem isQuasiKernel_matchingHeadSet_union_kernel_sdiff {V : Type*} {D : Digraph V}
    {Q : Set V} {M : Set (V × V)} (hQ : D.IsQuasiKernel Q)
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M)
    (hA_adj : ∀ a ∈ Q \ matchingHeadSet M, ∃ w ∈ D.twoStepInNeighborSet Q, D.Adj a w)
    {K : Set (D.twoStepInNeighborSet Q)}
    (hK : (D.induce (D.twoStepInNeighborSet Q)).IsKernelSet K) :
    D.IsQuasiKernel ((matchingHeadSet M ∪ Subtype.val '' K) \
      D.openInNeighborSet (Subtype.val '' K)) := by
  set M₁ : Set V := matchingHeadSet M
  set K_val : Set V := Subtype.val '' K
  have hM₁Q : M₁ ⊆ Q := matchingHeadSet_subset hM.prop
  have hN_eq : D.openInNeighborSet M₁ = D.openInNeighborSet Q :=
    openInNeighborSet_matchingHeadSet_eq hQ.isIndepSet hM
  have hK_sub : K_val ⊆ D.twoStepInNeighborSet Q := by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hK_indep : D.IsIndepSet K_val := Digraph.IsIndepSet.induce_iff.mp hK.isIndepSet
  have hno_K_M₁ : ∀ k ∈ K_val, ∀ m ∈ M₁, ¬ D.Adj k m := by
    intro k hk m hm hkm
    exact (hK_sub hk).1 (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨m, hM₁Q hm, hkm⟩))
  have hdisj_M₁_K : Disjoint M₁ K_val := by
    rw [Set.disjoint_left]
    intro x hxM hxK
    exact (hK_sub hxK).1 (Digraph.subset_closedInNeighborSet D Q (hM₁Q hxM))
  have hK_sub_Q' : K_val ⊆ (M₁ ∪ K_val) \ D.openInNeighborSet K_val := fun k hk ↦
    ⟨.inr hk, fun hN ↦ (Digraph.disjoint_openInNeighborSet D K_val).notMem_of_mem_left hk hN⟩
  have hreach_K : ∀ z ∈ D.twoStepInNeighborSet Q,
      z ∈ (M₁ ∪ K_val) \ D.openInNeighborSet K_val ∨
        ∃ k ∈ (M₁ ∪ K_val) \ D.openInNeighborSet K_val, D.Adj z k := by
    intro z hz
    rcases (Digraph.isKernelSet_iff_forall.mp hK).2 ⟨z, hz⟩ with hzK | ⟨y, hyK, hzy⟩
    · exact .inl (hK_sub_Q' ⟨⟨z, hz⟩, hzK, rfl⟩)
    · exact .inr ⟨y.1, hK_sub_Q' ⟨y, hyK, rfl⟩, Digraph.induce_adj.mp hzy⟩
  rw [Digraph.isQuasiKernel_iff_forall]
  refine ⟨?_, fun u ↦ ?_⟩
  · rintro x ⟨hxU, hxN⟩ y ⟨hyU, hyN⟩ hxy
    rcases hxU with hxM | hxK <;> rcases hyU with hyM | hyK
    · exact hQ.isIndepSet (hM₁Q hxM) (hM₁Q hyM) hxy
    · exact hxN (Digraph.mem_openInNeighborSet_iff.mpr
        ⟨fun hxK ↦ (Set.disjoint_left.mp hdisj_M₁_K) hxM hxK, y, hyK, hxy⟩)
    · exact hno_K_M₁ x hxK y hyM hxy
    · exact hK_indep hxK hyK hxy
  · have hu_mem := hQ.union_eq_univ ▸ Set.mem_univ u
    rcases hu_mem with (huQ | huN) | huN2
    · by_cases huM : u ∈ M₁
      · by_cases huNK : u ∈ D.openInNeighborSet K_val
        · obtain ⟨_, k, hk, huk⟩ := Digraph.mem_openInNeighborSet_iff.mp huNK
          exact .inr (.inl ⟨k, hK_sub_Q' hk, huk⟩)
        · exact .inl ⟨.inl huM, huNK⟩
      · obtain ⟨z, hzN2, huz⟩ := hA_adj u ⟨huQ, huM⟩
        rcases hreach_K z hzN2 with hzQ' | ⟨k, hkQ', hzk⟩
        · exact .inr (.inl ⟨z, hzQ', huz⟩)
        · exact .inr (.inr ⟨z, huz, k, hkQ', hzk⟩)
    · rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at huN
      obtain ⟨_, m, hmM, hum⟩ := huN
      by_cases hmNK : m ∈ D.openInNeighborSet K_val
      · obtain ⟨_, k, hk, hmk⟩ := Digraph.mem_openInNeighborSet_iff.mp hmNK
        exact .inr (.inr ⟨m, hum, k, hK_sub_Q' hk, hmk⟩)
      · exact .inr (.inl ⟨m, ⟨.inl hmM, hmNK⟩, hum⟩)
    · rcases hreach_K u huN2 with huQ' | ⟨k, hkQ', huk⟩
      · exact .inl huQ'
      · exact .inr (.inl ⟨k, hkQ', huk⟩)

private theorem lem2_general {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) {Q : Set V} (hQ : D.IsQuasiKernel Q)
    {M : Set (V × V)} (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M)
    (hsf : ∀ a ∈ Q \ matchingHeadSet M, ¬ D.IsSink a)
    (hK : ∃ K : Set (D.twoStepInNeighborSet Q),
      (D.induce (D.twoStepInNeighborSet Q)).IsKernelSet K) :
    HasSmallQK D := by
  induction hn : Q.ncard using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    by_cases hdrop : ∃ v ∈ Q \ matchingHeadSet M,
        ∀ w ∈ D.twoStepInNeighborSet Q, ¬ D.Adj v w
    · obtain ⟨v, hv, hv_no⟩ := hdrop
      have hv_ns : ¬ D.IsSink v := hsf v hv
      set Q' : Set V := Q \ {v}
      have hQ' : D.IsQuasiKernel Q' :=
        isQuasiKernel_sdiff_singleton_of_not_adj_twoStep hQ hM hv hv_ns hv_no
      have hN'_eq : D.openInNeighborSet Q' = D.openInNeighborSet Q :=
        openInNeighborSet_sdiff_singleton_eq hQ hM hv
      have hM₁Q' : matchingHeadSet M ⊆ Q' := fun m hm ↦
        ⟨matchingHeadSet_subset hM.prop hm, fun hmv ↦ hv.2 (hmv ▸ hm)⟩
      have hM' : IsMaximalDirectedMatching D (D.openInNeighborSet Q') Q' M := by
        rw [hN'_eq]
        refine ⟨⟨fun p hp ↦ ⟨(hM.prop.1 p hp).1, hM₁Q' (mem_matchingHeadSet_iff.mpr
            ⟨p.1, hp⟩), (hM.prop.1 p hp).2.2⟩, hM.prop.2⟩, fun M' hM' hsub ↦ ?_⟩
        exact hM.le_of_ge ⟨fun p hp ↦ ⟨(hM'.1 p hp).1, Set.sdiff_subset (hM'.1 p hp).2.1,
          (hM'.1 p hp).2.2⟩, hM'.2⟩ hsub
      have hsf' : ∀ a ∈ Q' \ matchingHeadSet M, ¬ D.IsSink a := fun a ha ↦
        hsf a ⟨ha.1.1, ha.2⟩
      have hN2' : D.twoStepInNeighborSet Q' = insert v (D.twoStepInNeighborSet Q) :=
        twoStepInNeighborSet_sdiff_singleton_eq hQ hM hv hv_ns hv_no
      obtain ⟨K, hK_set⟩ := hK
      let K_val : Set V := Subtype.val '' K
      let K' : Set (D.twoStepInNeighborSet Q') :=
        {x : D.twoStepInNeighborSet Q' | x.1 = v ∨ x.1 ∈ K_val}
      have hK'_set : (D.induce (D.twoStepInNeighborSet Q')).IsKernelSet K' := by
        rw [Digraph.isKernelSet_iff_forall]
        refine ⟨?_, fun x ↦ ?_⟩
        · intro x hx y hy hxy
          rw [Digraph.induce_adj] at hxy
          rcases hx with hxv | ⟨kx, hkx, hkx_val⟩ <;>
            rcases hy with hyv | ⟨ky, hky, hky_val⟩
          · rw [hxv, hyv] at hxy; exact hD_loop _ hxy
          · rw [hxv, ← hky_val] at hxy; exact hv_no ky.1 ky.2 hxy
          · rw [hyv, ← hkx_val] at hxy
            exact kx.2.1 (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨v, hv.1, hxy⟩))
          · exact (Digraph.IsIndepSet.induce_iff.mp hK_set.isIndepSet)
              ⟨kx, hkx, hkx_val⟩ ⟨ky, hky, hky_val⟩ hxy
        · have hx_mem : x.1 ∈ insert v (D.twoStepInNeighborSet Q) := hN2' ▸ x.2
          rcases hx_mem with hxv | hxN2
          · exact .inl (.inl hxv)
          · rcases (Digraph.isKernelSet_iff_forall.mp hK_set).2 ⟨x.1, hxN2⟩ with
              hxK | ⟨y, hyK, hxy⟩
            · exact .inl (.inr ⟨⟨x.1, hxN2⟩, hxK, rfl⟩)
            · have hyN2' : y.1 ∈ D.twoStepInNeighborSet Q' :=
                hN2'.symm ▸ Set.mem_insert_of_mem v y.2
              have hxy' : D.Adj x.1 y.1 := Digraph.induce_adj.mp hxy
              exact .inr ⟨⟨y.1, hyN2'⟩, .inr ⟨y, hyK, rfl⟩, Digraph.induce_adj.mpr hxy'⟩
      have hcard_lt : Q'.ncard < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard
          (Set.sdiff_singleton_ssubset.mpr hv.1) Q.toFinite
      exact ih Q'.ncard hcard_lt hQ' hM' hsf' ⟨K', hK'_set⟩ rfl
    · push Not at hdrop
      set M₁ : Set V := matchingHeadSet M
      set M₂ : Set V := matchingTailSet M
      set A : Set V := Q \ M₁
      have hM₁Q : M₁ ⊆ Q := matchingHeadSet_subset hM.prop
      have hM₂N : M₂ ⊆ D.openInNeighborSet Q := matchingTailSet_subset hM.prop
      have hM_card : M₁.ncard = M₂.ncard := hM.prop.ncard_head_eq_tail
      have hM₂_le : M₂.ncard ≤ (D.openInNeighborSet Q).ncard :=
        Set.ncard_le_ncard hM₂N (Set.toFinite _)
      have hQ_part : Q.ncard = M₁.ncard + A.ncard := by
        rw [← Set.ncard_union_eq disjoint_sdiff_self_right M₁.toFinite A.toFinite,
          Set.union_sdiff_cancel hM₁Q]
      have hV_part : Nat.card V = Q.ncard + (D.openInNeighborSet Q).ncard +
          (D.twoStepInNeighborSet Q).ncard := by
        rw [← Set.ncard_univ, ← hQ.2, D.closedTwoStepInNeighborSet_partition Q]
      by_cases hA_le : A.ncard ≤ (D.twoStepInNeighborSet Q).ncard
      · refine ⟨Q, hQ, ?_⟩
        omega
      · obtain ⟨K, hK_set⟩ := hK
        set K_val : Set V := Subtype.val '' K
        set Q' : Set V := (M₁ ∪ K_val) \ D.openInNeighborSet K_val
        have hQ' : D.IsQuasiKernel Q' :=
          isQuasiKernel_matchingHeadSet_union_kernel_sdiff hQ hM hdrop hK_set
        have hK_sub : K_val ⊆ D.twoStepInNeighborSet Q := by
          rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
        have hK_le : K_val.ncard ≤ (D.twoStepInNeighborSet Q).ncard :=
          Set.ncard_le_ncard hK_sub (Set.toFinite _)
        have hQ'_le : Q'.ncard ≤ M₁.ncard + K_val.ncard :=
          (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)).trans
            (Set.ncard_union_le M₁ K_val)
        refine ⟨Q', hQ', ?_⟩
        omega

/-- **Lemma 2 (`lem2`, `main.tex:310-318`)**: if `D` is a finite loopless sink-free digraph with
a quasi-kernel `Q` such that `D[N⁻⁻(Q)]` admits a kernel, then `D` has a small quasi-kernel
(`2 * Q'.ncard ≤ Nat.card V`). -/
theorem exists_small_quasiKernel_of_twoStep_has_kernel {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) (hD_sf : D.IsSinkFree) {Q : Set V} (hQ : D.IsQuasiKernel Q)
    (hK : ∃ K : Set (D.twoStepInNeighborSet Q),
      (D.induce (D.twoStepInNeighborSet Q)).IsKernelSet K) :
    HasSmallQK D := by
  obtain ⟨M, hM⟩ := exists_isMaximalDirectedMatching D (D.openInNeighborSet Q) Q
  exact lem2_general hD_loop hQ hM (fun a _ ↦ hD_sf a) hK

/-- Equivalent `Digraph.HasSmallQuasiKernel (1 / 2)` formulation of Lemma 2 (`lem2`). -/
theorem hasSmallQuasiKernel_of_twoStep_has_kernel {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) {Q : Set V} (hQ : D.IsQuasiKernel Q)
    (hK : ∃ K : Set (D.twoStepInNeighborSet Q),
      (D.induce (D.twoStepInNeighborSet Q)).IsKernelSet K) :
    D.HasSmallQuasiKernel (1 / 2) := by
  rw [Digraph.hasSmallQuasiKernel_iff]
  intro hD_sf
  obtain ⟨Q', hQ'⟩ := exists_small_quasiKernel_of_twoStep_has_kernel hD_loop hD_sf hQ hK
  rw [isSmallQuasiKernel_iff_real] at hQ'
  exact ⟨Q', hQ'.1, by linarith⟩

end TwoStepKernelLemma

section KernelPerfectPartition

private theorem exists_min_kernelPerfect_partition {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) {W V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = W)
    (hkp₁ : D.IsKernelPerfectSet V₁) (hkp₂ : D.IsKernelPerfectSet V₂) :
    ∃ P₁ P₂ : Set V, Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = W ∧ D.IsKernelPerfectSet P₁ ∧
      D.IsKernelPerfectSet P₂ ∧ ∀ v ∈ P₂, ∃ w ∈ P₁, D.Adj v w := by
  cases nonempty_fintype V
  classical
  let parts : Finset (Finset V × Finset V) :=
    Finset.univ.filter fun p ↦ Disjoint (p.1 : Set V) (p.2 : Set V) ∧
      (p.1 : Set V) ∪ (p.2 : Set V) = W ∧
      D.IsKernelPerfectSet (p.1 : Set V) ∧ D.IsKernelPerfectSet (p.2 : Set V)
  obtain ⟨F₁₀, hF₁₀⟩ := V₁.toFinite.exists_finset_coe
  obtain ⟨F₂₀, hF₂₀⟩ := V₂.toFinite.exists_finset_coe
  have hmem₀ : (F₁₀, F₂₀) ∈ parts := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hF₁₀, hF₂₀]
    exact ⟨hdisj, huniv, hkp₁, hkp₂⟩
  obtain ⟨⟨F₁, F₂⟩, hF, hmin⟩ := Finset.exists_min_image parts (fun p ↦ p.2.card) ⟨_, hmem₀⟩
  rw [Finset.mem_filter] at hF
  rcases hF with ⟨-, hF_disj, hF_univ, hF_kp₁, hF_kp₂⟩
  refine ⟨(F₁ : Set V), (F₂ : Set V), hF_disj, hF_univ, hF_kp₁, hF_kp₂, fun v hv ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hv_mem : v ∈ F₂ := hv
  have hmem' : (insert v F₁, F₂.erase v) ∈ parts := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert, Finset.coe_erase, Set.disjoint_insert_left]
      exact ⟨fun h ↦ h.2 rfl, hF_disj.mono_right Set.sdiff_subset⟩
    · rw [Finset.coe_insert, Finset.coe_erase, ← hF_univ]
      ext x
      by_cases hxv : x = v <;> simp [hxv, hv]
    · rw [Finset.coe_insert]
      exact hF_kp₁.insert_no_outAdj (hD_loop v) hno
    · rw [Finset.coe_erase]
      exact hF_kp₂.mono Set.sdiff_subset
  have hcard_lt : (F₂.erase v).card < F₂.card := Finset.card_erase_lt_of_mem hv_mem
  exact (Nat.not_lt_of_ge (hmin _ hmem')) hcard_lt

/-- **Theorem 6 (`thm6`, `main.tex:323-333`, Kostochka–Luo–Shan)**: if `D` is a finite loopless
digraph with sink set `S = {v : V | D.IsSink v}` such that `V(D) \ N⁻[S]` partitions into two
kernel-perfect sets `V₁` and `V₂`, then `D` has a quasi-kernel `Q` satisfying
`2 * Q.ncard + (D.openInNeighborSet S).ncard ≤ Nat.card V + S.ncard`. -/
theorem exists_quasiKernel_card_bound_of_kernelPerfect_partition {V : Type*} [Finite V]
    {D : Digraph V} (hD_loop : D.IsLoopless) {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = (D.closedInNeighborSet {v : V | D.IsSink v})ᶜ)
    (hkp₁ : D.IsKernelPerfectSet V₁) (hkp₂ : D.IsKernelPerfectSet V₂) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧
      2 * Q.ncard + (D.openInNeighborSet {v : V | D.IsSink v}).ncard ≤
        Nat.card V + {v : V | D.IsSink v}.ncard := by
  set S : Set V := {v : V | D.IsSink v}
  set W : Set V := (D.closedInNeighborSet S)ᶜ
  obtain ⟨P₁, P₂, -, hP_univ, hP_kp₁, hP_kp₂, hP₂_adj⟩ :=
    exists_min_kernelPerfect_partition hD_loop hdisj huniv hkp₁ hkp₂
  let D_W : Digraph W := D.induce W
  have hD_W_loop : D_W.IsLoopless := hD_loop.induce W
  let P₁_W : Set W := Subtype.val ⁻¹' P₁
  let P₂_W : Set W := Subtype.val ⁻¹' P₂
  have hP₁_W_kp : D_W.IsKernelPerfectSet P₁_W := hP_kp₁.preimage_val W
  have hP₂_W_kp : D_W.IsKernelPerfectSet P₂_W := hP_kp₂.preimage_val W
  obtain ⟨K₀, hK₀⟩ := hP₁_W_kp.exists_isKernelSet
  let K : Set W := Subtype.val '' K₀
  have hP₁_cov_K : ∀ x ∈ P₁_W, x ∈ D_W.closedInNeighborSet K := by
    intro x hx
    rcases (Digraph.isKernelSet_iff_forall.mp hK₀).2 ⟨x, hx⟩ with hxK | ⟨y, hyK, hxy⟩
    · exact Digraph.mem_closedInNeighborSet_iff.mpr (.inl ⟨⟨x, hx⟩, hxK, rfl⟩)
    · exact Digraph.mem_closedInNeighborSet_iff.mpr
        (.inr ⟨y.1, ⟨y, hyK, rfl⟩, Digraph.induce_adj.mp hxy⟩)
  have hK_qk : D_W.IsQuasiKernel K := by
    rw [Digraph.isQuasiKernel_iff_forall]
    refine ⟨Digraph.IsIndepSet.induce_iff.mp hK₀.isIndepSet, fun x ↦ ?_⟩
    have hx_mem : x.1 ∈ P₁ ∪ P₂ := hP_univ.symm ▸ x.2
    rcases hx_mem with hx₁ | hx₂
    · have hcl := hP₁_cov_K x hx₁
      rw [Digraph.mem_closedInNeighborSet_iff] at hcl
      exact hcl.imp id .inl
    · obtain ⟨w, hw₁, hxw⟩ := hP₂_adj x.1 hx₂
      have hwW : w ∈ W := hP_univ ▸ .inl hw₁
      have hcl := hP₁_cov_K ⟨w, hwW⟩ hw₁
      rw [Digraph.mem_closedInNeighborSet_iff] at hcl
      rcases hcl with hwK | ⟨y, hyK, hwy⟩
      · exact .inr (.inl ⟨⟨w, hwW⟩, hwK, Digraph.induce_adj.mpr hxw⟩)
      · exact .inr (.inr ⟨⟨w, hwW⟩, Digraph.induce_adj.mpr hxw, y, hyK, hwy⟩)
  have hN2_K_sub_P₂ : D_W.twoStepInNeighborSet K ⊆ P₂_W := by
    intro x hx
    have hx_not_P₁ : x ∉ P₁_W := fun hx₁ ↦ hx.1 (hP₁_cov_K x hx₁)
    have hx_mem : x.1 ∈ P₁ ∪ P₂ := hP_univ.symm ▸ x.2
    exact hx_mem.resolve_left hx_not_P₁
  obtain ⟨M, hM⟩ := exists_isMaximalDirectedMatching D_W (D_W.openInNeighborSet K) K
  set M₁ : Set W := matchingHeadSet M
  have hM₁K : M₁ ⊆ K := matchingHeadSet_subset hM.prop
  have hNW_eq : D_W.openInNeighborSet M₁ = D_W.openInNeighborSet K :=
    openInNeighborSet_matchingHeadSet_eq hK_qk.isIndepSet hM
  let A' : Set W := {a ∈ K \ M₁ | D_W.IsSink a}
  let U : Set W := A'ᶜ
  let D_U : Digraph U := D_W.induce U
  let Q₀ : Set U := Subtype.val ⁻¹' (K \ A')
  have hM₁_disj_A' : ∀ m ∈ M₁, m ∉ A' := fun m hm hmA' ↦ hmA'.1.2 hm
  have hNU_eq : D_U.openInNeighborSet Q₀ = Subtype.val ⁻¹' (D_W.openInNeighborSet K) := by
    ext x
    simp only [Digraph.mem_openInNeighborSet_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hxQ₀, q, hqQ₀, hxq⟩
      exact ⟨fun hxK ↦ hxQ₀ ⟨hxK, x.2⟩, q.1, hqQ₀.1, Digraph.induce_adj.mp hxq⟩
    · rintro ⟨hxK, q, hqK, hxq⟩
      have hxNK : x.1 ∈ D_W.openInNeighborSet K :=
        Digraph.mem_openInNeighborSet_iff.mpr ⟨hxK, q, hqK, hxq⟩
      rw [← hNW_eq, Digraph.mem_openInNeighborSet_iff] at hxNK
      obtain ⟨_, m, hm, hxm⟩ := hxNK
      have hmU : m ∈ U := hM₁_disj_A' m hm
      exact ⟨fun hxQ₀ ↦ hxK hxQ₀.1, ⟨m, hmU⟩, ⟨hM₁K hm, hmU⟩, Digraph.induce_adj.mpr hxm⟩
  have hQ₀_qk : D_U.IsQuasiKernel Q₀ := by
    rw [Digraph.isQuasiKernel_iff_forall]
    refine ⟨Digraph.IsIndepSet.induce_iff.mpr (hK_qk.isIndepSet.mono
      ((Set.image_preimage_subset Subtype.val (K \ A')).trans Set.sdiff_subset)), fun x ↦ ?_⟩
    rcases (Digraph.isQuasiKernel_iff_forall.mp hK_qk).2 x.1 with
      hxK | ⟨q, hqK, hxq⟩ | ⟨w, hxw, q, hqK, hwq⟩
    · exact .inl ⟨hxK, x.2⟩
    · have hxNU : x ∈ D_U.openInNeighborSet Q₀ := by
        rw [hNU_eq, Set.mem_preimage, Digraph.mem_openInNeighborSet_iff]
        exact ⟨fun hxK ↦ hK_qk.isIndepSet hxK hqK hxq, q, hqK, hxq⟩
      obtain ⟨_, q', hq', hxq'⟩ := Digraph.mem_openInNeighborSet_iff.mp hxNU
      exact .inr (.inl ⟨q', hq', hxq'⟩)
    · by_cases hwK : w ∈ K
      · have hxNU : x ∈ D_U.openInNeighborSet Q₀ := by
          rw [hNU_eq, Set.mem_preimage, Digraph.mem_openInNeighborSet_iff]
          exact ⟨fun hxK ↦ hK_qk.isIndepSet hxK hwK hxw, w, hwK, hxw⟩
        obtain ⟨_, q', hq', hxq'⟩ := Digraph.mem_openInNeighborSet_iff.mp hxNU
        exact .inr (.inl ⟨q', hq', hxq'⟩)
      · have hwU : w ∈ U := fun hwA' ↦ hwK hwA'.1.1
        have hwNU : ⟨w, hwU⟩ ∈ D_U.openInNeighborSet Q₀ := by
          rw [hNU_eq, Set.mem_preimage, Digraph.mem_openInNeighborSet_iff]
          exact ⟨hwK, q, hqK, hwq⟩
        obtain ⟨_, q', hq', hwq'⟩ := Digraph.mem_openInNeighborSet_iff.mp hwNU
        exact .inr (.inr ⟨⟨w, hwU⟩, Digraph.induce_adj.mpr hxw, q', hq', hwq'⟩)
  let M_U : Set (U × U) := {p : U × U | (p.1.1, p.2.1) ∈ M}
  have hM_U : IsMaximalDirectedMatching D_U (D_U.openInNeighborSet Q₀) Q₀ M_U := by
    refine ⟨⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩, fun M' hM' hsub ↦ ?_⟩
    · have hpM := hM.prop.1 (p.1.1, p.2.1) hp
      refine ⟨?_, ⟨hpM.2.1, p.2.2⟩, Digraph.induce_adj.mpr hpM.2.2⟩
      rw [hNU_eq, Set.mem_preimage]
      exact hpM.1
    · have hneW : (p₁.1.1, p₁.2.1) ≠ (p₂.1.1, p₂.2.1) := fun h ↦
        hne (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
      have hdisj := hM.prop.2 _ hp₁ _ hp₂ hneW
      exact ⟨fun h ↦ hdisj.1 (congrArg Subtype.val h), fun h ↦ hdisj.2 (congrArg Subtype.val h)⟩
    · let f : U × U → W × W := fun p ↦ (p.1.1, p.2.1)
      have hM'_W : IsDirectedMatching D_W (D_W.openInNeighborSet K) K (f '' M') := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨p, hp, rfl⟩
          have hp' := hM'.1 p hp
          refine ⟨?_, hp'.2.1.1, Digraph.induce_adj.mp hp'.2.2⟩
          have hp1 := hp'.1
          rw [hNU_eq, Set.mem_preimage] at hp1
          exact hp1
        · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
          have hne' : p₁ ≠ p₂ := fun h ↦ hne (congrArg f h)
          have hdisj := hM'.2 p₁ hp₁ p₂ hp₂ hne'
          exact ⟨fun h ↦ hdisj.1 (Subtype.ext h), fun h ↦ hdisj.2 (Subtype.ext h)⟩
      have hsub_W : M ⊆ f '' M' := by
        rintro ⟨u, w⟩ huw
        have huw_prop := hM.prop.1 (u, w) huw
        have huU : u ∈ U := fun huA' ↦ huw_prop.1.1 huA'.1.1
        have hwU : w ∈ U := hM₁_disj_A' w (mem_matchingHeadSet_iff.mpr ⟨u, huw⟩)
        exact ⟨(⟨u, huU⟩, ⟨w, hwU⟩), hsub huw, rfl⟩
      have hle_W := hM.le_of_ge hM'_W hsub_W
      intro p hp
      exact hle_W ⟨p, hp, rfl⟩
  have hU_sf : ∀ a ∈ Q₀ \ matchingHeadSet M_U, ¬ D_U.IsSink a := by
    rintro a ⟨haQ₀, haMU⟩
    have haM₁ : a.1 ∉ M₁ := by
      intro haM₁
      obtain ⟨u, hu⟩ := mem_matchingHeadSet_iff.mp haM₁
      have huU : u ∈ U := fun huA' ↦ (hM.prop.1 (u, a.1) hu).1.1 huA'.1.1
      exact haMU (mem_matchingHeadSet_iff.mpr ⟨⟨u, huU⟩, hu⟩)
    have ha_not_A' : a.1 ∉ A' := a.2
    have ha_ns : ¬ D_W.IsSink a.1 := fun hs ↦ ha_not_A' ⟨⟨haQ₀.1, haM₁⟩, hs⟩
    rw [Digraph.isSink_iff] at ha_ns ⊢
    push Not at ha_ns ⊢
    obtain ⟨w, haw⟩ := ha_ns
    have hwU : w ∈ U := fun hwA' ↦ hK_qk.isIndepSet haQ₀.1 hwA'.1.1 haw
    exact ⟨⟨w, hwU⟩, Digraph.induce_adj.mpr haw⟩
  have hN2_U_sub_P₂ : Subtype.val '' (D_U.twoStepInNeighborSet Q₀) ⊆ P₂_W := by
    rintro _ ⟨x, hx, rfl⟩
    apply hN2_K_sub_P₂
    rw [Digraph.mem_twoStepInNeighborSet_iff] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [Digraph.mem_closedInNeighborSet_iff]
      rintro (hxK | ⟨k, hkK, hxk⟩)
      · exact hx.1 (Digraph.mem_closedInNeighborSet_iff.mpr (.inl ⟨hxK, x.2⟩))
      · have hxNU : x ∈ D_U.openInNeighborSet Q₀ := by
          rw [hNU_eq, Set.mem_preimage, Digraph.mem_openInNeighborSet_iff]
          exact ⟨fun hxK ↦ hK_qk.isIndepSet hxK hkK hxk, k, hkK, hxk⟩
        obtain ⟨_, q', hq', hxq'⟩ := Digraph.mem_openInNeighborSet_iff.mp hxNU
        exact hx.1 (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨q', hq', hxq'⟩))
    · obtain ⟨y, hyNU, hxy⟩ := hx.2
      rw [hNU_eq, Set.mem_preimage] at hyNU
      exact ⟨y.1, hyNU, Digraph.induce_adj.mp hxy⟩
  have hN2_U_kp : D_U.IsKernelPerfectSet (D_U.twoStepInNeighborSet Q₀) :=
    Digraph.IsKernelPerfectSet.induce_iff.mpr (hP₂_W_kp.mono hN2_U_sub_P₂)
  obtain ⟨K₂, hK₂⟩ := hN2_U_kp.exists_isKernelSet
  obtain ⟨Q_U, hQ_U_qk, hQ_U_card⟩ :=
    lem2_general (hD_W_loop.induce U) hQ₀_qk hM_U hU_sf ⟨K₂, hK₂⟩
  let Q_V : Set V := Subtype.val '' (Subtype.val '' Q_U)
  let Q_total : Set V := S ∪ Q_V
  have hQ_V_sub_W : Q_V ⊆ W := by
    rintro _ ⟨w, ⟨_, -, hyw⟩, rfl⟩
    exact w.2
  have hQ_total_qk : D.IsQuasiKernel Q_total := by
    rw [Digraph.isQuasiKernel_iff_forall]
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro x (hxS | hxQ) y (hyS | hyQ) hxy
      · exact hxS y hxy
      · exact hxS y hxy
      · exact (hQ_V_sub_W hxQ) (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨y, hyS, hxy⟩))
      · obtain ⟨ux, ⟨x', hx', rfl⟩, rfl⟩ := hxQ
        obtain ⟨uy, ⟨y', hy', rfl⟩, rfl⟩ := hyQ
        exact hQ_U_qk.isIndepSet hx' hy' (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr hxy))
    · by_cases hvS : v ∈ S
      · exact .inl (.inl hvS)
      · by_cases hvNS : v ∈ D.openInNeighborSet S
        · obtain ⟨_, s, hsS, hvs⟩ := Digraph.mem_openInNeighborSet_iff.mp hvNS
          exact .inr (.inl ⟨s, .inl hsS, hvs⟩)
        · have hvW : v ∈ W := fun hvcl ↦ by
            rw [Digraph.mem_closedInNeighborSet_iff] at hvcl
            rcases hvcl with hvS' | ⟨s, hsS, hvs⟩
            · exact hvS hvS'
            · exact hvNS (Digraph.mem_openInNeighborSet_iff.mpr ⟨hvS, s, hsS, hvs⟩)
          by_cases hvU : (⟨v, hvW⟩ : W) ∈ U
          · rcases (Digraph.isQuasiKernel_iff_forall.mp hQ_U_qk).2 ⟨⟨v, hvW⟩, hvU⟩ with
              hvQ | ⟨q, hqQ, hvq⟩ | ⟨w, hvw, q, hqQ, hwq⟩
            · exact .inl (.inr ⟨⟨v, hvW⟩, ⟨⟨⟨v, hvW⟩, hvU⟩, hvQ, rfl⟩, rfl⟩)
            · exact .inr (.inl ⟨q.1.1, .inr ⟨q.1, ⟨q, hqQ, rfl⟩, rfl⟩,
                Digraph.induce_adj.mp (Digraph.induce_adj.mp hvq)⟩)
            · exact .inr (.inr ⟨w.1.1, Digraph.induce_adj.mp (Digraph.induce_adj.mp hvw),
                q.1.1, .inr ⟨q.1, ⟨q, hqQ, rfl⟩, rfl⟩,
                Digraph.induce_adj.mp (Digraph.induce_adj.mp hwq)⟩)
          · have hvA' : (⟨v, hvW⟩ : W) ∈ A' := not_not.mp hvU
            have hv_ns : ¬ D.IsSink v := hvS
            rw [Digraph.isSink_iff] at hv_ns
            push Not at hv_ns
            obtain ⟨w, hvw⟩ := hv_ns
            have hw_not_W : w ∉ W := fun hwW ↦ hvA'.2 ⟨w, hwW⟩ (Digraph.induce_adj.mpr hvw)
            have hwcl : w ∈ D.closedInNeighborSet S := by_contra hw_not_W
            rw [Digraph.mem_closedInNeighborSet_iff] at hwcl
            rcases hwcl with hwS | ⟨s, hsS, hws⟩
            · exact (hvW (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨w, hwS, hvw⟩))).elim
            · exact .inr (.inr ⟨w, hvw, s, .inl hsS, hws⟩)
  have hdisj_S_QV : Disjoint S Q_V := Set.disjoint_left.mpr fun x hxS hxQ ↦
    (hQ_V_sub_W hxQ) (Digraph.subset_closedInNeighborSet D S hxS)
  have hQ_total_card : Q_total.ncard = S.ncard + Q_V.ncard :=
    Set.ncard_union_eq hdisj_S_QV S.toFinite Q_V.toFinite
  have hQV_card : Q_V.ncard = Q_U.ncard := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have hU_le_W : Nat.card U ≤ W.ncard := by
    rw [Nat.card_coe_set_eq, ← Nat.card_coe_set_eq W, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ U) Set.finite_univ
  have hW_add : (D.closedInNeighborSet S).ncard + W.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  have hcl_card := D.ncard_closedInNeighborSet S
  refine ⟨Q_total, hQ_total_qk, ?_⟩
  omega

/-- Real-valued corollary of Theorem 6 (`thm6`, Kostochka–Luo–Shan). -/
theorem exists_quasiKernel_card_bound_of_kernelPerfect_partition_real {V : Type*} [Finite V]
    {D : Digraph V} (hD_loop : D.IsLoopless) {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = (D.closedInNeighborSet {v : V | D.IsSink v})ᶜ)
    (hkp₁ : D.IsKernelPerfectSet V₁) (hkp₂ : D.IsKernelPerfectSet V₂) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧
      (Q.ncard : ℝ) ≤ ((Nat.card V : ℝ) + ({v : V | D.IsSink v}.ncard : ℝ) -
        ((D.openInNeighborSet {v : V | D.IsSink v}).ncard : ℝ)) / 2 := by
  obtain ⟨Q, hQ, hcard⟩ :=
    exists_quasiKernel_card_bound_of_kernelPerfect_partition hD_loop hdisj huniv hkp₁ hkp₂
  refine ⟨Q, hQ, ?_⟩
  have hr : (2 : ℝ) * (Q.ncard : ℝ) +
      ((D.openInNeighborSet {v : V | D.IsSink v}).ncard : ℝ) ≤
      (Nat.card V : ℝ) + ({v : V | D.IsSink v}.ncard : ℝ) := by exact_mod_cast hcard
  linarith

end KernelPerfectPartition

section FourColorable

/-- **4-Colorable Digraph Bound (`main.tex:55, 321`, Kostochka–Luo–Shan)**: every finite loopless
digraph whose underlying simple graph is 4-colorable admits a quasi-kernel `Q` of cardinality at
most `(|V(D)| + |S| - |N⁻(S)|) / 2`, where `S` is the set of sinks of `D`. -/
theorem exists_quasiKernel_card_bound_of_four_colorable {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) (hcol : D.toSimpleGraphInclusive.Colorable 4) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧
      (Q.ncard : ℝ) ≤ ((Nat.card V : ℝ) + ({v : V | D.IsSink v}.ncard : ℝ) -
        ((D.openInNeighborSet {v : V | D.IsSink v}).ncard : ℝ)) / 2 := by
  obtain ⟨c⟩ := hcol
  set U : Set V := (D.closedInNeighborSet {v : V | D.IsSink v})ᶜ
  let V₁ : Set V := (c.colorClass 0 ∪ c.colorClass 1) ∩ U
  let V₂ : Set V := (c.colorClass 2 ∪ c.colorClass 3) ∩ U
  have hdisj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]
    rintro v ⟨hv1 | hv1, _⟩ ⟨hv2 | hv2, _⟩ <;>
      simp only [SimpleGraph.Coloring.colorClass, Set.mem_ofPred_eq] at hv1 hv2 <;>
      omega
  have huniv : V₁ ∪ V₂ = U := by
    ext v
    simp only [V₁, V₂, Set.mem_union, Set.mem_inter_iff, SimpleGraph.Coloring.colorClass,
      Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, hvU⟩ | ⟨_, hvU⟩) <;> exact hvU
    · intro hvU
      have hlt : (c v).val < 4 := (c v).isLt
      have hcv : (c v).val = 0 ∨ (c v).val = 1 ∨ (c v).val = 2 ∨ (c v).val = 3 := by omega
      rcases hcv with h | h | h | h
      · exact .inl ⟨.inl (Fin.ext h), hvU⟩
      · exact .inl ⟨.inr (Fin.ext h), hvU⟩
      · exact .inr ⟨.inl (Fin.ext h), hvU⟩
      · exact .inr ⟨.inr (Fin.ext h), hvU⟩
  have hindep : ∀ i : Fin 4, D.IsIndepSet (c.colorClass i) := fun i ↦
    (hD_loop.isIndepSet_iff_toSimpleGraphInclusive).mpr (c.isIndepSet_colorClass i)
  have hkp₁ : D.IsKernelPerfectSet V₁ :=
    (Digraph.isKernelPerfectSet_union_of_isIndepSet (hindep 0) (hindep 1)).mono
      Set.inter_subset_left
  have hkp₂ : D.IsKernelPerfectSet V₂ :=
    (Digraph.isKernelPerfectSet_union_of_isIndepSet (hindep 2) (hindep 3)).mono
      Set.inter_subset_left
  exact exists_quasiKernel_card_bound_of_kernelPerfect_partition_real
    hD_loop hdisj huniv hkp₁ hkp₂

/-- Every finite loopless sink-free 4-colorable digraph has a small quasi-kernel (`HasSmallQK D`).
-/
theorem exists_small_quasiKernel_of_four_colorable {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) (hD_sf : D.IsSinkFree)
    (hcol : D.toSimpleGraphInclusive.Colorable 4) : HasSmallQK D := by
  obtain ⟨Q, hQ, hcard⟩ := exists_quasiKernel_card_bound_of_four_colorable hD_loop hcol
  have hS_empty : {v : V | D.IsSink v} = ∅ := by
    ext v
    simp [hD_sf v]
  rw [hS_empty, Digraph.openInNeighborSet_empty, Set.ncard_empty] at hcard
  exact ⟨Q, isSmallQuasiKernel_iff_real.mpr ⟨hQ, by simpa using hcard⟩⟩

/-- Equivalent `Digraph.HasSmallQuasiKernel (1 / 2)` formulation for 4-colorable digraphs. -/
theorem hasSmallQuasiKernel_of_four_colorable {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) (hcol : D.toSimpleGraphInclusive.Colorable 4) :
    D.HasSmallQuasiKernel (1 / 2) := by
  rw [Digraph.hasSmallQuasiKernel_iff]
  intro hD_sf
  obtain ⟨Q, hQ⟩ := exists_small_quasiKernel_of_four_colorable hD_loop hD_sf hcol
  rw [isSmallQuasiKernel_iff_real] at hQ
  exact ⟨Q, hQ.1, by linarith⟩

end FourColorable

end Papers.arxiv_2207_12157
