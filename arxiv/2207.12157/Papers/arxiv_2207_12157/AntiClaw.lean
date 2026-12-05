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

/-!
# Anti-Claw-Free, $\vec{K}_{4,1}/\vec{K}_{4,1}^+$-Free, and Indegree Theorems (`arxiv-2207.12157`)

This module formalizes Section 2 of Ai–Gerke–Gutin–Yeo–Zhou, *Results on the small quasi-kernel
conjecture* (`arXiv:2207.12157v1`), inside `namespace Papers.arxiv_2207_12157`:

1. **Anti-claw-free theorem (`thm:claw`, `main.tex:185-193`)**: every finite loopless sink-free
   digraph without an induced anti-claw $\vec{K}_{3,1}$ has a small quasi-kernel
   (`exists_small_quasiKernel_of_antiClawFree`, `hasSmallQuasiKernel_of_antiClawFree`).
2. **Forbidden $\vec{K}_{4,1}$ and $\vec{K}_{4,1}^+$ theorem (`4claw`, `main.tex:254-279`)**:
   every finite loopless sink-free digraph avoiding induced $\vec{K}_{4,1}$ and $\vec{K}_{4,1}^+$
   has a small quasi-kernel (`exists_small_quasiKernel_of_no_dirK41_dirK41Plus`,
   `hasSmallQuasiKernel_of_no_dirK41_dirK41Plus`).
3. **Maximum in-degree at most $3$ corollary (`main.tex:281`)**: every finite loopless sink-free
   digraph with all in-degrees at most $3$ has a small quasi-kernel
   (`exists_small_quasiKernel_of_inDegree_le_three`, `hasSmallQuasiKernel_of_inDegree_le_three`).
4. **Unlabelled theorem (`main.tex:283-304`)**:
   - `unlabelled_thm_counterexample_finOne` shows `(⊥ : Digraph (Fin 1))` is loopless and has no
     small quasi-kernel (`¬ HasSmallQK D`), yet violates both disjuncts of `main.tex:283-286`.
   - `exists_five_inNeighbors_or_two_indep_arcs_of_not_hasSmallQK` proves the theorem under the
     standing hypothesis `D.IsSinkFree`.

## Main declarations

- `exists_small_quasiKernel_of_antiClawFree`, `hasSmallQuasiKernel_of_antiClawFree`
- `exists_small_quasiKernel_of_no_dirK41_dirK41Plus`,
  `hasSmallQuasiKernel_of_no_dirK41_dirK41Plus`
- `exists_small_quasiKernel_of_inDegree_le_three`, `hasSmallQuasiKernel_of_inDegree_le_three`
- `unlabelled_thm_counterexample_finOne`,
  `exists_five_inNeighbors_or_two_indep_arcs_of_not_hasSmallQK`

## Source correspondence

- `main.tex` (`arXiv:2207.12157v1`):
  - Section 2 (`main.tex:185-193`): Theorem `\ref{thm:claw}`.
  - Section 2 (`main.tex:254-279`): Theorem `\ref{4claw}`.
  - Section 2 (`main.tex:281`): Corollary for max in-degree at most $3$.
  - Section 2 (`main.tex:283-304`): Unlabelled theorem (counterexample without sink-freeness and
    repaired theorem with `D.IsSinkFree`).
-/

public section

namespace Papers.arxiv_2207_12157

open Finset Function

/-! ### 1. Shared Minimum Quasi-Kernel Setup and Second-Neighborhood Reduction -/

section SharedSetup

private lemma disjoint_twoStepInNeighborSet {V : Type*} (D : Digraph V) (Q : Set V) :
    Disjoint Q (D.twoStepInNeighborSet Q) :=
  Set.disjoint_left.mpr fun _ hxQ hxN2 ↦
    (Digraph.mem_twoStepInNeighborSet_iff.mp hxN2).1 (D.subset_closedInNeighborSet Q hxQ)

private lemma not_adj_twoStepInNeighborSet_to_set {V : Type*} {D : Digraph V} {Q : Set V}
    {z x : V} (hz : z ∈ D.twoStepInNeighborSet Q) (hx : x ∈ Q) : ¬ D.Adj z x := fun hzx ↦
  (Digraph.mem_twoStepInNeighborSet_iff.mp hz).1
    (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨x, hx, hzx⟩))

private lemma exists_minCard_isQuasiKernel {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧ D.IsMinimalQuasiKernel Q ∧
      ∀ Q' : Set V, D.IsQuasiKernel Q' → Q.ncard ≤ Q'.ncard := by
  cases nonempty_fintype V; classical
  let fam := Finset.univ.filter fun F : Finset V ↦ D.IsQuasiKernel (F : Set V)
  obtain ⟨Q₀, hQ₀⟩ := hD.exists_isQuasiKernel_finset
  obtain ⟨F, hF, hmin⟩ :=
    Finset.exists_min_image fam Finset.card ⟨Q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ₀⟩⟩
  rw [Finset.mem_filter] at hF
  have hle : ∀ Q' : Set V, D.IsQuasiKernel Q' → (F : Set V).ncard ≤ Q'.ncard := fun Q' hQ' ↦ by
    obtain ⟨F', hF'⟩ := Q'.toFinite.exists_finset_coe
    rw [Set.ncard_coe_finset, ← hF', Set.ncard_coe_finset]
    exact hmin F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF' ▸ hQ'⟩)
  refine ⟨(F : Set V), hF.2,
    Digraph.isMinimalQuasiKernel_iff.mpr ⟨hF.2, fun Q' hss hQ' ↦ ?_⟩, hle⟩
  have hlt := Set.ncard_lt_ncard hss (F : Set V).toFinite
  have := hle Q' hQ'; omega

private lemma twoStepInNeighborSet_ncard_lt_sdiff {V : Type*} [Finite V] {D : Digraph V}
    {Q : Set V} (hQ : D.IsQuasiKernel Q) (hno : ¬ HasSmallQK D) {M : Set (V × V)}
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M) :
    (D.twoStepInNeighborSet Q).ncard < (Q \ matchingHeadSet M).ncard := by
  have hnot : ¬ 2 * Q.ncard ≤ Nat.card V := fun h ↦ hno ⟨Q, hQ, h⟩
  have hV : Nat.card V =
      Q.ncard + (D.openInNeighborSet Q).ncard + (D.twoStepInNeighborSet Q).ncard := by
    rw [← Set.ncard_univ, ← hQ.2, D.closedTwoStepInNeighborSet_partition Q]
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset (matchingHeadSet_subset hM.prop) Q.toFinite
  have hM_card := hM.prop.ncard_head_eq_tail
  have hM₂_le :=
    Set.ncard_le_ncard (matchingTailSet_subset hM.prop) (D.openInNeighborSet Q).toFinite
  omega

private lemma exists_adj_twoStepInNeighborSet_of_mem_sdiff {V : Type*} {D : Digraph V}
    (hD_sf : D.IsSinkFree) {Q : Set V} (hQ_min : D.IsMinimalQuasiKernel Q)
    {M : Set (V × V)} (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M)
    {a : V} (ha : a ∈ Q \ matchingHeadSet M) :
    ∃ v ∈ D.twoStepInNeighborSet Q, D.Adj a v := by
  obtain ⟨v, hav⟩ := (Digraph.isSinkFree_iff.mp hD_sf) a
  rcases hQ_min.isQuasiKernel.union_eq_univ ▸ Set.mem_univ v with (hvQ | hvN1) | hvN2
  · exact (hQ_min.isQuasiKernel.isIndepSet ha.1 hvQ hav).elim
  · exact (not_adj_of_isMinimalQuasiKernel_mem_sdiff hQ_min hM ha hvN1 hav).elim
  · exact ⟨v, hvN2, hav⟩

private lemma exists_adj_matchingHeadSet_of_two_adj_sdiff {V : Type*} [Finite V]
    {D : Digraph V} (hD_loop : D.IsLoopless) {Q : Set V} (hQ : D.IsQuasiKernel Q)
    (hmin : ∀ Q' : Set V, D.IsQuasiKernel Q' → Q.ncard ≤ Q'.ncard)
    {M : Set (V × V)} (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M)
    {v : V} (hv : v ∈ D.twoStepInNeighborSet Q) {a₁ a₂ : V}
    (ha₁ : a₁ ∈ Q \ matchingHeadSet M) (ha₂ : a₂ ∈ Q \ matchingHeadSet M)
    (hne : a₁ ≠ a₂) (h1v : D.Adj a₁ v) (h2v : D.Adj a₂ v) :
    ∃ m ∈ matchingHeadSet M, D.Adj m v := by
  by_contra hno_m
  push Not at hno_m
  let B : Set V := {a ∈ Q \ matchingHeadSet M | D.Adj a v}
  let Q' : Set V := insert v (Q \ B)
  have hBQ : B ⊆ Q := fun _ ha ↦ ha.1.1
  have hM₁_sub : matchingHeadSet M ⊆ Q \ B := fun m hm ↦
    ⟨matchingHeadSet_subset hM.prop hm, fun hmB ↦ hmB.1.2 hm⟩
  have hN_eq := openInNeighborSet_matchingHeadSet_eq hQ.isIndepSet hM
  have hv_not_closed := (Digraph.mem_twoStepInNeighborSet_iff.mp hv).1
  have hv_not_Q : v ∉ Q := fun hvQ ↦ hv_not_closed (D.subset_closedInNeighborSet Q hvQ)
  have hv_no_out_Q : ∀ q ∈ Q, ¬ D.Adj v q := fun q hq hvq ↦
    hv_not_closed (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨q, hq, hvq⟩))
  have hQ'_qk : D.IsQuasiKernel Q' := by
    rw [Digraph.isQuasiKernel_iff_forall]
    refine ⟨?_, fun u ↦ ?_⟩
    · rw [Digraph.isIndepSet_insert_iff]
      refine ⟨hD_loop v, hQ.isIndepSet.mono Set.sdiff_subset, fun q hq ↦
        ⟨hv_no_out_Q q hq.1, fun hqv ↦ ?_⟩⟩
      by_cases hqm : q ∈ matchingHeadSet M
      · exact hno_m q hqm hqv
      · exact hq.2 ⟨⟨hq.1, hqm⟩, hqv⟩
    · rcases hQ.union_eq_univ ▸ Set.mem_univ u with (huQ | huN1) | huN2
      · by_cases huB : u ∈ B
        · exact .inr (.inl ⟨v, Set.mem_insert v _, huB.2⟩)
        · exact .inl (.inr ⟨huQ, huB⟩)
      · rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at huN1
        obtain ⟨_, m, hm, hum⟩ := huN1
        exact .inr (.inl ⟨m, .inr (hM₁_sub hm), hum⟩)
      · obtain ⟨_, w, hwN, huw⟩ := Digraph.mem_twoStepInNeighborSet_iff.mp huN2
        rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at hwN
        obtain ⟨_, m, hm, hwm⟩ := hwN
        exact .inr (.inr ⟨w, huw, m, .inr (hM₁_sub hm), hwm⟩)
  have hle : Q.ncard ≤ Q'.ncard := hmin Q' hQ'_qk
  have hQ'_card : Q'.ncard = (Q \ B).ncard + 1 :=
    Set.ncard_insert_of_notMem (fun h ↦ hv_not_Q h.1) (Q \ B).toFinite
  have hQ_split : (Q \ B).ncard + B.ncard = Q.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hBQ Q.toFinite
  have h2B : 2 ≤ B.ncard := by
    have hsub : ({a₁, a₂} : Set V) ⊆ B := by rintro x (rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩
    exact (Set.ncard_pair hne).symm ▸ Set.ncard_le_ncard hsub B.toFinite
  omega

private lemma exists_adj_of_maximal_isQuasiKernel_mem_twoStep {V : Type*} {D : Digraph V}
    (hD_loop : D.IsLoopless) {Q : Set V} (hQ_max : Maximal D.IsQuasiKernel Q)
    {v : V} (hv : v ∈ D.twoStepInNeighborSet Q) :
    ∃ q ∈ Q, D.Adj q v := by
  by_contra hno
  push Not at hno
  have hv_not_closed := (Digraph.mem_twoStepInNeighborSet_iff.mp hv).1
  have hv_not_Q : v ∉ Q := fun hvQ ↦ hv_not_closed (D.subset_closedInNeighborSet Q hvQ)
  have hins_qk : D.IsQuasiKernel (insert v Q) := by
    rw [Digraph.isQuasiKernel_iff_forall]
    refine ⟨?_, fun u ↦ ?_⟩
    · rw [Digraph.isIndepSet_insert_iff]
      refine ⟨hD_loop v, hQ_max.prop.isIndepSet, fun q hq ↦ ⟨fun hvq ↦ ?_, hno q hq⟩⟩
      exact hv_not_closed (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨q, hq, hvq⟩))
    · rcases (Digraph.isQuasiKernel_iff_forall.mp hQ_max.prop).2 u with
        huQ | ⟨q, hq, huq⟩ | ⟨w, huw, q, hq, hwq⟩
      · exact .inl (.inr huQ)
      · exact .inr (.inl ⟨q, .inr hq, huq⟩)
      · exact .inr (.inr ⟨w, huw, q, .inr hq, hwq⟩)
  exact hv_not_Q ((hQ_max.le_of_ge hins_qk (Set.subset_insert v Q)) (Set.mem_insert v Q))

private lemma exists_ne_map_eq_of_ncard_lt {V W : Type*} [Finite V] [Finite W]
    {S : Set V} {T : Set W} (hlt : T.ncard < S.ncard) (f : V → W) (hf : ∀ x ∈ S, f x ∈ T) :
    ∃ v ∈ T, ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧ f x₁ = v ∧ f x₂ = v := by
  cases nonempty_fintype V; cases nonempty_fintype W; classical
  have hcard : Fintype.card T < Fintype.card S := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hlt
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun x : S ↦ (⟨f x.1, hf x.1 x.2⟩ : T)) hcard
  exact ⟨f x₁, hf x₁ hx₁, x₁, hx₁, x₂, hx₂, fun h ↦ hne (Subtype.ext h), rfl,
    (congrArg Subtype.val heq).symm⟩

private lemma exists_maximal_isQuasiKernel {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : ∃ Q : Set V, Maximal D.IsQuasiKernel Q := by
  cases nonempty_fintype V; classical
  let fam := Finset.univ.filter fun F : Finset V ↦ D.IsQuasiKernel (F : Set V)
  obtain ⟨Q₀, hQ₀⟩ := hD.exists_isQuasiKernel_finset
  obtain ⟨F, hF, hmax⟩ :=
    Finset.exists_min_image fam (fun F ↦ Fintype.card V - F.card)
      ⟨Q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ₀⟩⟩
  rw [Finset.mem_filter] at hF
  refine ⟨(F : Set V), hF.2, fun Q' hQ' hsub ↦ ?_⟩
  obtain ⟨F', hF'⟩ := Q'.toFinite.exists_finset_coe
  have hle := hmax F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF' ▸ hQ'⟩)
  have hsubF : F ⊆ F' := by rw [← Finset.coe_subset, hF']; exact hsub
  have hc1 := Finset.card_le_univ F
  have hc2 := Finset.card_le_univ F'
  rw [← hF', ← Finset.eq_of_subset_of_card_le hsubF (by omega)]

private lemma twoStep_sdiff_reduction {V : Type*} [Finite V] {D : Digraph V}
    (hD_sf : D.IsSinkFree) {Q : Set V} (hQ_min : D.IsMinimalQuasiKernel Q)
    (hmin : ∀ Q' : Set V, D.IsQuasiKernel Q' → Q.ncard ≤ Q'.ncard)
    (hno : ¬ HasSmallQK D) {M : Set (V × V)}
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M)
    {Qtilde : Set (D.twoStepInNeighborSet Q)}
    (hQt : (D.induce (D.twoStepInNeighborSet Q)).IsQuasiKernel Qtilde) :
    let Qt : Set V := Subtype.val '' Qtilde
    let A : Set V := Q \ matchingHeadSet M
    let A' : Set V :=
      {a ∈ A | ∃ w ∈ Qt ∪ (D.openInNeighborSet Qt ∩ D.twoStepInNeighborSet Q), D.Adj a w}
    ((D.induce (D.twoStepInNeighborSet Q)).twoStepInNeighborSet Qtilde).ncard + 2 ≤
        (A \ A').ncard ∧
      ∀ a ∈ A \ A',
        ∃ v ∈ (D.induce (D.twoStepInNeighborSet Q)).twoStepInNeighborSet Qtilde, D.Adj a v.1 := by
  intro Qt A A'
  let N2Q := D.twoStepInNeighborSet Q
  let D₂ := D.induce N2Q
  have hQ := hQ_min.isQuasiKernel
  have hQt_sub : Qt ⊆ N2Q := by rintro _ ⟨⟨q, hq⟩, _, rfl⟩; exact hq
  have hdisj_Q_N2 := disjoint_twoStepInNeighborSet D Q
  have hQt_sub_Q'' : Qt ⊆ ((Q ∪ Qt) \ D.openInNeighborSet Qt) \ A' := fun q hq ↦
    ⟨⟨.inr hq, fun hN ↦ (D.disjoint_openInNeighborSet Qt).notMem_of_mem_left hq hN⟩,
      fun hA' ↦ (Set.disjoint_left.mp (hdisj_Q_N2.mono_right hQt_sub)) hA'.1.1 hq⟩
  have hM₁_sub_diff : matchingHeadSet M \ D.openInNeighborSet Qt ⊆
      ((Q ∪ Qt) \ D.openInNeighborSet Qt) \ A' := fun m ⟨hm, hmN⟩ ↦
    ⟨⟨.inl (matchingHeadSet_subset hM.prop hm), hmN⟩, fun hmA' ↦ hmA'.1.2 hm⟩
  have hN_eq := openInNeighborSet_matchingHeadSet_eq hQ.isIndepSet hM
  let Q'' : Set V := ((Q ∪ Qt) \ D.openInNeighborSet Qt) \ A'
  have hQ''_qk : D.IsQuasiKernel Q'' := by
    rw [Digraph.isQuasiKernel_iff_forall]
    refine ⟨(isQuasiKernel_union_twoStep_sdiff hQ hQt).isIndepSet.mono Set.sdiff_subset,
      fun u ↦ ?_⟩
    rcases hQ.union_eq_univ ▸ Set.mem_univ u with (huQ | huN1) | huN2
    · by_cases huN : u ∈ D.openInNeighborSet Qt
      · obtain ⟨_, t, ht, hut⟩ := Digraph.mem_openInNeighborSet_iff.mp huN
        exact .inr (.inl ⟨t, hQt_sub_Q'' ht, hut⟩)
      · by_cases huA' : u ∈ A'
        · obtain ⟨_, w, hw, huw⟩ := huA'
          rcases hw with hwQt | ⟨hwN, _⟩
          · exact .inr (.inl ⟨w, hQt_sub_Q'' hwQt, huw⟩)
          · obtain ⟨_, t, ht, hwt⟩ := Digraph.mem_openInNeighborSet_iff.mp hwN
            exact .inr (.inr ⟨w, huw, t, hQt_sub_Q'' ht, hwt⟩)
        · exact .inl ⟨⟨.inl huQ, huN⟩, huA'⟩
    · rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at huN1
      obtain ⟨_, m, hm, hum⟩ := huN1
      by_cases hmN : m ∈ D.openInNeighborSet Qt
      · obtain ⟨_, t, ht, hmt⟩ := Digraph.mem_openInNeighborSet_iff.mp hmN
        exact .inr (.inr ⟨m, hum, t, hQt_sub_Q'' ht, hmt⟩)
      · exact .inr (.inl ⟨m, hM₁_sub_diff ⟨hm, hmN⟩, hum⟩)
    · have hmem := Digraph.subtype_val_mem_closedTwoStepInNeighborSet_of_induce
        (hQt.mem_closedTwoStepInNeighborSet ⟨u, huN2⟩)
      rw [Digraph.mem_closedTwoStepInNeighborSet_iff] at hmem
      rcases hmem with ht | ⟨t, ht, hut⟩ | ⟨z, huz, t, ht, hzt⟩
      · exact .inl (hQt_sub_Q'' ht)
      · exact .inr (.inl ⟨t, hQt_sub_Q'' ht, hut⟩)
      · exact .inr (.inr ⟨z, huz, t, hQt_sub_Q'' ht, hzt⟩)
  have hA'_sub_A : A' ⊆ A := fun _ ha ↦ ha.1
  have hQ''_sub : Q'' ⊆ (Q \ A') ∪ Qt := by
    rintro x ⟨⟨hxQ | hxQt, _⟩, hxA'⟩ <;> [exact .inl ⟨hxQ, hxA'⟩; exact .inr hxQt]
  have hQ''_card_le : Q.ncard ≤ (Q \ A').ncard + Qt.ncard :=
    (hmin Q'' hQ''_qk).trans ((Set.ncard_le_ncard hQ''_sub ((Q \ A') ∪ Qt).toFinite).trans
      (Set.ncard_union_le (Q \ A') Qt))
  have hQ_split :=
    Set.ncard_sdiff_add_ncard_of_subset (hA'_sub_A.trans Set.sdiff_subset) Q.toFinite
  have hQt_card : Qt.ncard = Qtilde.ncard :=
    Set.ncard_image_of_injective Qtilde Subtype.val_injective
  have heq1 : N2Q.ncard < A.ncard := twoStepInNeighborSet_ncard_lt_sdiff hQ hno hM
  have hN2_part : N2Q.ncard = Qtilde.ncard + (D₂.openInNeighborSet Qtilde).ncard +
      (D₂.twoStepInNeighborSet Qtilde).ncard := by
    have hN2_card : N2Q.ncard = Nat.card N2Q := (Nat.card_coe_set_eq N2Q).symm
    rw [hN2_card, ← Set.ncard_univ, ← hQt.2, D₂.closedTwoStepInNeighborSet_partition Qtilde]
  have hA_split := Set.ncard_sdiff_add_ncard_of_subset hA'_sub_A A.toFinite
  have hopen_pos : 1 ≤ (D₂.openInNeighborSet Qtilde).ncard := by
    by_contra hnot
    have hempty := (Set.ncard_eq_zero (D₂.openInNeighborSet Qtilde).toFinite).mp (by omega)
    have hts_empty : D₂.twoStepInNeighborSet Qtilde = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨_, w, hw, _⟩ := Digraph.mem_twoStepInNeighborSet_iff.mp hx
      rw [hempty] at hw; exact hw
    have hQt_univ : Qt = N2Q := by
      apply Set.Subset.antisymm hQt_sub
      intro v hv
      have hv_u := hQt.union_eq_univ ▸ Set.mem_univ (⟨v, hv⟩ : N2Q)
      rw [hempty, hts_empty, Set.union_empty, Set.union_empty] at hv_u
      exact ⟨⟨v, hv⟩, hv_u, rfl⟩
    have hA_eq : A ⊆ A' := fun a ha ↦ by
      obtain ⟨v, hvN2, hav⟩ := exists_adj_twoStepInNeighborSet_of_mem_sdiff hD_sf hQ_min hM ha
      exact ⟨ha, v, .inl (hQt_univ ▸ hvN2), hav⟩
    have hA_le := Set.ncard_le_ncard hA_eq A'.toFinite
    rw [← hQt_univ] at heq1; omega
  have hts_eq : ((D.induce (D.twoStepInNeighborSet Q)).twoStepInNeighborSet Qtilde).ncard =
      (D₂.twoStepInNeighborSet Qtilde).ncard := rfl
  have hAA'_eq : (Q \ matchingHeadSet M) \
      {a ∈ Q \ matchingHeadSet M |
        ∃ w ∈ Subtype.val '' Qtilde ∪
          (D.openInNeighborSet (Subtype.val '' Qtilde) ∩ D.twoStepInNeighborSet Q), D.Adj a w} =
      A \ A' := rfl
  refine ⟨by rw [hts_eq, hAA'_eq]; omega, fun a ⟨haA, haA'⟩ ↦ ?_⟩
  obtain ⟨v, hvN2, hav⟩ := exists_adj_twoStepInNeighborSet_of_mem_sdiff hD_sf hQ_min hM haA
  rcases hQt.union_eq_univ ▸ Set.mem_univ (⟨v, hvN2⟩ : N2Q) with (hvQt | hvOpen) | hvTS
  · have hw : v ∈ Qt ∪ (D.openInNeighborSet Qt ∩ N2Q) := .inl ⟨⟨v, hvN2⟩, hvQt, rfl⟩
    exact (haA' ⟨haA, v, hw, hav⟩).elim
  · have hvOpen_D : v ∈ D.openInNeighborSet Qt := by
      rw [Digraph.mem_openInNeighborSet_iff] at hvOpen ⊢
      refine ⟨fun ⟨q, hqQt, hqv⟩ ↦ hvOpen.1 ?_, ?_⟩
      · have hqeq : q = ⟨v, hvN2⟩ := Subtype.ext hqv
        exact hqeq ▸ hqQt
      · obtain ⟨q, hqQt, hvq⟩ := hvOpen.2
        exact ⟨q.1, ⟨q, hqQt, rfl⟩, Digraph.induce_adj.mp hvq⟩
    have hw : v ∈ Qt ∪ (D.openInNeighborSet Qt ∩ N2Q) := .inr ⟨hvOpen_D, hvN2⟩
    exact (haA' ⟨haA, v, hw, hav⟩).elim
  · exact ⟨⟨v, hvN2⟩, hvTS, hav⟩

end SharedSetup

/-! ### 2. Anti-Claw-Free Digraphs (`thm:claw`, `main.tex:185-193`) -/

section AntiClaw

/-- **Theorem `thm:claw` (`main.tex:185-193`)**: every finite loopless sink-free anti-claw-free
digraph has a small quasi-kernel (`2 * Q.ncard ≤ Nat.card V`). -/
theorem exists_small_quasiKernel_of_antiClawFree {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) (hD_sf : D.IsSinkFree)
    (hno : IsEmpty (dirAntiClawFinFour.Embedding D)) : HasSmallQK D := by
  classical
  by_contra hnot
  obtain ⟨Q, hQ, hQ_min, hQ_mincard⟩ := exists_minCard_isQuasiKernel hD_loop
  obtain ⟨M, hM⟩ := exists_isMaximalDirectedMatching D (D.openInNeighborSet Q) Q
  let A := Q \ matchingHeadSet M
  let f : V → V := fun a ↦
    if h : a ∈ A then
      Classical.choose (exists_adj_twoStepInNeighborSet_of_mem_sdiff hD_sf hQ_min hM h)
    else a
  have hf : ∀ a ∈ A, f a ∈ D.twoStepInNeighborSet Q ∧ D.Adj a (f a) := fun a ha ↦ by
    dsimp only [f]; split_ifs
    exact Classical.choose_spec (exists_adj_twoStepInNeighborSet_of_mem_sdiff hD_sf hQ_min hM ha)
  obtain ⟨v, hvN2, a₁, ha₁, a₂, ha₂, hne, h1v, h2v⟩ :=
    exists_ne_map_eq_of_ncard_lt (twoStepInNeighborSet_ncard_lt_sdiff hQ hnot hM)
      f fun a ha ↦ (hf a ha).1
  have ha₁v : D.Adj a₁ v := h1v ▸ (hf a₁ ha₁).2
  have ha₂v : D.Adj a₂ v := h2v ▸ (hf a₂ ha₂).2
  obtain ⟨m, hm, hmv⟩ := exists_adj_matchingHeadSet_of_two_adj_sdiff
    hD_loop hQ hQ_mincard hM hvN2 ha₁ ha₂ hne ha₁v ha₂v
  have hm_Q : m ∈ Q := matchingHeadSet_subset hM.prop hm
  have hv_no_out : ∀ q ∈ Q, ¬ D.Adj v q := fun q hq ↦ not_adj_twoStepInNeighborSet_to_set hvN2 hq
  have hind : D.IsIndepSet {a₁, a₂, m} := hQ.isIndepSet.mono (by
    rintro x (rfl | rfl | rfl); exacts [ha₁.1, ha₂.1, hm_Q])
  exact hno.false (Classical.choice ((nonempty_embedding_dirAntiClawFinFour_iff hD_loop).mpr
    ⟨v, a₁, a₂, m, hne, fun h ↦ ha₁.2 (h ▸ hm), fun h ↦ ha₂.2 (h ▸ hm),
      ha₁v, ha₂v, hmv, hv_no_out a₁ ha₁.1, hv_no_out a₂ ha₂.1, hv_no_out m hm_Q, hind⟩))

/-- Equivalent `Digraph.HasSmallQuasiKernel (1 / 2)` form of `thm:claw`. -/
theorem hasSmallQuasiKernel_of_antiClawFree {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) (hD_sf : D.IsSinkFree)
    (hno : IsEmpty (dirAntiClawFinFour.Embedding D)) : D.HasSmallQuasiKernel (1 / 2) :=
  (hasSmallQK_iff_hasSmallQuasiKernel hD_sf).mp
    (exists_small_quasiKernel_of_antiClawFree hD_loop hD_sf hno)

end AntiClaw

/-! ### 3. Forbidden $\vec{K}_{4,1}/\vec{K}_{4,1}^+$ and Max In-Degree $\le 3$ Corollary -/

section K41AndDegreeThree

/-- **Theorem `4claw` (`main.tex:254-279`)**: every finite loopless sink-free digraph with no
induced $\vec{K}_{4,1}$ and no induced $\vec{K}_{4,1}^+$ has a small quasi-kernel. -/
theorem exists_small_quasiKernel_of_no_dirK41_dirK41Plus {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) (hD_sf : D.IsSinkFree)
    (hno1 : IsEmpty (dirK41FinFive.Embedding D))
    (hno2 : IsEmpty (dirK41PlusFinFive.Embedding D)) : HasSmallQK D := by
  classical
  by_contra hnot
  obtain ⟨Q, hQ, hQ_min, hQ_mincard⟩ := exists_minCard_isQuasiKernel hD_loop
  obtain ⟨M, hM⟩ := exists_isMaximalDirectedMatching D (D.openInNeighborSet Q) Q
  let N2Q := D.twoStepInNeighborSet Q
  let D₂ := D.induce N2Q
  have hD₂_loop : D₂.IsLoopless := hD_loop.induce N2Q
  obtain ⟨Qtilde, hQt_max⟩ := exists_maximal_isQuasiKernel hD₂_loop
  obtain ⟨heq2, hmap⟩ := twoStep_sdiff_reduction hD_sf hQ_min hQ_mincard hnot hM hQt_max.prop
  let Qt : Set V := Subtype.val '' Qtilde
  let A : Set V := Q \ matchingHeadSet M
  let A' : Set V := {a ∈ A | ∃ w ∈ Qt ∪ (D.openInNeighborSet Qt ∩ N2Q), D.Adj a w}
  have hlt : (D₂.twoStepInNeighborSet Qtilde).ncard < (A \ A').ncard := by
    dsimp only [D₂, N2Q, A, A', Qt]; omega
  have hAA'_ne : (A \ A').Nonempty := Set.nonempty_iff_ne_empty.mpr fun hem ↦ by
    rw [hem, Set.ncard_empty] at hlt; omega
  obtain ⟨a₀, ha₀⟩ := hAA'_ne
  obtain ⟨v₀, _, _⟩ := hmap a₀ ha₀
  let g : V → N2Q := fun a ↦ if h : a ∈ A \ A' then Classical.choose (hmap a h) else v₀
  have hg : ∀ a ∈ A \ A', g a ∈ D₂.twoStepInNeighborSet Qtilde ∧ D.Adj a (g a).1 := fun a ha ↦ by
    dsimp only [g]; split_ifs; exact Classical.choose_spec (hmap a ha)
  obtain ⟨v', hv', a₁, ha₁, a₂, ha₂, hne, h1v, h2v⟩ :=
    exists_ne_map_eq_of_ncard_lt hlt g fun a ha ↦ (hg a ha).1
  let v : V := v'.1
  have ha₁v : D.Adj a₁ v := by simpa [v, h1v] using (hg a₁ ha₁).2
  have ha₂v : D.Adj a₂ v := by simpa [v, h2v] using (hg a₂ ha₂).2
  obtain ⟨m, hm, hmv⟩ :=
    exists_adj_matchingHeadSet_of_two_adj_sdiff hD_loop hQ hQ_mincard hM v'.2
      ha₁.1 ha₂.1 hne ha₁v ha₂v
  obtain ⟨q', hq', hqv'⟩ :=
    exists_adj_of_maximal_isQuasiKernel_mem_twoStep hD₂_loop hQt_max hv'
  let q : V := q'.1
  have hmQ : m ∈ Q := matchingHeadSet_subset hM.prop hm
  have hdisj_Q_N2 := disjoint_twoStepInNeighborSet D Q
  have ne_N2 : ∀ {x y : V}, x ∈ Q → y ∈ N2Q → x ≠ y := fun hx hy h ↦
    (Set.disjoint_left.mp hdisj_Q_N2) hx (h ▸ hy)
  have hvq : ¬ D.Adj v q := fun hvq ↦
    (Digraph.mem_twoStepInNeighborSet_iff.mp hv').1
      (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨q', hq', Digraph.induce_adj.mpr hvq⟩))
  have hind : D.IsIndepSet {a₁, a₂, m} := hQ.isIndepSet.mono (by
    rintro x (rfl | rfl | rfl); exacts [ha₁.1.1, ha₂.1.1, hmQ])
  exact (exists_embedding_dirK41_or_dirK41Plus hne (fun h ↦ ha₁.1.2 (h ▸ hm))
      (ne_N2 ha₁.1.1 q'.2) (fun h ↦ ha₂.1.2 (h ▸ hm)) (ne_N2 ha₂.1.1 q'.2) (ne_N2 hmQ q'.2)
      ha₁v ha₂v hmv (Digraph.induce_adj.mp hqv')
      (not_adj_twoStepInNeighborSet_to_set v'.2 ha₁.1.1)
      (not_adj_twoStepInNeighborSet_to_set v'.2 ha₂.1.1)
      (not_adj_twoStepInNeighborSet_to_set v'.2 hmQ) hvq hind
      (not_adj_twoStepInNeighborSet_to_set q'.2 ha₁.1.1)
      (not_adj_twoStepInNeighborSet_to_set q'.2 ha₂.1.1)
      (not_adj_twoStepInNeighborSet_to_set q'.2 hmQ)
      (fun h ↦ ha₁.2 ⟨ha₁.1, q, .inl ⟨q', hq', rfl⟩, h⟩)
      (fun h ↦ ha₂.2 ⟨ha₂.1, q, .inl ⟨q', hq', rfl⟩, h⟩)
      (hD_loop q) (hD_loop v)).elim
    (fun h ↦ hno1.false (Classical.choice h)) (fun h ↦ hno2.false (Classical.choice h))

/-- Equivalent `Digraph.HasSmallQuasiKernel (1 / 2)` form of `4claw`. -/
theorem hasSmallQuasiKernel_of_no_dirK41_dirK41Plus {V : Type*} [Finite V] {D : Digraph V}
    (hD_loop : D.IsLoopless) (hD_sf : D.IsSinkFree)
    (hno1 : IsEmpty (dirK41FinFive.Embedding D))
    (hno2 : IsEmpty (dirK41PlusFinFive.Embedding D)) : D.HasSmallQuasiKernel (1 / 2) :=
  (hasSmallQK_iff_hasSmallQuasiKernel hD_sf).mp
    (exists_small_quasiKernel_of_no_dirK41_dirK41Plus hD_loop hD_sf hno1 hno2)

private lemma four_le_inDegree_of_finFour_inj {V : Type*} [Fintype V] {D : Digraph V}
    {u : V} (f : Fin 4 → V) (hinj : Injective f) (hadj : ∀ i : Fin 4, D.Adj (f i) u) :
    4 ≤ D.inDegree u := by
  classical
  have hsub : Finset.image f Finset.univ ⊆ Finset.univ.filter fun w ↦ D.Adj w u := by
    intro w hw; rw [Finset.mem_image] at hw; obtain ⟨i, -, rfl⟩ := hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj i⟩
  rw [D.inDegree_eq_card_filter u]
  calc 4 = #(Finset.image f Finset.univ) := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ #(Finset.univ.filter fun w ↦ D.Adj w u) := Finset.card_le_card hsub

/-- **Corollary (`main.tex:281`)**: every finite loopless sink-free digraph whose vertices all
have in-degree at most $3$ has a small quasi-kernel. -/
theorem exists_small_quasiKernel_of_inDegree_le_three {V : Type*} [Fintype V] {D : Digraph V}
    (hD_loop : D.IsLoopless) (hD_sf : D.IsSinkFree) (hdeg : ∀ v : V, D.inDegree v ≤ 3) :
    HasSmallQK D := by
  have hno1 : IsEmpty (dirK41FinFive.Embedding D) := ⟨fun e ↦ by
    have h4 := four_le_inDegree_of_finFour_inj (fun i : Fin 4 ↦ e i.succ)
      (fun i j h ↦ Fin.succ_injective _ (e.inj' h))
      fun i ↦ e.map_rel_iff.mpr (by simp [Fin.succ_ne_zero] : dirK41FinFive.Adj i.succ 0)
    have := hdeg (e 0); omega⟩
  have hno2 : IsEmpty (dirK41PlusFinFive.Embedding D) := ⟨fun e ↦ by
    have h4 := four_le_inDegree_of_finFour_inj (fun i : Fin 4 ↦ e i.succ)
      (fun i j h ↦ Fin.succ_injective _ (e.inj' h))
      fun i ↦ e.map_rel_iff.mpr (by simp [Fin.succ_ne_zero] : dirK41PlusFinFive.Adj i.succ 0)
    have := hdeg (e 0); omega⟩
  exact exists_small_quasiKernel_of_no_dirK41_dirK41Plus hD_loop hD_sf hno1 hno2

/-- Equivalent `Digraph.HasSmallQuasiKernel (1 / 2)` form of the max in-degree at most $3$
corollary (`main.tex:281`). -/
theorem hasSmallQuasiKernel_of_inDegree_le_three {V : Type*} [Fintype V] {D : Digraph V}
    (hD_loop : D.IsLoopless) (hD_sf : D.IsSinkFree) (hdeg : ∀ v : V, D.inDegree v ≤ 3) :
    D.HasSmallQuasiKernel (1 / 2) :=
  (hasSmallQK_iff_hasSmallQuasiKernel hD_sf).mp
    (exists_small_quasiKernel_of_inDegree_le_three hD_loop hD_sf hdeg)

end K41AndDegreeThree

/-! ### 4. Unlabelled Theorem (`main.tex:283-304`): Literal Counterexample and Repair -/

section UnlabelledTheorem

/-- **Source counterexample (`main.tex:283-286`)**: without the standing sink-freeness hypothesis,
the single-vertex edgeless digraph `(⊥ : Digraph (Fin 1))` is loopless and has no small
quasi-kernel (`¬ HasSmallQK D`), yet violates both disjuncts of the unlabelled theorem. -/
theorem unlabelled_thm_counterexample_finOne :
    let D : Digraph (Fin 1) := ⊥
    D.IsLoopless ∧ ¬ HasSmallQK D ∧
      ¬ ((∃ v : Fin 1, 5 ≤ D.inDegree v ∧
            ∃ a b c : Fin 1, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              D.Adj a v ∧ D.Adj b v ∧ D.Adj c v ∧ D.IsIndepSet {a, b, c}) ∨
          (∃ u₁ v₁ u₂ v₂ : Fin 1, D.Adj u₁ v₁ ∧ D.Adj u₂ v₂ ∧
            Disjoint ({u₁, v₁} : Set (Fin 1)) {u₂, v₂} ∧
            ∀ x ∈ ({u₁, v₁, u₂, v₂} : Set (Fin 1)), 4 ≤ D.inDegree x ∧
              ∃ a b c : Fin 1, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
                D.Adj a x ∧ D.Adj b x ∧ D.Adj c x ∧ D.IsIndepSet {a, b, c})) := by
  dsimp only
  refine ⟨Digraph.isLoopless_bot, ?_, ?_⟩
  · rintro ⟨Q, hQ, hcard⟩
    obtain ⟨q, hq⟩ := hQ.nonempty
    have h1 : 1 ≤ Q.ncard := (Set.ncard_pos Q.toFinite).mpr ⟨q, hq⟩
    have hV : Nat.card (Fin 1) = 1 := by simp
    omega
  · rintro (⟨v, hv, _⟩ | ⟨u₁, v₁, _, _, hadj, _⟩)
    · rw [Digraph.inDegree_bot] at hv; omega
    · exact hadj

private lemma five_le_inDegree_of_distinct {V : Type*} [Fintype V] {D : Digraph V}
    {v x₁ x₂ x₃ x₄ x₅ : V} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h15 : x₁ ≠ x₅) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h25 : x₂ ≠ x₅)
    (h34 : x₃ ≠ x₄) (h35 : x₃ ≠ x₅) (h45 : x₄ ≠ x₅)
    (hx₁ : D.Adj x₁ v) (hx₂ : D.Adj x₂ v) (hx₃ : D.Adj x₃ v)
    (hx₄ : D.Adj x₄ v) (hx₅ : D.Adj x₅ v) : 5 ≤ D.inDegree v := by
  classical
  let S : Finset V := {x₁, x₂, x₃, x₄, x₅}
  have hS : S.card = 5 := by simp [S, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have hsub : S ⊆ Finset.univ.filter fun w ↦ D.Adj w v := fun w hw ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
  rw [D.inDegree_eq_card_filter v, ← hS]; exact Finset.card_le_card hsub

private lemma four_le_inDegree_of_three_Q_one_N2 {V : Type*} [Fintype V] {D : Digraph V}
    {Q : Set V} (hQ_ind : D.IsIndepSet Q) (hdisj : Disjoint Q (D.twoStepInNeighborSet Q))
    {v a b c r : V} (haQ : a ∈ Q) (hbQ : b ∈ Q) (hcQ : c ∈ Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hav : D.Adj a v) (hbv : D.Adj b v) (hcv : D.Adj c v)
    (hrN2 : r ∈ D.twoStepInNeighborSet Q) (hrv : D.Adj r v) :
    4 ≤ D.inDegree v ∧ ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      D.Adj x v ∧ D.Adj y v ∧ D.Adj z v ∧ D.IsIndepSet {x, y, z} := by
  have ne_N2 : ∀ {x : V}, x ∈ Q → x ≠ r := fun hx h ↦ (Set.disjoint_left.mp hdisj) hx (h ▸ hrN2)
  let f : Fin 4 → V := fun i ↦ match i with | 0 => a | 1 => b | 2 => c | 3 => r
  refine ⟨four_le_inDegree_of_finFour_inj f (fun i j hij ↦ ?_) (fun i ↦ ?_),
    a, b, c, hab, hac, hbc, hav, hbv, hcv, hQ_ind.mono ?_⟩
  · have har := ne_N2 haQ; have hbr := ne_N2 hbQ; have hcr := ne_N2 hcQ
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  · fin_cases i <;> dsimp [f] <;> assumption
  · rintro x (rfl | rfl | rfl) <;> assumption

private lemma five_le_inDegree_of_three_Q_two_N2 {V : Type*} [Fintype V] {D : Digraph V}
    {Q : Set V} (hQ_ind : D.IsIndepSet Q) (hdisj : Disjoint Q (D.twoStepInNeighborSet Q))
    {v a b c r₁ r₂ : V} (haQ : a ∈ Q) (hbQ : b ∈ Q) (hcQ : c ∈ Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hav : D.Adj a v) (hbv : D.Adj b v) (hcv : D.Adj c v)
    (hr₁ : r₁ ∈ D.twoStepInNeighborSet Q) (hr₂ : r₂ ∈ D.twoStepInNeighborSet Q)
    (hrne : r₁ ≠ r₂) (hr₁v : D.Adj r₁ v) (hr₂v : D.Adj r₂ v) :
    5 ≤ D.inDegree v ∧ ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      D.Adj x v ∧ D.Adj y v ∧ D.Adj z v ∧ D.IsIndepSet {x, y, z} := by
  have ne_N2 : ∀ {x y : V}, x ∈ Q → y ∈ D.twoStepInNeighborSet Q → x ≠ y := fun hx hy h ↦
    (Set.disjoint_left.mp hdisj) hx (h ▸ hy)
  refine ⟨five_le_inDegree_of_distinct hab hac (ne_N2 haQ hr₁) (ne_N2 haQ hr₂) hbc
      (ne_N2 hbQ hr₁) (ne_N2 hbQ hr₂) (ne_N2 hcQ hr₁) (ne_N2 hcQ hr₂) hrne
      hav hbv hcv hr₁v hr₂v,
    a, b, c, hab, hac, hbc, hav, hbv, hcv, hQ_ind.mono ?_⟩
  rintro x (rfl | rfl | rfl) <;> assumption

private lemma exists_special_Qtilde {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) (N2_sub : Set V) :
    ∃ N2_prime : Set V, N2_prime ⊆ N2_sub ∧ D.IsIndepSet N2_prime ∧
      (∀ I : Set V, I ⊆ N2_sub → D.IsIndepSet I → I.ncard ≤ N2_prime.ncard) ∧
      ∃ Qtilde : Set V, D.IsQuasiKernel Qtilde ∧ N2_prime ⊆ D.closedInNeighborSet Qtilde ∧
        Maximal D.IsQuasiKernel Qtilde ∧
        ∀ Q' : Set V, D.IsQuasiKernel Q' → N2_prime ⊆ D.closedInNeighborSet Q' →
          (D.closedInNeighborSet Q' ∩ N2_sub).ncard ≤
            (D.closedInNeighborSet Qtilde ∩ N2_sub).ncard := by
  cases nonempty_fintype V; classical
  let indFam := Finset.univ.filter fun I : Finset V ↦
    (I : Set V) ⊆ N2_sub ∧ D.IsIndepSet (I : Set V)
  obtain ⟨I₀, hI₀, hI₀_max⟩ := Finset.exists_max_image indFam Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp⟩⟩
  rw [Finset.mem_filter] at hI₀
  let N2' : Set V := (I₀ : Set V)
  have hN2'_max : ∀ I : Set V, I ⊆ N2_sub → D.IsIndepSet I → I.ncard ≤ N2'.ncard := by
    intro I hIsub hIind
    obtain ⟨F, hF⟩ := I.toFinite.exists_finset_coe
    rw [← hF, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hI₀_max F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF ▸ hIsub, hF ▸ hIind⟩)
  let qkFam := Finset.univ.filter fun F : Finset V ↦
    D.IsQuasiKernel (F : Set V) ∧ N2' ⊆ D.closedInNeighborSet (F : Set V)
  obtain ⟨Q₀, hQ₀_qk, hQ₀_cov, _⟩ :=
    hD.exists_isQuasiKernel_of_isKernelPerfectSet hI₀.2.2.isKernelPerfectSet
  obtain ⟨F₀, hF₀⟩ := Q₀.toFinite.exists_finset_coe
  let w : Finset V → ℕ := fun F ↦
    (D.closedInNeighborSet (F : Set V) ∩ N2_sub).ncard * (Fintype.card V + 1) + F.card
  obtain ⟨Fmax, hFmax, hw_max⟩ := Finset.exists_max_image qkFam w
    ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀ ▸ hQ₀_qk, hF₀ ▸ hQ₀_cov⟩⟩
  rw [Finset.mem_filter] at hFmax
  let Qt : Set V := (Fmax : Set V)
  have hw_le : ∀ Q' : Set V, D.IsQuasiKernel Q' → N2' ⊆ D.closedInNeighborSet Q' →
      (D.closedInNeighborSet Q' ∩ N2_sub).ncard ≤
        (D.closedInNeighborSet Qt ∩ N2_sub).ncard := by
    intro Q' hQ' hQ'cov
    obtain ⟨F', hF'⟩ := Q'.toFinite.exists_finset_coe
    have hwm := hw_max F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF' ▸ hQ', hF' ▸ hQ'cov⟩)
    have hcard_le := Finset.card_le_univ Fmax
    dsimp only [w] at hwm; rw [← hF']; nlinarith
  have hQt_max : Maximal D.IsQuasiKernel Qt := by
    refine ⟨hFmax.2.1, fun Q' hQ' hsub ↦ ?_⟩
    have hQ'cov := hFmax.2.2.trans (D.closedInNeighborSet_mono hsub)
    obtain ⟨F', hF'⟩ := Q'.toFinite.exists_finset_coe
    have hwm := hw_max F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF' ▸ hQ', hF' ▸ hQ'cov⟩)
    have hncard_mono : (D.closedInNeighborSet Qt ∩ N2_sub).ncard ≤
        (D.closedInNeighborSet Q' ∩ N2_sub).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_left N2_sub (D.closedInNeighborSet_mono hsub))
        (Set.toFinite _)
    have hncard_eq : (D.closedInNeighborSet Qt ∩ N2_sub).ncard =
        (D.closedInNeighborSet (F' : Set V) ∩ N2_sub).ncard := by
      have h1 := hw_le Q' hQ' hQ'cov; rw [← hF'] at h1 hncard_mono; omega
    have hF'_le : F'.card ≤ Fmax.card := by
      dsimp only [w] at hwm
      change (D.closedInNeighborSet (F' : Set V) ∩ N2_sub).ncard * (Fintype.card V + 1) +
        F'.card ≤ (D.closedInNeighborSet Qt ∩ N2_sub).ncard * (Fintype.card V + 1) +
        Fmax.card at hwm
      rw [← hncard_eq] at hwm; omega
    have hsubF : Fmax ⊆ F' := by rw [← Finset.coe_subset, hF']; exact hsub
    rw [← hF', ← Finset.eq_of_subset_of_card_le hsubF hF'_le]
  exact ⟨N2', hI₀.2.1, hI₀.2.2, hN2'_max, Qt, hFmax.2.1, hFmax.2.2, hQt_max, hw_le⟩

private lemma exists_three_or_two_vertices_of_fiber_sum {V W : Type*} [DecidableEq W]
    (AA' : Finset V) (Sfin : Finset W) (g : V → W) (hg : ∀ a ∈ AA', g a ∈ Sfin)
    (hcard : Sfin.card + 2 ≤ AA'.card) :
    (∃ v ∈ Sfin, 3 ≤ #{a ∈ AA' | g a = v}) ∨
      (∃ u ∈ Sfin, ∃ w ∈ Sfin, u ≠ w ∧
        2 ≤ #{a ∈ AA' | g a = u} ∧ 2 ≤ #{a ∈ AA' | g a = w}) := by
  classical
  let fib : W → ℕ := fun v ↦ #{a ∈ AA' | g a = v}
  have hsum : ∑ v ∈ Sfin, fib v = AA'.card := by
    simpa [fib] using (Finset.card_eq_sum_card_fiberwise (f := g) (s := AA') (t := Sfin) hg).symm
  by_cases h3 : ∃ v ∈ Sfin, 3 ≤ fib v
  · exact .inl h3
  · push Not at h3
    let S2 : Finset W := Sfin.filter fun v ↦ 2 ≤ fib v
    have h2 : 2 ≤ S2.card := by
      by_contra hnot2
      have hS2_sub : S2 ⊆ Sfin := Finset.filter_subset (fun v ↦ 2 ≤ fib v) Sfin
      have hsplit : ∑ v ∈ Sfin, fib v = ∑ v ∈ S2, fib v + ∑ v ∈ Sfin \ S2, fib v := by
        rw [← Finset.sum_sdiff hS2_sub]; exact add_comm _ _
      have hle1 : ∑ v ∈ S2, fib v ≤ 2 * S2.card := by
        calc ∑ v ∈ S2, fib v ≤ ∑ _v ∈ S2, 2 := Finset.sum_le_sum fun v hv ↦ by
              have := h3 v (Finset.mem_filter.mp hv).1; omega
          _ = 2 * S2.card := by simp [mul_comm]
      have hle2 : ∑ v ∈ Sfin \ S2, fib v ≤ (Sfin \ S2).card := by
        calc ∑ v ∈ Sfin \ S2, fib v ≤ ∑ _v ∈ Sfin \ S2, 1 := Finset.sum_le_sum fun v hv ↦ by
              rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hv
              have := hv.2 hv.1; omega
          _ = (Sfin \ S2).card := by simp
      have hsdiff : (Sfin \ S2).card = Sfin.card - S2.card := Finset.card_sdiff_of_subset hS2_sub
      have hleS := Finset.card_le_card hS2_sub
      omega
    obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp h2
    rw [Finset.mem_filter] at hu hw
    exact .inr ⟨u, hu.1, w, hw.1, hne, hu.2, hw.2⟩

private lemma exists_distinct_indep_neighbors_in_maxIndep {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {N2_sub N2' : Set V}
    (hN2'_sub : N2' ⊆ N2_sub) (hN2'_ind : D.IsIndepSet N2')
    (hN2'_max : ∀ I : Set V, I ⊆ N2_sub → D.IsIndepSet I → I.ncard ≤ N2'.ncard)
    {u w : V} (hu : u ∈ N2_sub) (hw : w ∈ N2_sub) (hu' : u ∉ N2') (hw' : w ∉ N2')
    (hne : u ≠ w) (hnuw : ¬ D.Adj u w) (hnwu : ¬ D.Adj w u) :
    ∃ x ∈ N2', ∃ y ∈ N2', x ≠ y ∧ (D.Adj u x ∨ D.Adj x u) ∧ (D.Adj w y ∨ D.Adj y w) := by
  by_contra hno_pair
  push Not at hno_pair
  let nbrs : V → Set V := fun z ↦ {x ∈ N2' | D.Adj z x ∨ D.Adj x z}
  have hne_nbr : ∀ {z : V}, z ∈ N2_sub → z ∉ N2' → (nbrs z).Nonempty := by
    intro z hz hz'
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hem
    have hins_ind : D.IsIndepSet (insert z N2') := by
      rw [Digraph.isIndepSet_insert_iff]
      refine ⟨hD z, hN2'_ind, fun x hx ↦ ?_⟩
      have hx' := hem x
      simp only [nbrs, Set.mem_ofPred_eq, not_and, not_or] at hx'
      exact hx' hx
    have hle := hN2'_max (insert z N2') (Set.insert_subset hz hN2'_sub) hins_ind
    rw [Set.ncard_insert_of_notMem hz' N2'.toFinite] at hle; omega
  obtain ⟨x, hx⟩ := hne_nbr hu hu'
  obtain ⟨y, hy⟩ := hne_nbr hw hw'
  have hxy : x = y := by_contra fun h ↦ not_or.mpr (hno_pair x hx.1 y hy.1 h hx.2) hy.2
  subst hxy
  let Istar : Set V := insert u (insert w (N2' \ {x}))
  have hI_sub : Istar ⊆ N2_sub :=
    Set.insert_subset hu (Set.insert_subset hw (Set.sdiff_subset.trans hN2'_sub))
  have hI_ind : D.IsIndepSet Istar := by
    rw [Digraph.isIndepSet_insert_iff, Digraph.isIndepSet_insert_iff]
    refine ⟨hD u, ⟨hD w, hN2'_ind.mono Set.sdiff_subset, fun z hz ↦ ?_⟩, ?_⟩
    · exact hno_pair x hx.1 z hz.1 (Ne.symm hz.2) hx.2
    · rintro z (rfl | hz)
      · exact ⟨hnuw, hnwu⟩
      · exact ⟨fun h1 ↦ not_or.mpr (hno_pair z hz.1 x hx.1 hz.2 (.inl h1)) hy.2,
          fun h2 ↦ not_or.mpr (hno_pair z hz.1 x hx.1 hz.2 (.inr h2)) hy.2⟩
  have hle := hN2'_max Istar hI_sub hI_ind
  have hw_not_diff : w ∉ N2' \ {x} := fun h ↦ hw' h.1
  have hu_not_ins : u ∉ insert w (N2' \ {x}) := by
    rintro (rfl | h) <;> [exact hne rfl; exact hu' h.1]
  have hcard_I : Istar.ncard = (N2' \ {x}).ncard + 2 := by
    dsimp only [Istar]
    rw [Set.ncard_insert_of_notMem hu_not_ins (Set.toFinite _),
      Set.ncard_insert_of_notMem hw_not_diff (Set.toFinite _)]
  have hsplit :=
    Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx.1) N2'.toFinite
  rw [Set.ncard_singleton] at hsplit; omega

/-- **Repaired unlabelled theorem (`main.tex:283-304`)**: every finite loopless sink-free digraph
with no small quasi-kernel contains either a vertex of in-degree at least $5$ with $3$ independent
in-neighbors, or two vertex-disjoint arcs each of whose endpoints has in-degree at least $4$ with
$3$ independent in-neighbors. -/
theorem exists_five_inNeighbors_or_two_indep_arcs_of_not_hasSmallQK
    {V : Type*} [Fintype V] {D : Digraph V} (hD_loop : D.IsLoopless) (hD_sf : D.IsSinkFree)
    (hno : ¬ HasSmallQK D) :
    (∃ v : V, 5 ≤ D.inDegree v ∧ ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      D.Adj a v ∧ D.Adj b v ∧ D.Adj c v ∧ D.IsIndepSet {a, b, c}) ∨
    (∃ u₁ v₁ u₂ v₂ : V, D.Adj u₁ v₁ ∧ D.Adj u₂ v₂ ∧
      Disjoint ({u₁, v₁} : Set V) {u₂, v₂} ∧
      ∀ x ∈ ({u₁, v₁, u₂, v₂} : Set V), 4 ≤ D.inDegree x ∧
        ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          D.Adj a x ∧ D.Adj b x ∧ D.Adj c x ∧ D.IsIndepSet {a, b, c}) := by
  classical
  obtain ⟨Q, hQ, hQ_min, hQ_mincard⟩ := exists_minCard_isQuasiKernel hD_loop
  obtain ⟨M, hM⟩ := exists_isMaximalDirectedMatching D (D.openInNeighborSet Q) Q
  let N2Q := D.twoStepInNeighborSet Q
  let D₂ := D.induce N2Q
  have hD₂_loop : D₂.IsLoopless := hD_loop.induce N2Q
  let A : Set V := Q \ matchingHeadSet M
  let N₂ : Set V := {v ∈ N2Q | ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ D.Adj a₁ v ∧ D.Adj a₂ v}
  let N₂_sub : Set N2Q := Subtype.val ⁻¹' N₂
  have hdisj_Q_N2 := disjoint_twoStepInNeighborSet D Q
  have ne_N2 : ∀ {x y : V}, x ∈ Q → y ∈ N2Q → x ≠ y := fun hx hy h ↦
    (Set.disjoint_left.mp hdisj_Q_N2) hx (h ▸ hy)
  have hN2_indep3 : ∀ {v : V}, v ∈ N₂ →
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ Q ∧ b ∈ Q ∧ c ∈ Q ∧
        D.Adj a v ∧ D.Adj b v ∧ D.Adj c v := by
    rintro v ⟨hvN2, a₁, ha₁, a₂, ha₂, hne, h1v, h2v⟩
    obtain ⟨m, hm, hmv⟩ := exists_adj_matchingHeadSet_of_two_adj_sdiff
      hD_loop hQ hQ_mincard hM hvN2 ha₁ ha₂ hne h1v h2v
    exact ⟨a₁, a₂, m, hne, fun h ↦ ha₁.2 (h ▸ hm), fun h ↦ ha₂.2 (h ▸ hm),
      ha₁.1, ha₂.1, matchingHeadSet_subset hM.prop hm, h1v, h2v, hmv⟩
  obtain ⟨N2_prime, hN2'_sub, hN2'_ind, hN2'_max, Qtilde, hQt, hQt_cov, hQt_max, hw_max⟩ :=
    exists_special_Qtilde hD₂_loop N₂_sub
  obtain ⟨heq2, hmap⟩ := twoStep_sdiff_reduction hD_sf hQ_min hQ_mincard hno hM hQt
  let Qt : Set V := Subtype.val '' Qtilde
  let A' : Set V := {a ∈ A | ∃ w ∈ Qt ∪ (D.openInNeighborSet Qt ∩ N2Q), D.Adj a w}
  have hlt : (D₂.twoStepInNeighborSet Qtilde).ncard < (A \ A').ncard := by
    dsimp only [D₂, N2Q, A, A', Qt]; omega
  have hAA'_ne : (A \ A').Nonempty := Set.nonempty_iff_ne_empty.mpr fun hem ↦ by
    rw [hem, Set.ncard_empty] at hlt; omega
  obtain ⟨a₀, ha₀⟩ := hAA'_ne
  obtain ⟨v₀, _, _⟩ := hmap a₀ ha₀
  let g : V → N2Q := fun a ↦ if h : a ∈ A \ A' then Classical.choose (hmap a h) else v₀
  have hg : ∀ a ∈ A \ A', g a ∈ D₂.twoStepInNeighborSet Qtilde ∧ D.Adj a (g a).1 := fun a ha ↦ by
    dsimp only [g]; split_ifs; exact Classical.choose_spec (hmap a ha)
  let AA'fin : Finset V := (A \ A').toFinset
  let Sfin : Finset N2Q := (D₂.twoStepInNeighborSet Qtilde).toFinset
  have hcard : Sfin.card + 2 ≤ AA'fin.card := by
    simpa only [AA'fin, Sfin, Set.ncard_eq_toFinset_card'] using heq2
  have hg_mem : ∀ a ∈ AA'fin, g a ∈ Sfin := fun a ha ↦ by
    rw [Set.mem_toFinset] at ha ⊢; exact (hg a ha).1
  rcases exists_three_or_two_vertices_of_fiber_sum AA'fin Sfin g hg_mem hcard with
    ⟨v', hv', h3v⟩ | ⟨u', hu', w', hw', huw_ne, h2u, h2w⟩
  · rw [Set.mem_toFinset] at hv'
    let fibV := AA'fin.filter fun a ↦ g a = v'
    have h2lt : 2 < fibV.card := by change 3 ≤ fibV.card at h3v; omega
    obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h2lt
    rw [Finset.mem_filter, Set.mem_toFinset] at ha₁ ha₂ ha₃
    have h1v : D.Adj a₁ v'.1 := ha₁.2 ▸ (hg a₁ ha₁.1).2
    have h2v : D.Adj a₂ v'.1 := ha₂.2 ▸ (hg a₂ ha₂.1).2
    have h3v' : D.Adj a₃ v'.1 := ha₃.2 ▸ (hg a₃ ha₃.1).2
    obtain ⟨m, hm, hmv⟩ := exists_adj_matchingHeadSet_of_two_adj_sdiff hD_loop hQ hQ_mincard hM
      v'.2 ha₁.1.1 ha₂.1.1 h12 h1v h2v
    obtain ⟨q', hq', hqv'⟩ := exists_adj_of_maximal_isQuasiKernel_mem_twoStep hD₂_loop hQt_max hv'
    have hmQ : m ∈ Q := matchingHeadSet_subset hM.prop hm
    exact .inl ⟨v'.1, five_le_inDegree_of_distinct h12 h13 (fun h ↦ ha₁.1.1.2 (h ▸ hm))
        (ne_N2 ha₁.1.1.1 q'.2) h23 (fun h ↦ ha₂.1.1.2 (h ▸ hm)) (ne_N2 ha₂.1.1.1 q'.2)
        (fun h ↦ ha₃.1.1.2 (h ▸ hm)) (ne_N2 ha₃.1.1.1 q'.2) (ne_N2 hmQ q'.2)
        h1v h2v h3v' hmv (Digraph.induce_adj.mp hqv'),
      a₁, a₂, a₃, h12, h13, h23, h1v, h2v, h3v',
      hQ.isIndepSet.mono (by
        rintro x (rfl | rfl | rfl); exacts [ha₁.1.1.1, ha₂.1.1.1, ha₃.1.1.1])⟩
  · rw [Set.mem_toFinset] at hu' hw'
    have htwo_fib : ∀ {z' : N2Q}, 2 ≤ #{a ∈ AA'fin | g a = z'} →
        ∃ a₁ ∈ A \ A', ∃ a₂ ∈ A \ A', a₁ ≠ a₂ ∧ D.Adj a₁ z'.1 ∧ D.Adj a₂ z'.1 := by
      intro z' hz'
      obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < #{a ∈ AA'fin | g a = z'})
      rw [Finset.mem_filter, Set.mem_toFinset] at ha₁ ha₂
      exact ⟨a₁, ha₁.1, a₂, ha₂.1, hne, ha₁.2 ▸ (hg a₁ ha₁.1).2, ha₂.2 ▸ (hg a₂ ha₂.1).2⟩
    obtain ⟨au₁, hau₁, au₂, hau₂, hau_ne, hau₁u, hau₂u⟩ := htwo_fib h2u
    obtain ⟨aw₁, haw₁, aw₂, haw₂, haw_ne, haw₁w, haw₂w⟩ := htwo_fib h2w
    have hu_N2 : u'.1 ∈ N₂ := ⟨u'.2, au₁, hau₁.1, au₂, hau₂.1, hau_ne, hau₁u, hau₂u⟩
    have hw_N2 : w'.1 ∈ N₂ := ⟨w'.2, aw₁, haw₁.1, aw₂, haw₂.1, haw_ne, haw₁w, haw₂w⟩
    have adj_five : ∀ {x' y' : N2Q}, x' ∈ D₂.twoStepInNeighborSet Qtilde → x'.1 ∈ N₂ →
        y' ∈ D₂.twoStepInNeighborSet Qtilde → D.Adj y'.1 x'.1 →
        5 ≤ D.inDegree x'.1 ∧ ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          D.Adj a x'.1 ∧ D.Adj b x'.1 ∧ D.Adj c x'.1 ∧ D.IsIndepSet {a, b, c} := by
      intro x' y' hx' hxN2 hy' hyx
      obtain ⟨b₁, b₂, mx, h12, h1m, h2m, hb₁Q, hb₂Q, hmQ, hb₁x, hb₂x, hmx⟩ := hN2_indep3 hxN2
      obtain ⟨qx', hqx', hqx_adj⟩ :=
        exists_adj_of_maximal_isQuasiKernel_mem_twoStep hD₂_loop hQt_max hx'
      have hqy : qx'.1 ≠ y'.1 := fun h ↦
        (Digraph.mem_twoStepInNeighborSet_iff.mp hy').1
          (D₂.subset_closedInNeighborSet Qtilde (Subtype.ext h.symm ▸ hqx'))
      exact five_le_inDegree_of_three_Q_two_N2 hQ.isIndepSet hdisj_Q_N2
        hb₁Q hb₂Q hmQ h12 h1m h2m hb₁x hb₂x hmx qx'.2 y'.2 hqy
        (Digraph.induce_adj.mp hqx_adj) hyx
    by_cases huw : D.Adj u'.1 w'.1
    · exact .inl ⟨w'.1, adj_five hw' hw_N2 hu' huw⟩
    · by_cases hwu : D.Adj w'.1 u'.1
      · exact .inl ⟨u'.1, adj_five hu' hu_N2 hw' hwu⟩
      · have hu_not_N2' : u' ∉ N2_prime := fun h ↦
          (Digraph.mem_twoStepInNeighborSet_iff.mp hu').1 (hQt_cov h)
        have hw_not_N2' : w' ∉ N2_prime := fun h ↦
          (Digraph.mem_twoStepInNeighborSet_iff.mp hw').1 (hQt_cov h)
        obtain ⟨x', hx', y', hy', hxy, hux, hwy⟩ :=
          exists_distinct_indep_neighbors_in_maxIndep hD₂_loop hN2'_sub hN2'_ind hN2'_max
            hu_N2 hw_N2 hu_not_N2' hw_not_N2' huw_ne
            (fun h ↦ huw (Digraph.induce_adj.mp h)) (fun h ↦ hwu (Digraph.induce_adj.mp h))
        have arm_analysis : ∀ {z' p' : N2Q},
            z' ∈ D₂.twoStepInNeighborSet Qtilde → z'.1 ∈ N₂ → p' ∈ N2_prime →
            (D₂.Adj z' p' ∨ D₂.Adj p' z') →
            (∃ v : V, 5 ≤ D.inDegree v ∧ ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              D.Adj a v ∧ D.Adj b v ∧ D.Adj c v ∧ D.IsIndepSet {a, b, c}) ∨
            (∃ a b : V, (a = z'.1 ∧ b = p'.1 ∨ a = p'.1 ∧ b = z'.1) ∧ D.Adj a b ∧
              (4 ≤ D.inDegree z'.1 ∧ ∃ c₁ c₂ c₃ : V, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
                D.Adj c₁ z'.1 ∧ D.Adj c₂ z'.1 ∧ D.Adj c₃ z'.1 ∧ D.IsIndepSet {c₁, c₂, c₃}) ∧
              (4 ≤ D.inDegree p'.1 ∧ ∃ c₁ c₂ c₃ : V, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
                D.Adj c₁ p'.1 ∧ D.Adj c₂ p'.1 ∧ D.Adj c₃ p'.1 ∧
                D.IsIndepSet {c₁, c₂, c₃})) := by
          intro z' p' hz' hzN2 hp' hzp
          obtain ⟨a₁, a₂, m₁, ha₁₂, ha₁m, ha₂m, ha₁Q, ha₂Q, hm₁Q, ha₁z, ha₂z, hm₁z⟩ :=
            hN2_indep3 hzN2
          obtain ⟨b₁, b₂, m₂, hb₁₂, hb₁m, hb₂m, hb₁Q, hb₂Q, hm₂Q, hb₁p, hb₂p, hm₂p⟩ :=
            hN2_indep3 (hN2'_sub hp')
          obtain ⟨qz', hqz', hqz_adj⟩ :=
            exists_adj_of_maximal_isQuasiKernel_mem_twoStep hD₂_loop hQt_max hz'
          rcases hzp with hzp_dir | hpz_dir
          · exact .inr ⟨z'.1, p'.1, .inl ⟨rfl, rfl⟩, Digraph.induce_adj.mp hzp_dir,
              four_le_inDegree_of_three_Q_one_N2 hQ.isIndepSet hdisj_Q_N2
                ha₁Q ha₂Q hm₁Q ha₁₂ ha₁m ha₂m ha₁z ha₂z hm₁z
                qz'.2 (Digraph.induce_adj.mp hqz_adj),
              four_le_inDegree_of_three_Q_one_N2 hQ.isIndepSet hdisj_Q_N2
                hb₁Q hb₂Q hm₂Q hb₁₂ hb₁m hb₂m hb₁p hb₂p hm₂p
                z'.2 (Digraph.induce_adj.mp hzp_dir)⟩
          · by_cases hpQt : p' ∈ Qtilde
            · by_cases hother_q : ∃ q₂ ∈ Qtilde, q₂ ≠ p' ∧ D₂.Adj q₂ z'
              · obtain ⟨q₂, _, hq₂p, hq₂z⟩ := hother_q
                exact .inl ⟨z'.1, five_le_inDegree_of_three_Q_two_N2 hQ.isIndepSet hdisj_Q_N2
                  ha₁Q ha₂Q hm₁Q ha₁₂ ha₁m ha₂m ha₁z ha₂z hm₁z p'.2 q₂.2
                  (fun h ↦ hq₂p (Subtype.ext h.symm))
                  (Digraph.induce_adj.mp hpz_dir) (Digraph.induce_adj.mp hq₂z)⟩
              · by_cases hp_in : ∃ r : N2Q, D₂.Adj r p'
                · obtain ⟨r, hrp⟩ := hp_in
                  exact .inr ⟨p'.1, z'.1, .inr ⟨rfl, rfl⟩, Digraph.induce_adj.mp hpz_dir,
                    four_le_inDegree_of_three_Q_one_N2 hQ.isIndepSet hdisj_Q_N2
                      ha₁Q ha₂Q hm₁Q ha₁₂ ha₁m ha₂m ha₁z ha₂z hm₁z
                      p'.2 (Digraph.induce_adj.mp hpz_dir),
                    four_le_inDegree_of_three_Q_one_N2 hQ.isIndepSet hdisj_Q_N2
                      hb₁Q hb₂Q hm₂Q hb₁₂ hb₁m hb₂m hb₁p hb₂p hm₂p
                      r.2 (Digraph.induce_adj.mp hrp)⟩
                · exfalso
                  push Not at hother_q hp_in
                  let Qstar : Set N2Q := insert z' (Qtilde \ {p'})
                  have hQstar_qk : D₂.IsQuasiKernel Qstar := by
                    rw [Digraph.isQuasiKernel_iff_forall]
                    refine ⟨?_, fun s ↦ ?_⟩
                    · rw [Digraph.isIndepSet_insert_iff]
                      refine ⟨hD₂_loop z', hQt.isIndepSet.mono Set.sdiff_subset,
                        fun q ⟨hqQt, hqp⟩ ↦ ⟨fun hzq ↦ ?_, hother_q q hqQt hqp⟩⟩
                      exact (Digraph.mem_twoStepInNeighborSet_iff.mp hz').1
                        (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨q, hqQt, hzq⟩))
                    · rcases (Digraph.isQuasiKernel_iff_forall.mp hQt).2 s with
                        hsQ | ⟨q, hqQt, hsq⟩ | ⟨r, hsr, q, hqQt, hrq⟩
                      · by_cases hsp : s = p'
                        · exact .inr (.inl ⟨z', Set.mem_insert z' _, hsp ▸ hpz_dir⟩)
                        · exact .inl (.inr ⟨hsQ, hsp⟩)
                      · exact .inr (.inl ⟨q, .inr ⟨hqQt, fun h ↦ hp_in s (h ▸ hsq)⟩, hsq⟩)
                      · exact .inr (.inr ⟨r, hsr, q, .inr ⟨hqQt, fun h ↦ hp_in r (h ▸ hrq)⟩, hrq⟩)
                  have hcov_mono : D₂.closedInNeighborSet Qtilde ⊆
                      D₂.closedInNeighborSet Qstar := by
                    intro s hs
                    rw [Digraph.mem_closedInNeighborSet_iff] at hs ⊢
                    rcases hs with hsQ | ⟨q, hqQt, hsq⟩
                    · by_cases hsp : s = p'
                      · exact .inr ⟨z', Set.mem_insert z' _, hsp ▸ hpz_dir⟩
                      · exact .inl (.inr ⟨hsQ, hsp⟩)
                    · exact .inr ⟨q, .inr ⟨hqQt, fun h ↦ hp_in s (h ▸ hsq)⟩, hsq⟩
                  have hlt_inter : (D₂.closedInNeighborSet Qtilde ∩ N₂_sub).ncard <
                      (D₂.closedInNeighborSet Qstar ∩ N₂_sub).ncard :=
                    Set.ncard_lt_ncard (LE.le.ssubset_of_mem_notMem
                      (Set.inter_subset_inter_left _ hcov_mono)
                      ⟨D₂.subset_closedInNeighborSet Qstar (Set.mem_insert z' _), hzN2⟩
                      (fun h ↦ (Digraph.mem_twoStepInNeighborSet_iff.mp hz').1 h.1))
                      (Set.toFinite _)
                  have hle_inter := hw_max Qstar hQstar_qk (hQt_cov.trans hcov_mono)
                  omega
            · exact .inl ⟨z'.1, five_le_inDegree_of_three_Q_two_N2 hQ.isIndepSet hdisj_Q_N2
                ha₁Q ha₂Q hm₁Q ha₁₂ ha₁m ha₂m ha₁z ha₂z hm₁z qz'.2 p'.2
                (fun h ↦ hpQt (Subtype.ext h ▸ hqz'))
                (Digraph.induce_adj.mp hqz_adj) (Digraph.induce_adj.mp hpz_dir)⟩
        rcases arm_analysis hu' hu_N2 hx' hux with h5 | ⟨u₁, v₁, huv_eq, huv_adj, hdu, hdx⟩
        · exact .inl h5
        · rcases arm_analysis hw' hw_N2 hy' hwy with h5 | ⟨u₂, v₂, hwy_eq, hwy_adj, hdw, hdy⟩
          · exact .inl h5
          · refine .inr ⟨u₁, v₁, u₂, v₂, huv_adj, hwy_adj, ?_, ?_⟩
            · rw [Set.disjoint_left]
              intro s hs1 hs2
              have hs1' : s = u'.1 ∨ s = x'.1 := by
                rcases hs1 with rfl | rfl <;> rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
              have hs2' : s = w'.1 ∨ s = y'.1 := by
                rcases hs2 with rfl | rfl <;> rcases hwy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
              rcases hs1' with rfl | rfl <;> rcases hs2' with h | h
              · exact huw_ne (Subtype.ext h)
              · exact hu_not_N2' (Subtype.ext h ▸ hy')
              · exact hw_not_N2' (Subtype.ext h.symm ▸ hx')
              · exact hxy (Subtype.ext h)
            · intro s hs
              rcases hs with rfl | rfl | rfl | rfl <;>
                rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases hwy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                first | exact hdu | exact hdx | exact hdw | exact hdy

end UnlabelledTheorem

end Papers.arxiv_2207_12157
