module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaorong He, Zhongqiang Yang, Dongsheng
   Zhao, "Quasiexact posets and the moderate meet-continuity", arXiv:2211.14707v2,
   https://arxiv.org/abs/2211.14707, DOI: https://doi.org/10.46298/entics.10383. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14707.Defs
public import Papers.arxiv_2211_14707.Quasiexact

/-!
# Weak Way-Below Finitely Determined Topology and Moderate Meet-Continuity

This module formalizes Section 4 ("The wf topology and moderate meet continuity") and the
resulting domain characterization from Section 1 of Zhaorong He, Zhongqiang Yang, and Dongsheng
Zhao, *Quasiexact posets and the moderate meet-continuity* (ENTICS, 2023; `arXiv:2211.14707v2`),
under standard Lean axioms.

## Main declarations

- `lemma_4_1`, `weakWayBelowSetIoi_singleton`, `weakWayBelowSetIoi_subset_upperClosure`,
  `weakWayBelowSetIoi_mono`, `isOpen_weakWayBelowSetIoi_of_finite`: basic properties of
  `weakWayBelowSetIoi` ($\twoheaduparrow_w F$) and `wfBasis` imported from
  `Papers.arxiv_2211_14707.Defs`.
- `lemma_4_2`: on every quasiexact preorder `P`, `wfBasis P` forms a topological basis for `wf P`.
- `remark_4_3_part1_finite`, `remark_4_3_part1_dcpo`, `remark_4_3_part1`, `remark_4_3_part2`,
  `lemma_4_4`: inclusion of `weakWayBelowSetIoi F` in the `wf`-interior of `upperClosure F`,
  comparison `wf P ≤ Topology.wwb P`, and `wf P ≤ Topology.scott P Set.univ` on exact preorders.
- `prop_4_6`, `prop_4_7`: sufficient conditions for quasiexactness via finite upper-closure
  approximations and absence of infinite antichains.
- `lemma_4_9`, `cor_4_10_finite`, `thm_4_11`, `thm_4_12`, `lemma_4_9_of_isQuasiexact`,
  `cor_4_10`, `cor_4_13`, `wf_eq_scott_of_isContinuousPreorder`,
  `isContinuousPreorder_iff_quasiexact_moderatelyMeetContinuous_weaklyIncreasing`,
  `isWeakDomain_of_quasiexact_moderatelyMeetContinuous_weaklyIncreasing`, `cor_4_13_dcpo`, and
  `isContinuousDcpo_iff`: equality of `weakWayBelowSetIoi F`,
  `⋃ x ∈ F, Order.weakWayBelowIoi x`, and the `wf`-interior of `upperClosure F`; coincidence of
  `Topology.wwb P` and `wf P`; exactness and meet-continuity of moderately meet-continuous
  quasiexact preorders; and characterization of continuous partial orders, weak domains, and
  continuous dcpos.
- `isQuasiexact_bool`, `hasWfTopology_bool`, `isModeratelyMeetContinuous_bool`,
  `prop_4_6_witness_bool`, `prop_4_7_witness_bool`, and `joint_hypotheses_witness_bool`:
  unconditional non-degenerate joint-hypothesis witnesses on `Bool`.

## Source correspondence

- Section 4 (`\section{The wf topology and moderate meet continuity}`):
  - `\label{wwb topology and Scott topology}`, `\label{Mushburn's result}`: `lemma_4_1`
  - `\label{basis of wf topology}`: `weakWayBelowSetIoi_singleton`,
    `weakWayBelowSetIoi_subset_upperClosure`, `weakWayBelowSetIoi_mono`,
    `isOpen_weakWayBelowSetIoi_of_finite`, `lemma_4_2`
  - `\label{Remark-4.1}`: `remark_4_3_part1_finite`, `remark_4_3_part1_dcpo`, `remark_4_3_part1`,
    `remark_4_3_part2`
  - `\label{wf is finer that Scott topology}`: `lemma_4_4`
  - `\label{Proposition-5.6}`: `prop_4_6`
  - Proposition 4.7: `prop_4_7`
  - `\label{wf topology}`: `lemma_4_9`, `lemma_4_9_of_isQuasiexact`
  - `\label{Corollary-4.9}`: `cor_4_10_finite`, `cor_4_10`
  - Theorem 4.11: `thm_4_11`
  - `\label{moderately meet continuous quasiexact posets are meet continuous and exact}`:
    `thm_4_12`
  - Corollary 4.13: `cor_4_13`,
    `isWeakDomain_of_quasiexact_moderatelyMeetContinuous_weaklyIncreasing`, `cor_4_13_dcpo`
- Section 1 (`\section{Introduction}`):
  - Domain characterization: `wf_eq_scott_of_isContinuousPreorder`,
    `isContinuousPreorder_iff_quasiexact_moderatelyMeetContinuous_weaklyIncreasing`,
    `isContinuousDcpo_iff`
- Non-vacuity witnesses:
  - `isQuasiexact_bool`, `hasWfTopology_bool`, `isModeratelyMeetContinuous_bool`,
    `joint_hypotheses_witness_bool`

## Formalization notes

- Lemma 4.9 is proved for finite `F` (`lemma_4_9`) and for arbitrary `F`
  assuming `IsQuasiexact P` (`lemma_4_9_of_isQuasiexact`); see
  `Papers.arxiv_2211_14707.Lemma49Counterexample` for the counterexample without `F.Finite`
  or `IsQuasiexact P`.
-/

public section

namespace Papers.arxiv_2211_14707

open Set Order PaperLib PaperLib.Order
open scoped Topology

section WfTopologyDefs

/-- **Mushburn's Basis and Comparison Lemma**: on any exact preorder `P`, the weak way-below
upper cones form a topological basis for `Topology.wwb P`, which is finer than the Scott
topology `Topology.scott P Set.univ`. -/
theorem lemma_4_1 {P : Type*} [Preorder P] [Order.IsExact P] :
    Topology.HasWWBTopology P ∧ Topology.wwb P ≤ Topology.scott P Set.univ :=
  ⟨Topology.hasWWBTopology_of_isExact, Topology.wwb_le_scott_of_isExact⟩

/-- For a singleton `{x}`, `weakWayBelowSetIoi {x}` coincides with `Order.weakWayBelowIoi x`. -/
theorem weakWayBelowSetIoi_singleton {P : Type*} [Preorder P] (x : P) :
    weakWayBelowSetIoi ({x} : Set P) = Order.weakWayBelowIoi x := by
  ext a
  rw [mem_weakWayBelowSetIoi_iff, weakWayBelowSet_singleton_iff, Order.mem_weakWayBelowIoi_iff]

/-- Every element in `weakWayBelowSetIoi F` belongs to the upward closure `upperClosure F`. -/
theorem weakWayBelowSetIoi_subset_upperClosure {P : Type*} [Preorder P] (F : Set P) :
    weakWayBelowSetIoi F ⊆ (upperClosure F : Set P) := fun _ ha ↦
  (mem_weakWayBelowSetIoi_iff.mp ha).mem_upperClosure_of_singleton

/-- `weakWayBelowSetIoi` is monotone with respect to subset inclusion. -/
theorem weakWayBelowSetIoi_mono {P : Type*} [Preorder P] {F G : Set P} (hFG : F ⊆ G) :
    weakWayBelowSetIoi F ⊆ weakWayBelowSetIoi G := fun _ ha ↦
  (mem_weakWayBelowSetIoi_iff.mp ha).mono_left hFG

/-- For every finite subset `F : Set P`, `weakWayBelowSetIoi F` is open in `wf P`. -/
theorem isOpen_weakWayBelowSetIoi_of_finite {P : Type*} [Preorder P] {F : Set P} (hF : F.Finite) :
    IsOpen[wf P] (weakWayBelowSetIoi F) :=
  TopologicalSpace.GenerateOpen.basic _ (mem_wfBasis_iff.mpr ⟨F, hF, rfl⟩)

end WfTopologyDefs

section WfTopologyBasic

/-- **Basis of the wf Topology**: on every quasiexact preorder `P`, the collection
`{weakWayBelowSetIoi F | F.Finite}` is a topological basis for `wf P`. -/
theorem lemma_4_2 {P : Type*} [Preorder P] (hQ : IsQuasiexact P) : HasWfTopology P := by
  refine @TopologicalSpace.IsTopologicalBasis.mk P (wf P) (wfBasis P) ?_ ?_ (wf_def P)
  · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩ b ⟨hb₁, hb₂⟩
    have h₁ : F₁ ∈ finWeakWayBelow b := ⟨hF₁, mem_weakWayBelowSetIoi_iff.mp hb₁⟩
    have h₂ : F₂ ∈ finWeakWayBelow b := ⟨hF₂, mem_weakWayBelowSetIoi_iff.mp hb₂⟩
    obtain ⟨F₃, hF₃, hsub⟩ := (isQuasiexact_iff.mp hQ b).2.1 F₁ h₁ F₂ h₂
    refine ⟨weakWayBelowSetIoi F₃, mem_wfBasis_iff.mpr ⟨F₃, hF₃.1, rfl⟩,
      mem_weakWayBelowSetIoi_iff.mpr hF₃.2, fun e he ↦ ⟨?_, ?_⟩⟩
    · have he₃ : WeakWayBelowSet F₃ {e} := mem_weakWayBelowSetIoi_iff.mp he
      exact mem_weakWayBelowSetIoi_iff.mpr
        (weakWayBelowSet_upperClosure_left_iff.mp
          (he₃.mono_left (hsub.trans inter_subset_left)))
    · have he₃ : WeakWayBelowSet F₃ {e} := mem_weakWayBelowSetIoi_iff.mp he
      exact mem_weakWayBelowSetIoi_iff.mpr
        (weakWayBelowSet_upperClosure_left_iff.mp
          (he₃.mono_left (hsub.trans inter_subset_right)))
  · refine Set.sUnion_eq_univ_iff.mpr fun a ↦ ?_
    obtain ⟨F, hF⟩ := (isQuasiexact_iff.mp hQ a).1
    exact ⟨weakWayBelowSetIoi F, mem_wfBasis_iff.mpr ⟨F, hF.1, rfl⟩,
      mem_weakWayBelowSetIoi_iff.mpr hF.2⟩

/-- For any finite subset `F : Set P` of a preorder `P`, `weakWayBelowSetIoi F` is contained in
the `wf`-interior of `upperClosure F`. -/
theorem remark_4_3_part1_finite {P : Type*} [Preorder P] {F : Set P} (hF : F.Finite) :
    weakWayBelowSetIoi F ⊆ @interior P (wf P) (upperClosure F : Set P) :=
  @interior_maximal P (wf P) (upperClosure F : Set P) (weakWayBelowSetIoi F)
    (weakWayBelowSetIoi_subset_upperClosure F) (isOpen_weakWayBelowSetIoi_of_finite hF)

/-- For any subset `F : Set P` of a quasiexact preorder `P`, `weakWayBelowSetIoi F` is contained
in the `wf`-interior of `upperClosure F`. -/
theorem remark_4_3_part1_dcpo {P : Type*} [Preorder P]
    (hQ : IsQuasiexact P) (F : Set P) :
    weakWayBelowSetIoi F ⊆ @interior P (wf P) (upperClosure F : Set P) := by
  intro x hx
  obtain ⟨hne, hfilt, hinter⟩ := (isQuasiexact_iff_finBelowWeakWayBelow.mp hQ) x
  obtain ⟨F₀, hF₀, hF₀sub⟩ := exists_subset_upperClosure_of_weakWayBelowSet
    (mem_weakWayBelowSetIoi_iff.mp hx) hne (fun _ hG ↦ hG.1.1)
    (fun _ hG ↦ ⟨FinWeakWayBelow.nonempty hG.1, hG.2⟩) hfilt hinter.subset
  have hup_sub : (upperClosure F₀ : Set P) ⊆ (upperClosure F : Set P) :=
    upperClosure_min hF₀sub (UpperSet.upper _)
  exact (@interior_maximal P (wf P) (upperClosure F : Set P) (weakWayBelowSetIoi F₀)
    ((weakWayBelowSetIoi_subset_upperClosure F₀).trans hup_sub)
    (isOpen_weakWayBelowSetIoi_of_finite hF₀.1.1)) (mem_weakWayBelowSetIoi_iff.mpr hF₀.1.2)

/-- For any subset `F : Set P` of a quasiexact preorder `P`, `weakWayBelowSetIoi F` is contained
in the `wf`-interior of `upperClosure F`. -/
theorem remark_4_3_part1 {P : Type*} [Preorder P]
    (hQ : IsQuasiexact P) (F : Set P) :
    weakWayBelowSetIoi F ⊆ @interior P (wf P) (upperClosure F : Set P) :=
  remark_4_3_part1_dcpo hQ F

/-- On every preorder `P`, the wf topology `wf P` is finer than the wwb topology
`Topology.wwb P` (`wf P ≤ Topology.wwb P`). -/
theorem remark_4_3_part2 {P : Type*} [Preorder P] : wf P ≤ Topology.wwb P := by
  rw [Topology.wwb_def]
  refine le_generateFrom fun U hU ↦ ?_
  obtain ⟨x, rfl⟩ := Topology.mem_wwbBasis_iff.mp hU
  rw [← weakWayBelowSetIoi_singleton]
  exact isOpen_weakWayBelowSetIoi_of_finite (finite_singleton x)

/-- On every exact preorder `P`, the wf topology `wf P` is finer than the Scott topology
`Topology.scott P Set.univ`. -/
theorem lemma_4_4 {P : Type*} [Preorder P] [Order.IsExact P] :
    wf P ≤ Topology.scott P Set.univ :=
  remark_4_3_part2.trans Topology.wwb_le_scott_of_isExact

end WfTopologyBasic

section QuasiexactCriteria

/-- A partial order `P` is quasiexact whenever for every nonempty `H : Set P` and `x : P` with
`WeakWayBelowSet H {x}`, there exists a finite `F ⊆ (upperClosure H : Set P)` with
`WeakWayBelowSet F {x}`. -/
theorem prop_4_6 {P : Type*} [PartialOrder P]
    (h : ∀ (H : Set P) (x : P), H.Nonempty → WeakWayBelowSet H {x} →
      ∃ F : Set P, F.Finite ∧ F ⊆ (upperClosure H : Set P) ∧ WeakWayBelowSet F {x}) :
    IsQuasiexact P := by
  intro x
  by_cases hx_bot : ∀ y : P, x ≤ y
  · have hxx : WeakWayBelowSet ({x} : Set P) {x} := by
      intro D hDne _ u hu _
      obtain ⟨d, hdD⟩ := hDne
      have hux : u = x := mem_singleton_iff.mp hu
      subst hux
      exact ⟨d, hdD, mem_upperClosure.mpr ⟨u, mem_singleton u, hx_bot d⟩⟩
    have hx_mem : ({x} : Set P) ∈ finWeakWayBelow x := ⟨finite_singleton x, hxx⟩
    refine ⟨⟨{x}, hx_mem⟩, fun F₁ hF₁ F₂ hF₂ ↦ ⟨{x}, hx_mem, ?_⟩, ?_⟩
    · rw [singleton_subset_iff]
      exact ⟨hF₁.2.mem_upperClosure_of_singleton, hF₂.2.mem_upperClosure_of_singleton⟩
    · refine Subset.antisymm (fun y _ ↦ hx_bot y) (remark_3_1_subset x _ Subset.rfl)
  · have h_approx : ∀ y ∉ Set.Ici x, ∃ F ∈ finWeakWayBelow x, y ∉ (upperClosure F : Set P) := by
      intro y hy
      have hyx : ¬ x ≤ y := hy
      let H : Set P := (Set.Iic y)ᶜ
      have hHne : H.Nonempty := ⟨x, hyx⟩
      have hHwb : WeakWayBelowSet H {x} := by
        intro D hDne _ u hu hDlub
        have hux : u = x := mem_singleton_iff.mp hu
        subst hux
        by_contra! hall
        have hub : u ≤ y := hDlub.2 fun d hdD ↦ by
          by_contra hdy
          exact hall d hdD (subset_upperClosure hdy)
        exact hyx hub
      obtain ⟨F, hFfin, hFsub, hFwb⟩ := h H x hHne hHwb
      have hHup : IsUpperSet H := fun a b hab ha hby ↦ ha (hab.trans hby)
      have hFsubH : F ⊆ H := by
        simpa [hHup.upperClosure] using hFsub
      refine ⟨F, ⟨hFfin, hFwb⟩, fun hyF ↦ ?_⟩
      obtain ⟨f, hfF, hfy⟩ := mem_upperClosure.mp hyF
      exact hFsubH hfF hfy
    push Not at hx_bot
    obtain ⟨y₀, hy₀⟩ := hx_bot
    obtain ⟨F₀, hF₀, _⟩ := h_approx y₀ hy₀
    refine ⟨⟨F₀, hF₀⟩, fun F₁ hF₁ F₂ hF₂ ↦ ?_, ?_⟩
    · let H : Set P := (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)
      have hHne : H.Nonempty :=
        ⟨x, hF₁.2.mem_upperClosure_of_singleton, hF₂.2.mem_upperClosure_of_singleton⟩
      have hHwb : WeakWayBelowSet H {x} := by
        intro D hDne hDdir u hu hDlub
        obtain ⟨d₁, hd₁D, hd₁⟩ := hF₁.2 hDne hDdir u hu hDlub
        obtain ⟨d₂, hd₂D, hd₂⟩ := hF₂.2 hDne hDdir u hu hDlub
        obtain ⟨d₃, hd₃D, hd₁₃, hd₂₃⟩ := hDdir d₁ hd₁D d₂ hd₂D
        exact ⟨d₃, hd₃D, subset_upperClosure
          ⟨(upperClosure F₁).upper hd₁₃ hd₁, (upperClosure F₂).upper hd₂₃ hd₂⟩⟩
      obtain ⟨F₃, hF₃fin, hF₃sub, hF₃wb⟩ := h H x hHne hHwb
      have hHup : IsUpperSet H := (upperClosure F₁).upper.inter (upperClosure F₂).upper
      rw [hHup.upperClosure] at hF₃sub
      exact ⟨F₃, ⟨hF₃fin, hF₃wb⟩, hF₃sub⟩
    · refine Subset.antisymm (fun y hy ↦ ?_) (remark_3_1_subset x _ Subset.rfl)
      by_contra hyx
      obtain ⟨F, hF, hyF⟩ := h_approx y hyx
      exact hyF ((mem_iInter₂.mp hy) F hF)

/-- Every partial order `P` having no infinite antichain is quasiexact. -/
theorem prop_4_7 {P : Type*} [PartialOrder P]
    (hNoInf : ∀ A : Set P, IsAntichain (· ≤ ·) A → A.Finite) :
    IsQuasiexact P := by
  refine prop_4_6 fun H x hHne hHx ↦ ?_
  let S : Set P := (upperClosure H : Set P) \ Set.Ici x
  let 𝒜 : Set (Set P) := {A : Set P | A ⊆ S ∧ IsAntichain (· ≤ ·) A}
  obtain ⟨A, hA_mem, hA_max⟩ := zorn_subset 𝒜 fun 𝒞 h𝒞sub h𝒞chain ↦ by
    refine ⟨⋃₀ 𝒞, ⟨fun a ⟨B, hB𝒞, haB⟩ ↦ (h𝒞sub hB𝒞).1 haB, ?_⟩,
      fun B hB𝒞 ↦ subset_sUnion_of_mem hB𝒞⟩
    rintro a ⟨B₁, hB₁𝒞, ha₁⟩ b ⟨B₂, hB₂𝒞, hb₂⟩ hab hle
    rcases h𝒞chain.total hB₁𝒞 hB₂𝒞 with h₁₂ | h₂₁
    · exact (h𝒞sub hB₂𝒞).2 (h₁₂ ha₁) hb₂ hab hle
    · exact (h𝒞sub hB₁𝒞).2 ha₁ (h₂₁ hb₂) hab hle
  have hAfin : A.Finite := hNoInf A hA_mem.2
  let F : Set P := insert x A
  refine ⟨F, hAfin.insert x, ?_, ?_⟩
  · rintro z (rfl | hzA)
    · exact hHx.mem_upperClosure_of_singleton
    · exact (hA_mem.1 hzA).1
  · intro D hDne hDdir u hu hDlub
    have hux : u = x := mem_singleton_iff.mp hu
    subst hux
    by_cases hHitTop : ∃ d ∈ D, u ≤ d
    · obtain ⟨d, hdD, hud⟩ := hHitTop
      exact ⟨d, hdD, mem_upperClosure.mpr ⟨u, mem_insert u A, hud⟩⟩
    · push Not at hHitTop
      have hSubComp : ∀ d ∈ D, d ∈ (upperClosure H : Set P) →
          d ∈ (upperClosure A : Set P) ∪ (lowerClosure A : Set P) := by
        intro d hdD hdH
        by_contra hnot
        have hdS : d ∈ S := ⟨hdH, hHitTop d hdD⟩
        have hAntiIns : IsAntichain (· ≤ ·) (insert d A) := by
          intro a₁ ha₁ a₂ ha₂ hne hle
          rcases mem_insert_iff.mp ha₁ with rfl | ha₁A <;>
            rcases mem_insert_iff.mp ha₂ with rfl | ha₂A
          · exact hne rfl
          · exact hnot (Or.inr (mem_lowerClosure.mpr ⟨a₂, ha₂A, hle⟩))
          · exact hnot (Or.inl (mem_upperClosure.mpr ⟨a₁, ha₁A, hle⟩))
          · exact hA_mem.2 ha₁A ha₂A hne hle
        have hdA : d ∈ A :=
          hA_max ⟨insert_subset hdS hA_mem.1, hAntiIns⟩ (subset_insert d A) (mem_insert d A)
        exact hnot (Or.inl (subset_upperClosure hdA))
      by_contra! hNoF
      have hNoA : ∀ d ∈ D, d ∉ (upperClosure A : Set P) := fun d hdD hdA ↦
        hNoF d hdD (upperClosure_anti (subset_insert u A) hdA)
      have hD_lowA : D ⊆ (lowerClosure A : Set P) := by
        intro d hdD
        obtain ⟨d₀, hd₀D, hd₀H⟩ := hHx hDne hDdir u (mem_singleton u) hDlub
        obtain ⟨d', hd'D, hdd', hd₀d'⟩ := hDdir d hdD d₀ hd₀D
        have hd'H : d' ∈ (upperClosure H : Set P) := (upperClosure H).upper hd₀d' hd₀H
        rcases hSubComp d' hd'D hd'H with hd'up | hd'low
        · exact absurd hd'up (hNoA d' hd'D)
        · exact (lowerClosure A).lower hdd' hd'low
      have hNotUB : ∀ a ∈ A, ∃ d ∈ D, ¬ (d ≤ a) := by
        intro a haA
        by_contra! hall
        exact (hA_mem.1 haA).2 (hDlub.2 hall)
      have hAvoidAll : ∀ T : Set P, T.Finite → T ⊆ A → ∃ d ∈ D, ∀ a ∈ T, ¬ (d ≤ a) := by
        intro T hTfin
        induction T, hTfin using Set.Finite.induction_on with
        | empty =>
          intro _
          obtain ⟨d₀, hd₀D⟩ := hDne
          exact ⟨d₀, hd₀D, fun _ h ↦ h.elim⟩
        | @insert a T' _ _ ih =>
          intro hSub
          obtain ⟨d₁, hd₁D, hd₁⟩ := ih ((subset_insert a T').trans hSub)
          obtain ⟨d₂, hd₂D, hd₂⟩ := hNotUB a (hSub (mem_insert a T'))
          obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
          refine ⟨d, hdD, fun b hb hdb ↦ ?_⟩
          rcases mem_insert_iff.mp hb with rfl | hbT'
          · exact hd₂ (hd₂d.trans hdb)
          · exact hd₁ b hbT' (hd₁d.trans hdb)
      obtain ⟨d_star, hd_starD, hd_star⟩ := hAvoidAll A hAfin Subset.rfl
      obtain ⟨a₀, ha₀A, hd_star_le⟩ := mem_lowerClosure.mp (hD_lowA hd_starD)
      exact hd_star a₀ ha₀A hd_star_le

end QuasiexactCriteria

section ModerateMeetContinuity

/-- In a moderately meet-continuous preorder `P`, the `wf`-interior of `upperClosure F` for any
finite `F : Set P` is contained in `⋃ x ∈ F, Order.weakWayBelowIoi x`. -/
theorem lemma_4_9 {P : Type*} [Preorder P] (hMMC : IsModeratelyMeetContinuous P)
    {F : Set P} (hF : F.Finite) :
    @interior P (wf P) (upperClosure F : Set P) ⊆ ⋃ x ∈ F, Order.weakWayBelowIoi x := by
  classical
  let U : Set P := @interior P (wf P) (upperClosure F : Set P)
  have hUopen : IsOpen[wf P] U := @isOpen_interior P (wf P) (upperClosure F : Set P)
  have hMC := (isModeratelyMeetContinuous_iff.mp hMMC).2
  intro y hyU
  by_contra hy_not
  simp only [mem_iUnion, Order.mem_weakWayBelowIoi_iff, exists_prop, not_exists, not_and] at hy_not
  have hDirEx : ∀ x : P, x ∈ F →
      ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ IsLUB D y ∧ ∀ d ∈ D, ¬ (x ≤ d) := by
    intro x hxF
    have hnot : ¬ Order.WeakWayBelow x y := hy_not x hxF
    rw [Order.weakWayBelow_iff] at hnot
    push Not at hnot
    exact hnot
  let D : P → Set P := fun x ↦ if hx : x ∈ F then (hDirEx x hx).choose else {y}
  have hD_spec : ∀ {x : P} (hx : x ∈ F),
      (D x).Nonempty ∧ DirectedOn (· ≤ ·) (D x) ∧ IsLUB (D x) y ∧ ∀ d ∈ D x, ¬ (x ≤ d) := by
    intro x hx
    dsimp only [D]
    split_ifs
    exact (hDirEx x hx).choose_spec
  have hInd : ∀ S : Set P, S.Finite → S ⊆ F → ∃ w ∈ U, w ≤ y ∧ ∀ x ∈ S, ¬ (x ≤ w) := by
    intro S hSfin
    induction S, hSfin using Set.Finite.induction_on with
    | empty =>
      intro _
      exact ⟨y, hyU, le_rfl, fun _ h ↦ h.elim⟩
    | @insert a S' _ _ ih =>
      intro hSub
      obtain ⟨w', hw'U, hw'y, hw'S'⟩ := ih ((subset_insert a S').trans hSub)
      have haF : a ∈ F := hSub (mem_insert a S')
      obtain ⟨hDane, hDadir, hDalub, hDa_avoid⟩ := hD_spec haF
      have hw'cl : w' ∈ @closure P (wf P) (Set.Iic w' ∩ (lowerClosure (D a) : Set P)) :=
        hMC hDane hDadir hDalub hw'y
      obtain ⟨w, hwU, hww', hwlow⟩ :=
        (@mem_closure_iff P (wf P) w' (Set.Iic w' ∩ (lowerClosure (D a) : Set P))).mp hw'cl
          U hUopen hw'U
      refine ⟨w, hwU, hww'.trans hw'y, fun x hx hxw ↦ ?_⟩
      rcases mem_insert_iff.mp hx with rfl | hxS'
      · obtain ⟨d, hdDa, hwd⟩ := mem_lowerClosure.mp hwlow
        exact hDa_avoid d hdDa (hxw.trans hwd)
      · exact hw'S' x hxS' (hxw.trans hww')
  obtain ⟨w, hwU, _, hwF⟩ := hInd F hF Subset.rfl
  obtain ⟨x, hxF, hxw⟩ :=
    mem_upperClosure.mp ((@interior_subset P (wf P) (upperClosure F : Set P)) hwU)
  exact hwF x hxF hxw

/-- In a moderately meet-continuous preorder `P`, for every finite `F : Set P`,
`weakWayBelowSetIoi F`, `⋃ x ∈ F, Order.weakWayBelowIoi x`, and the `wf`-interior of
`upperClosure F` all coincide. -/
theorem cor_4_10_finite {P : Type*} [Preorder P] (hMMC : IsModeratelyMeetContinuous P)
    {F : Set P} (hF : F.Finite) :
    weakWayBelowSetIoi F = (⋃ x ∈ F, Order.weakWayBelowIoi x) ∧
      (⋃ x ∈ F, Order.weakWayBelowIoi x) = @interior P (wf P) (upperClosure F : Set P) := by
  have h1 : (⋃ x ∈ F, Order.weakWayBelowIoi x) ⊆ weakWayBelowSetIoi F := by
    intro y hy
    simp only [mem_iUnion, Order.mem_weakWayBelowIoi_iff, exists_prop] at hy
    obtain ⟨x, hxF, hxy⟩ := hy
    exact mem_weakWayBelowSetIoi_iff.mpr
      ((weakWayBelowSet_singleton_iff.mpr hxy).mono_left (singleton_subset_iff.mpr hxF))
  have h2 : weakWayBelowSetIoi F ⊆ @interior P (wf P) (upperClosure F : Set P) :=
    remark_4_3_part1_finite hF
  have h3 : @interior P (wf P) (upperClosure F : Set P) ⊆ ⋃ x ∈ F, Order.weakWayBelowIoi x :=
    lemma_4_9 hMMC hF
  exact ⟨Subset.antisymm (h2.trans h3) h1, Subset.antisymm (h1.trans h2) h3⟩

private lemma wwb_eq_wf_of_isModeratelyMeetContinuous {P : Type*} [Preorder P]
    (hMMC : IsModeratelyMeetContinuous P) :
    Topology.wwb P = wf P := by
  refine le_antisymm ?_ remark_4_3_part2
  rw [wf_def]
  refine le_generateFrom fun U hU ↦ ?_
  obtain ⟨F, hF, rfl⟩ := mem_wfBasis_iff.mp hU
  rw [(cor_4_10_finite hMMC hF).1]
  exact @isOpen_biUnion P P (Topology.wwb P) F Order.weakWayBelowIoi fun x _ ↦
    Topology.isOpen_weakWayBelowIoi_wwb x

private lemma hasWWBTopology_of_isModeratelyMeetContinuous {P : Type*} [Preorder P]
    (hMMC : IsModeratelyMeetContinuous P) :
    Topology.HasWWBTopology P := by
  have hWfBasis : @TopologicalSpace.IsTopologicalBasis P (wf P) (wfBasis P) :=
    (isModeratelyMeetContinuous_iff.mp hMMC).1
  refine @TopologicalSpace.IsTopologicalBasis.mk P (Topology.wwb P) (Topology.wwbBasis P) ?_ ?_ rfl
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ y ⟨hy₁, hy₂⟩
    have hB₁ : Order.weakWayBelowIoi x₁ ∈ wfBasis P :=
      mem_wfBasis_iff.mpr ⟨{x₁}, finite_singleton x₁, (weakWayBelowSetIoi_singleton x₁).symm⟩
    have hB₂ : Order.weakWayBelowIoi x₂ ∈ wfBasis P :=
      mem_wfBasis_iff.mpr ⟨{x₂}, finite_singleton x₂, (weakWayBelowSetIoi_singleton x₂).symm⟩
    obtain ⟨V, hV, hyV, hVsub⟩ :=
      (@TopologicalSpace.IsTopologicalBasis.exists_subset_inter P (wf P) (wfBasis P) hWfBasis)
        _ hB₁ _ hB₂ y ⟨hy₁, hy₂⟩
    obtain ⟨F, hF, rfl⟩ := mem_wfBasis_iff.mp hV
    rw [(cor_4_10_finite hMMC hF).1] at hyV
    simp only [mem_iUnion, exists_prop] at hyV
    obtain ⟨x₃, hx₃F, hy₃⟩ := hyV
    refine ⟨Order.weakWayBelowIoi x₃, Topology.mem_wwbBasis_iff.mpr ⟨x₃, rfl⟩, hy₃, ?_⟩
    have hsubV : Order.weakWayBelowIoi x₃ ⊆ weakWayBelowSetIoi F := by
      rw [(cor_4_10_finite hMMC hF).1]
      exact subset_biUnion_of_mem hx₃F
    exact hsubV.trans hVsub
  · refine Set.sUnion_eq_univ_iff.mpr fun y ↦ ?_
    obtain ⟨V, hV, hyV⟩ := Set.sUnion_eq_univ_iff.mp
      (@TopologicalSpace.IsTopologicalBasis.sUnion_eq P (wf P) (wfBasis P) hWfBasis) y
    obtain ⟨F, hF, rfl⟩ := mem_wfBasis_iff.mp hV
    rw [(cor_4_10_finite hMMC hF).1] at hyV
    simp only [mem_iUnion, exists_prop] at hyV
    obtain ⟨x, _, hyx⟩ := hyV
    exact ⟨Order.weakWayBelowIoi x, Topology.mem_wwbBasis_iff.mpr ⟨x, rfl⟩, hyx⟩

private lemma isExact_of_isModeratelyMeetContinuous {P : Type*} [Preorder P]
    (hQ : IsQuasiexact P) (hMMC : IsModeratelyMeetContinuous P) :
    Order.IsExact P := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨F, hF⟩ := (isQuasiexact_iff.mp hQ a).1
    have ha : a ∈ weakWayBelowSetIoi F := mem_weakWayBelowSetIoi_iff.mpr hF.2
    rw [(cor_4_10_finite hMMC hF.1).1] at ha
    simp only [mem_iUnion, Order.mem_weakWayBelowIoi_iff, exists_prop] at ha
    obtain ⟨x, _, hxa⟩ := ha
    exact ⟨x, hxa⟩
  · intro y₁ hy₁ y₂ hy₂
    have h₁ : ({y₁} : Set P) ∈ finWeakWayBelow a :=
      ⟨finite_singleton y₁, weakWayBelowSet_singleton_iff.mpr hy₁⟩
    have h₂ : ({y₂} : Set P) ∈ finWeakWayBelow a :=
      ⟨finite_singleton y₂, weakWayBelowSet_singleton_iff.mpr hy₂⟩
    obtain ⟨F, hF, hsub⟩ := (isQuasiexact_iff.mp hQ a).2.1 {y₁} h₁ {y₂} h₂
    have ha : a ∈ weakWayBelowSetIoi F := mem_weakWayBelowSetIoi_iff.mpr hF.2
    rw [(cor_4_10_finite hMMC hF.1).1] at ha
    simp only [mem_iUnion, Order.mem_weakWayBelowIoi_iff, exists_prop] at ha
    obtain ⟨x, hxF, hxa⟩ := ha
    obtain ⟨hx₁, hx₂⟩ := hsub hxF
    rw [upperClosure_singleton, UpperSet.coe_Ici, mem_Ici] at hx₁ hx₂
    exact ⟨x, hxa, hx₁, hx₂⟩
  · refine ⟨fun y hy ↦ Order.WeakWayBelow.le hy, fun u hu ↦ ?_⟩
    have hIci : u ∈ Set.Ici a := by
      rw [← (isQuasiexact_iff.mp hQ a).2.2]
      simp only [mem_iInter]
      intro F hF
      have ha : a ∈ weakWayBelowSetIoi F := mem_weakWayBelowSetIoi_iff.mpr hF.2
      rw [(cor_4_10_finite hMMC hF.1).1] at ha
      simp only [mem_iUnion, Order.mem_weakWayBelowIoi_iff, exists_prop] at ha
      obtain ⟨aF, haFF, haFa⟩ := ha
      exact mem_upperClosure.mpr ⟨aF, haFF, hu haFa⟩
    exact hIci

/-- **Topological Coincidence Theorem**: on any moderately meet-continuous quasiexact preorder
`P`, the wwb topology and wf topology coincide, admit their canonical bases, and are finer than
the Scott topology (`wf P ≤ Topology.scott P Set.univ`). -/
theorem thm_4_11 {P : Type*} [Preorder P] (hQ : IsQuasiexact P)
    (hMMC : IsModeratelyMeetContinuous P) :
    wf P ≤ Topology.scott P Set.univ ∧ Topology.wwb P = wf P ∧ Topology.HasWWBTopology P := by
  have : Order.IsExact P := isExact_of_isModeratelyMeetContinuous hQ hMMC
  exact ⟨lemma_4_4, wwb_eq_wf_of_isModeratelyMeetContinuous hMMC,
    hasWWBTopology_of_isModeratelyMeetContinuous hMMC⟩

/-- Every moderately meet-continuous quasiexact preorder `P` is exact and meet continuous. -/
theorem thm_4_12 {P : Type*} [Preorder P] (hQ : IsQuasiexact P)
    (hMMC : IsModeratelyMeetContinuous P) :
    Order.IsExact P ∧ Order.IsMeetContinuous P := by
  have : Order.IsExact P := isExact_of_isModeratelyMeetContinuous hQ hMMC
  refine ⟨‹Order.IsExact P›, Order.isMeetContinuous_iff.mpr fun x u D hDne hDdir hDlub hxu ↦ ?_⟩
  let S : Set P := Set.Iic x ∩ (lowerClosure D : Set P)
  have hcl_wf : x ∈ @closure P (wf P) S :=
    (isModeratelyMeetContinuous_iff.mp hMMC).2 hDne hDdir hDlub hxu
  have hcl_closed : IsClosed[wf P] (@closure P (Topology.scott P Set.univ) S) :=
    (@isOpen_compl_iff P _ (wf P)).mp
      (lemma_4_4 _ ((@isOpen_compl_iff P _ (Topology.scott P Set.univ)).mpr
        (@isClosed_closure P (Topology.scott P Set.univ) S)))
  exact (@closure_minimal P (wf P) S (@closure P (Topology.scott P Set.univ) S)
    (@subset_closure P (Topology.scott P Set.univ) S) hcl_closed) hcl_wf

/-- In a moderately meet-continuous quasiexact preorder `P`, the `wf`-interior of
`upperClosure F` for any subset `F : Set P` is contained in
`⋃ x ∈ F, Order.weakWayBelowIoi x`. -/
theorem lemma_4_9_of_isQuasiexact {P : Type*} [Preorder P] (hQ : IsQuasiexact P)
    (hMMC : IsModeratelyMeetContinuous P) (F : Set P) :
    @interior P (wf P) (upperClosure F : Set P) ⊆ ⋃ x ∈ F, Order.weakWayBelowIoi x := by
  have : Order.IsExact P := (thm_4_12 hQ hMMC).1
  let U : Set P := @interior P (wf P) (upperClosure F : Set P)
  have hUopen : IsOpen[wf P] U := @isOpen_interior P (wf P) (upperClosure F : Set P)
  intro y hyU
  let D : Set P := Order.weakWayBelowIio y
  have hDne : D.Nonempty := Order.IsExact.nonempty_weakWayBelow y
  have hDdir : DirectedOn (· ≤ ·) D := Order.IsExact.directedOn_weakWayBelow y
  have hDlub : IsLUB D y := Order.IsExact.isLUB_weakWayBelow y
  have hycl : y ∈ @closure P (wf P) (Set.Iic y ∩ (lowerClosure D : Set P)) :=
    (isModeratelyMeetContinuous_iff.mp hMMC).2 hDne hDdir hDlub le_rfl
  obtain ⟨z, hzU, _, hzlow⟩ :=
    (@mem_closure_iff P (wf P) y (Set.Iic y ∩ (lowerClosure D : Set P))).mp hycl U hUopen hyU
  obtain ⟨w, hwD, hzw⟩ := mem_lowerClosure.mp hzlow
  have hwy : Order.WeakWayBelow w y := Order.mem_weakWayBelowIio_iff.mp hwD
  obtain ⟨x, hxF, hxz⟩ :=
    mem_upperClosure.mp ((@interior_subset P (wf P) (upperClosure F : Set P)) hzU)
  exact mem_iUnion₂.mpr ⟨x, hxF, Order.mem_weakWayBelowIoi_iff.mpr (hwy.mono_left (hxz.trans hzw))⟩

/-- In a moderately meet-continuous quasiexact preorder `P`, for every subset `F : Set P`,
`weakWayBelowSetIoi F`, `⋃ x ∈ F, Order.weakWayBelowIoi x`, and the `wf`-interior of
`upperClosure F` all coincide. -/
theorem cor_4_10 {P : Type*} [Preorder P] (hQ : IsQuasiexact P)
    (hMMC : IsModeratelyMeetContinuous P) (F : Set P) :
    weakWayBelowSetIoi F = (⋃ x ∈ F, Order.weakWayBelowIoi x) ∧
      (⋃ x ∈ F, Order.weakWayBelowIoi x) = @interior P (wf P) (upperClosure F : Set P) := by
  have h1 : (⋃ x ∈ F, Order.weakWayBelowIoi x) ⊆ weakWayBelowSetIoi F := by
    intro y hy
    simp only [mem_iUnion, Order.mem_weakWayBelowIoi_iff, exists_prop] at hy
    obtain ⟨x, hxF, hxy⟩ := hy
    exact mem_weakWayBelowSetIoi_iff.mpr
      ((weakWayBelowSet_singleton_iff.mpr hxy).mono_left (singleton_subset_iff.mpr hxF))
  have h2 : weakWayBelowSetIoi F ⊆ @interior P (wf P) (upperClosure F : Set P) :=
    remark_4_3_part1 hQ F
  have h3 : @interior P (wf P) (upperClosure F : Set P) ⊆ ⋃ x ∈ F, Order.weakWayBelowIoi x :=
    lemma_4_9_of_isQuasiexact hQ hMMC F
  exact ⟨Subset.antisymm (h2.trans h3) h1, Subset.antisymm (h1.trans h2) h3⟩

/-- Every moderately meet-continuous quasiexact partial order `P` whose weak way-below relation is
weakly increasing is a continuous partial order (`Order.IsContinuousPreorder P`). -/
theorem cor_4_13 {P : Type*} [PartialOrder P]
    (hQ : IsQuasiexact P) (hMMC : IsModeratelyMeetContinuous P) [Order.IsWeaklyIncreasing P] :
    Order.IsContinuousPreorder P := by
  obtain ⟨hEx, hMC⟩ := thm_4_12 hQ hMMC
  have : Order.IsExact P := hEx
  refine Order.isContinuousPreorder_of_exact_weaklyIncreasing_scottClosure
    fun x D u hDne hDdir hDlub hxu ↦ ?_
  rw [Set.inter_comm]
  exact (Order.isMeetContinuous_iff.mp hMC) hDne hDdir hDlub hxu

/-- On any continuous preorder `P`, the wf topology `wf P` coincides with the Scott topology
`Topology.scott P Set.univ`. -/
theorem wf_eq_scott_of_isContinuousPreorder {P : Type*} [Preorder P]
    [Order.IsContinuousPreorder P] :
    wf P = Topology.scott P Set.univ := by
  have : Order.IsExact P := Order.IsExact.of_isContinuousPreorder
  refine le_antisymm lemma_4_4 ?_
  rw [← Topology.wwb_eq_scott_of_isContinuousPreorder, wf_def]
  refine le_generateFrom fun U hU ↦ ?_
  obtain ⟨F, _, rfl⟩ := mem_wfBasis_iff.mp hU
  have heq : weakWayBelowSetIoi F = ⋃ x ∈ F, Order.weakWayBelowIoi x := by
    ext y
    simp only [mem_weakWayBelowSetIoi_iff, mem_iUnion, Order.mem_weakWayBelowIoi_iff, exists_prop]
    refine ⟨fun hy ↦ ?_, fun ⟨x, hxF, hxy⟩ ↦
      (weakWayBelowSet_singleton_iff.mpr hxy).mono_left (singleton_subset_iff.mpr hxF)⟩
    obtain ⟨d, hd, hdy⟩ := hy (Order.IsExact.nonempty_weakWayBelow y)
      (Order.IsExact.directedOn_weakWayBelow y) y (mem_singleton y)
      (Order.IsExact.isLUB_weakWayBelow y)
    obtain ⟨x, hxF, hxd⟩ := mem_upperClosure.mp hdy
    exact ⟨x, hxF, hd.mono_left hxd⟩
  rw [heq]
  exact @isOpen_biUnion P P (Topology.wwb P) F Order.weakWayBelowIoi fun x _ ↦
    Topology.isOpen_weakWayBelowIoi_wwb x

/-- A partial order `P` is continuous (`Order.IsContinuousPreorder P`) if and only if it is
quasiexact, moderately meet continuous, and has weakly increasing weak way-below relation. -/
theorem isContinuousPreorder_iff_quasiexact_moderatelyMeetContinuous_weaklyIncreasing
    {P : Type*} [PartialOrder P] :
    Order.IsContinuousPreorder P ↔
      IsQuasiexact P ∧ IsModeratelyMeetContinuous P ∧ Order.IsWeaklyIncreasing P := by
  refine ⟨fun hC ↦ ?_, fun ⟨hQ, hMMC, hWI⟩ ↦ @cor_4_13 P _ hQ hMMC hWI⟩
  have hEx : Order.IsExact P := Order.IsExact.of_isContinuousPreorder
  have hQ : IsQuasiexact P := IsQuasiexact.of_isExact P
  have hWI : Order.IsWeaklyIncreasing P := Order.IsWeaklyIncreasing.of_isContinuousPreorder
  have hMC : Order.IsMeetContinuous P := Order.IsMeetContinuous.of_isContinuousPreorder
  refine ⟨hQ, isModeratelyMeetContinuous_iff.mpr
    ⟨lemma_4_2 hQ, fun x u D hDne hDdir hDlub hxu ↦ ?_⟩, hWI⟩
  rw [wf_eq_scott_of_isContinuousPreorder]
  exact (Order.isMeetContinuous_iff.mp hMC) hDne hDdir hDlub hxu

/-- Every moderately meet-continuous quasiexact dcpo `P` whose weak way-below relation is
weakly increasing is a weak domain (`Order.IsWeakDomain P`). -/
theorem isWeakDomain_of_quasiexact_moderatelyMeetContinuous_weaklyIncreasing
    {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    (hQ : IsQuasiexact P) (hMMC : IsModeratelyMeetContinuous P) [Order.IsWeaklyIncreasing P] :
    Order.IsWeakDomain P :=
  Order.isWeakDomain_iff.mpr
    ⟨‹Order.IsDirectedComplete P›, (thm_4_12 hQ hMMC).1, ‹Order.IsWeaklyIncreasing P›⟩

/-- Every moderately meet-continuous quasiexact dcpo `P` whose weak way-below relation is
weakly increasing is a continuous dcpo. -/
theorem cor_4_13_dcpo {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    (hQ : IsQuasiexact P) (hMMC : IsModeratelyMeetContinuous P) [Order.IsWeaklyIncreasing P] :
    Order.IsDirectedComplete P ∧ Order.IsContinuousPreorder P :=
  ⟨‹Order.IsDirectedComplete P›, cor_4_13 hQ hMMC⟩

/-- A partial order `P` is a continuous dcpo if and only if it is directed-complete, quasiexact,
moderately meet continuous, and has weakly increasing weak way-below relation. -/
theorem isContinuousDcpo_iff {P : Type*} [PartialOrder P] :
    (Order.IsDirectedComplete P ∧ Order.IsContinuousPreorder P) ↔
      (Order.IsDirectedComplete P ∧ IsQuasiexact P ∧ IsModeratelyMeetContinuous P ∧
        Order.IsWeaklyIncreasing P) :=
  and_congr_right fun _ ↦
    isContinuousPreorder_iff_quasiexact_moderatelyMeetContinuous_weaklyIncreasing

end ModerateMeetContinuity

section NonVacuityWitnesses

/-- The two-element Boolean lattice `Bool` is quasiexact. -/
theorem isQuasiexact_bool : IsQuasiexact Bool :=
  have : Order.IsExact Bool := Order.isExact_bool
  IsQuasiexact.of_isExact Bool

/-- The two-element Boolean lattice `Bool` admits the canonical `wfBasis Bool` topological
basis for `wf Bool`. -/
theorem hasWfTopology_bool : HasWfTopology Bool :=
  lemma_4_2 isQuasiexact_bool

/-- The two-element Boolean lattice `Bool` is moderately meet continuous. -/
theorem isModeratelyMeetContinuous_bool : IsModeratelyMeetContinuous Bool :=
  (isContinuousPreorder_iff_quasiexact_moderatelyMeetContinuous_weaklyIncreasing.mp
    inferInstance).2.1

/-- The two-element Boolean lattice `Bool` satisfies the finite upper-closure approximation
hypothesis of `prop_4_6`. -/
theorem prop_4_6_witness_bool :
    ∀ (H : Set Bool) (x : Bool), H.Nonempty → WeakWayBelowSet H {x} →
      ∃ F : Set Bool, F.Finite ∧ F ⊆ (upperClosure H : Set Bool) ∧ WeakWayBelowSet F {x} :=
  fun H _ _ hHwb ↦ ⟨H, Set.toFinite H, subset_upperClosure, hHwb⟩

/-- Every antichain in `Bool` is finite (non-vacuity witness for `prop_4_7`). -/
theorem prop_4_7_witness_bool :
    ∀ A : Set Bool, IsAntichain (· ≤ ·) A → A.Finite :=
  fun A _ ↦ Set.toFinite A

/-- Joint non-degenerate witness showing that `Bool` satisfies `Nontrivial`, directed
completeness, quasiexactness, moderate meet-continuity, weak increasingness, and continuity. -/
theorem joint_hypotheses_witness_bool :
    Nontrivial Bool ∧ Order.IsDirectedComplete Bool ∧ IsQuasiexact Bool ∧
      IsModeratelyMeetContinuous Bool ∧ Order.IsWeaklyIncreasing Bool ∧
      Order.IsContinuousPreorder Bool :=
  ⟨inferInstance, Order.isWeakDomain_bool.toIsDirectedComplete, isQuasiexact_bool,
    isModeratelyMeetContinuous_bool, Order.isWeaklyIncreasing_bool, inferInstance⟩

end NonVacuityWitnesses

end Papers.arxiv_2211_14707
