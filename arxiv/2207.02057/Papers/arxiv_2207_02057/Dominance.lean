module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Paul
   Youssef, "Online 2-stage Stable Matching", arXiv:2207.02057,
   https://arxiv.org/abs/2207.02057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02057.DifferenceGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Dominance property and reduction to regular instances

Formalizes Section 3.1.2 (`main.tex:323-354`), Section 3.2 (`main.tex:387-438`), and Property 1
(, `main.tex:272-274`) of E. Bampis, B. Escoffier, and P. Youssef,
*Online 2-stage Stable Matching* (`arXiv:2207.02057`):

* **Construction of `M'₂`** (`main.tex:391-396`): `combinedMatching`, taking edges of `M'₁` on
  Type II cycles of `G(M'₁, M₂)` and edges of `M₂` on paths, Type I cycles, and `M'₁ ∩ M₂`.
* **Lemma 3** (, `main.tex:402-411`): `divorcedMen_combinedMatching_subset`
  and `divorceCount_combinedMatching_le` (`|M'₁ \ M'₂| ≤ |M₁ \ M₂|`).
* **Lemma 4** (, `main.tex:414-438`): `isStage2Stable_combinedMatching`
  (`M'₂` is stable in stage 2) and `menDominates_combinedMatching` (`M'₂` men-dominates `M₂`).
* **Lemma 1** (`main.tex:327-352`): `dominance_of_regular_reduction` and
  `dominanceProperty_iff_regular` (the dominance property holds on all `2-A-SMP` instances iff it
  holds on regular instances, proved via the explicit three-case reduction).
* **Property 1** (, `main.tex:272-274`): `dominance_property` and its
  strengthened form `dominance_property_strong` (also certifying `MenDominates I.stage2 M'₂ M₂`).
-/

public section

namespace Papers.arxiv_2207_02057

open Cslib.Algorithms.Lean.StableMatching

/-! ### Construction of `M'₂` and Lemmas 3 & 4 (`main.tex:391-438`) -/

/-- Auxiliary map for the construction of `M'₂` (`main.tex:391-396`): each man `u` in a Type II
cycle of `G(M'₁, M₂)` keeps his `M'₁`-partner, and every other man takes his `M₂`-partner. -/
@[expose] def combinedFun {m n : ℕ} (I : CompleteInstance m n)
    (M'₁ M₂ : PartialMatching m n) (u : Fin m) : Option (Fin n) :=
  if u ∈ typeIIMen I M'₁ M₂ then M'₁ u else M₂ u

/-- `combinedFun` coincides with taking the man-preferred partner from `M'₁` and `M₂`. -/
theorem combinedFun_eq_best {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂)
    (u : Fin m) :
    combinedFun I.prefs M'₁ M₂ u =
      if I.stage2.propRank u (M'₁ u) ≤ I.stage2.propRank u (M₂ u) then M'₁ u else M₂ u := by
  unfold combinedFun
  cases h1 : M'₁ u with
  | none =>
    have hnot : u ∉ typeIIMen I.prefs M'₁ M₂ := by
      simp [mem_typeIIMen, h1]
    rw [ite_eq_right hnot]
    cases h2 : M₂ u with
    | none => simp
    | some w₂ =>
      have hlt : I.stage2.propRank u (some w₂) < I.stage2.propRank u none := by
        rw [I.stage2.propRank_some_lt_none_iff]
        exact I.prefs.mem_toIncomplete_propPref u w₂
      rw [ite_eq_right (not_le.2 hlt)]
  | some w₁ =>
    have h2some : (M₂ u).isSome := matched_man_persists I hM'₁ hM₂ (by simp [h1])
    obtain ⟨w₂, h2⟩ := Option.isSome_iff_exists.1 h2some
    rw [h2]
    rcases lt_trichotomy (I.prefs.menRank u w₁) (I.prefs.menRank u w₂) with hlt | heq | hgt
    · have hmem : u ∈ typeIIMen I.prefs M'₁ M₂ := mem_typeIIMen.2 ⟨w₁, w₂, h1, h2, hlt⟩
      have hle : I.stage2.propRank u (some w₁) ≤ I.stage2.propRank u (some w₂) := by
        rw [I.stage2_propRank_some, I.stage2_propRank_some]
        exact le_of_lt hlt
      rw [ite_eq_left hmem, ite_eq_left hle]
    · have hww : w₁ = w₂ := I.prefs.menRank_injective u heq
      subst hww
      split_ifs <;> rfl
    · have hnot : u ∉ typeIIMen I.prefs M'₁ M₂ := by
        intro hmem
        obtain ⟨w₁', w₂', h1', h2', hlt'⟩ := mem_typeIIMen.1 hmem
        have e1 : w₁ = w₁' := Option.some.inj (h1.symm.trans h1')
        have e2 : w₂ = w₂' := Option.some.inj (h2.symm.trans h2')
        exact lt_asymm hgt (e1 ▸ e2 ▸ hlt')
      have hnotle : ¬ I.stage2.propRank u (some w₁) ≤ I.stage2.propRank u (some w₂) := by
        rw [I.stage2_propRank_some, I.stage2_propRank_some]
        exact not_le.2 hgt
      rw [ite_eq_right hnot, ite_eq_right hnotle]

theorem combinedFun_injOn {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂) :
    ∀ u v w, combinedFun I.prefs M'₁ M₂ u = some w →
      combinedFun I.prefs M'₁ M₂ v = some w → u = v := by
  intro u v w hu hv
  have hM₂' := (I.isStage2Stable_iff M₂).1 hM₂
  have hdom₁ := ((I.prefs.isStable_restrict_iff M'₁).1 hM'₁).1
  have hnb₁ := ((I.prefs.isStable_restrict_iff M'₁).1 hM'₁).2
  unfold combinedFun at hu hv
  split_ifs at hu hv with h1 h2 h2
  · exact M'₁.inj hu hv
  · -- `u ∈ typeIIMen` with `M'₁ u = some w`, `v ∉ typeIIMen` with `M₂ v = some w`.
    obtain ⟨w₁, w₂, hM₁u, hM₂u, hlt⟩ := mem_typeIIMen.1 h1
    have hww₁ : w = w₁ := Option.some.inj (hu.symm.trans hM₁u)
    subst hww₁
    by_contra huv
    have hwW₁ : w ∈ I.W₁ := (hdom₁ u w hM₁u).2
    -- `w` must prefer `v = M₂⁻¹ w` to `u`, else `(u, w)` blocks `M₂`.
    have hw_pref : I.prefs.womenRank w v < I.prefs.womenRank w u := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.1 hnot) with heq | hltw
      · exact huv (I.prefs.womenRank_injective w heq)
      · refine hM₂'.2 u w ⟨?_, ?_⟩
        · rw [hM₂u, I.stage2_propRank_some, I.stage2_propRank_some]
          exact hlt
        · rw [M₂.eq_some_iff.2 hv, I.stage2_recvRank_some, I.stage2_recvRank_some]
          exact hltw
    -- Now `w ∈ typeIIWomen`, so `v` must be in `typeIIMen`!
    cases hM₁v : M'₁ v with
    | none =>
      exact hnb₁ v (Finset.mem_univ v) w hwW₁
        ⟨Or.inl hM₁v, Or.inr ⟨u, M'₁.eq_some_iff.2 hM₁u, hw_pref⟩⟩
    | some w' =>
      have hv_pref : I.prefs.menRank v w' < I.prefs.menRank v w := by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.1 hnot) with heq | hltv
        · exact huv (M'₁.inj hM₁u ((I.prefs.menRank_injective v heq) ▸ hM₁v))
        · exact hnb₁ v (Finset.mem_univ v) w hwW₁
            ⟨Or.inr ⟨w', hM₁v, hltv⟩, Or.inr ⟨u, M'₁.eq_some_iff.2 hM₁u, hw_pref⟩⟩
      exact h2 (mem_typeIIMen.2 ⟨w', w, hM₁v, hv, hv_pref⟩)
  · -- Symmetric case: swap `u` and `v`.
    obtain ⟨w₁, w₂, hM₁v, hM₂v, hlt⟩ := mem_typeIIMen.1 h2
    have hww₁ : w = w₁ := Option.some.inj (hv.symm.trans hM₁v)
    subst hww₁
    by_contra huv
    have hwW₁ : w ∈ I.W₁ := (hdom₁ v w hM₁v).2
    have hw_pref : I.prefs.womenRank w u < I.prefs.womenRank w v := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.1 hnot) with heq | hltw
      · exact huv (I.prefs.womenRank_injective w heq).symm
      · refine hM₂'.2 v w ⟨?_, ?_⟩
        · rw [hM₂v, I.stage2_propRank_some, I.stage2_propRank_some]
          exact hlt
        · rw [M₂.eq_some_iff.2 hu, I.stage2_recvRank_some, I.stage2_recvRank_some]
          exact hltw
    cases hM₁u : M'₁ u with
    | none =>
      exact hnb₁ u (Finset.mem_univ u) w hwW₁
        ⟨Or.inl hM₁u, Or.inr ⟨v, M'₁.eq_some_iff.2 hM₁v, hw_pref⟩⟩
    | some w' =>
      have hu_pref : I.prefs.menRank u w' < I.prefs.menRank u w := by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.1 hnot) with heq | hltu
        · exact huv (M'₁.inj ((I.prefs.menRank_injective u heq) ▸ hM₁u) hM₁v)
        · exact hnb₁ u (Finset.mem_univ u) w hwW₁
            ⟨Or.inr ⟨w', hM₁u, hltu⟩, Or.inr ⟨v, M'₁.eq_some_iff.2 hM₁v, hw_pref⟩⟩
      exact h1 (mem_typeIIMen.2 ⟨w', w, hM₁u, hu, hu_pref⟩)
  · exact M₂.inj hu hv

/-- Construction of `M'₂` from `M'₁ ∈ Δ₁` and `M₂ ∈ Δ₂` (`main.tex:391-396`): keep edges of
`M'₁ ∩ M₂`, take edges of `M₂` on paths and Type I cycles of `G(M'₁, M₂)`, and take edges of
`M'₁` on Type II cycles of `G(M'₁, M₂)`. -/
@[expose] def combinedMatching {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂) :
    PartialMatching m n :=
  PartialMatching.ofInjOn (combinedFun I.prefs M'₁ M₂) (combinedFun_injOn I hM'₁ hM₂)

theorem combinedMatching_apply {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂)
    (u : Fin m) :
    combinedMatching I hM'₁ hM₂ u = combinedFun I.prefs M'₁ M₂ u := rfl

theorem combinedMatching_mem {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂)
    (u : Fin m) :
    combinedMatching I hM'₁ hM₂ u = M'₁ u ∨ combinedMatching I hM'₁ hM₂ u = M₂ u := by
  change combinedFun I.prefs M'₁ M₂ u = M'₁ u ∨ combinedFun I.prefs M'₁ M₂ u = M₂ u
  unfold combinedFun
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `combinedMatching` matches the exact same men as `M₂`. -/
theorem matchedProposers_combinedMatching {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂) :
    PartialMatching.matchedProposers (combinedMatching I hM'₁ hM₂) =
      PartialMatching.matchedProposers M₂ := by
  ext u
  simp only [PartialMatching.mem_matchedProposers, combinedMatching_apply, combinedFun]
  split_ifs with hu
  · obtain ⟨w₁, w₂, h1, h2, -⟩ := mem_typeIIMen.1 hu
    simp [h1, h2]
  · rfl

/-- `combinedMatching` matches the exact same women as `M₂`. -/
theorem matchedReceivers_combinedMatching {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂) :
    PartialMatching.matchedReceivers (combinedMatching I hM'₁ hM₂) =
      PartialMatching.matchedReceivers M₂ := by
  have hsub : PartialMatching.matchedReceivers (combinedMatching I hM'₁ hM₂) ⊆
      PartialMatching.matchedReceivers M₂ := by
    intro w hw
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (PartialMatching.mem_matchedReceivers.1 hw)
    have hcu : combinedMatching I hM'₁ hM₂ u = some w :=
      (combinedMatching I hM'₁ hM₂).eq_some_iff.1 hu
    rw [combinedMatching_apply, combinedFun] at hcu
    split_ifs at hcu with huII
    · obtain ⟨w', u', h1, h2, -, -⟩ := typeII_step_man I hM'₁ hM₂ huII
      have hww' : w = w' := Option.some.inj (hcu.symm.trans h1)
      exact PartialMatching.mem_matchedReceivers.2 (by rw [hww', h2]; rfl)
    · exact PartialMatching.mem_matchedReceivers.2 (by rw [M₂.eq_some_iff.2 hcu]; rfl)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [PartialMatching.card_matchedReceivers, PartialMatching.card_matchedReceivers,
    matchedProposers_combinedMatching]

/-- On regular instances, `combinedMatching` is a perfect matching (`main.tex:398`). -/
theorem combinedMatching_isPerfect_of_regular {m n : ℕ} (I : TwoStageArrivalInstance m n)
    (hreg : I.IsRegular) {M'₁ M₂ : PartialMatching m n}
    (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂) :
    (∀ u : Fin m, (combinedMatching I hM'₁ hM₂ u).isSome) ∧
    (∀ w : Fin n, ((combinedMatching I hM'₁ hM₂).symm w).isSome) := by
  constructor
  · intro u
    have := congrArg (u ∈ ·) (matchedProposers_combinedMatching I hM'₁ hM₂)
    rw [PartialMatching.mem_matchedProposers, PartialMatching.mem_matchedProposers] at this
    exact this.mpr (I.prefs.isSome_of_isStable_of_le hM₂ (le_of_eq hreg.2.symm) u)
  · intro w
    have := congrArg (w ∈ ·) (matchedReceivers_combinedMatching I hM'₁ hM₂)
    rw [PartialMatching.mem_matchedReceivers, PartialMatching.mem_matchedReceivers] at this
    exact this.mpr (I.prefs.isSome_symm_of_isStable_of_le hM₂ (le_of_eq hreg.2) w)

/-- Explicit agreement with the difference-graph component rule (`main.tex:391-396`): on a regular
instance, `combinedMatching` agrees with `M'₁` on `M'₁ ∩ M₂` and on Type II cycles of
`G(M'₁, M₂)`, and agrees with `M₂` on paths and Type I cycles of `G(M'₁, M₂)`. -/
theorem combinedMatching_component_spec {m n : ℕ} (I : TwoStageArrivalInstance m n)
    (hreg : I.IsRegular) {M'₁ M₂ : PartialMatching m n}
    (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂) (u : Fin m) :
    (M'₁ u = M₂ u → combinedMatching I hM'₁ hM₂ u = M₂ u) ∧
    (IsCycleComponent ((differenceGraph M'₁ M₂).connectedComponentMk (Sum.inl u)) ∧
      IsTypeIIComponent I.prefs ((differenceGraph M'₁ M₂).connectedComponentMk (Sum.inl u)) →
      combinedMatching I hM'₁ hM₂ u = M'₁ u) ∧
    ((IsPathComponent ((differenceGraph M'₁ M₂).connectedComponentMk (Sum.inl u)) ∨
      (IsCycleComponent ((differenceGraph M'₁ M₂).connectedComponentMk (Sum.inl u)) ∧
        IsTypeIComponent I.prefs ((differenceGraph M'₁ M₂).connectedComponentMk (Sum.inl u)))) →
      combinedMatching I hM'₁ hM₂ u = M₂ u) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases combinedMatching_mem I hM'₁ hM₂ u with h1 | h2
    · exact h1.trans h
    · exact h2
  · have hu : u ∈ typeIIMen I.prefs M'₁ M₂ := (mem_typeIICycle_inl_iff I hreg hM'₁ hM₂ u).1 h
    simp [combinedMatching_apply, combinedFun, hu]
  · have hnot : u ∉ typeIIMen I.prefs M'₁ M₂ := by
      intro hu
      have hII := (mem_typeIICycle_inl_iff I hreg hM'₁ hM₂ u).2 hu
      rcases h with ⟨x, hxC, hxdeg⟩ | ⟨hcyc, hI⟩
      · have h2 := hII.1 x hxC
        omega
      · exact (differenceGraph_structure I hreg hM'₁ hM₂).1 _ hcyc |>.2 ⟨hI, hII.2⟩
    simp [combinedMatching_apply, combinedFun, hnot]

/-- `combinedMatching` men-dominates both `M'₁` and `M₂` in stage 2 (the latter is required in
Section 4.3, `main.tex:567`). -/
theorem propRank_combinedMatching {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂)
    (u : Fin m) :
    I.stage2.propRank u (combinedMatching I hM'₁ hM₂ u) =
      min (I.stage2.propRank u (M'₁ u)) (I.stage2.propRank u (M₂ u)) := by
  rw [combinedMatching_apply, combinedFun_eq_best I hM'₁ hM₂ u]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

/-- `M'₂ = combinedMatching` men-dominates `M₂` (`main.tex:567`). -/
theorem menDominates_combinedMatching {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂) :
    MenDominates I.stage2 (combinedMatching I hM'₁ hM₂) M₂ :=
  fun u => (propRank_combinedMatching I hM'₁ hM₂ u).trans_le (min_le_right _ _)

/-- **Lemma 3 (stronger inclusion, `main.tex:410`)**: every man who divorced between `M'₁` and
`M'₂` also divorced between `M₁` and `M₂`. -/
theorem divorcedMen_combinedMatching_subset {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M₁ M'₁ M₂ : PartialMatching m n}
    (hM₁ : I.IsStage1Stable M₁) (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂)
    (hdom : MenDominates I.stage1 M'₁ M₁) :
    divorcedMen M'₁ (combinedMatching I hM'₁ hM₂) ⊆ divorcedMen M₁ M₂ := by
  intro u hu
  obtain ⟨hM'₁_some, hne⟩ := mem_divorcedMen.1 hu
  obtain ⟨w'₁, hw'₁⟩ := Option.isSome_iff_exists.1 hM'₁_some
  -- Since `M'₂ u ≠ M'₁ u`, we have `u ∉ typeIIMen` and `M'₂ u = M₂ u`.
  have hnotII : u ∉ typeIIMen I.prefs M'₁ M₂ := by
    intro hII
    have heq : combinedMatching I hM'₁ hM₂ u = M'₁ u := by
      simp [combinedMatching_apply, combinedFun, hII]
    exact hne heq.symm
  have hM'₂_eq : combinedMatching I hM'₁ hM₂ u = M₂ u := by
    simp [combinedMatching_apply, combinedFun, hnotII]
  have hM₂_some : (M₂ u).isSome := matched_man_persists I hM'₁ hM₂ hM'₁_some
  obtain ⟨w₂, hw₂⟩ := Option.isSome_iff_exists.1 hM₂_some
  have hw_ne : w'₁ ≠ w₂ := fun heq => hne (by rw [hw'₁, hM'₂_eq, hw₂, heq])
  -- Since `u ∉ typeIIMen`, `u` strictly prefers `w₂ = M₂ u` to `w'₁ = M'₁ u`.
  have hu_pref : I.prefs.menRank u w₂ < I.prefs.menRank u w'₁ := by
    rcases lt_trichotomy (I.prefs.menRank u w₂) (I.prefs.menRank u w'₁) with hlt | heq | hgt
    · exact hlt
    · exact absurd (I.prefs.menRank_injective u heq).symm hw_ne
    · exact absurd (mem_typeIIMen.2 ⟨w'₁, w₂, hw'₁, hw₂, hgt⟩) hnotII
  -- By Rural Hospitals on stage 1, `u` is also matched in `M₁`.
  have hsame₁ := I.stage1.matchedProposers_eq_of_isStable hM'₁ hM₁
  have hM₁_some : (M₁ u).isSome := by
    have hEq := congrArg (u ∈ ·) hsame₁
    rw [PartialMatching.mem_matchedProposers, PartialMatching.mem_matchedProposers] at hEq
    exact hEq.mp hM'₁_some
  obtain ⟨w₁, hw₁⟩ := Option.isSome_iff_exists.1 hM₁_some
  -- Since `M'₁` men-dominates `M₁` in stage 1, `u` weakly prefers `w'₁` to `w₁` in stage 2.
  have hdom₂ := (menDominates_restrict_iff_toIncomplete I.prefs hM'₁ hM₁).1 hdom u
  rw [hw'₁, hw₁, I.prefs.toIncomplete_propRank_some, I.prefs.toIncomplete_propRank_some] at hdom₂
  have hu_pref₁ : I.prefs.menRank u w₂ < I.prefs.menRank u w₁ := lt_of_lt_of_le hu_pref hdom₂
  refine mem_divorcedMen.2 ⟨hM₁_some, fun heq => ?_⟩
  rw [hw₁, hw₂] at heq
  exact lt_irrefl _ ((Option.some.inj heq) ▸ hu_pref₁)

/-- **Lemma 3** (, `main.tex:402-404`): `|M'₁ \ M'₂| ≤ |M₁ \ M₂|`. -/
theorem divorceCount_combinedMatching_le {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M₁ M'₁ M₂ : PartialMatching m n}
    (hM₁ : I.IsStage1Stable M₁) (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂)
    (hdom : MenDominates I.stage1 M'₁ M₁) :
    divorceCount M'₁ (combinedMatching I hM'₁ hM₂) ≤ divorceCount M₁ M₂ := by
  rw [divorceCount_eq_card_divorcedMen, divorceCount_eq_card_divorcedMen]
  exact Finset.card_le_card (divorcedMen_combinedMatching_subset I hM₁ hM'₁ hM₂ hdom)

/-- **Lemma 4** (, `main.tex:414-438`): `M'₂ = combinedMatching` is a stable
matching in stage 2. -/
theorem isStage2Stable_combinedMatching {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂) :
    I.IsStage2Stable (combinedMatching I hM'₁ hM₂) := by
  rw [I.isStage2Stable_iff]
  have hM₂' := (I.isStage2Stable_iff M₂).1 hM₂
  have hdom₁ := ((I.prefs.isStable_restrict_iff M'₁).1 hM'₁).1
  refine ⟨I.prefs.isIndividuallyRational_toIncomplete _, fun u w ⟨hu_lt, hw_lt⟩ => ?_⟩
  rw [propRank_combinedMatching, lt_min_iff] at hu_lt
  cases hsym : (combinedMatching I hM'₁ hM₂).symm w with
  | none =>
    -- Since `combinedMatching` matches the same women as `M₂`, `M₂.symm w = none` too.
    have hM₂w : M₂.symm w = none := by
      have hEq := congrArg (w ∈ ·) (matchedReceivers_combinedMatching I hM'₁ hM₂)
      rw [PartialMatching.mem_matchedReceivers, PartialMatching.mem_matchedReceivers, hsym] at hEq
      exact Option.not_isSome_iff_eq_none.1 (by simp [← hEq])
    exact hM₂'.2 u w ⟨hu_lt.2, by rw [hM₂w]; rwa [hsym] at hw_lt⟩
  | some u' =>
    have hcu' : combinedMatching I hM'₁ hM₂ u' = some w :=
      (combinedMatching I hM'₁ hM₂).eq_some_iff.1 hsym
    rcases combinedMatching_mem I hM'₁ hM₂ u' with h1 | h2
    · -- `(u', w) ∈ M'₁`, so `w ∈ W₁` and `(u, w)` blocks `M'₁`.
      have hM'₁u' : M'₁ u' = some w := h1.symm.trans hcu'
      have hwW₁ : w ∈ I.W₁ := (hdom₁ u' w hM'₁u').2
      refine hM'₁.2 u w ⟨?_, ?_⟩
      · cases hM'₁u : M'₁ u with
        | none =>
          rw [I.stage1.propRank_some_lt_none_iff]
          exact (I.prefs.mem_restrict_propPref_iff u w).2 ⟨Finset.mem_univ u, hwW₁⟩
        | some w₁ =>
          rw [hM'₁u, I.stage2_propRank_some, I.stage2_propRank_some] at hu_lt
          rw [I.stage1_propRank_lt_iff hwW₁ (hdom₁ u w₁ hM'₁u).2]
          exact hu_lt.1
      · rw [hsym, I.stage2_recvRank_some, I.stage2_recvRank_some] at hw_lt
        rw [M'₁.eq_some_iff.2 hM'₁u', I.stage1_recvRank_lt_iff hwW₁]
        exact hw_lt
    · -- `(u', w) ∈ M₂`, so `(u, w)` blocks `M₂`.
      have hM₂u' : M₂ u' = some w := h2.symm.trans hcu'
      exact hM₂'.2 u w ⟨hu_lt.2, by rwa [M₂.eq_some_iff.2 hM₂u', ← hsym]⟩

/-- Woman-side monotonicity of `combinedMatching` (used for Section 4.1 university admissions,
`main.tex:468`): if a woman `w` has a different partner in `M'₂` than in `M'₁` (both matched),
then her `M'₂`-partner equals her `M₂`-partner and she strictly prefers her `M'₁`-partner to her
`M₂`-partner. -/
theorem combinedMatching_woman_divorce_pref {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M'₁ M₂ : PartialMatching m n} (hM'₁ : I.IsStage1Stable M'₁) (hM₂ : I.IsStage2Stable M₂)
    {w : Fin n} {u₁ u₂ : Fin m}
    (h1 : M'₁.symm w = some u₁) (h2 : (combinedMatching I hM'₁ hM₂).symm w = some u₂)
    (hne : u₁ ≠ u₂) :
    M₂.symm w = some u₂ ∧ I.prefs.womenRank w u₁ < I.prefs.womenRank w u₂ := by
  have hcu₂ : combinedMatching I hM'₁ hM₂ u₂ = some w :=
    (combinedMatching I hM'₁ hM₂).eq_some_iff.1 h2
  have hu₂_notII : u₂ ∉ typeIIMen I.prefs M'₁ M₂ := by
    intro hII
    have hM'₁u₂ : M'₁ u₂ = some w := by simpa [combinedMatching_apply, combinedFun, hII] using hcu₂
    exact hne (M'₁.inj (M'₁.eq_some_iff.1 h1) hM'₁u₂)
  have hM₂u₂ : M₂ u₂ = some w := by
    simpa [combinedMatching_apply, combinedFun, hu₂_notII] using hcu₂
  have hM₂w : M₂.symm w = some u₂ := M₂.eq_some_iff.2 hM₂u₂
  refine ⟨hM₂w, ?_⟩
  rcases lt_trichotomy (I.prefs.womenRank w u₁) (I.prefs.womenRank w u₂) with hlt | heq | hgt
  · exact hlt
  · exact absurd (I.prefs.womenRank_injective w heq) hne
  · -- If `w` preferred `u₂` to `u₁`, then `w ∈ typeIIWomen`, so `u₂ ∈ typeIIMen`, contradiction!
    have hwII : w ∈ typeIIWomen I.prefs M'₁ M₂ := mem_typeIIWomen.2 ⟨u₁, u₂, h1, hM₂w, hgt⟩
    have hadj : (differenceGraph M'₁ M₂).Adj (Sum.inr w) (Sum.inl u₂) := by
      rw [differenceGraph_adj_inr_inl, Finset.mem_symmDiff]
      right
      refine ⟨mem_matchingEdges.2 hM₂u₂, fun hmem => ?_⟩
      exact hne (M'₁.inj (M'₁.eq_some_iff.1 h1) (mem_matchingEdges.1 hmem))
    have hclosed := (typeII_closed_adj I hM'₁ hM₂ (Sum.inr w) (Sum.inl u₂) hadj).1
      (Or.inr ⟨w, rfl, hwII⟩)
    rcases hclosed with ⟨u, hu, huII⟩ | ⟨w', hw', _⟩
    · exact absurd ((Sum.inl.inj hu) ▸ huII) hu₂_notII
    · exact absurd hw' (by simp)

/-! ### Property 1: Dominance property (, `main.tex:272-274`) -/

/-- The Dominance Property predicate on a `2-A-SMP` instance (`main.tex:272-274`). -/
@[expose] def DominancePropertyFor {m n : ℕ} (I : TwoStageArrivalInstance m n) : Prop :=
  ∀ {M₁ M₂ M'₁ : PartialMatching m n},
    I.IsStage1Stable M₁ → I.IsStage2Stable M₂ → I.IsStage1Stable M'₁ →
    MenDominates I.stage1 M'₁ M₁ →
    ∃ M'₂ : PartialMatching m n, I.IsStage2Stable M'₂ ∧ divorceCount M'₁ M'₂ ≤ divorceCount M₁ M₂

/-- **Property 1 (Dominance property, strengthened form)**: for any `2-A-SMP` instance,
`(M₁, M₂) ∈ Δ₁ × Δ₂`, and `M'₁ ∈ Δ₁` men-dominating `M₁`, there exists `M'₂ ∈ Δ₂` such that
`|M'₁ \ M'₂| ≤ |M₁ \ M₂|` AND `M'₂` men-dominates `M₂` (`main.tex:272-274, 566-567`). -/
theorem dominance_property_strong {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M₁ M₂ M'₁ : PartialMatching m n}
    (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂) (hM'₁ : I.IsStage1Stable M'₁)
    (hdom : MenDominates I.stage1 M'₁ M₁) :
    ∃ M'₂ : PartialMatching m n,
      I.IsStage2Stable M'₂ ∧
      divorceCount M'₁ M'₂ ≤ divorceCount M₁ M₂ ∧
      MenDominates I.stage2 M'₂ M₂ :=
  ⟨combinedMatching I hM'₁ hM₂,
    isStage2Stable_combinedMatching I hM'₁ hM₂,
    divorceCount_combinedMatching_le I hM₁ hM'₁ hM₂ hdom,
    menDominates_combinedMatching I hM'₁ hM₂⟩

/-- **Property 1 (Dominance property, , `main.tex:272-274`)**:
for any `(M₁, M₂) ∈ Δ₁ × Δ₂` and any `M'₁ ∈ Δ₁` that men-dominates `M₁`, there exists `M'₂ ∈ Δ₂`
with `|M'₁ \ M'₂| ≤ |M₁ \ M₂|`. -/
theorem dominance_property {m n : ℕ} (I : TwoStageArrivalInstance m n) :
    DominancePropertyFor I :=
  fun hM₁ hM₂ hM'₁ hdom =>
    let ⟨M'₂, hst, hdiv, _⟩ := dominance_property_strong I hM₁ hM₂ hM'₁ hdom
    ⟨M'₂, hst, hdiv⟩

/-! ### Lemma 1: Constructive reduction to regular instances (`main.tex:327-352`) -/

/-- Concatenate two permutations `σ` on `Fin a` and `τ` on `Fin b` into a permutation on
`Fin (a + b)` placing every element of `Fin a` strictly before every element of `Fin b`. -/
private def appendPerm {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a + b)) :=
  (finSumFinEquiv (m := a) (n := b)).symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

private theorem appendPerm_symm_castAdd {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
    (x : Fin a) :
    (appendPerm σ τ).symm (Fin.castAdd b x) = Fin.castAdd b (σ.symm x) := by
  simp [appendPerm, finSumFinEquiv_symm_apply_castAdd]

private theorem appendPerm_symm_natAdd {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
    (y : Fin b) :
    (appendPerm σ τ).symm (Fin.natAdd a y) = Fin.natAdd a (τ.symm y) := by
  simp [appendPerm, finSumFinEquiv_symm_apply_natAdd]

private theorem appendPerm_symm_castAdd_lt_natAdd {a b : ℕ} (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin b)) (x : Fin a) (y : Fin b) :
    (appendPerm σ τ).symm (Fin.castAdd b x) < (appendPerm σ τ).symm (Fin.natAdd a y) := by
  rw [appendPerm_symm_castAdd, appendPerm_symm_natAdd, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  have := (σ.symm x).isLt
  omega

/-- Case `m < n` of the reduction to regular instances (`main.tex:331-347`): add `k = n - m` dummy
men `T` ranked after all original men by every woman, handling both `|U| < |W₁|` and
`|W₁| ≤ |U| < |W₂|` uniformly while preserving stage-1 and stage-2 stable matchings and divorce
counts identically. -/
private theorem reduction_of_lt {m n : ℕ} (I : TwoStageArrivalInstance m n) (hmn : m < n)
    (hreg : ∀ {m' n' : ℕ} (J : TwoStageArrivalInstance m' n'),
      J.IsRegular → DominancePropertyFor J) :
    DominancePropertyFor I := by
  classical
  let k := n - m
  have hk_pos : 0 < k := by omega
  have hmk : m + k = n := by omega
  -- `W'` is the set of `k` women unmatched in every stage-2 stable matching of `I`.
  let W' : Finset (Fin n) := Finset.univ \ PartialMatching.matchedReceivers I.prefs.menOptimal
  have hcardW' : W'.card = k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      PartialMatching.card_matchedReceivers,
      I.prefs.card_matchedProposers_of_isStable I.prefs.isStable_menOptimal,
      min_eq_left (le_of_lt hmn)]
  let eW' : Fin k ≃ W' := (Fintype.equivOfCardEq (by simp [hcardW'])).symm
  -- `W₀` is the set of stage-1 women unmatched in every stage-1 stable matching of `I`.
  let W₀ : Finset (Fin n) := I.W₁ \ PartialMatching.matchedReceivers I.stage1MenOptimal
  have hW₀_sub_W' : W₀ ⊆ W' := by
    intro w hw
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ w, fun hmem => ?_⟩
    have hnone₁ : I.stage1MenOptimal.symm w = none := by
      have hnot := (Finset.mem_sdiff.1 hw).2
      rwa [PartialMatching.mem_matchedReceivers, Option.not_isSome_iff_eq_none] at hnot
    have hnone₂ := unmatched_woman_persists I I.isStage1Stable_stage1MenOptimal
      I.prefs.isStable_menOptimal (Finset.mem_sdiff.1 hw).1 hnone₁
    rw [PartialMatching.mem_matchedReceivers, hnone₂] at hmem
    exact Bool.false_ne_true hmem
  -- Construct the regular instance `J : TwoStageArrivalInstance (m + k) n`.
  let dummyMenPref (i : Fin k) : Equiv.Perm (Fin n) :=
    Equiv.swap ⟨0, by omega⟩ (eW' i).1
  let womenPrefJ (w : Fin n) : Equiv.Perm (Fin (m + k)) :=
    appendPerm (I.prefs.womenPref w)
      (if hw : w ∈ W' then Equiv.swap ⟨0, hk_pos⟩ (eW'.symm ⟨w, hw⟩) else 1)
  let J : TwoStageArrivalInstance (m + k) n :=
    { prefs :=
        { menPref := fun u =>
            if hu : u.val < m then I.prefs.menPref ⟨u.val, hu⟩
            else dummyMenPref ⟨u.val - m, by omega⟩
          womenPref := womenPrefJ }
      W₁ := I.W₁ }
  have hJ_reg : J.IsRegular := ⟨by simpa using Finset.card_le_univ I.W₁, hmk.symm⟩
  -- Rank properties of `J`.
  have hJ_menRank_orig (u : Fin m) (w : Fin n) :
      J.prefs.menRank (Fin.castAdd k u) w = I.prefs.menRank u w := by
    rw [CompleteInstance.menRank_eq_iff]
    simpa [J, u.isLt] using I.prefs.menPref_menRank u w
  have hJ_menRank_dummy_top (i : Fin k) :
      J.prefs.menRank (Fin.natAdd m i) (eW' i).1 = ⟨0, by omega⟩ := by
    rw [CompleteInstance.menRank_eq_iff]
    simp [J, dummyMenPref]
  have hJ_womenRank_castAdd (w : Fin n) (u : Fin m) :
      J.prefs.womenRank w (Fin.castAdd k u) = Fin.castAdd k (I.prefs.womenRank w u) := by
    simp only [J, CompleteInstance.womenRank_mk, womenPrefJ, appendPerm_symm_castAdd]
    rfl
  have hJ_womenRank_orig_lt_dummy (w : Fin n) (u : Fin m) (i : Fin k) :
      J.prefs.womenRank w (Fin.castAdd k u) < J.prefs.womenRank w (Fin.natAdd m i) := by
    simpa [J, CompleteInstance.womenRank_mk, womenPrefJ] using
      appendPerm_symm_castAdd_lt_natAdd (I.prefs.womenPref w)
        (if hw : w ∈ W' then Equiv.swap ⟨0, hk_pos⟩ (eW'.symm ⟨w, hw⟩) else 1) u i
  have hJ_womenRank_dummy_top (i : Fin k) {j : Fin k} (hne : j ≠ i) :
      J.prefs.womenRank (eW' i).1 (Fin.natAdd m i) <
        J.prefs.womenRank (eW' i).1 (Fin.natAdd m j) := by
    have hiW' : (eW' i).1 ∈ W' := (eW' i).2
    have hsymm_eq : eW'.symm ⟨(eW' i).1, hiW'⟩ = i := eW'.symm_apply_apply i
    simp only [J, CompleteInstance.womenRank_mk, womenPrefJ, hiW', ↓reduceDIte, hsymm_eq,
      appendPerm_symm_natAdd, Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]
    rw [Equiv.symm_swap, Equiv.swap_apply_right]
    change 0 < (Equiv.swap (⟨0, hk_pos⟩ : Fin k) i j).val
    have h0 : (Equiv.swap (⟨0, hk_pos⟩ : Fin k) i j).val ≠ 0 := by
      intro hzero
      have hj0 : Equiv.swap (⟨0, hk_pos⟩ : Fin k) i j = ⟨0, hk_pos⟩ := Fin.ext hzero
      have heq := (Equiv.swap_apply_right (⟨0, hk_pos⟩ : Fin k) i).trans hj0.symm
      exact hne ((Equiv.swap (⟨0, hk_pos⟩ : Fin k) i).injective heq.symm)
    exact Nat.pos_of_ne_zero h0
  -- Helper: lift a stage-1 matching `M₁` of `I` by matching `t_i` to `w'_i` whenever `w'_i ∈ W₀`.
  let lift1 (M₁ : PartialMatching m n) (hM₁ : I.IsStage1Stable M₁) : PartialMatching (m + k) n :=
    PartialMatching.ofInjOn
      (fun u =>
        if hu : u.val < m then M₁ ⟨u.val, hu⟩
        else
          let i : Fin k := ⟨u.val - m, by omega⟩
          if (eW' i).1 ∈ W₀ then some (eW' i).1 else none)
      (fun u v w hu hv => by
        have hsame₁ :=
          I.stage1.matchedReceivers_eq_of_isStable hM₁ I.isStage1Stable_stage1MenOptimal
        by_cases hu' : u.val < m <;> by_cases hv' : v.val < m
        · simp only [hu', hv', ↓reduceDIte] at hu hv
          exact Fin.ext (by simpa using congrArg Fin.val (M₁.inj hu hv))
        · simp only [hu', hv', ↓reduceDIte] at hu hv
          split_ifs at hv with hmem
          have hEq := Option.some.inj hv
          have hwM₁ : w ∈ PartialMatching.matchedReceivers M₁ :=
            PartialMatching.mem_matchedReceivers.2 (by rw [M₁.eq_some_iff.2 hu]; rfl)
          rw [hsame₁] at hwM₁
          exact absurd (hEq ▸ hwM₁) (Finset.mem_sdiff.1 hmem).2
        · simp only [hu', hv', ↓reduceDIte] at hu hv
          split_ifs at hu with hmem
          have hEq := Option.some.inj hu
          have hwM₁ : w ∈ PartialMatching.matchedReceivers M₁ :=
            PartialMatching.mem_matchedReceivers.2 (by rw [M₁.eq_some_iff.2 hv]; rfl)
          rw [hsame₁] at hwM₁
          exact absurd (hEq ▸ hwM₁) (Finset.mem_sdiff.1 hmem).2
        · simp only [hu', hv', ↓reduceDIte] at hu hv
          split_ifs at hu hv with h1 h2
          have hEq : (eW' ⟨u.val - m, by omega⟩).1 = (eW' ⟨v.val - m, by omega⟩).1 :=
            (Option.some.inj hu).trans (Option.some.inj hv).symm
          have hi : (⟨u.val - m, by omega⟩ : Fin k) = ⟨v.val - m, by omega⟩ :=
            eW'.injective (Subtype.ext hEq)
          have hval : u.val - m = v.val - m := by simpa using congrArg Fin.val hi
          exact Fin.ext (by omega))
  have hlift1_stable (M₁ : PartialMatching m n) (hM₁ : I.IsStage1Stable M₁) :
      J.IsStage1Stable (lift1 M₁ hM₁) := by
    have hsame₁ := I.stage1.matchedReceivers_eq_of_isStable hM₁ I.isStage1Stable_stage1MenOptimal
    have ⟨hdom₁, hnb₁⟩ := (I.prefs.isStable_restrict_iff M₁).1 hM₁
    refine (J.prefs.isStable_restrict_iff (lift1 M₁ hM₁)).2 ⟨fun u w hw => ?_, fun u _ w hw ⟨hpu,
      hwu⟩ => ?_⟩
    · simp only [lift1, PartialMatching.ofInjOn_apply] at hw
      by_cases hu : u.val < m
      · simp only [hu, ↓reduceDIte] at hw
        exact ⟨Finset.mem_univ u, (hdom₁ _ _ hw).2⟩
      · simp only [hu, ↓reduceDIte] at hw
        split_ifs at hw with hmem
        exact ⟨Finset.mem_univ u, (Option.some.inj hw) ▸ (Finset.mem_sdiff.1 hmem).1⟩
    · -- Show `(u, w)` cannot block `lift1 M₁ hM₁`.
      by_cases hu : u.val < m
      · -- `u` is an original man `u₀ : Fin m`.
        let u₀ : Fin m := ⟨u.val, hu⟩
        have hu_eq : u = Fin.castAdd k u₀ := Fin.ext rfl
        have hpu' : M₁ u₀ = none ∨ ∃ w', M₁ u₀ = some w' ∧
          I.prefs.menRank u₀ w < I.prefs.menRank u₀ w' := by
          rcases hpu with hnone | ⟨w', hw', hlt⟩
          · exact Or.inl (by simpa [lift1, hu, u₀] using hnone)
          · have hw'₁ : M₁ u₀ = some w' := by simpa [lift1, hu, u₀] using hw'
            rw [hu_eq, hJ_menRank_orig, hJ_menRank_orig] at hlt
            exact Or.inr ⟨w', hw'₁, hlt⟩
        by_cases hw₀ : w ∈ W₀
        · -- `w ∈ W₀`, so `M₁.symm w = none`, hence `(u₀, w)` blocks `M₁`!
          have hM₁w : M₁.symm w = none := by
            have hnot : w ∉ PartialMatching.matchedReceivers M₁ := by
              rw [hsame₁]; exact (Finset.mem_sdiff.1 hw₀).2
            rwa [PartialMatching.mem_matchedReceivers, Option.not_isSome_iff_eq_none] at hnot
          exact hnb₁ u₀ (Finset.mem_univ u₀) w hw ⟨hpu', Or.inl hM₁w⟩
        · -- `w ∈ I.W₁ \ W₀`, so `w` is matched in `M₁` to some original man `u₁`.
          have hwM₁ : w ∈ PartialMatching.matchedReceivers M₁ := by
            rw [hsame₁]
            by_contra hnot
            exact hw₀ (Finset.mem_sdiff.2 ⟨hw, hnot⟩)
          obtain ⟨u₁, hu₁⟩ :=
            Option.isSome_iff_exists.1 (PartialMatching.mem_matchedReceivers.1 hwM₁)
          have hsym : (lift1 M₁ hM₁).symm w = some (Fin.castAdd k u₁) :=
            (lift1 M₁ hM₁).eq_some_iff.2 (by simp [lift1, u₁.isLt, M₁.eq_some_iff.1 hu₁])
          rw [hsym] at hwu
          rcases hwu with hnone | ⟨u', hu', hlt⟩
          · cases hnone
          · have hu'eq : u' = Fin.castAdd k u₁ := (Option.some.inj hu').symm
            rw [hu'eq, hu_eq, hJ_womenRank_castAdd, hJ_womenRank_castAdd, Fin.lt_def,
              Fin.val_castAdd, Fin.val_castAdd] at hlt
            exact hnb₁ u₀ (Finset.mem_univ u₀) w hw ⟨hpu', Or.inr ⟨u₁, hu₁, hlt⟩⟩
      · -- `u` is a dummy man `Fin.natAdd m i`.
        let i : Fin k := ⟨u.val - m, by omega⟩
        have hu_eq : u = Fin.natAdd m i := Fin.ext (by simp [i]; omega)
        by_cases hi₀ : (eW' i).1 ∈ W₀
        · -- `u` is matched to `(eW' i).1`, his rank-0 choice!
          have hmatch : lift1 M₁ hM₁ u = some (eW' i).1 := by
            simp [lift1, hu, i, hi₀]
          rcases hpu with hnone | ⟨w', hw', hlt⟩
          · simp [hmatch] at hnone
          · have hEq : w' = (eW' i).1 := Option.some.inj (hw'.symm.trans hmatch)
            rw [hEq, hu_eq, hJ_menRank_dummy_top] at hlt
            exact absurd hlt (Nat.not_lt_zero _)
        · -- `u` is unmatched, so `w ≠ (eW' i).1`. Check `w`'s partner in `lift1`.
          by_cases hw₀ : w ∈ W₀
          · have hwW' : w ∈ W' := hW₀_sub_W' hw₀
            let j : Fin k := eW'.symm ⟨w, hwW'⟩
            have hj_eq : (eW' j).1 = w := congrArg Subtype.val (eW'.apply_symm_apply ⟨w, hwW'⟩)
            have hne : i ≠ j := fun heq => hi₀ (heq ▸ hj_eq.symm ▸ hw₀)
            have hsym : (lift1 M₁ hM₁).symm w = some (Fin.natAdd m j) := by
              refine (lift1 M₁ hM₁).eq_some_iff.2 ?_
              have hnot : ¬ (Fin.natAdd m j).val < m := by simp
              have hsub : (⟨(Fin.natAdd m j).val - m, by omega⟩ : Fin k) = j := by
                ext; simp
              simp only [lift1, PartialMatching.ofInjOn_apply, hnot, ↓reduceDIte, hsub, hj_eq, hw₀,
                ↓reduceIte]
            rw [hsym] at hwu
            rcases hwu with hnone | ⟨u', hu', hlt⟩
            · cases hnone
            · have hu'eq : u' = Fin.natAdd m j := (Option.some.inj hu').symm
              rw [hu'eq, hu_eq, ← hj_eq] at hlt
              exact lt_asymm hlt (hJ_womenRank_dummy_top j hne)
          · have hwM₁ : w ∈ PartialMatching.matchedReceivers M₁ := by
              rw [hsame₁]
              by_contra hnot
              exact hw₀ (Finset.mem_sdiff.2 ⟨hw, hnot⟩)
            obtain ⟨u₁, hu₁⟩ :=
              Option.isSome_iff_exists.1 (PartialMatching.mem_matchedReceivers.1 hwM₁)
            have hsym : (lift1 M₁ hM₁).symm w = some (Fin.castAdd k u₁) :=
              (lift1 M₁ hM₁).eq_some_iff.2 (by simp [lift1, u₁.isLt, M₁.eq_some_iff.1 hu₁])
            rw [hsym] at hwu
            rcases hwu with hnone | ⟨u', hu', hlt⟩
            · cases hnone
            · have hu'eq : u' = Fin.castAdd k u₁ := (Option.some.inj hu').symm
              rw [hu'eq, hu_eq] at hlt
              exact lt_asymm hlt (hJ_womenRank_orig_lt_dummy w u₁ i)
  -- Helper: lift a stage-2 matching `M₂` of `I` by matching every `t_i` to `w'_i`.
  let lift2 (M₂ : PartialMatching m n) (hM₂ : I.IsStage2Stable M₂) : PartialMatching (m + k) n :=
    PartialMatching.ofInjOn
      (fun u => if hu : u.val < m then M₂ ⟨u.val, hu⟩ else some (eW' ⟨u.val - m, by omega⟩).1)
      (fun u v w hu hv => by
        have hsame₂ := I.prefs.matchedWomen_eq_of_isStable hM₂ I.prefs.isStable_menOptimal
        by_cases hu' : u.val < m <;> by_cases hv' : v.val < m
        · simp only [hu', hv', ↓reduceDIte] at hu hv
          exact Fin.ext (by simpa using congrArg Fin.val (M₂.inj hu hv))
        · simp only [hu', hv', ↓reduceDIte] at hu hv
          have hEq := Option.some.inj hv
          have hwM₂ : w ∈ PartialMatching.matchedReceivers M₂ :=
            PartialMatching.mem_matchedReceivers.2 (by rw [M₂.eq_some_iff.2 hu]; rfl)
          rw [hsame₂] at hwM₂
          exact absurd (hEq ▸ hwM₂) (Finset.mem_sdiff.1 (eW' ⟨v.val - m, by omega⟩).2).2
        · simp only [hu', hv', ↓reduceDIte] at hu hv
          have hEq := Option.some.inj hu
          have hwM₂ : w ∈ PartialMatching.matchedReceivers M₂ :=
            PartialMatching.mem_matchedReceivers.2 (by rw [M₂.eq_some_iff.2 hv]; rfl)
          rw [hsame₂] at hwM₂
          exact absurd (hEq ▸ hwM₂) (Finset.mem_sdiff.1 (eW' ⟨u.val - m, by omega⟩).2).2
        · simp only [hu', hv', ↓reduceDIte] at hu hv
          have hEq : (eW' ⟨u.val - m, by omega⟩).1 = (eW' ⟨v.val - m, by omega⟩).1 :=
            (Option.some.inj hu).trans (Option.some.inj hv).symm
          have hval : u.val - m = v.val - m := by
            simpa using congrArg Fin.val (eW'.injective (Subtype.ext hEq))
          exact Fin.ext (by omega))
  have hlift2_stable (M₂ : PartialMatching m n) (hM₂ : I.IsStage2Stable M₂) :
      J.IsStage2Stable (lift2 M₂ hM₂) := by
    have hsame₂ := I.prefs.matchedWomen_eq_of_isStable hM₂ I.prefs.isStable_menOptimal
    intro u w ⟨_, hpu, hwu⟩
    by_cases hu : u.val < m
    · let u₀ : Fin m := ⟨u.val, hu⟩
      have hu_eq : u = Fin.castAdd k u₀ := Fin.ext rfl
      have hpu' : M₂ u₀ = none ∨ ∃ w', M₂ u₀ = some w' ∧
        I.prefs.menRank u₀ w < I.prefs.menRank u₀ w' := by
        rcases hpu with hnone | ⟨w', hw', hlt⟩
        · exact Or.inl (by simpa [lift2, hu, u₀] using hnone)
        · have hw'₂ : M₂ u₀ = some w' := by simpa [lift2, hu, u₀] using hw'
          rw [hu_eq, hJ_menRank_orig, hJ_menRank_orig] at hlt
          exact Or.inr ⟨w', hw'₂, hlt⟩
      have hne₂ : M₂ u₀ ≠ some w := by
        intro heq
        rcases hpu' with hnone | ⟨w', hw', hlt⟩
        · simp [heq] at hnone
        · exact lt_irrefl _ ((Option.some.inj (hw'.symm.trans heq)) ▸ hlt)
      by_cases hwW' : w ∈ W'
      · have hM₂w : M₂.symm w = none := by
          have hnot : w ∉ PartialMatching.matchedReceivers M₂ := by
            rw [hsame₂]; exact (Finset.mem_sdiff.1 hwW').2
          rwa [PartialMatching.mem_matchedReceivers, Option.not_isSome_iff_eq_none] at hnot
        exact hM₂ u₀ w ⟨hne₂, hpu', Or.inl hM₂w⟩
      · have hwM₂ : w ∈ PartialMatching.matchedReceivers M₂ := by
          rw [hsame₂]
          by_contra hnot
          exact hwW' (Finset.mem_sdiff.2 ⟨Finset.mem_univ w, hnot⟩)
        obtain ⟨u₁, hu₁⟩ := Option.isSome_iff_exists.1 (PartialMatching.mem_matchedReceivers.1 hwM₂)
        have hsym : (lift2 M₂ hM₂).symm w = some (Fin.castAdd k u₁) :=
          (lift2 M₂ hM₂).eq_some_iff.2 (by simp [lift2, u₁.isLt, M₂.eq_some_iff.1 hu₁])
        rw [hsym] at hwu
        rcases hwu with hnone | ⟨u', hu', hlt⟩
        · cases hnone
        · have hu'eq : u' = Fin.castAdd k u₁ := (Option.some.inj hu').symm
          rw [hu'eq, hu_eq, hJ_womenRank_castAdd, hJ_womenRank_castAdd, Fin.lt_def,
            Fin.val_castAdd, Fin.val_castAdd] at hlt
          exact hM₂ u₀ w ⟨hne₂, hpu', Or.inr ⟨u₁, hu₁, hlt⟩⟩
    · -- Dummy man `u` has his rank-0 partner `(eW' i).1`!
      let i : Fin k := ⟨u.val - m, by omega⟩
      have hu_eq : u = Fin.natAdd m i := Fin.ext (by simp [i]; omega)
      have hmatch : lift2 M₂ hM₂ u = some (eW' i).1 := by simp [lift2, hu, i]
      rcases hpu with hnone | ⟨w', hw', hlt⟩
      · simp [hmatch] at hnone
      · have hEq : w' = (eW' i).1 := Option.some.inj (hw'.symm.trans hmatch)
        rw [hEq, hu_eq, hJ_menRank_dummy_top] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
  -- Helper: restrict any stage-2 stable matching `Mtilde` of `J` back to `I` and show it contains
  -- `(t_i, w'_i)`.
  let restrict2 (Mtilde : PartialMatching (m + k) n) : PartialMatching m n :=
    PartialMatching.ofInjOn (fun u => Mtilde (Fin.castAdd k u))
      (fun u v w hu hv => by
        have hEq := Mtilde.inj hu hv
        exact Fin.ext (by simpa using congrArg Fin.val hEq))
  have hrestrict2_stable (Mtilde : PartialMatching (m + k) n) (hMtilde : J.IsStage2Stable Mtilde) :
      I.IsStage2Stable (restrict2 Mtilde) ∧
        ∀ i : Fin k, Mtilde (Fin.natAdd m i) = some (eW' i).1 := by
    have hstI : I.IsStage2Stable (restrict2 Mtilde) := by
      intro u w ⟨hne, hpu, hwu⟩
      refine hMtilde (Fin.castAdd k u) w ⟨by simpa [restrict2] using hne, ?_, ?_⟩
      · rcases hpu with hnone | ⟨w', hw', hlt⟩
        · exact Or.inl (by simpa [restrict2] using hnone)
        · exact Or.inr ⟨w', by simpa [restrict2] using hw',
            by rwa [hJ_menRank_orig, hJ_menRank_orig]⟩
      · cases hsym : Mtilde.symm w with
        | none => exact Or.inl rfl
        | some u' =>
          by_cases hu' : u'.val < m
          · let u₁ : Fin m := ⟨u'.val, hu'⟩
            have hu'eq : u' = Fin.castAdd k u₁ := Fin.ext rfl
            have hsymR : (restrict2 Mtilde).symm w = some u₁ :=
              (restrict2 Mtilde).eq_some_iff.2 (by simpa [restrict2,
                ← hu'eq] using Mtilde.eq_some_iff.1 hsym)
            rw [hsymR] at hwu
            rcases hwu with hnone | ⟨u₂, hu₂, hlt⟩
            · cases hnone
            · have hEq : u₂ = u₁ := Option.some.inj hu₂.symm
              refine Or.inr ⟨u', rfl, ?_⟩
              rw [hu'eq, hJ_womenRank_castAdd, hJ_womenRank_castAdd, Fin.lt_def,
                Fin.val_castAdd, Fin.val_castAdd]
              exact hEq ▸ hlt
          · -- `w` is matched to a dummy man in `Mtilde`, so `w` strictly prefers original man `u`!
            let i : Fin k := ⟨u'.val - m, by omega⟩
            have hu'eq : u' = Fin.natAdd m i := Fin.ext (by simp [i]; omega)
            exact Or.inr ⟨u', rfl, hu'eq ▸ hJ_womenRank_orig_lt_dummy w u i⟩
    refine ⟨hstI, fun i => ?_⟩
    -- Every `w' ∈ W'` is unmatched in `restrict2 Mtilde`, so in `Mtilde` it must be matched to a
    -- dummy man.
    have hsame₂ := I.prefs.matchedWomen_eq_of_isStable hstI I.prefs.isStable_menOptimal
    have hMtilde_perf : ∀ w : Fin n, (Mtilde.symm w).isSome :=
      J.prefs.isSome_symm_of_isStable_of_le hMtilde (le_of_eq hmk.symm)
    obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.1 (hMtilde_perf (eW' i).1)
    have hu'_dummy : ¬ u'.val < m := by
      intro hlt
      let u₀ : Fin m := ⟨u'.val, hlt⟩
      have hR : restrict2 Mtilde u₀ = some (eW' i).1 := Mtilde.eq_some_iff.1 hu'
      have hmem : (eW' i).1 ∈ PartialMatching.matchedReceivers (restrict2 Mtilde) :=
        PartialMatching.mem_matchedReceivers.2 (by rw [(restrict2 Mtilde).eq_some_iff.2 hR]; rfl)
      rw [hsame₂] at hmem
      exact (Finset.mem_sdiff.1 (eW' i).2).2 hmem
    let j : Fin k := ⟨u'.val - m, by omega⟩
    have hu'eq : u' = Fin.natAdd m j := Fin.ext (by simp [j]; omega)
    by_cases hji : j = i
    · rw [← hji, ← hu'eq]
      exact Mtilde.eq_some_iff.1 (by simpa [hji] using hu')
    · exfalso
      have hne : Mtilde (Fin.natAdd m i) ≠ some (eW' i).1 := fun h =>
        hji (Fin.ext (by
          have := congrArg Fin.val (Mtilde.inj h (Mtilde.eq_some_iff.1 (hu'eq ▸ hu')))
          simp at this
          exact this.symm))
      refine hMtilde (Fin.natAdd m i) (eW' i).1 ⟨hne, ?_, ?_⟩
      · cases hmi : Mtilde (Fin.natAdd m i) with
        | none => exact Or.inl rfl
        | some w' =>
          have hwne : w' ≠ (eW' i).1 := fun heq => hne (hmi.trans (congrArg some heq))
          refine Or.inr ⟨w', rfl, ?_⟩
          rw [hJ_menRank_dummy_top]
          have hnz : (J.prefs.menRank (Fin.natAdd m i) w').val ≠ 0 := by
            intro hz
            have h0 : J.prefs.menRank (Fin.natAdd m i) w' = ⟨0, by omega⟩ := Fin.ext hz
            exact hwne (J.prefs.menRank_injective _ (h0.trans (hJ_menRank_dummy_top i).symm))
          exact Nat.pos_of_ne_zero hnz
      · exact Or.inr ⟨u', hu', hu'eq ▸ hJ_womenRank_dummy_top i hji⟩
  -- Divorce count identity: dummy men in `W₀` stay matched to the same `w'_i`, so never divorce.
  have hdiv_eq : ∀ (M₁ : PartialMatching m n) (hM₁ : I.IsStage1Stable M₁)
      (Mtilde₂ : PartialMatching (m + k) n) (hMtilde₂ : ∀ i : Fin k, Mtilde₂ (Fin.natAdd m i) =
        some (eW' i).1),
      divorceCount (lift1 M₁ hM₁) Mtilde₂ = divorceCount M₁ (restrict2 Mtilde₂) := by
    intro M₁ hM₁ Mtilde₂ hMtilde₂
    rw [divorceCount_eq_card_divorcedMen, divorceCount_eq_card_divorcedMen]
    refine Finset.card_bij (fun u hu => ⟨u.val, by
      have ⟨hsome, hne⟩ := mem_divorcedMen.1 hu
      by_contra hge
      let i : Fin k := ⟨u.val - m, by omega⟩
      have hu_eq : u = Fin.natAdd m i := Fin.ext (by simp [i]; omega)
      simp only [lift1, PartialMatching.ofInjOn_apply, hge, ↓reduceDIte] at hsome hne
      split_ifs at hsome hne with hmem
      · exact hne (by simpa [i, ← hu_eq] using (hMtilde₂ i).symm)
      · simp at hsome⟩)
      (fun u hu => by
        have ⟨hsome, hne⟩ := mem_divorcedMen.1 hu
        have hlt : u.val < m := by
          by_contra hge
          let i : Fin k := ⟨u.val - m, by omega⟩
          have hu_eq : u = Fin.natAdd m i := Fin.ext (by simp [i]; omega)
          simp only [lift1, PartialMatching.ofInjOn_apply, hge, ↓reduceDIte] at hsome hne
          split_ifs at hsome hne with hmem
          · exact hne (by simpa [i, ← hu_eq] using (hMtilde₂ i).symm)
          · simp at hsome
        simp only [mem_divorcedMen, restrict2, PartialMatching.ofInjOn_apply]
        have hu_eq : Fin.castAdd k ⟨u.val, hlt⟩ = u := Fin.ext rfl
        rw [hu_eq]
        exact ⟨by simpa [lift1, hlt] using hsome, by simpa [lift1, hlt] using hne⟩)
      (fun u₁ _ u₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
      (fun u₀ hu₀ => by
        refine ⟨Fin.castAdd k u₀, ?_, Fin.ext rfl⟩
        have ⟨hsome, hne⟩ := mem_divorcedMen.1 hu₀
        simp only [mem_divorcedMen, lift1, PartialMatching.ofInjOn_apply]
        simpa [restrict2] using ⟨hsome, hne⟩)
  -- Apply `hreg J hJ_reg` to conclude `DominancePropertyFor I`.
  intro M₁ M₂ M'₁ hM₁ hM₂ hM'₁ hmenDom
  have hJ_dom : MenDominates J.stage1 (lift1 M'₁ hM'₁) (lift1 M₁ hM₁) := by
    change MenDominates (J.prefs.restrict Finset.univ J.W₁) (lift1 M'₁ hM'₁) (lift1 M₁ hM₁)
    rw [menDominates_restrict_iff_toIncomplete J.prefs (hlift1_stable M'₁ hM'₁)
      (hlift1_stable M₁ hM₁)]
    have hdomI := (menDominates_restrict_iff_toIncomplete I.prefs hM'₁ hM₁).1 hmenDom
    intro u
    by_cases hu : u.val < m
    · let u₀ : Fin m := ⟨u.val, hu⟩
      have hu_eq : u = Fin.castAdd k u₀ := Fin.ext rfl
      have h1 : lift1 M'₁ hM'₁ u = M'₁ u₀ := by simp [lift1, hu, u₀]
      have h2 : lift1 M₁ hM₁ u = M₁ u₀ := by simp [lift1, hu, u₀]
      rw [h1, h2]
      have hle := hdomI u₀
      cases hM'₁u : M'₁ u₀ with
      | none =>
        cases hM₁u : M₁ u₀ with
        | none => exact le_rfl
        | some w =>
          rw [hM'₁u, hM₁u, I.prefs.toIncomplete_propRank_none,
            I.prefs.toIncomplete_propRank_some] at hle
          exact absurd hle (not_le.2 (I.prefs.menRank u₀ w).isLt)
      | some w' =>
        cases hM₁u : M₁ u₀ with
        | none => exact J.prefs.toIncomplete.propRank_le_propRank_none u _
        | some w =>
          rw [hM'₁u, hM₁u, I.prefs.toIncomplete_propRank_some,
            I.prefs.toIncomplete_propRank_some] at hle
          rw [J.prefs.toIncomplete_propRank_some, J.prefs.toIncomplete_propRank_some,
            hu_eq, hJ_menRank_orig, hJ_menRank_orig]
          exact hle
    · -- Dummy men have the identical partner in `lift1 M'₁` and `lift1 M₁`.
      have hEq : lift1 M'₁ hM'₁ u = lift1 M₁ hM₁ u := by simp [lift1, hu]
      rw [hEq]
  obtain ⟨Mtilde'₂, hMtilde'₂_st, hMtilde'₂_div⟩ := hreg J hJ_reg
    (hlift1_stable M₁ hM₁) (hlift2_stable M₂ hM₂) (hlift1_stable M'₁ hM'₁) hJ_dom
  obtain ⟨hR_st, hR_dummy⟩ := hrestrict2_stable Mtilde'₂ hMtilde'₂_st
  refine ⟨restrict2 Mtilde'₂, hR_st, ?_⟩
  have hL2_dummy : ∀ i : Fin k, lift2 M₂ hM₂ (Fin.natAdd m i) = some (eW' i).1 := fun i => by
    simp [lift2]
  have hR_L2 : restrict2 (lift2 M₂ hM₂) = M₂ :=
    PEquiv.ext fun u => by simp [restrict2, lift2]
  rw [hdiv_eq M'₁ hM'₁ Mtilde'₂ hR_dummy, hdiv_eq M₁ hM₁ (lift2 M₂ hM₂) hL2_dummy,
    hR_L2] at hMtilde'₂_div
  exact hMtilde'₂_div

/-- Case `n < m` of the reduction to regular instances (`main.tex:351`): add `k = m - n` dummy
women `W'` at stage 2 ranked after all original women by every man, with each unmatched man `u'_i`
ranking `w'_i` first among `W'` and `w'_i` ranking `u'_i` first overall. -/
private theorem reduction_of_gt {m n : ℕ} (I : TwoStageArrivalInstance m n) (hnm : n < m)
    (hreg : ∀ {m' n' : ℕ} (J : TwoStageArrivalInstance m' n'),
      J.IsRegular → DominancePropertyFor J) :
    DominancePropertyFor I := by
  classical
  let k := m - n
  have hk_pos : 0 < k := by omega
  have hnk : n + k = m := by omega
  let U' : Finset (Fin m) := Finset.univ \ PartialMatching.matchedProposers I.prefs.menOptimal
  have hcardU' : U'.card = k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      I.prefs.card_matchedProposers_of_isStable I.prefs.isStable_menOptimal,
      min_eq_right (le_of_lt hnm)]
  let eU' : Fin k ≃ U' := (Fintype.equivOfCardEq (by simp [hcardU'])).symm
  -- Every man in `U'` is unmatched in every stage-1 stable matching (by Property 2!).
  have hU'_unmatched1 : ∀ M₁, I.IsStage1Stable M₁ → ∀ u ∈ U', M₁ u = none := by
    intro M₁ hM₁ u hu
    by_contra hne
    have h2 := matched_man_persists I hM₁ I.prefs.isStable_menOptimal
      (Option.isSome_iff_ne_none.2 hne)
    exact (Finset.mem_sdiff.1 hu).2 (PartialMatching.mem_matchedProposers.2 h2)
  -- Construct regular `J : TwoStageArrivalInstance m (n + k)`.
  let dummyWomenPref (i : Fin k) : Equiv.Perm (Fin m) :=
    Equiv.swap ⟨0, by omega⟩ (eU' i).1
  let menPrefJ (u : Fin m) : Equiv.Perm (Fin (n + k)) :=
    appendPerm (I.prefs.menPref u)
      (if hu : u ∈ U' then Equiv.swap ⟨0, hk_pos⟩ (eU'.symm ⟨u, hu⟩) else 1)
  let J : TwoStageArrivalInstance m (n + k) :=
    { prefs :=
        { menPref := menPrefJ
          womenPref := fun w =>
            if hw : w.val < n then I.prefs.womenPref ⟨w.val, hw⟩
            else dummyWomenPref ⟨w.val - n, by omega⟩ }
      W₁ := I.W₁.map (Fin.castAddEmb k) }
  have hJ_reg : J.IsRegular := ⟨by simpa using Finset.card_le_univ J.W₁, hnk⟩
  have hJ_womenRank_orig (w : Fin n) (u : Fin m) :
      J.prefs.womenRank (Fin.castAdd k w) u = I.prefs.womenRank w u := by
    rw [CompleteInstance.womenRank_eq_iff]
    simpa [J, w.isLt] using I.prefs.womenPref_womenRank w u
  have hJ_womenRank_dummy_top (i : Fin k) :
      J.prefs.womenRank (Fin.natAdd n i) (eU' i).1 = ⟨0, by omega⟩ := by
    rw [CompleteInstance.womenRank_eq_iff]
    simp [J, dummyWomenPref]
  have hJ_menRank_castAdd (u : Fin m) (w : Fin n) :
      J.prefs.menRank u (Fin.castAdd k w) = Fin.castAdd k (I.prefs.menRank u w) := by
    simp only [J, CompleteInstance.menRank_mk, menPrefJ, appendPerm_symm_castAdd]
    rfl
  have hJ_menRank_orig_lt_dummy (u : Fin m) (w : Fin n) (i : Fin k) :
      J.prefs.menRank u (Fin.castAdd k w) < J.prefs.menRank u (Fin.natAdd n i) := by
    simpa [J, CompleteInstance.menRank_mk, menPrefJ] using
      appendPerm_symm_castAdd_lt_natAdd (I.prefs.menPref u)
        (if hu : u ∈ U' then Equiv.swap ⟨0, hk_pos⟩ (eU'.symm ⟨u, hu⟩) else 1) w i
  have hJ_menRank_dummy_top (i : Fin k) {j : Fin k} (hne : j ≠ i) :
      J.prefs.menRank (eU' i).1 (Fin.natAdd n i) <
        J.prefs.menRank (eU' i).1 (Fin.natAdd n j) := by
    have hiU' : (eU' i).1 ∈ U' := (eU' i).2
    have hsymm_eq : eU'.symm ⟨(eU' i).1, hiU'⟩ = i := eU'.symm_apply_apply i
    simp only [J, CompleteInstance.menRank_mk, menPrefJ, hiU', ↓reduceDIte, hsymm_eq,
      appendPerm_symm_natAdd, Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]
    rw [Equiv.symm_swap, Equiv.swap_apply_right]
    change 0 < (Equiv.swap (⟨0, hk_pos⟩ : Fin k) i j).val
    have h0 : (Equiv.swap (⟨0, hk_pos⟩ : Fin k) i j).val ≠ 0 := by
      intro hzero
      have hj0 : Equiv.swap (⟨0, hk_pos⟩ : Fin k) i j = ⟨0, hk_pos⟩ := Fin.ext hzero
      have heq := (Equiv.swap_apply_right (⟨0, hk_pos⟩ : Fin k) i).trans hj0.symm
      exact hne ((Equiv.swap (⟨0, hk_pos⟩ : Fin k) i).injective heq.symm)
    exact Nat.pos_of_ne_zero h0
  -- Lift stage-1 matching `M₁` via `castWomen` (leaving dummy women unmatched).
  let lift1 (M₁ : PartialMatching m n) : PartialMatching m (n + k) :=
    castWomen (Nat.le_add_right n k) M₁
  have hlift1_stable (M₁ : PartialMatching m n) (hM₁ : I.IsStage1Stable M₁) :
      J.IsStage1Stable (lift1 M₁) := by
    have ⟨hdom₁, hnb₁⟩ := (I.prefs.isStable_restrict_iff M₁).1 hM₁
    refine (J.prefs.isStable_restrict_iff (lift1 M₁)).2
      ⟨fun u w hw => ?_, fun u _ w hw ⟨hpu, hwu⟩ => ?_⟩
    · simp only [lift1, castWomen_apply, Option.map_eq_some_iff] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      exact ⟨Finset.mem_univ u, Finset.mem_map.2 ⟨w₀, (hdom₁ u w₀ hw₀).2, rfl⟩⟩
    · obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_map.1 hw
      refine hnb₁ u (Finset.mem_univ u) w₀ hw₀ ⟨?_, ?_⟩
      · rcases hpu with hnone | ⟨w', hw', hlt⟩
        · exact Or.inl (by simpa [lift1, castWomen_apply] using hnone)
        · simp only [lift1, castWomen_apply, Option.map_eq_some_iff] at hw'
          obtain ⟨w₁, hw₁, rfl⟩ := hw'
          change J.prefs.menRank u (Fin.castAdd k w₀) < J.prefs.menRank u (Fin.castAdd k w₁) at hlt
          rw [hJ_menRank_castAdd, hJ_menRank_castAdd, Fin.lt_def, Fin.val_castAdd,
            Fin.val_castAdd] at hlt
          exact Or.inr ⟨w₁, hw₁, hlt⟩
      · change (castWomen (Nat.le_add_right n k) M₁).symm (w₀.castLE (Nat.le_add_right n k)) =
        none ∨
          ∃ u', (castWomen (Nat.le_add_right n k) M₁).symm (w₀.castLE (Nat.le_add_right n k)) =
            some u' ∧
            J.prefs.womenRank (Fin.castAdd k w₀) u < J.prefs.womenRank (Fin.castAdd k w₀) u' at hwu
        rw [castWomen_symm_castLE] at hwu
        rcases hwu with hnone | ⟨u', hu', hlt⟩
        · exact Or.inl hnone
        · rw [hJ_womenRank_orig, hJ_womenRank_orig] at hlt
          exact Or.inr ⟨u', hu', hlt⟩
  -- Lift stage-2 matching `M₂` by adding `(u'_i, w'_i)` for `u'_i ∈ U'`.
  let lift2 (M₂ : PartialMatching m n) (hM₂ : I.IsStage2Stable M₂) : PartialMatching m (n + k) :=
    PartialMatching.ofInjOn
      (fun u =>
        if hu : u ∈ U' then some (Fin.natAdd n (eU'.symm ⟨u, hu⟩))
        else (M₂ u).map (Fin.castAdd k))
      (fun u v w hu hv => by
        by_cases hu' : u ∈ U' <;> by_cases hv' : v ∈ U'
        · simp only [hu', hv', ↓reduceDIte, Option.some.injEq] at hu hv
          have hEq := hu.trans hv.symm
          have hi : eU'.symm ⟨u, hu'⟩ = eU'.symm ⟨v, hv'⟩ :=
            Fin.ext (by simpa using congrArg Fin.val hEq)
          exact congrArg Subtype.val (eU'.symm.injective hi)
        · simp only [hu', hv', ↓reduceDIte, Option.map_eq_some_iff] at hu hv
          obtain ⟨w₀, -, hw₀⟩ := hv
          have := congrArg Fin.val ((Option.some.inj hu).trans hw₀.symm)
          simp at this
          have := w₀.isLt
          omega
        · simp only [hu', hv', ↓reduceDIte, Option.map_eq_some_iff] at hu hv
          obtain ⟨w₀, -, hw₀⟩ := hu
          have := congrArg Fin.val ((Option.some.inj hv).trans hw₀.symm)
          simp at this
          have := w₀.isLt
          omega
        · simp only [hu', hv', ↓reduceDIte, Option.map_eq_some_iff] at hu hv
          obtain ⟨w₁, h1, hw₁⟩ := hu
          obtain ⟨w₂, h2, hw₂⟩ := hv
          have h12 : w₁ = w₂ := Fin.ext (by simpa using congrArg Fin.val (hw₁.trans hw₂.symm))
          exact M₂.inj h1 (h12 ▸ h2))
  have hlift2_stable (M₂ : PartialMatching m n) (hM₂ : I.IsStage2Stable M₂) :
      J.IsStage2Stable (lift2 M₂ hM₂) := by
    have hsame₂ := I.prefs.matchedMen_eq_of_isStable hM₂ I.prefs.isStable_menOptimal
    intro u w ⟨_, hpu, hwu⟩
    by_cases hw : w.val < n
    · let w₀ : Fin n := ⟨w.val, hw⟩
      have hw_eq : w = Fin.castAdd k w₀ := Fin.ext rfl
      -- `w₀` is matched in `M₂` to some `u₁ ∉ U'`.
      have hwM₂ : (M₂.symm w₀).isSome := I.prefs.isSome_symm_of_isStable_of_le hM₂ (le_of_lt hnm) w₀
      obtain ⟨u₁, hu₁⟩ := Option.isSome_iff_exists.1 hwM₂
      have hu₁_notU' : u₁ ∉ U' := by
        intro hmem
        have hM₂u₁ : u₁ ∈ PartialMatching.matchedProposers M₂ :=
          PartialMatching.mem_matchedProposers.2 (by rw [M₂.eq_some_iff.1 hu₁]; rfl)
        rw [hsame₂] at hM₂u₁
        exact (Finset.mem_sdiff.1 hmem).2 hM₂u₁
      have hsym : (lift2 M₂ hM₂).symm w = some u₁ :=
        (lift2 M₂ hM₂).eq_some_iff.2 (by
          simp [lift2, hu₁_notU', M₂.eq_some_iff.1 hu₁, hw_eq])
      rw [hsym] at hwu
      rcases hwu with hnone | ⟨u', hu', hlt⟩
      · cases hnone
      · have hu'eq : u' = u₁ := (Option.some.inj hu').symm
        rw [hu'eq, hw_eq, hJ_womenRank_orig, hJ_womenRank_orig] at hlt
        by_cases huU' : u ∈ U'
        · -- `u ∈ U'` is unmatched in `M₂`, so `(u, w₀)` blocks `M₂`!
          have hM₂u : M₂ u = none := by
            have hnot : u ∉ PartialMatching.matchedProposers M₂ := by
              rw [hsame₂]; exact (Finset.mem_sdiff.1 huU').2
            rwa [PartialMatching.mem_matchedProposers, Option.not_isSome_iff_eq_none] at hnot
          exact hM₂ u w₀ ⟨by simp [hM₂u], Or.inl hM₂u, Or.inr ⟨u₁, hu₁, hlt⟩⟩
        · -- `u ∉ U'` has the same partner in `M₂` as in `lift2 M₂`.
          have hpu' : M₂ u = none ∨ ∃ w', M₂ u = some w' ∧
            I.prefs.menRank u w₀ < I.prefs.menRank u w' := by
            rcases hpu with hnone | ⟨w', hw', hlt'⟩
            · exact Or.inl (by simpa [lift2, huU'] using hnone)
            · simp only [lift2, PartialMatching.ofInjOn_apply, huU', ↓reduceDIte,
                Option.map_eq_some_iff] at hw'
              obtain ⟨w₁, hw₁, rfl⟩ := hw'
              rw [hw_eq, hJ_menRank_castAdd, hJ_menRank_castAdd, Fin.lt_def, Fin.val_castAdd,
                Fin.val_castAdd] at hlt'
              exact Or.inr ⟨w₁, hw₁, hlt'⟩
          have hne₂ : M₂ u ≠ some w₀ := by
            intro heq
            have : u = u₁ := M₂.inj heq (M₂.eq_some_iff.1 hu₁)
            exact lt_irrefl _ (this ▸ hlt)
          exact hM₂ u w₀ ⟨hne₂, hpu', Or.inr ⟨u₁, hu₁, hlt⟩⟩
    · -- Dummy woman `w = Fin.natAdd n i` is matched to her rank-0 partner `(eU' i).1`!
      let i : Fin k := ⟨w.val - n, by omega⟩
      have hw_eq : w = Fin.natAdd n i := Fin.ext (by simp [i]; omega)
      have hsym : (lift2 M₂ hM₂).symm w = some (eU' i).1 := by
        refine (lift2 M₂ hM₂).eq_some_iff.2 ?_
        have hiU' : (eU' i).1 ∈ U' := (eU' i).2
        simp [lift2, hiU', hw_eq]
      rw [hsym] at hwu
      rcases hwu with hnone | ⟨u', hu', hlt⟩
      · cases hnone
      · have hu'eq : u' = (eU' i).1 := (Option.some.inj hu').symm
        rw [hu'eq, hw_eq, hJ_womenRank_dummy_top] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
  -- Restrict any stage-2 stable matching `Mtilde` of `J` back to `I`.
  let restrict2 (Mtilde : PartialMatching m (n + k)) : PartialMatching m n :=
    PartialMatching.ofInjOn
      (fun u => (Mtilde u).bind fun w => if hw : w.val < n then some ⟨w.val, hw⟩ else none)
      (fun u v w₀ hu hv => by
        cases hMu : Mtilde u with
        | none => simp [hMu] at hu
        | some wu =>
          cases hMv : Mtilde v with
          | none => simp [hMv] at hv
          | some wv =>
            simp only [hMu, hMv, Option.bind_some] at hu hv
            split_ifs at hu hv with hwu hwv
            have hEq : (⟨wu.val, hwu⟩ : Fin n) = ⟨wv.val, hwv⟩ :=
              (Option.some.inj hu).trans (Option.some.inj hv).symm
            exact Mtilde.inj hMu (Fin.ext (by simpa using congrArg Fin.val hEq) ▸ hMv))
  have hrestrict2_stable (Mtilde : PartialMatching m (n + k)) (hMtilde : J.IsStage2Stable Mtilde) :
      I.IsStage2Stable (restrict2 Mtilde) ∧
        ∀ i : Fin k, Mtilde (eU' i).1 = some (Fin.natAdd n i) := by
    have hstI : I.IsStage2Stable (restrict2 Mtilde) := by
      intro u w₀ ⟨hne, hpu, hwu⟩
      have hne' : Mtilde u ≠ some (Fin.castAdd k w₀) := fun heq => hne (by
        simp [restrict2, heq, w₀.isLt])
      refine hMtilde u (Fin.castAdd k w₀) ⟨hne', ?_, ?_⟩
      · cases hMu : Mtilde u with
        | none => exact Or.inl rfl
        | some w' =>
          by_cases hw' : w'.val < n
          · let w₁ : Fin n := ⟨w'.val, hw'⟩
            have hw'eq : w' = Fin.castAdd k w₁ := Fin.ext rfl
            have hR : restrict2 Mtilde u = some w₁ := by simp [restrict2, hMu, hw', w₁]
            rw [hR] at hpu
            rcases hpu with hnone | ⟨w₂, hw₂, hlt⟩
            · cases hnone
            · have hEq : w₂ = w₁ := Option.some.inj hw₂.symm
              refine Or.inr ⟨w', rfl, ?_⟩
              rw [hw'eq, hJ_menRank_castAdd, hJ_menRank_castAdd, Fin.lt_def, Fin.val_castAdd,
                Fin.val_castAdd]
              exact hEq ▸ hlt
          · let i : Fin k := ⟨w'.val - n, by omega⟩
            have hw'eq : w' = Fin.natAdd n i := Fin.ext (by simp [i]; omega)
            exact Or.inr ⟨w', rfl, hw'eq ▸ hJ_menRank_orig_lt_dummy u w₀ i⟩
      · cases hsym : Mtilde.symm (Fin.castAdd k w₀) with
        | none => exact Or.inl rfl
        | some u₁ =>
          have hsymR : (restrict2 Mtilde).symm w₀ = some u₁ :=
            (restrict2 Mtilde).eq_some_iff.2 (by simp [restrict2, Mtilde.eq_some_iff.1 hsym,
              w₀.isLt])
          rw [hsymR] at hwu
          rcases hwu with hnone | ⟨u₂, hu₂, hlt⟩
          · cases hnone
          · have hEq : u₂ = u₁ := Option.some.inj hu₂.symm
            exact Or.inr ⟨u₁, rfl, by rwa [hJ_womenRank_orig, hJ_womenRank_orig, ← hEq]⟩
    refine ⟨hstI, fun i => ?_⟩
    have hsame₂ := I.prefs.matchedMen_eq_of_isStable hstI I.prefs.isStable_menOptimal
    have hMtilde_perf : ∀ u : Fin m, (Mtilde u).isSome :=
      J.prefs.isSome_of_isStable_of_le hMtilde (le_of_eq hnk.symm)
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (hMtilde_perf (eU' i).1)
    have hw'_dummy : ¬ w'.val < n := by
      intro hlt
      have hR : restrict2 Mtilde (eU' i).1 = some ⟨w'.val, hlt⟩ := by simp [restrict2, hw', hlt]
      have hmem : (eU' i).1 ∈ PartialMatching.matchedProposers (restrict2 Mtilde) :=
        PartialMatching.mem_matchedProposers.2 (by simp [hR])
      rw [hsame₂] at hmem
      exact (Finset.mem_sdiff.1 (eU' i).2).2 hmem
    let j : Fin k := ⟨w'.val - n, by omega⟩
    have hw'eq : w' = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
    by_cases hji : j = i
    · rw [hw'eq, hji] at hw'; exact hw'
    · exfalso
      have hne : Mtilde (eU' i).1 ≠ some (Fin.natAdd n i) := fun h =>
        hji (Fin.ext (by
          have hval := congrArg Fin.val (Option.some.inj ((hw'eq ▸ hw').symm.trans h))
          simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at hval
          exact hval))
      refine hMtilde (eU' i).1 (Fin.natAdd n i) ⟨hne, Or.inr ⟨w', hw',
        hw'eq ▸ hJ_menRank_dummy_top i hji⟩, ?_⟩
      cases hsym : Mtilde.symm (Fin.natAdd n i) with
      | none => exact Or.inl rfl
      | some u' =>
        have hune : u' ≠ (eU' i).1 := fun heq => hne (Mtilde.eq_some_iff.1 (heq ▸ hsym))
        refine Or.inr ⟨u', rfl, ?_⟩
        rw [hJ_womenRank_dummy_top]
        have hnz : (J.prefs.womenRank (Fin.natAdd n i) u').val ≠ 0 := by
          intro hz
          have h0 : J.prefs.womenRank (Fin.natAdd n i) u' = ⟨0, by omega⟩ := Fin.ext hz
          exact hune (J.prefs.womenRank_injective _ (h0.trans (hJ_womenRank_dummy_top i).symm))
        exact Nat.pos_of_ne_zero hnz
  -- Divorce count identity: men in `U'` are unmatched in `M₁`, so adding `(u'_i, w'_i)` does not
  -- change `divorcedMen`.
  have hdiv_eq : ∀ (M₁ : PartialMatching m n) (hM₁ : I.IsStage1Stable M₁)
      (Mtilde₂ : PartialMatching m (n + k)) (hMtilde₂ : ∀ i : Fin k, Mtilde₂ (eU' i).1 =
        some (Fin.natAdd n i))
      (hR_eq : ∀ u ∉ U', Mtilde₂ u = (restrict2 Mtilde₂ u).map (Fin.castAdd k)),
      divorceCount (lift1 M₁) Mtilde₂ = divorceCount M₁ (restrict2 Mtilde₂) := by
    intro M₁ hM₁ Mtilde₂ _ hR_eq
    rw [divorceCount_eq_card_divorcedMen, divorceCount_eq_card_divorcedMen]
    congr 1
    ext u
    simp only [mem_divorcedMen, lift1, castWomen_apply]
    by_cases hu : u ∈ U'
    · have hM₁u := hU'_unmatched1 M₁ hM₁ u hu
      simp [hM₁u]
    · rw [hR_eq u hu]
      cases h1 : M₁ u <;> cases h2 : restrict2 Mtilde₂ u
      · simp
      · simp
      · simp
      · simp only [Option.isSome_some, Option.map_some, ne_eq, Option.some.injEq, true_and]
        exact not_congr ⟨fun heq => Fin.ext (by simpa using congrArg Fin.val heq),
          fun heq => Fin.ext (by simp [heq])⟩
  -- Helper: outside `U'`, `Mtilde` matches to original women `< n`.
  have houtside_orig : ∀ (Mtilde : PartialMatching m (n + k)),
      (∀ i : Fin k, Mtilde (eU' i).1 = some (Fin.natAdd n i)) →
      ∀ u ∉ U', Mtilde u = (restrict2 Mtilde u).map (Fin.castAdd k) := by
    intro Mtilde hMtilde u hu
    cases hMu : Mtilde u with
    | none => simp [restrict2, hMu]
    | some w =>
      have hw : w.val < n := by
        by_contra hge
        let i : Fin k := ⟨w.val - n, by omega⟩
        have hw_eq : w = Fin.natAdd n i := Fin.ext (by simp [i]; omega)
        have hu_eq : u = (eU' i).1 := Mtilde.inj (hw_eq ▸ hMu) (hMtilde i)
        exact hu (hu_eq ▸ (eU' i).2)
      simp [restrict2, hMu, hw, Fin.castAdd]
  intro M₁ M₂ M'₁ hM₁ hM₂ hM'₁ hmenDom
  have hJ_dom : MenDominates J.stage1 (lift1 M'₁) (lift1 M₁) := by
    change MenDominates (J.prefs.restrict Finset.univ J.W₁) (lift1 M'₁) (lift1 M₁)
    rw [menDominates_restrict_iff_toIncomplete J.prefs (hlift1_stable M'₁ hM'₁)
      (hlift1_stable M₁ hM₁)]
    have hdomI := (menDominates_restrict_iff_toIncomplete I.prefs hM'₁ hM₁).1 hmenDom
    intro u
    have hle := hdomI u
    simp only [lift1, castWomen_apply]
    cases h1 : M'₁ u with
    | none =>
      cases h2 : M₁ u with
      | none => exact le_rfl
      | some w =>
        rw [h1, h2, I.prefs.toIncomplete_propRank_none, I.prefs.toIncomplete_propRank_some] at hle
        exact absurd hle (not_le.2 (I.prefs.menRank u w).isLt)
    | some w' =>
      cases h2 : M₁ u with
      | none => exact J.prefs.toIncomplete.propRank_le_propRank_none u _
      | some w =>
        rw [h1, h2, I.prefs.toIncomplete_propRank_some, I.prefs.toIncomplete_propRank_some] at hle
        change J.prefs.toIncomplete.propRank u (some (Fin.castAdd k w')) ≤
          J.prefs.toIncomplete.propRank u (some (Fin.castAdd k w))
        rw [J.prefs.toIncomplete_propRank_some, J.prefs.toIncomplete_propRank_some,
          hJ_menRank_castAdd, hJ_menRank_castAdd, Fin.val_castAdd, Fin.val_castAdd]
        exact hle
  obtain ⟨Mtilde'₂, hMtilde'₂_st, hMtilde'₂_div⟩ := hreg J hJ_reg
    (hlift1_stable M₁ hM₁) (hlift2_stable M₂ hM₂) (hlift1_stable M'₁ hM'₁) hJ_dom
  obtain ⟨hR_st, hR_dummy⟩ := hrestrict2_stable Mtilde'₂ hMtilde'₂_st
  refine ⟨restrict2 Mtilde'₂, hR_st, ?_⟩
  have hL2_dummy : ∀ i : Fin k, lift2 M₂ hM₂ (eU' i).1 = some (Fin.natAdd n i) := fun i => by
    have hiU' : (eU' i).1 ∈ U' := (eU' i).2
    simp [lift2, hiU']
  have hR_L2 : restrict2 (lift2 M₂ hM₂) = M₂ := by
    refine PEquiv.ext fun u => ?_
    by_cases hu : u ∈ U'
    · have hM₂u : M₂ u = none := by
        have hsame := I.prefs.matchedMen_eq_of_isStable hM₂ I.prefs.isStable_menOptimal
        have hnot : u ∉ PartialMatching.matchedProposers M₂ := by
          rw [hsame]; exact (Finset.mem_sdiff.1 hu).2
        rwa [PartialMatching.mem_matchedProposers, Option.not_isSome_iff_eq_none] at hnot
      simp [restrict2, lift2, hu, hM₂u]
    · cases hMu : M₂ u with
      | none => simp [restrict2, lift2, hu, hMu]
      | some w => simp [restrict2, lift2, hu, hMu, w.isLt]
  rw [hdiv_eq M'₁ hM'₁ Mtilde'₂ hR_dummy (houtside_orig Mtilde'₂ hR_dummy),
    hdiv_eq M₁ hM₁ (lift2 M₂ hM₂) hL2_dummy (houtside_orig (lift2 M₂ hM₂) hL2_dummy),
    hR_L2] at hMtilde'₂_div
  exact hMtilde'₂_div

/-- **Lemma 1 (constructive reduction, `main.tex:327-352`)**: if the dominance property holds on
every regular `2-A-SMP` instance, then it holds on every `2-A-SMP` instance. -/
theorem dominance_of_regular_reduction
    (hreg : ∀ {m' n' : ℕ} (J : TwoStageArrivalInstance m' n'),
      J.IsRegular → DominancePropertyFor J)
    {m n : ℕ} (I : TwoStageArrivalInstance m n) :
    DominancePropertyFor I := by
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact reduction_of_lt I hlt hreg
  · exact hreg I ⟨by simpa using Finset.card_le_univ I.W₁, heq.symm⟩
  · exact reduction_of_gt I hgt hreg

/-- **Lemma 1 (`main.tex:327-329`)**: the dominance property holds on all `2-A-SMP` instances if
and only if it holds on all regular `2-A-SMP` instances. -/
theorem dominanceProperty_iff_regular :
    (∀ {m n : ℕ} (I : TwoStageArrivalInstance m n), DominancePropertyFor I) ↔
    (∀ {m n : ℕ} (I : TwoStageArrivalInstance m n), I.IsRegular → DominancePropertyFor I) :=
  ⟨fun h _ _ I _ => h I, fun h _ _ I => dominance_of_regular_reduction h I⟩

end Papers.arxiv_2207_02057
