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

public import Papers.arxiv_2207_02057.Defs
public import Papers.arxiv_2207_02057.Dominance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Section 4.3 (Part 2): Multi-Stage Dominance (Lemma 6) and Corollary 1

Formalizes **Lemma 6** (`main.tex:562-568`) and **Corollary 1** (`main.tex:573-575`) of
E. Bampis, B. Escoffier, and P. Youssef, *Online 2-stage Stable Matching* (`arXiv:2207.02057`):
although no constant-competitive online algorithm exists for `3-A-SMP` (see `MultiStage.lean`),
the dominance property extends inductively across any `T ≥ 1` stages of `T-A-SMP`, and there
always exists an optimal `T`-stage solution choosing the men-optimal matching at stage 1.

## Main results

* `dominance_property_strong_subset`: strengthened Dominance Property between any two nested women
  subsets `W₁ ⊆ W₂ ⊆ Fin n`.
* `multiStage_dominance`: **Lemma 6 (`main.tex:562-568`)** — multi-stage dominance property for
  `T-A-SMP`.
* `exists_optimal_multiStage_menOptimal_stage1`: **Corollary 1 (`main.tex:573-575`)** — existence
  of an optimal `T`-stage solution selecting the men-optimal matching at stage 1.
-/

public section

namespace Papers.arxiv_2207_02057

open Cslib.Algorithms.Lean.StableMatching

/-- Restrict a permutation `π` on `Fin n` to a subset `W : Finset (Fin n)` via `e : Fin k ≃ W`. -/
private def subWomenList {n k : ℕ} {W : Finset (Fin n)} (e : Fin k ≃ W)
    (π : Equiv.Perm (Fin n)) : List (Fin k) :=
  (List.ofFn π).filterMap fun w => if hw : w ∈ W then some (e.symm ⟨w, hw⟩) else none

private theorem mem_subWomenList {n k : ℕ} {W : Finset (Fin n)} (e : Fin k ≃ W)
    (π : Equiv.Perm (Fin n)) (i : Fin k) :
    i ∈ subWomenList e π := by
  rw [subWomenList, List.mem_filterMap]
  refine ⟨(e i).1, List.mem_ofFn.2 ⟨π.symm (e i).1, π.apply_symm_apply _⟩, ?_⟩
  simp [(e i).2]

private theorem nodup_subWomenList {n k : ℕ} {W : Finset (Fin n)} (e : Fin k ≃ W)
    (π : Equiv.Perm (Fin n)) :
    (subWomenList e π).Nodup := by
  refine (List.nodup_ofFn.2 π.injective).filterMap ?_
  intro a b c ha hb
  simp only [Option.mem_def] at ha hb
  split_ifs at ha hb with ha' hb'
  have hEq : e.symm ⟨a, ha'⟩ = e.symm ⟨b, hb'⟩ :=
    (Option.some.inj ha).trans (Option.some.inj hb).symm
  exact congrArg Subtype.val (e.symm.injective hEq)

private theorem length_subWomenList {n k : ℕ} {W : Finset (Fin n)} (e : Fin k ≃ W)
    (π : Equiv.Perm (Fin n)) :
    (subWomenList e π).length = k := by
  have hperm : (subWomenList e π).Perm (List.finRange k) :=
    (List.perm_ext_iff_of_nodup (nodup_subWomenList e π) (List.nodup_finRange k)).2
      fun i => by simp [mem_subWomenList]
  simpa using hperm.length_eq

private noncomputable def permOfInjFin {k : ℕ} (f : Fin k → Fin k) (hf : Function.Injective f) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)

private theorem idxOf_map_inj' {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun h => hxa (hf h)),
        List.idxOf_cons_ne _ hxa, ih]

private theorem map_subWomenList {n k : ℕ} {W : Finset (Fin n)} (e : Fin k ≃ W)
    (π : Equiv.Perm (Fin n)) :
    (subWomenList e π).map (fun i => (e i).1) = (List.ofFn π).filter (fun w => decide (w ∈ W)) := by
  have haux : ∀ l : List (Fin n),
      (l.filterMap fun w => if hw : w ∈ W then some (e.symm ⟨w, hw⟩) else none).map
        (fun i => (e i).1) =
      l.filter (fun w => decide (w ∈ W)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hx : x ∈ W
      · simp [hx, ih]
      · simp [hx, ih]
  exact haux (List.ofFn π)

/-- Strengthened Dominance Property between two arbitrary nested women subsets `W₁ ⊆ W₂ ⊆ Fin n`:
there exists `M'₂` stable on `(U, W₂)` with `|M'₁ \ M'₂| ≤ |M₁ \ M₂|` AND `M'₂` men-dominating `M₂`
on `(U, W₂)`. -/
theorem dominance_property_strong_subset {m n : ℕ} (I : CompleteInstance m n)
    {W₁ W₂ : Finset (Fin n)} (hW : W₁ ⊆ W₂)
    {M₁ M₂ M'₁ : PartialMatching m n}
    (hM₁ : (I.restrict Finset.univ W₁).IsStable M₁)
    (hM₂ : (I.restrict Finset.univ W₂).IsStable M₂)
    (hM'₁ : (I.restrict Finset.univ W₁).IsStable M'₁)
    (hdom : MenDominates (I.restrict Finset.univ W₁) M'₁ M₁) :
    ∃ M'₂ : PartialMatching m n,
      (I.restrict Finset.univ W₂).IsStable M'₂ ∧
      divorceCount M'₁ M'₂ ≤ divorceCount M₁ M₂ ∧
      MenDominates (I.restrict Finset.univ W₂) M'₂ M₂ := by
  classical
  let k := W₂.card
  let e : Fin k ≃ W₂ := (Fintype.equivOfCardEq (by simp [k])).symm
  let Jprefs : CompleteInstance m k :=
    { menPref := fun u =>
        permOfInjFin
          (fun idx => (subWomenList e (I.menPref u))[idx.val]'(by
            rw [length_subWomenList]; exact idx.isLt))
          (fun i₁ i₂ hEq => Fin.ext <|
            (List.Nodup.getElem_inj_iff (nodup_subWomenList e (I.menPref u))).1 hEq)
      womenPref := fun i => I.womenPref (e i).1 }
  let J : TwoStageArrivalInstance m k :=
    { prefs := Jprefs
      W₁ := Finset.univ.filter fun i : Fin k => (e i).1 ∈ W₁ }
  have hofFn : ∀ u : Fin m, List.ofFn (Jprefs.menPref u) = subWomenList e (I.menPref u) := by
    intro u
    refine List.ext_getElem (by simp [length_subWomenList]) fun i hi₁ hi₂ => ?_
    rw [List.getElem_ofFn]
    rfl
  have hmenRank_lt : ∀ u (i₁ i₂ : Fin k),
      Jprefs.menRank u i₁ < Jprefs.menRank u i₂ ↔ I.menRank u (e i₁).1 < I.menRank u (e i₂).1 := by
    intro u i₁ i₂
    have h1 : (Jprefs.menRank u i₁).val < (Jprefs.menRank u i₂).val ↔
        (subWomenList e (I.menPref u)).idxOf i₁ < (subWomenList e (I.menPref u)).idxOf i₂ := by
      rw [← Jprefs.toIncomplete_propRank_some, ← Jprefs.toIncomplete_propRank_some]
      simp [IncompleteInstance.propRank_some, Jprefs.toIncomplete_propPref, hofFn]
    have h2 : (subWomenList e (I.menPref u)).idxOf i₁ < (subWomenList e (I.menPref u)).idxOf i₂ ↔
        ((subWomenList e (I.menPref u)).map fun i => (e i).1).idxOf (e i₁).1 <
          ((subWomenList e (I.menPref u)).map fun i => (e i).1).idxOf (e i₂).1 := by
      have hinj : Function.Injective (fun i : Fin k => (e i).1) :=
        fun _ _ h => e.injective (Subtype.ext h)
      rw [idxOf_map_inj' _ hinj, idxOf_map_inj' _ hinj]
    have h3 : ((subWomenList e (I.menPref u)).map fun i => (e i).1).idxOf (e i₁).1 <
          ((subWomenList e (I.menPref u)).map fun i => (e i).1).idxOf (e i₂).1 ↔
        I.menRank u (e i₁).1 < I.menRank u (e i₂).1 := by
      rw [map_subWomenList]
      simpa [IncompleteInstance.propRank_some,
        I.restrict_propPref_of_mem (U := Finset.univ) (W := W₂) (Finset.mem_univ u)] using
        I.restrict_propRank_lt_iff (U := Finset.univ) (W := W₂) (Finset.mem_univ u)
          (e i₁).2 (e i₂).2
    exact Fin.lt_def.trans (h1.trans (h2.trans h3))
  have hwomenRank : ∀ (i : Fin k) (u : Fin m), Jprefs.womenRank i u = I.womenRank (e i).1 u :=
    fun _ _ => rfl
  let toJ (M : PartialMatching m n) : PartialMatching m k :=
    PartialMatching.ofInjOn
      (fun u => (M u).bind fun w => if hw : w ∈ W₂ then some (e.symm ⟨w, hw⟩) else none)
      (fun u v i hu hv => by
        cases hMu : M u with
        | none => simp [hMu] at hu
        | some wu =>
          cases hMv : M v with
          | none => simp [hMv] at hv
          | some wv =>
            simp only [hMu, hMv, Option.bind_some] at hu hv
            split_ifs at hu hv with hwu hwv
            have hEq := e.symm.injective ((Option.some.inj hu).trans (Option.some.inj hv).symm)
            have hwu_wv : wu = wv := congrArg Subtype.val hEq
            exact M.inj hMu (hwu_wv ▸ hMv))
  let fromJ (N : PartialMatching m k) : PartialMatching m n :=
    PartialMatching.ofInjOn
      (fun u => (N u).map fun i => (e i).1)
      (fun u v w hu hv => by
        rw [Option.map_eq_some_iff] at hu hv
        obtain ⟨i₁, h1, hw1⟩ := hu
        obtain ⟨i₂, h2, hw2⟩ := hv
        have hi : i₁ = i₂ := e.injective (Subtype.ext (hw1.trans hw2.symm))
        exact N.inj h1 (hi ▸ h2))
  have hfrom_to : ∀ (M : PartialMatching m n), (∀ u w, M u = some w → w ∈ W₂) →
      fromJ (toJ M) = M := by
    intro M hdomM
    refine PEquiv.ext fun u => ?_
    cases hMu : M u with
    | none => simp [fromJ, toJ, hMu]
    | some w =>
      have hw : w ∈ W₂ := hdomM u w hMu
      simp [fromJ, toJ, hMu, hw]
  have hto_from : ∀ (N : PartialMatching m k), toJ (fromJ N) = N := by
    intro N
    refine PEquiv.ext fun u => ?_
    cases hNu : N u with
    | none => simp [fromJ, toJ, hNu]
    | some i => simp [fromJ, toJ, hNu, (e i).2]
  have hdiv_from : ∀ (N₁ N₂ : PartialMatching m k),
      divorceCount (fromJ N₁) (fromJ N₂) = divorceCount N₁ N₂ := by
    intro N₁ N₂
    rw [divorceCount_eq_card_divorcedMen, divorceCount_eq_card_divorcedMen]
    congr 1
    ext u
    simp only [mem_divorcedMen, fromJ, PartialMatching.ofInjOn_apply]
    cases h1 : N₁ u <;> cases h2 : N₂ u
    · simp
    · simp
    · simp
    · simp only [Option.map_some, Option.isSome_some, ne_eq, Option.some.injEq, true_and]
      exact not_congr ⟨fun h => e.injective (Subtype.ext h), fun h => congrArg (fun x => (e x).1) h⟩
  have hst1_toJ : ∀ {M : PartialMatching m n}, (I.restrict Finset.univ W₁).IsStable M →
      J.IsStage1Stable (toJ M) := by
    intro M hM
    have ⟨hdomM, hnbM⟩ := (I.isStable_restrict_iff M).1 hM
    have hdomW₂ : ∀ u w, M u = some w → w ∈ W₂ := fun u w h => hW (hdomM u w h).2
    refine (J.prefs.isStable_restrict_iff (toJ M)).2
      ⟨fun u i hi => ?_, fun u _ i hi ⟨hpu, hwu⟩ => ?_⟩
    · cases hMu : M u with
      | none => simp [toJ, hMu] at hi
      | some w =>
        have hwW₁ : w ∈ W₁ := (hdomM u w hMu).2
        have hwW₂ : w ∈ W₂ := hW hwW₁
        simp only [toJ, PartialMatching.ofInjOn_apply, hMu, Option.bind_some, hwW₂, ↓reduceDIte,
          Option.some.injEq] at hi
        refine ⟨Finset.mem_univ u, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        rw [← hi, e.apply_symm_apply]
        exact hwW₁
    · have hiW₁ : (e i).1 ∈ W₁ := (Finset.mem_filter.1 hi).2
      refine hnbM u (Finset.mem_univ u) (e i).1 hiW₁ ⟨?_, ?_⟩
      · rcases hpu with hnone | ⟨i', hi', hlt⟩
        · left
          cases hMu : M u with
          | none => rfl
          | some w =>
            have hw := hdomW₂ u w hMu
            simp [toJ, hMu, hw] at hnone
        · have hMu : M u = some (e i').1 := by
            have hEq := congrArg (fun N => N u) (hfrom_to M hdomW₂)
            simpa [fromJ, hi'] using hEq.symm
          exact Or.inr ⟨(e i').1, hMu, (hmenRank_lt u i i').1 hlt⟩
      · rcases hwu with hnone | ⟨u', hu', hlt⟩
        · left
          cases hMw : M.symm (e i).1 with
          | none => rfl
          | some u' =>
            have hsym : (toJ M).symm i = some u' := (toJ M).eq_some_iff.2 (by
              simp [toJ, M.eq_some_iff.1 hMw, (e i).2])
            rw [hsym] at hnone; cases hnone
        · have hMu' : M u' = some (e i).1 := by
            have hEq := congrArg (fun N => N u') (hfrom_to M hdomW₂)
            simpa [fromJ, (toJ M).eq_some_iff.1 hu'] using hEq.symm
          exact Or.inr ⟨u', M.eq_some_iff.2 hMu', by rwa [hwomenRank, hwomenRank] at hlt⟩
  have hst2_toJ : ∀ {M : PartialMatching m n}, (I.restrict Finset.univ W₂).IsStable M →
      J.IsStage2Stable (toJ M) := by
    intro M hM
    have ⟨hdomM, hnbM⟩ := (I.isStable_restrict_iff M).1 hM
    have hdomW₂ : ∀ u w, M u = some w → w ∈ W₂ := fun u w h => (hdomM u w h).2
    intro u i ⟨_, hpu, hwu⟩
    refine hnbM u (Finset.mem_univ u) (e i).1 (e i).2 ⟨?_, ?_⟩
    · rcases hpu with hnone | ⟨i', hi', hlt⟩
      · left
        cases hMu : M u with
        | none => rfl
        | some w =>
          have hw := hdomW₂ u w hMu
          simp [toJ, hMu, hw] at hnone
      · have hMu : M u = some (e i').1 := by
          have hEq := congrArg (fun N => N u) (hfrom_to M hdomW₂)
          simpa [fromJ, hi'] using hEq.symm
        exact Or.inr ⟨(e i').1, hMu, (hmenRank_lt u i i').1 hlt⟩
    · rcases hwu with hnone | ⟨u', hu', hlt⟩
      · left
        cases hMw : M.symm (e i).1 with
        | none => rfl
        | some u' =>
          have hsym : (toJ M).symm i = some u' := (toJ M).eq_some_iff.2 (by
            simp [toJ, M.eq_some_iff.1 hMw, (e i).2])
          rw [hsym] at hnone; cases hnone
      · have hMu' : M u' = some (e i).1 := by
          have hEq := congrArg (fun N => N u') (hfrom_to M hdomW₂)
          simpa [fromJ, (toJ M).eq_some_iff.1 hu'] using hEq.symm
        exact Or.inr ⟨u', M.eq_some_iff.2 hMu', by rwa [hwomenRank, hwomenRank] at hlt⟩
  have hst2_fromJ : ∀ {N : PartialMatching m k}, J.IsStage2Stable N →
      (I.restrict Finset.univ W₂).IsStable (fromJ N) := by
    intro N hN
    refine (I.isStable_restrict_iff (fromJ N)).2 ⟨fun u w hw => ?_, fun u _ w hw ⟨hpu, hwu⟩ => ?_⟩
    · simp only [fromJ, PartialMatching.ofInjOn_apply, Option.map_eq_some_iff] at hw
      obtain ⟨i, -, rfl⟩ := hw
      exact ⟨Finset.mem_univ u, (e i).2⟩
    · let i : Fin k := e.symm ⟨w, hw⟩
      have hi_eq : (e i).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
      have hpu' : N u = none ∨ ∃ i', N u = some i' ∧ Jprefs.menRank u i < Jprefs.menRank u i' := by
        rcases hpu with hnone | ⟨w', hw', hlt⟩
        · exact Or.inl (by simpa [fromJ] using hnone)
        · simp only [fromJ, PartialMatching.ofInjOn_apply, Option.map_eq_some_iff] at hw'
          obtain ⟨i', hi', rfl⟩ := hw'
          exact Or.inr ⟨i', hi', (hmenRank_lt u i i').2 (hi_eq.symm ▸ hlt)⟩
      have hwu' : N.symm i = none ∨ ∃ u', N.symm i = some u' ∧
          Jprefs.womenRank i u < Jprefs.womenRank i u' := by
        rcases hwu with hnone | ⟨u', hu', hlt⟩
        · left
          cases hNi : N.symm i with
          | none => rfl
          | some u' =>
            have hsym : (fromJ N).symm w = some u' := (fromJ N).eq_some_iff.2 (by
              simp [fromJ, N.eq_some_iff.1 hNi, hi_eq])
            rw [hsym] at hnone; cases hnone
        · have hsym : N.symm i = some u' := by
            have hEq := congrArg (fun M => M u') (hto_from N)
            have hFu' : fromJ N u' = some w := (fromJ N).eq_some_iff.1 hu'
            refine N.eq_some_iff.2 ?_
            simpa [toJ, hFu', hw, i] using hEq.symm
          exact Or.inr ⟨u', hsym, by rwa [hwomenRank, hwomenRank, hi_eq]⟩
      have hne : N u ≠ some i := by
        intro hEq
        rcases hpu' with hnone | ⟨i', hi', hlt⟩
        · simp [hEq] at hnone
        · exact lt_irrefl _ ((Option.some.inj (hi'.symm.trans hEq)) ▸ hlt)
      exact hN u i ⟨hne, hpu', hwu'⟩
  have hdom_J : MenDominates J.stage1 (toJ M'₁) (toJ M₁) := by
    change MenDominates (J.prefs.restrict Finset.univ J.W₁) (toJ M'₁) (toJ M₁)
    rw [menDominates_restrict_iff_toIncomplete J.prefs (hst1_toJ hM'₁) (hst1_toJ hM₁)]
    have hdomI := (menDominates_restrict_iff_toIncomplete I hM'₁ hM₁).1 hdom
    have hdomM₁ : ∀ u w, M₁ u = some w → w ∈ W₂ :=
      fun u w h => hW (((I.isStable_restrict_iff M₁).1 hM₁).1 u w h).2
    have hdomM'₁ : ∀ u w, M'₁ u = some w → w ∈ W₂ :=
      fun u w h => hW (((I.isStable_restrict_iff M'₁).1 hM'₁).1 u w h).2
    intro u
    have hle := hdomI u
    cases ha : M'₁ u with
    | none =>
      cases hb : M₁ u with
      | none => simp [toJ, ha, hb]
      | some w =>
        rw [ha, hb, I.toIncomplete_propRank_none, I.toIncomplete_propRank_some] at hle
        exact absurd hle (not_le.2 (I.menRank u w).isLt)
    | some w' =>
      have hw' := hdomM'₁ u w' ha
      cases hb : M₁ u with
      | none =>
        have h2 : toJ M₁ u = none := by simp [toJ, hb]
        rw [h2]
        exact J.prefs.toIncomplete.propRank_le_propRank_none u _
      | some w =>
        have hw := hdomM₁ u w hb
        rw [ha, hb, I.toIncomplete_propRank_some, I.toIncomplete_propRank_some] at hle
        have h1 : toJ M'₁ u = some (e.symm ⟨w', hw'⟩) := by simp [toJ, ha, hw']
        have h2 : toJ M₁ u = some (e.symm ⟨w, hw⟩) := by simp [toJ, hb, hw]
        rw [h1, h2, Jprefs.toIncomplete_propRank_some, Jprefs.toIncomplete_propRank_some]
        exact not_lt.1 fun hlt => (not_lt.2 hle) (by
          have := (hmenRank_lt u (e.symm ⟨w, hw⟩) (e.symm ⟨w', hw'⟩)).1 hlt
          simpa using this)
  obtain ⟨N'₂, hN'₂_st, hN'₂_div, hN'₂_dom⟩ :=
    dominance_property_strong J (hst1_toJ hM₁) (hst2_toJ hM₂) (hst1_toJ hM'₁) hdom_J
  have hM'₂_st := hst2_fromJ hN'₂_st
  refine ⟨fromJ N'₂, hM'₂_st, ?_, ?_⟩
  · have hdomM₁ : ∀ u w, M₁ u = some w → w ∈ W₂ :=
      fun u w h => hW (((I.isStable_restrict_iff M₁).1 hM₁).1 u w h).2
    have hdomM'₁ : ∀ u w, M'₁ u = some w → w ∈ W₂ :=
      fun u w h => hW (((I.isStable_restrict_iff M'₁).1 hM'₁).1 u w h).2
    have hdomM₂ : ∀ u w, M₂ u = some w → w ∈ W₂ :=
      fun u w h => (((I.isStable_restrict_iff M₂).1 hM₂).1 u w h).2
    rw [← hfrom_to M'₁ hdomM'₁, ← hfrom_to M₁ hdomM₁, ← hfrom_to M₂ hdomM₂,
      hdiv_from, hdiv_from]
    exact hN'₂_div
  · rw [menDominates_restrict_iff_toIncomplete I hM'₂_st hM₂]
    have hdomM₂ : ∀ u w, M₂ u = some w → w ∈ W₂ :=
      fun u w h => (((I.isStable_restrict_iff M₂).1 hM₂).1 u w h).2
    intro u
    have hle := hN'₂_dom u
    cases ha : N'₂ u with
    | none =>
      cases hb : M₂ u with
      | none => simp [fromJ, ha]
      | some w =>
        have hw := hdomM₂ u w hb
        have h2 : toJ M₂ u = some (e.symm ⟨w, hw⟩) := by simp [toJ, hb, hw]
        rw [ha, h2, J.stage2_propRank_none, J.stage2_propRank_some] at hle
        exact absurd hle (not_le.2 (Jprefs.menRank u _).isLt)
    | some i' =>
      cases hb : M₂ u with
      | none => exact I.toIncomplete.propRank_le_propRank_none u _
      | some w =>
        have hw := hdomM₂ u w hb
        have h2 : toJ M₂ u = some (e.symm ⟨w, hw⟩) := by simp [toJ, hb, hw]
        rw [ha, h2, J.stage2_propRank_some, J.stage2_propRank_some] at hle
        have h1 : fromJ N'₂ u = some (e i').1 := by simp [fromJ, ha]
        rw [h1, I.toIncomplete_propRank_some, I.toIncomplete_propRank_some]
        exact not_lt.1 fun hlt => (not_lt.2 hle) (by
          have hlt' : I.menRank u (e (e.symm ⟨w, hw⟩)).1 < I.menRank u (e i').1 := by
            simpa using hlt
          exact (hmenRank_lt u (e.symm ⟨w, hw⟩) i').2 hlt')

/-- **Lemma 6 (`main.tex:562-568`)**: for any `T`-stage `T-A-SMP` instance (`T ≥ 1`), any sequence
of stable matchings `M` (`M t ∈ Δₜ`), and any `M'₀ ∈ Δ₀` that men-dominates `M 0`, there exists a
sequence of stable matchings `M'` with `M' 0 = M'₀`, `M' t` men-dominating `M t` at every stage,
and `totalDivorces M' ≤ totalDivorces M`. -/
theorem multiStage_dominance {T m n : ℕ} (hT : 0 < T) (I : MultiStageArrivalInstance T m n)
    (M : Fin T → PartialMatching m n) (hM : ∀ t, I.IsStageStable t (M t))
    (M'₀ : PartialMatching m n) (hM'₀ : I.IsStageStable ⟨0, hT⟩ M'₀)
    (hdom₀ : MenDominates (I.stage ⟨0, hT⟩) M'₀ (M ⟨0, hT⟩)) :
    ∃ M' : Fin T → PartialMatching m n,
      M' ⟨0, hT⟩ = M'₀ ∧
      (∀ t, I.IsStageStable t (M' t)) ∧
      (∀ t, MenDominates (I.stage t) (M' t) (M t)) ∧
      MultiStageArrivalInstance.totalDivorces M' ≤
        MultiStageArrivalInstance.totalDivorces M := by
  classical
  have hrec : ∀ k : ℕ, (hk : k < T) →
      ∃ seq : ∀ j : Fin (k + 1), PartialMatching m n,
        seq ⟨0, Nat.zero_lt_succ k⟩ = M'₀ ∧
        (∀ j : Fin (k + 1), I.IsStageStable ⟨j.val, by omega⟩ (seq j)) ∧
        (∀ j : Fin (k + 1),
          MenDominates (I.stage ⟨j.val, by omega⟩) (seq j) (M ⟨j.val, by omega⟩)) ∧
        (∀ j : Fin k,
          divorceCount (seq ⟨j.val, by omega⟩) (seq ⟨j.val + 1, by omega⟩) ≤
            divorceCount (M ⟨j.val, by omega⟩) (M ⟨j.val + 1, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => M'₀, rfl, fun j => ?_, fun j => ?_, fun j => Fin.elim0 j⟩
      · have hj : j.val = 0 := by omega
        simpa [hj] using hM'₀
      · have hj : j.val = 0 := by omega
        simpa [hj] using hdom₀
    | succ k ih =>
      intro hk
      obtain ⟨seq, h0, hst, hdom, hdiv⟩ := ih (by omega)
      have hWsub : I.W ⟨k, by omega⟩ ⊆ I.W ⟨k + 1, hk⟩ :=
        I.mono (show (⟨k, by omega⟩ : Fin T) ≤ ⟨k + 1, hk⟩ from Nat.le_succ k)
      obtain ⟨Mnext, hMnext_st, hMnext_div, hMnext_dom⟩ :=
        dominance_property_strong_subset I.prefs hWsub
          (hM ⟨k, by omega⟩) (hM ⟨k + 1, hk⟩)
          (hst ⟨k, Nat.lt_succ_self k⟩) (hdom ⟨k, Nat.lt_succ_self k⟩)
      let seq' : Fin (k + 2) → PartialMatching m n := fun j =>
        if hj : j.val ≤ k then seq ⟨j.val, by omega⟩ else Mnext
      refine ⟨seq', ?_, ?_, ?_, ?_⟩
      · simpa [seq'] using h0
      · intro j
        by_cases hj : j.val ≤ k
        · simp only [seq', hj, ↓reduceDIte]
          exact hst ⟨j.val, by omega⟩
        · have hj_val : j.val = k + 1 := by have := j.isLt; omega
          have hj_eq : (⟨j.val, by omega⟩ : Fin T) = ⟨k + 1, hk⟩ := Fin.ext hj_val
          simp only [seq', hj, ↓reduceDIte]
          rw [hj_eq]
          exact hMnext_st
      · intro j
        by_cases hj : j.val ≤ k
        · simp only [seq', hj, ↓reduceDIte]
          exact hdom ⟨j.val, by omega⟩
        · have hj_val : j.val = k + 1 := by have := j.isLt; omega
          have hj_eq : (⟨j.val, by omega⟩ : Fin T) = ⟨k + 1, hk⟩ := Fin.ext hj_val
          simp only [seq', hj, ↓reduceDIte]
          rw [hj_eq]
          exact hMnext_dom
      · intro j
        by_cases hj : j.val < k
        · have hle1 : j.val ≤ k := by omega
          have hle2 : j.val + 1 ≤ k := by omega
          simp only [seq', hle1, hle2, ↓reduceDIte]
          exact hdiv ⟨j.val, hj⟩
        · have hj_eq : j.val = k := by have := j.isLt; omega
          have hle1 : j.val ≤ k := by omega
          have hnot : ¬ j.val + 1 ≤ k := by omega
          simp only [seq', hle1, hnot, ↓reduceDIte]
          simpa [hj_eq] using hMnext_div
  obtain ⟨seq, h0, hst, hdom, hdiv⟩ := hrec (T - 1) (by omega)
  let M' : Fin T → PartialMatching m n := fun t => seq ⟨t.val, by omega⟩
  refine ⟨M', h0, fun t => hst ⟨t.val, by omega⟩, fun t => hdom ⟨t.val, by omega⟩,
    MultiStageArrivalInstance.totalDivorces_le_of_step_le hdiv⟩

/-- **Corollary 1 (`main.tex:573-575`)**: for every `T-A-SMP` instance (`T ≥ 1`), there exists an
optimal `T`-stage solution whose stage-1 matching is the men-optimal stable matching. -/
theorem exists_optimal_multiStage_menOptimal_stage1 {T m n : ℕ} (hT : 0 < T)
    (I : MultiStageArrivalInstance T m n) :
    ∃ Mstar : Fin T → PartialMatching m n,
      Mstar ⟨0, hT⟩ = (I.stage ⟨0, hT⟩).deferredAcceptance ∧
      (∀ t, I.IsStageStable t (Mstar t)) ∧
      (∀ M : Fin T → PartialMatching m n, (∀ t, I.IsStageStable t (M t)) →
        MultiStageArrivalInstance.totalDivorces Mstar ≤
          MultiStageArrivalInstance.totalDivorces M) := by
  classical
  have hex : ∃ M : Fin T → PartialMatching m n, ∀ t, I.IsStageStable t (M t) :=
    ⟨fun t => (I.stage t).deferredAcceptance, fun t => (I.stage t).isStable_deferredAcceptance⟩
  let P : ℕ → Prop := fun d =>
    ∃ M : Fin T → PartialMatching m n, (∀ t, I.IsStageStable t (M t)) ∧
      MultiStageArrivalInstance.totalDivorces M = d
  have hP : ∃ d, P d :=
    let ⟨M, hM⟩ := hex
    ⟨MultiStageArrivalInstance.totalDivorces M, M, hM, rfl⟩
  obtain ⟨Mopt, hMopt_st, hMopt_val⟩ := Nat.find_spec hP
  have hMopt_min : ∀ M : Fin T → PartialMatching m n, (∀ t, I.IsStageStable t (M t)) →
      MultiStageArrivalInstance.totalDivorces Mopt ≤
        MultiStageArrivalInstance.totalDivorces M := fun M hM => by
    rw [hMopt_val]
    exact Nat.find_min' hP ⟨M, hM, rfl⟩
  let M'₀ := (I.stage ⟨0, hT⟩).deferredAcceptance
  obtain ⟨Mstar, hMstar0, hMstar_st, _, hMstar_div⟩ :=
    multiStage_dominance hT I Mopt hMopt_st M'₀
      (I.stage ⟨0, hT⟩).isStable_deferredAcceptance
      ((I.stage ⟨0, hT⟩).propRank_deferredAcceptance_le_of_isStable (hMopt_st ⟨0, hT⟩))
  exact ⟨Mstar, hMstar0, hMstar_st, fun M hM => hMstar_div.trans (hMopt_min M hM)⟩

/-- Concrete 3-stage non-vacuity witness for Lemma 6 and Corollary 1 (`T = 3`, `m = 2`, `n = 3`,
`W 0 = {0}`, `W 1 = {0, 1}`, `W 2 = {0, 1, 2}`): an optimal 3-stage solution starting from the
stage-1 men-optimal matching exists and incurs `0` divorces. -/
theorem multiStage_nonvacuity_witness :
    ∃ (I : MultiStageArrivalInstance 3 2 3) (Mstar : Fin 3 → PartialMatching 2 3),
      Mstar ⟨0, by omega⟩ = (I.stage ⟨0, by omega⟩).deferredAcceptance ∧
      (∀ t, I.IsStageStable t (Mstar t)) ∧
      MultiStageArrivalInstance.totalDivorces Mstar = 0 := by
  let I : MultiStageArrivalInstance 3 2 3 :=
    { prefs := { menPref := fun _ => 1, womenPref := fun _ => 1 }
      W := fun t => if t.val = 0 then {0} else if t.val = 1 then {0, 1} else {0, 1, 2}
      mono := by decide }
  obtain ⟨Mstar, h0, hst, hmin⟩ := exists_optimal_multiStage_menOptimal_stage1 (by omega) I
  let M : Fin 3 → PartialMatching 2 3 := fun t => (I.stage t).deferredAcceptance
  have hMst : ∀ t, I.IsStageStable t (M t) := fun t => (I.stage t).isStable_deferredAcceptance
  have hMdiv : MultiStageArrivalInstance.totalDivorces M = 0 := by decide
  have hle := hmin M hMst
  exact ⟨I, Mstar, h0, hst, by omega⟩

end Papers.arxiv_2207_02057
