/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Park, "Extension of Simple Algorithms
   to the Matroid Secretary Problem", arXiv:2211.02755, https://arxiv.org/abs/2211.02755.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02755.HatGraph
public import Papers.arxiv_2211_02755.ModifiedHatGraph
public import Papers.arxiv_2211_02755.ForbiddenSetsLowerBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses and Proof-Formula Note

This module records concrete intended-domain joint non-vacuity witnesses (`n = 3`) for the
structures and predicates formalized in `Papers.arxiv_2211_02755`:

* `IsHatWeight 3`, `HasStrongForbiddenSets`, `HasForbiddenSets`, `HasProbCompRatio`, and
  `HasUtilityCompRatio` jointly inhabited by the Virtual Algorithm on `hatMatroid 3`;
* `IsOnlineGreedyAlgo` and `IsGreedyAlgo` inhabited by `sampleContractedAlgo` on `hatMatroid 3`;
* `IsModHatWeight 3` inhabited by `modHatWeight 3 20` on `modHatMatroid 3`;
* An explicit arrival profile on `hatGraph 3` showing why the literal singleton formula `{b_2}` in
  the proof of Proposition `\label{prop:VirtualAlgoForbiddenSets}` (`main.tex:579`) does not block
  a later claw from closing a cycle when `t_2` arrives after the sampling phase (whereas the
  statement itself is true and proved in `prop_virtualAlgoForbiddenSets` using the 2-element
  generalized Claw Blocker `{t_j, b_j}`).

## Main results

* `Papers.arxiv_2211_02755.witness_isHatWeight_and_virtualAlgo`: joint intended-domain witness
  on `hatMatroid 3` with `hatWeight 3 10` and `p = 1 / 2`.
* `Papers.arxiv_2211_02755.witness_isOnlineGreedyAlgo_sampleContracted`: concrete intended-domain
  witness for `IsOnlineGreedyAlgo` and `IsGreedyAlgo` on `hatMatroid 3`.
* `Papers.arxiv_2211_02755.witness_isModHatWeight`: concrete intended-domain witness for
  `IsModHatWeight 3` on `modHatMatroid 3`.
* `Papers.arxiv_2211_02755.witness_propVirtualAlgoForbiddenSets_literal_b2_insufficient`: explicit
  witness on `hatGraph 3` illustrating the proof-formula refinement for
  `\label{prop:VirtualAlgoForbiddenSets}` (`main.tex:579`).
-/

public section

open Set Matroid

namespace Papers.arxiv_2211_02755

/-- Joint intended-domain non-vacuity witness on the 3-claw Hat Graph `H_3` with weights
`hatWeight 3 10` and sampling threshold `p = 1 / 2`, simultaneously inhabiting `IsHatWeight 3`,
`HasStrongForbiddenSets` of size `2`, `HasForbiddenSets` of size `2`, `HasProbCompRatio (1 / 4)`,
and `HasUtilityCompRatio (1 / 4)`. -/
theorem witness_isHatWeight_and_virtualAlgo :
    let v := hatWeight 3 10
    let alg := virtualAlgo (hatMatroid 3) v (1 / 2) (by norm_num) (by norm_num)
    IsHatWeight 3 v ∧
      HasStrongForbiddenSets (hatMatroid 3) v alg 2 ∧
      HasForbiddenSets (hatMatroid 3) v alg 2 ∧
      HasProbCompRatio (hatMatroid 3) v alg (1 / 4) ∧
      HasUtilityCompRatio (hatMatroid 3) v alg (1 / 4) := by
  have hv : IsHatWeight 3 (hatWeight 3 10) := isHatWeight_hatWeight (by norm_num)
  have hSFS := prop_virtualAlgoForbiddenSets hv (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hprob := thm_virtualHatGraphConstant hv
  exact ⟨hv, hSFS, hSFS.hasForbiddenSets, hprob, hprob.hasUtilityCompRatio hv.nonneg⟩

/-- Concrete intended-domain non-vacuity witness for `IsOnlineGreedyAlgo` and `IsGreedyAlgo`:
`SAMPLE-CONTRACTED` with `p = 1 / 2` on the 3-claw Hat Graph `H_3`. -/
theorem witness_isOnlineGreedyAlgo_sampleContracted :
    let v := hatWeight 3 10
    let alg := sampleContractedAlgo (hatMatroid 3) v (1 / 2) (by norm_num) (by norm_num)
    Nonempty (IsOnlineGreedyAlgo (hatMatroid 3) v alg) ∧
      Nonempty (IsGreedyAlgo (hatMatroid 3) v alg) := by
  have hv : IsHatWeight 3 (hatWeight 3 10) := isHatWeight_hatWeight (by norm_num)
  have hOG := thm_sampleContracted_isOnlineGreedyAlgo (hatMatroid 3) (hatWeight 3 10)
    (hatMatroid_ground 3) hv.injective (1 / 2 : ℝ) (by norm_num) (by norm_num)
  exact ⟨⟨hOG⟩, ⟨hOG.toIsGreedyAlgo⟩⟩

/-- Concrete intended-domain non-vacuity witness for `IsModHatWeight 3` on the 3-claw Modified Hat
Graph `modHatMatroid 3` with `modHatWeight 3 20`. -/
theorem witness_isModHatWeight :
    IsModHatWeight 3 (modHatWeight 3 20) ∧ ∀ e : ModHatEdge 3, 0 ≤ modHatWeight 3 20 e := by
  have hv : IsModHatWeight 3 (modHatWeight 3 20) := isModHatWeight_modHatWeight (by norm_num)
  exact ⟨hv, hv.nonneg⟩

private def hatLiteralProofRank : HatEdge 3 → ℕ
  | .botEdge ⟨1, _⟩ => 4
  | .topEdge ⟨2, _⟩ => 10
  | .botEdge ⟨2, _⟩ => 11
  | .topEdge ⟨1, _⟩ => 12
  | .botEdge ⟨0, _⟩ => 13
  | .topEdge ⟨0, _⟩ => 14
  | .eInfty => 15

/-- Explicit arrival times on `HatEdge 3` with `p = 1 / 2`: `S = {b_1}` (`4/16 = 1/4`), and
post-sample arrivals in order `t_2 (10/16), b_2 (11/16), t_1 (12/16), b_0 (13/16), t_0 (14/16),
e_∞ (15/16)` (0-indexed claws `0, 1, 2` correspond to 1-indexed claws `1, 2, 3`). -/
noncomputable def hatLiteralProofTime (e : HatEdge 3) : ℝ :=
  (hatLiteralProofRank e : ℝ) / 16

private theorem hatLiteralProofRank_inj : Function.Injective hatLiteralProofRank := by
  intro a b hab
  cases a with
  | eInfty =>
    cases b with
    | eInfty => rfl
    | topEdge j | botEdge j => fin_cases j <;> simp [hatLiteralProofRank] at hab
  | topEdge i =>
    fin_cases i <;> cases b with
    | eInfty => simp [hatLiteralProofRank] at hab
    | topEdge j => fin_cases j <;> first | rfl | simp [hatLiteralProofRank] at hab
    | botEdge j => fin_cases j <;> simp [hatLiteralProofRank] at hab
  | botEdge i =>
    fin_cases i <;> cases b with
    | eInfty => simp [hatLiteralProofRank] at hab
    | topEdge j => fin_cases j <;> simp [hatLiteralProofRank] at hab
    | botEdge j => fin_cases j <;> first | rfl | simp [hatLiteralProofRank] at hab

private theorem hatLiteralProofTime_inj : Function.Injective hatLiteralProofTime := by
  intro a b hab
  have hcast : (hatLiteralProofRank a : ℝ) = (hatLiteralProofRank b : ℝ) := by
    simp only [hatLiteralProofTime] at hab; linarith
  exact hatLiteralProofRank_inj (Nat.cast_injective hcast)

private theorem hatLiteralProofTime_Ioo (e : HatEdge 3) :
    hatLiteralProofTime e ∈ Ioo (0 : ℝ) 1 := by
  have hb : 0 < hatLiteralProofRank e ∧ hatLiteralProofRank e < 16 := by
    cases e with
    | eInfty => decide
    | topEdge i | botEdge i => fin_cases i <;> decide
  have h1 : (0 : ℝ) < (hatLiteralProofRank e : ℝ) := Nat.cast_pos.mpr hb.1
  have h2 : (hatLiteralProofRank e : ℝ) < 16 := Nat.cast_lt.mpr hb.2
  simp only [hatLiteralProofTime, mem_Ioo]
  constructor <;> linarith

/-- Proof-formula witness for Proposition `\label{prop:VirtualAlgoForbiddenSets}` (`main.tex:579`):
on `hatGraph 3` with `v = hatWeight 3 10`, `p = 1 / 2`, and `t = hatLiteralProofTime`, when
`u = t_0` arrives at `7 / 8`:
1. `e_∞ ∉ Y = V_{t(t_0)} ∪ {t_0}`, claw `0` is the leftmost complete claw in `Y`, and claw `1` is
   the next complete claw in `Y`;
2. `t_0 ∈ MWB(Y)` and every post-sample edge `u' ∈ V_{t(t_0)} \ S` avoids `{b_1}` (the literal
   singleton formula `{b_j}` of `main.tex:579`, since `b_1 ∈ S`);
3. Yet the Virtual Algorithm rejects `t_0`, because it already accepted `t_2, b_2, b_0` before
   `t_0` arrived, so `A_{t(t_0)} ∪ {t_0}` contains the cycle `{t_0, b_0, t_2, b_2}`.

(The proposition itself is true and proved in `prop_virtualAlgoForbiddenSets` using the 2-element
forbidden set `{t_j, b_j}`.) -/
theorem witness_propVirtualAlgoForbiddenSets_literal_b2_insufficient :
    let v := hatWeight 3 10
    let alg := virtualAlgo (hatMatroid 3) v (1 / 2) (by norm_num) (by norm_num)
    let t := hatLiteralProofTime
    let u : HatEdge 3 := .topEdge 0
    let Y : Set (HatEdge 3) := insert u (arrivedBefore t (t u))
    Function.Injective t ∧
      (∀ e, t e ∈ Ioo (0 : ℝ) 1) ∧
      (1 / 2 : ℝ) ≤ t u ∧
      HatEdge.eInfty ∉ Y ∧
      u ∈ mwbOn (hatMatroid 3) v Y ∧
      (∀ u' ∈ arrivedBefore t (t u) \ sampleSet t (1 / 2), u' ∉ ({HatEdge.botEdge 1} : Set _)) ∧
      u ∉ alg.accepted t := by
  have hv : IsHatWeight 3 (hatWeight 3 10) := isHatWeight_hatWeight (by norm_num)
  set v := hatWeight 3 10
  set alg := virtualAlgo (hatMatroid 3) v (1 / 2) (by norm_num) (by norm_num)
  set t := hatLiteralProofTime
  have htinj : Function.Injective t := hatLiteralProofTime_inj
  have hIoo : ∀ e, t e ∈ Ioo (0 : ℝ) 1 := hatLiteralProofTime_Ioo
  -- Step 1: `t_2` is accepted at `5 / 8`.
  have ht2_acc : HatEdge.topEdge 2 ∈ alg.accepted t := by
    rw [mem_virtualAlgo_iff]
    refine ⟨by simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num, ?_,
      (mem_mwbOn_hatMatroid_topEdge hv _ 2).mpr (mem_insert _ _), ?_⟩
    · have hAempty : acceptedBefore alg t (t (.topEdge 2)) = ∅ := by
        ext e
        simp only [mem_acceptedBefore, mem_empty_iff_false, iff_false, not_and]
        intro heacc
        have hge : (1 / 2 : ℝ) ≤ t e := by
          by_contra hlt
          exact alg.notMem_accepted_of_lt t e (by simpa [alg] using not_le.mp hlt) heacc
        cases e with
        | eInfty => simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num
        | topEdge i =>
          fin_cases i <;> simp [t, hatLiteralProofTime, hatLiteralProofRank] at hge ⊢ <;> linarith
        | botEdge i =>
          fin_cases i <;> simp [t, hatLiteralProofTime, hatLiteralProofRank] at hge ⊢ <;> linarith
      rw [hAempty, hatMatroid_indep_iff]
      refine ⟨(fun he _ _ => by rcases he with h | h <;> cases h),
        (fun _ _ _ _ hbi => by rcases hbi with h | h <;> cases h)⟩
    · intro x ⟨hxV, hxnotY⟩
      cases x with
      | eInfty =>
        exact absurd ((mem_mwbOn_hatMatroid_eInfty hv _).mpr
          (Or.inr ((mem_mwbOn_hatMatroid_eInfty hv _).mp hxV))) hxnotY
      | topEdge r =>
        exact absurd ((mem_mwbOn_hatMatroid_topEdge hv _ r).mpr
          (Or.inr ((mem_mwbOn_hatMatroid_topEdge hv _ r).mp hxV))) hxnotY
      | botEdge r =>
        have hr_lt : t (.botEdge r) < t (.topEdge 2) :=
          mem_arrivedBefore.mp ((mem_mwbOn_hatMatroid_botEdge hv _ r).mp hxV).1
        fin_cases r
        · simp [t, hatLiteralProofTime, hatLiteralProofRank] at hr_lt; norm_num at hr_lt
        · exact mem_sampleSet.mpr (by simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num)
        · simp [t, hatLiteralProofTime, hatLiteralProofRank] at hr_lt; norm_num at hr_lt
  -- Step 2: `b_2` is accepted at `11 / 16`.
  have hb2_acc : HatEdge.botEdge 2 ∈ alg.accepted t := by
    rw [mem_virtualAlgo_iff]
    refine ⟨by simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num, ?_, ?_, ?_⟩
    · have hAsub : acceptedBefore alg t (t (.botEdge 2)) ⊆ {.topEdge 2} := by
        intro e he
        rcases mem_acceptedBefore.mp he with ⟨heacc, hlt⟩
        have hge : (1 / 2 : ℝ) ≤ t e := by
          by_contra h
          exact alg.notMem_accepted_of_lt t e (by simpa [alg] using not_le.mp h) heacc
        cases e with
        | eInfty => simp [t, hatLiteralProofTime, hatLiteralProofRank] at hlt; norm_num at hlt
        | topEdge i =>
          fin_cases i
          · simp [t, hatLiteralProofTime, hatLiteralProofRank] at hlt; norm_num at hlt
          · simp [t, hatLiteralProofTime, hatLiteralProofRank] at hlt; norm_num at hlt
          · exact mem_singleton _
        | botEdge i =>
          fin_cases i <;>
            simp [t, hatLiteralProofTime, hatLiteralProofRank] at hge hlt <;> linarith
      have hpair_ind : (hatMatroid 3).Indep (insert (HatEdge.botEdge 2) {.topEdge 2}) := by
        rw [hatMatroid_indep_iff]
        refine ⟨(fun he _ _ => by rcases he with h | h <;> cases h), ?_⟩
        intro i j hij hti hbi ⟨htj, hbj⟩
        rcases hti with h | h
        · cases h
        · rcases htj with h' | h'
          · cases h'
          · exact hij ((HatEdge.topEdge.inj h).trans (HatEdge.topEdge.inj h').symm)
      exact hpair_ind.subset (insert_subset_insert hAsub)
    · rw [mem_mwbOn_hatMatroid_botEdge hv]
      refine ⟨mem_insert _ _, Or.inr ⟨?_, fun k hkl ⟨htk, _⟩ => ?_⟩⟩
      · rintro (h | h)
        · cases h
        · have hlt := mem_arrivedBefore.mp h
          simp [t, hatLiteralProofTime, hatLiteralProofRank] at hlt; norm_num at hlt
      · rcases htk with h | h
        · cases h
        · have hlt := mem_arrivedBefore.mp h
          fin_cases k <;>
            simp [t, hatLiteralProofTime, hatLiteralProofRank] at hlt hkl <;> linarith
    · intro x ⟨hxV, hxnotY⟩
      cases x with
      | eInfty =>
        exact absurd ((mem_mwbOn_hatMatroid_eInfty hv _).mpr
          (Or.inr ((mem_mwbOn_hatMatroid_eInfty hv _).mp hxV))) hxnotY
      | topEdge r =>
        exact absurd ((mem_mwbOn_hatMatroid_topEdge hv _ r).mpr
          (Or.inr ((mem_mwbOn_hatMatroid_topEdge hv _ r).mp hxV))) hxnotY
      | botEdge r =>
        have hr_lt : t (.botEdge r) < t (.botEdge 2) :=
          mem_arrivedBefore.mp ((mem_mwbOn_hatMatroid_botEdge hv _ r).mp hxV).1
        fin_cases r
        · simp [t, hatLiteralProofTime, hatLiteralProofRank] at hr_lt; norm_num at hr_lt
        · exact mem_sampleSet.mpr (by simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num)
        · exact absurd hr_lt (lt_irrefl _)
  -- Step 3: `b_0` is accepted at `13 / 16`.
  have hb0_acc : HatEdge.botEdge 0 ∈ alg.accepted t := by
    have ht0_notV : HatEdge.topEdge 0 ∉ arrivedBefore t (t (.botEdge 0)) := by
      intro h
      have hlt := mem_arrivedBefore.mp h
      simp [t, hatLiteralProofTime, hatLiteralProofRank] at hlt; norm_num at hlt
    have ht0_notA : HatEdge.topEdge 0 ∉ acceptedBefore alg t (t (.botEdge 0)) :=
      fun h => ht0_notV (acceptedBefore_subset_arrivedBefore alg t _ h)
    have hAind := acceptedBefore_indep alg htinj (t (.botEdge 0))
    rw [mem_virtualAlgo_iff]
    refine ⟨by simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num, ?_, ?_, ?_⟩
    · rw [hatMatroid_indep_iff] at hAind ⊢
      refine ⟨fun he k ⟨htk, hbk⟩ => ?_, fun k r hkr htk hbk ⟨htr, hbr⟩ => ?_⟩
      · rcases mem_insert_iff.mp he with h | he'
        · cases h
        · rcases mem_insert_iff.mp htk with h | htk'
          · cases h
          · rcases mem_insert_iff.mp hbk with h | hbk'
            · cases h; exact ht0_notA htk'
            · exact hAind.1 he' k ⟨htk', hbk'⟩
      · rcases mem_insert_iff.mp htk with h | htk'
        · cases h
        · rcases mem_insert_iff.mp htr with h | htr'
          · cases h
          · rcases mem_insert_iff.mp hbk with h | hbk'
            · cases h; exact ht0_notA htk'
            · rcases mem_insert_iff.mp hbr with h | hbr'
              · cases h; exact ht0_notA htr'
              · exact hAind.2 k r hkr htk' hbk' ⟨htr', hbr'⟩
    · rw [mem_mwbOn_hatMatroid_botEdge hv]
      refine ⟨mem_insert _ _, Or.inl fun h => ?_⟩
      rcases mem_insert_iff.mp h with h' | h'
      · cases h'
      · exact ht0_notV h'
    · intro x ⟨hxV, hxnotY⟩
      exfalso
      cases x with
      | eInfty =>
        exact hxnotY ((mem_mwbOn_hatMatroid_eInfty hv _).mpr
          (Or.inr ((mem_mwbOn_hatMatroid_eInfty hv _).mp hxV)))
      | topEdge r =>
        exact hxnotY ((mem_mwbOn_hatMatroid_topEdge hv _ r).mpr
          (Or.inr ((mem_mwbOn_hatMatroid_topEdge hv _ r).mp hxV)))
      | botEdge r =>
        rw [mem_mwbOn_hatMatroid_botEdge hv] at hxV hxnotY
        refine hxnotY ⟨Or.inr hxV.1, ?_⟩
        rcases hxV.2 with hnt | ⟨hne, hno⟩
        · left
          rintro (h | h)
          · cases h
          · exact hnt h
        · right
          refine ⟨fun h => by
            rcases h with h' | h'
            · cases h'
            · exact hne h',
            fun k hkr ⟨htk, hbk⟩ => ?_⟩
          have htkV : HatEdge.topEdge k ∈ arrivedBefore t (t (.botEdge 0)) := by
            rcases htk with h' | h'
            · cases h'
            · exact h'
          rcases hbk with h' | hbkV
          · cases h'; exact ht0_notV htkV
          · exact hno k hkr ⟨htkV, hbkV⟩
  -- Step 4: Conclude all 7 conjuncts; in particular `t_0` is rejected because
  -- `{t_0, b_0, t_2, b_2} ⊆ insert t_0 (acceptedBefore alg t (t t_0))` is dependent.
  refine ⟨htinj, hIoo, by simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num, ?_,
    (mem_mwbOn_hatMatroid_topEdge hv _ 0).mpr (mem_insert _ _), ?_, ?_⟩
  · rintro (h | h)
    · cases h
    · have hlt := mem_arrivedBefore.mp h
      simp [t, hatLiteralProofTime, hatLiteralProofRank] at hlt; norm_num at hlt
  · intro u' ⟨_, hu'notS⟩ hmem
    rcases mem_singleton_iff.mp hmem with rfl
    exact hu'notS (mem_sampleSet.mpr (by
      simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num))
  · intro ht0_acc
    rw [mem_virtualAlgo_iff] at ht0_acc
    have hind := ht0_acc.2.1
    rw [hatMatroid_indep_iff] at hind
    have hb0_before : HatEdge.botEdge 0 ∈ acceptedBefore alg t (t (.topEdge 0)) :=
      mem_acceptedBefore.mpr ⟨hb0_acc, by
        simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num⟩
    have ht2_before : HatEdge.topEdge 2 ∈ acceptedBefore alg t (t (.topEdge 0)) :=
      mem_acceptedBefore.mpr ⟨ht2_acc, by
        simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num⟩
    have hb2_before : HatEdge.botEdge 2 ∈ acceptedBefore alg t (t (.topEdge 0)) :=
      mem_acceptedBefore.mpr ⟨hb2_acc, by
        simp [t, hatLiteralProofTime, hatLiteralProofRank]; norm_num⟩
    exact hind.2 0 2 (by decide) (mem_insert _ _) (Or.inr hb0_before)
      ⟨Or.inr ht2_before, Or.inr hb2_before⟩

end Papers.arxiv_2211_02755
