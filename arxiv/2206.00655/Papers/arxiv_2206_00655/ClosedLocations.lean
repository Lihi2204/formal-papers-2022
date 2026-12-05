module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Gouleakis, Konstantinos Lakis,
   Golnoosh Shahkarami, "Learning-Augmented Algorithms for Online TSP on the Line",
   arXiv:2206.00655, https://arxiv.org/abs/2206.00655. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00655.ClosedCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed Variant under `LOCATIONS`: Smoothness and Theorem 1 (`the:FarFirstBound`)

This module proves the three-phase smoothness invariant for `FARFIRST` and Theorem 1
(`the:FarFirstBound`, `main.tex:151-154, 394`) of Gouleakis, Lakis, and Shahkarami
(`arXiv:2206.00655`).

## Main results

* `theorem_FarFirstBound`: Theorem 1 (`the:FarFirstBound`), establishing that `FARFIRST` is
  `min(3(1 + η)/2, 3)`-competitive for all instances with `0 < span Q`.
-/

namespace Papers.arxiv_2206_00655

public section

/-- Three-phase invariant for `farFirstRightPlanner` when `|R_P| ≥ |L_P|`. -/
private def FarFirstInv {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (t x : ℝ) (S : Finset (Fin (n + 1))) : Prop :=
  let M := maxPredErr Q P
  let S' := updateServed Q t S [(t, x)]
  let O := relUnservIdx Q t S'
  let U := unrelIdx Q t
  let p := farFirstNextPred P U
  (0 ≤ x ∧ (x < p → x = t) ∧
    t + x ≤ closedOpt Q + M ∧
    (∀ i ∈ O, (Q.req i).pos > x → t + 2 * (Q.req i).pos - x ≤ closedOpt Q + M)) ∨
  (∃ t_e : ℝ, 0 ≤ t_e ∧ t_e ≤ t ∧ t_e ≤ closedOpt Q + M ∧
    x < 0 ∧ p ≤ 0 ∧
    (∀ i : Fin (n + 1), 0 < P.pred i → (Q.req i).rel ≤ t_e) ∧
    (∀ i : Fin (n + 1), (Q.req i).rel ≤ t_e → 0 < (Q.req i).pos → i ∈ S') ∧
    (p < x → t + x = t_e) ∧
    t - x ≤ max (closedOpt Q + M) (t_e + 2 * |leftExt Q|) ∧
    (∀ i ∈ O, (Q.req i).pos < x →
      t - 2 * (Q.req i).pos + x ≤ max (closedOpt Q + M) (t_e + 2 * |leftExt Q|))) ∨
  (p = 0 ∧ |x| ≤ M ∧ ∀ i ∈ O, |(Q.req i).pos| ≤ M)

private theorem farFirstRight_inv_init {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    FarFirstInv Q P 0 0 ∅ := by
  classical
  left
  refine ⟨le_rfl, fun _ => rfl, ?_, fun i _ _ => ?_⟩
  · linarith [closedOpt_nonneg Q, maxPredErr_nonneg Q P]
  · have h2R : 2 * (Q.req i).pos ≤ closedOpt Q := by
      have hspan := two_mul_span_le_closedOpt Q
      rw [span_eq_right_sub_left] at hspan
      linarith [le_rightExt Q i, leftExt_nonpos Q]
    linarith [maxPredErr_nonneg Q P]

private theorem farFirstRight_inv_step {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (t tNext x : ℝ) (S : Finset (Fin (n + 1)))
    (ht0 : 0 ≤ t) (ht_lt : t < tNext)
    (hno_mid : ∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel)
    (_htNext_ex : ∃ i : Fin (n + 1), (Q.req i).rel = tNext)
    (hInv : FarFirstInv Q P t x S) :
    let S' := updateServed Q t S [(t, x)]
    let O := relUnservIdx Q t S'
    let U := unrelIdx Q t
    let ys := (farFirstRightPlanner P).targets t x O U (fun i => (Q.req i).pos)
    let seg := execTargetsClipped t x tNext ys
    let xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext ys)).2
    let SNext := updateServed Q t S' ((t, x) :: seg)
    FarFirstInv Q P tNext xNext SNext := by
  classical
  set M := maxPredErr Q P
  have hM0 : 0 ≤ M := maxPredErr_nonneg Q P
  set S' := updateServed Q t S [(t, x)]
  set O := relUnservIdx Q t S'
  set U := unrelIdx Q t
  set p := farFirstNextPred P U
  set posSide : Bool := if x = 0 then true else decide (0 < x)
  set pSide : Bool := if p = 0 then !posSide else decide (0 < p)
  set Opos := O.image (fun i => (Q.req i).pos)
  set x₁ := extSet posSide Opos x
  set x₂ := extSet pSide Opos p
  set seg := execTargetsClipped t x tNext [x₁, x₂, p] with hseg_def
  set xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext [x₁, x₂, p])).2 with hxNext_def
  have hcases := clipped_three_cases (t := t) (x := x) (tNext := tNext)
    (x₁ := x₁) (x₂ := x₂) (x₃ := p) (le_of_lt ht_lt)
  dsimp only at hcases
  simp only [← hseg_def] at hcases
  simp only [← hxNext_def] at hcases
  set SNext := updateServed Q t S' ((t, x) :: seg)
  suffices hgoal : FarFirstInv Q P tNext xNext SNext by
    dsimp only
    convert hgoal using 1 <;>
      simp only [farFirstRightPlanner_targets, S', O, U, p, posSide, pSide, Opos, x₁, x₂, seg,
        xNext, SNext]
  set SNext' := updateServed Q tNext SNext [(tNext, xNext)]
  set ONext := relUnservIdx Q tNext SNext'
  set UNext := unrelIdx Q tNext
  set pNext := farFirstNextPred P UNext
  have hU_sub : UNext ⊆ U := by
    intro i hi
    simp only [UNext, U, mem_unrelIdx] at hi ⊢
    exact ht_lt.trans hi
  have hONext_cases : ∀ i ∈ ONext,
      (i ∈ O ∧ ¬ hitsSegList (Q.req i).pos ((t, x) :: seg)) ∨
      ((Q.req i).rel = tNext ∧ i ∈ U) := by
    intro i hi
    simp only [ONext, mem_relUnservIdx] at hi
    by_cases hrel : (Q.req i).rel ≤ t
    · left
      have hniSNext : i ∉ SNext :=
        fun h => hi.2 ((mem_updateServed Q tNext SNext _ i).mpr (Or.inl h))
      have hniS' : i ∉ S' := fun h => hniSNext ((mem_updateServed Q t S' _ i).mpr (Or.inl h))
      have hnhit : ¬ hitsSegList (Q.req i).pos ((t, x) :: seg) := fun h =>
        hniSNext ((mem_updateServed Q t S' _ i).mpr (Or.inr ⟨hrel, h⟩))
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel, hniS'⟩, hnhit⟩
    · right
      push Not at hrel
      exact ⟨le_antisymm hi.1 (hno_mid i hrel), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩⟩
  have hp_pos_opt : 0 < p → tNext + p ≤ closedOpt Q + M := by
    intro hp_pos
    rcases (farFirstNextPred_pos_spec P U hp_pos).1 with ⟨j, hjU, hjeq⟩
    have hjrel : tNext ≤ (Q.req j).rel := hno_mid j (Finset.mem_filter.mp hjU).2
    have hopt := rel_add_abs_le_closedOpt Q j
    have herr := abs_sub_pred_le_maxPredErr Q P j
    rw [hjeq] at herr
    linarith [(abs_le.mp herr).1, le_abs_self (Q.req j).pos]
  have hp_neg_opt : p < 0 → tNext - p ≤ closedOpt Q + M := by
    intro hp_neg
    rcases (farFirstNextPred_neg_spec P U hp_neg).2.1 with ⟨j, hjU, hjeq⟩
    have hjrel : tNext ≤ (Q.req j).rel := hno_mid j (Finset.mem_filter.mp hjU).2
    have hopt := rel_add_abs_le_closedOpt Q j
    have herr := abs_sub_pred_le_maxPredErr Q P j
    rw [hjeq] at herr
    linarith [(abs_le.mp herr).2, neg_le_abs (Q.req j).pos]
  have htwo_R : ∀ i : Fin (n + 1), 2 * (Q.req i).pos ≤ closedOpt Q := by
    intro i
    have hspan := two_mul_span_le_closedOpt Q
    rw [span_eq_right_sub_left] at hspan
    linarith [le_rightExt Q i, leftExt_nonpos Q]
  rcases hInv with hP1 | hP2 | hP3
  · -- === STATE 1: `InPhase1` ===
    rcases hP1 with ⟨hx_nn, hx_lt_p, htx_opt, hO_bound⟩
    change x < p → x = t at hx_lt_p
    have hps : posSide = true := by
      unfold posSide
      rcases eq_or_lt_of_le hx_nn with rfl | hpos
      · simp
      · simp [ne_of_gt hpos, hpos]
    have hx1_ge : x ≤ x₁ := by simp only [x₁, hps]; exact le_extSet_true (Or.inr rfl)
    have hW1 : t + 2 * x₁ - x ≤ closedOpt Q + M := by
      rcases exists_eq_extSet_true Opos x with h | ⟨y, hyO, hyeq⟩
      · have : x₁ = x := by simp only [x₁, hps]; exact h
        rw [this]; linarith
      · have hx1y : x₁ = y := by simp only [x₁, hps]; exact hyeq
        rcases Finset.mem_image.mp hyO with ⟨i, hiO, rfl⟩
        rw [hx1y]
        by_cases hgt : (Q.req i).pos > x
        · exact hO_bound i hiO hgt
        · linarith
    have hO_le_x1 : ∀ i ∈ O, (Q.req i).pos ≤ x₁ := fun i hi => by
      simp only [x₁, hps]
      exact le_extSet_true (Or.inl (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    by_cases hp_pos : 0 < p
    · -- Subcase 1A: `p > 0` (`pSide = true`), stays in Phase 1
      have hpS : pSide = true := by unfold pSide; simp [ne_of_gt hp_pos, hp_pos]
      have hx2_eq : x₂ = max x₁ p ∨ x₂ ≤ x₁ := by
        by_cases h1p : p ≤ x₁
        · right
          simp only [x₂, hpS]
          exact extSet_true_le h1p (fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨i, hiO, rfl⟩; exact hO_le_x1 i hiO)
        · left
          push Not at h1p
          rw [max_eq_right (le_of_lt h1p)]
          apply le_antisymm
          · simp only [x₂, hpS]
            exact extSet_true_le le_rfl (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨i, hiO, rfl⟩
              exact (hO_le_x1 i hiO).trans (le_of_lt h1p))
          · simp only [x₂, hpS]; exact le_extSet_true (Or.inr rfl)
      have hx2_ge_p : p ≤ x₂ := by simp only [x₂, hpS]; exact le_extSet_true (Or.inr rfl)
      have hpNext_le : pNext ≤ p := farFirstNextPred_mono_pos P hU_sub (le_of_lt hp_pos)
      left
      rcases hcases with ⟨h1, hxN, _⟩ | ⟨h1, h2, hxN, _, hhit2⟩ |
          ⟨h2, h3, hxN, _, hhit2, hhit3⟩ | ⟨_, hxN, _, hhit2, hhit3⟩
      · have hxN' : xNext = x + (tNext - t) := by rw [hxN]; simp [hx1_ge]
        have hxN_le1 : xNext ≤ x₁ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge)] at h1; linarith
        refine ⟨by linarith, fun hlt => by linarith [hx_lt_p (by linarith)], by linarith,
          fun i hi hgt => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, _⟩ | ⟨hirel, hiU⟩
        · linarith [hO_le_x1 i hiO]
        · by_cases hgep : p ≤ xNext
          · have herr := abs_sub_pred_le_maxPredErr Q P i
            have hpi := (farFirstNextPred_pos_spec P U hp_pos).2 i hiU
            have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
            linarith [(abs_le.mp herr).2, le_abs_self (Q.req i).pos]
          · push Not at hgep
            have hxt : x = t := hx_lt_p (by linarith)
            linarith [htwo_R i]
      · by_cases h12 : x₁ ≤ x₂
        · have h12_lt : x₁ < x₂ := by
            by_contra hge; push Not at hge
            have h12eq : x₁ = x₂ := le_antisymm h12 hge
            have habs0 : |x₂ - x₁| = 0 := by rw [h12eq, sub_self, abs_zero]
            linarith
          have hx2_eq_p : x₂ = p := by
            rcases hx2_eq with h | h
            · have hp_gt : x₁ < p := by
                by_contra hle; push Not at hle
                rw [h, max_eq_left hle] at h12_lt; exact lt_irrefl _ h12_lt
              rw [h, max_eq_right (le_of_lt hp_gt)]
            · linarith
          have hxN' : xNext = x₁ + (tNext - (t + (x₁ - x))) := by
            rw [hxN, abs_of_nonneg (sub_nonneg.mpr hx1_ge)]; simp [h12]
          have hx_lt : x < p := by
            rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_nonneg (sub_nonneg.mpr h12)] at h2
            linarith
          have hxt : x = t := hx_lt_p hx_lt
          have hxN_le_p : xNext ≤ p := by
            rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_nonneg (sub_nonneg.mpr h12)] at h2
            linarith
          refine ⟨by linarith, fun _ => by linarith, by linarith [hp_pos_opt hp_pos],
            fun i hi hgt => ?_⟩
          rcases hONext_cases i hi with ⟨hiO, _⟩ | ⟨_, _⟩
          · exfalso; linarith [hO_le_x1 i hiO, abs_of_nonneg (sub_nonneg.mpr hx1_ge)]
          · linarith [htwo_R i]
        · push Not at h12
          have hxN' : xNext = x₁ - (tNext - (t + (x₁ - x))) := by
            rw [hxN, abs_of_nonneg (sub_nonneg.mpr hx1_ge)]; simp [not_le.mpr h12]
          have hxN_ge2 : x₂ ≤ xNext := by
            rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_neg (sub_neg.mpr h12)] at h2
            linarith
          have hxN_le1 : xNext ≤ x₁ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge)] at h1; linarith
          have hxN_ge_p : p ≤ xNext := hx2_ge_p.trans hxN_ge2
          refine ⟨(le_of_lt hp_pos).trans hxN_ge_p, fun hlt => by linarith, by linarith,
            fun i hi hgt => ?_⟩
          rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
          · exfalso
            apply hnhit
            apply hhit2
            · rw [min_eq_right hxN_le1]; exact le_of_lt hgt
            · rw [max_eq_left hxN_le1]; exact hO_le_x1 i hiO
          · have herr := abs_sub_pred_le_maxPredErr Q P i
            have hpi := (farFirstNextPred_pos_spec P U hp_pos).2 i hiU
            have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
            linarith [(abs_le.mp herr).2, le_abs_self (Q.req i).pos]
      · have h2p : ¬ x₂ ≤ p := by
          intro h
          have h2eq : x₂ = p := le_antisymm h hx2_ge_p
          have habs0 : |p - x₂| = 0 := by rw [h2eq, sub_self, abs_zero]
          linarith
        have hxN_ge_p : p ≤ xNext := by
          rw [hxN]; simp only [h2p, ↓reduceIte]
          rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h2p))] at h3
          linarith
        have hxN_le2 : xNext ≤ x₂ := by
          rw [hxN]; simp only [h2p, ↓reduceIte]; linarith
        have htxN_opt : tNext + xNext ≤ closedOpt Q + M := by
          by_cases h12 : x₁ ≤ x₂
          · have hx2_eq_x1 : x₂ = x₁ := by
              rcases hx2_eq with h | h
              · have hp_lt : p < x₂ := lt_of_not_ge h2p
                have hle : p ≤ x₁ := by
                  by_contra hgt; push Not at hgt
                  rw [h, max_eq_right (le_of_lt hgt)] at hp_lt; exact lt_irrefl _ hp_lt
                rw [h, max_eq_left hle]
              · exact le_antisymm h h12
            rw [hxN]; simp only [h2p, ↓reduceIte]
            rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge), hx2_eq_x1, sub_self, abs_zero]
            linarith
          · push Not at h12
            rw [hxN]; simp only [h2p, ↓reduceIte]
            rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_neg (sub_neg.mpr h12)]
            linarith
        refine ⟨(le_of_lt hp_pos).trans hxN_ge_p, fun hlt => by linarith, htxN_opt,
          fun i hi hgt => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
        · exfalso
          apply hnhit
          by_cases hle2 : (Q.req i).pos ≤ x₂
          · apply hhit3
            · rw [min_eq_right hxN_le2]; exact le_of_lt hgt
            · rw [max_eq_left hxN_le2]; exact hle2
          · push Not at hle2
            apply hhit2
            · exact (min_le_right x₁ x₂).trans (le_of_lt hle2)
            · exact (hO_le_x1 i hiO).trans (le_max_left x₁ x₂)
        · have herr := abs_sub_pred_le_maxPredErr Q P i
          have hpi := (farFirstNextPred_pos_spec P U hp_pos).2 i hiU
          have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
          linarith [(abs_le.mp herr).2, le_abs_self (Q.req i).pos]
      · refine ⟨by rw [hxN]; exact le_of_lt hp_pos, fun hlt => by linarith,
          by rw [hxN]; exact hp_pos_opt hp_pos, fun i hi hgt => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
        · exfalso
          apply hnhit
          by_cases hle2 : (Q.req i).pos ≤ x₂
          · apply hhit3
            · rw [min_eq_right hx2_ge_p]; linarith
            · rw [max_eq_left hx2_ge_p]; exact hle2
          · push Not at hle2
            apply hhit2
            · exact (min_le_right x₁ x₂).trans (le_of_lt hle2)
            · exact (hO_le_x1 i hiO).trans (le_max_left x₁ x₂)
        · have herr := abs_sub_pred_le_maxPredErr Q P i
          have hpi := (farFirstNextPred_pos_spec P U hp_pos).2 i hiU
          have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
          rw [hxN]; linarith [(abs_le.mp herr).2, le_abs_self (Q.req i).pos]
    · -- Subcase 1B: `p ≤ 0` (`pSide = false`), transitions to Phase 1 / Phase 2 / Phase 3
      have hp_le0 : p ≤ 0 := not_lt.mp hp_pos
      have hall_pos_rel : ∀ i : Fin (n + 1), 0 < P.pred i → (Q.req i).rel ≤ t := by
        intro i hpi
        by_contra hlt; push Not at hlt
        have := farFirstNextPred_nonpos_spec P U hp_le0 i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        linarith
      have hpS : pSide = false := by
        unfold pSide
        rcases eq_or_lt_of_le hp_le0 with hp0 | hpneg
        · simp [hp0, hps]
        · simp [ne_of_lt hpneg, not_lt.mpr (le_of_lt hpneg)]
      have hx2_le_p : x₂ ≤ p := by simp only [x₂, hpS]; exact extSet_false_le (Or.inr rfl)
      have hx2_le0 : x₂ ≤ 0 := hx2_le_p.trans hp_le0
      have hx2_le1 : x₂ ≤ x₁ := hx2_le0.trans (hx_nn.trans hx1_ge)
      have hx2_geL : leftExt Q ≤ x₂ ∨ x₂ = p := by
        rcases exists_eq_extSet_false Opos p with h | ⟨y, hyO, hyeq⟩
        · right; simp only [x₂, hpS]; exact h
        · left
          have : x₂ = y := by simp only [x₂, hpS]; exact hyeq
          rcases Finset.mem_image.mp hyO with ⟨i, _, rfl⟩
          rw [this]; exact leftExt_le Q i
      have hO_ge_x2 : ∀ i ∈ O, x₂ ≤ (Q.req i).pos := fun i hi => by
        simp only [x₂, hpS]
        exact extSet_false_le (Or.inl (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      have hmon_p := farFirstNextPred_mono_neg P hU_sub hp_le0
      set t_e := t + (x₁ - x) + x₁
      have hte_opt : t_e ≤ closedOpt Q + M := by linarith
      have hte_ge_t : t ≤ t_e := by linarith
      rcases hcases with ⟨h1, hxN, _⟩ | ⟨h1, h2, hxN, _, hhit2⟩ |
          ⟨h2, h3, hxN, _, hhit2, hhit3⟩ | ⟨h3, hxN, _, hhit2, hhit3⟩
      · left
        have hxN' : xNext = x + (tNext - t) := by rw [hxN]; simp [hx1_ge]
        have hxN_le1 : xNext ≤ x₁ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge)] at h1; linarith
        refine ⟨by linarith, fun hlt => by linarith [hmon_p.2], by linarith, fun i hi hgt => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, _⟩ | ⟨hirel, hiU⟩
        · linarith [hO_le_x1 i hiO]
        · have herr := abs_sub_pred_le_maxPredErr Q P i
          have hpi := farFirstNextPred_nonpos_spec P U hp_le0 i hiU
          have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
          linarith [(abs_le.mp herr).2, le_abs_self (Q.req i).pos]
      · have hxN' : xNext = x₁ - (tNext - (t + (x₁ - x))) := by
          rw [hxN, abs_of_nonneg (sub_nonneg.mpr hx1_ge)]
          by_cases h12 : x₁ ≤ x₂
          · have h12eq : x₁ = x₂ := le_antisymm h12 hx2_le1
            have habs0 : |x₂ - x₁| = 0 := by rw [h12eq, sub_self, abs_zero]
            linarith
          · simp [h12]
        have hxN_le1 : xNext ≤ x₁ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge)] at h1; linarith
        have hxN_ge2 : x₂ ≤ xNext := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_nonpos (sub_nonpos.mpr hx2_le1)] at h2
          linarith
        by_cases hxN_nn : 0 ≤ xNext
        · left
          refine ⟨hxN_nn, fun hlt => by linarith [hmon_p.2], by linarith, fun i hi hgt => ?_⟩
          rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
          · exfalso
            apply hnhit
            apply hhit2
            · rw [min_eq_right hxN_le1]; exact le_of_lt hgt
            · rw [max_eq_left hxN_le1]; exact hO_le_x1 i hiO
          · have herr := abs_sub_pred_le_maxPredErr Q P i
            have hpi := farFirstNextPred_nonpos_spec P U hp_le0 i hiU
            have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
            linarith [(abs_le.mp herr).2, le_abs_self (Q.req i).pos]
        · push Not at hxN_nn
          right; left
          have hte_le_tN : t_e ≤ tNext := by linarith
          have hall_pos_served : ∀ i : Fin (n + 1), (Q.req i).rel ≤ t_e → 0 < (Q.req i).pos →
              i ∈ SNext' := by
            intro i hirel hipos
            have hrel_t : (Q.req i).rel ≤ t := by
              by_contra hlt; push Not at hlt; linarith [hno_mid i hlt]
            apply (mem_updateServed Q tNext SNext _ i).mpr; left
            apply (mem_updateServed Q t S' _ i).mpr
            by_cases hiS' : i ∈ S'
            · exact Or.inl hiS'
            · right
              refine ⟨hrel_t, hhit2 (Q.req i).pos ?_ ?_⟩
              · rw [min_eq_right hxN_le1]; linarith
              · rw [max_eq_left hxN_le1]
                exact hO_le_x1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel_t, hiS'⟩)
          have hneg_bound : tNext - xNext ≤ max (closedOpt Q + M) (t_e + 2 * |leftExt Q|) := by
            rcases hx2_geL with hL | h2p
            · exact (show tNext - xNext ≤ t_e + 2 * |leftExt Q| by
                rw [abs_of_nonpos (leftExt_nonpos Q)]; linarith).trans (le_max_right _ _)
            · have hpneg : p < 0 := lt_of_le_of_lt (h2p ▸ hxN_ge2) hxN_nn
              exact (show tNext - xNext ≤ closedOpt Q + M by linarith [hp_neg_opt hpneg]).trans
                (le_max_left _ _)
          refine ⟨t_e, ht0.trans hte_ge_t, hte_le_tN, hte_opt, hxN_nn, hmon_p.2,
            fun i hpi => (hall_pos_rel i hpi).trans hte_ge_t, hall_pos_served,
            fun _ => by linarith, hneg_bound, fun i _ _ => ?_⟩
          have hL : leftExt Q ≤ (Q.req i).pos := leftExt_le Q i
          exact (show tNext - 2 * (Q.req i).pos + xNext ≤ t_e + 2 * |leftExt Q| by
            rw [abs_of_nonpos (leftExt_nonpos Q)]; linarith).trans (le_max_right _ _)
      · have hx2_lt_p : x₂ < p := by
          by_contra hge; push Not at hge
          have h2eq : x₂ = p := le_antisymm hx2_le_p hge
          have habs0 : |p - x₂| = 0 := by rw [h2eq, sub_self, abs_zero]
          linarith
        have hxN' : xNext = x₂ + (tNext - (t + (x₁ - x) + (x₁ - x₂))) := by
          rw [hxN, abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_nonpos (sub_nonpos.mpr hx2_le1)]
          simp [le_of_lt hx2_lt_p]
        have hxN_lt_p : xNext < p := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_nonpos (sub_nonpos.mpr hx2_le1),
            abs_of_nonneg (sub_nonneg.mpr (le_of_lt hx2_lt_p))] at h3
          linarith
        have hxN_ge2 : x₂ ≤ xNext := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_nonpos (sub_nonpos.mpr hx2_le1)] at h2
          linarith
        have hte_le_tN : t_e ≤ tNext := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_nonpos (sub_nonpos.mpr hx2_le1)] at h2
          linarith
        right; left
        have hall_pos_served : ∀ i : Fin (n + 1), (Q.req i).rel ≤ t_e → 0 < (Q.req i).pos →
            i ∈ SNext' := by
          intro i hirel hipos
          have hrel_t : (Q.req i).rel ≤ t := by
            by_contra hlt; push Not at hlt; linarith [hno_mid i hlt]
          apply (mem_updateServed Q tNext SNext _ i).mpr; left
          apply (mem_updateServed Q t S' _ i).mpr
          by_cases hiS' : i ∈ S'
          · exact Or.inl hiS'
          · right
            refine ⟨hrel_t, hhit2 (Q.req i).pos ?_ ?_⟩
            · rw [min_eq_right hx2_le1]; linarith
            · rw [max_eq_left hx2_le1]
              exact hO_le_x1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel_t, hiS'⟩)
        have hneg_bound : tNext - xNext ≤ max (closedOpt Q + M) (t_e + 2 * |leftExt Q|) := by
          rcases hx2_geL with hL | h2p
          · exact (show tNext - xNext ≤ t_e + 2 * |leftExt Q| by
              rw [abs_of_nonpos (leftExt_nonpos Q)]; linarith).trans (le_max_right _ _)
          · exact absurd h2p (ne_of_lt hx2_lt_p)
        refine ⟨t_e, ht0.trans hte_ge_t, hte_le_tN, hte_opt, hxN_lt_p.trans_le hp_le0, hmon_p.2,
          fun i hpi => (hall_pos_rel i hpi).trans hte_ge_t, hall_pos_served,
          fun hlt => by linarith [hmon_p.1], hneg_bound, fun i hi hlt => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
        · exfalso
          apply hnhit
          apply hhit3
          · rw [min_eq_left hxN_ge2]; exact hO_ge_x2 i hiO
          · rw [max_eq_right hxN_ge2]; exact le_of_lt hlt
        · have herr := abs_sub_pred_le_maxPredErr Q P i
          have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
          have hpi_ge : p ≤ P.pred i := by
            rcases eq_or_lt_of_le hp_le0 with hp0 | hpneg
            · rw [farFirstNextPred_zero_spec P U hp0 i hiU, hp0]
            · exact (farFirstNextPred_neg_spec P U hpneg).2.2 i hiU
          exact (show tNext - 2 * (Q.req i).pos + xNext ≤ closedOpt Q + M by
            linarith [(abs_le.mp herr).1, neg_le_abs (Q.req i).pos]).trans (le_max_left _ _)
      · rcases eq_or_lt_of_le hp_le0 with hp0 | hpneg
        · right; right
          have hpNext0 : pNext = 0 := le_antisymm hmon_p.2 (by linarith [hmon_p.1])
          refine ⟨hpNext0, by rw [hxN, hp0, abs_zero]; exact hM0, fun i hi => ?_⟩
          rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨_, hiU⟩
          · exfalso
            apply hnhit
            apply hhit2
            · rw [min_eq_right hx2_le1]; exact hO_ge_x2 i hiO
            · rw [max_eq_left hx2_le1]; exact hO_le_x1 i hiO
          · have hpi0 := farFirstNextPred_zero_spec P U hp0 i hiU
            have herr := abs_sub_pred_le_maxPredErr Q P i
            simpa [hpi0] using herr
        · right; left
          have hte_lt_tN : t_e < tNext := by
            rw [abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_nonpos (sub_nonpos.mpr hx2_le1),
              abs_of_nonneg (sub_nonneg.mpr hx2_le_p)] at h3
            linarith
          have hte_le_tN : t_e ≤ tNext := le_of_lt hte_lt_tN
          have hall_pos_served : ∀ i : Fin (n + 1), (Q.req i).rel ≤ t_e → 0 < (Q.req i).pos →
              i ∈ SNext' := by
            intro i hirel hipos
            have hrel_t : (Q.req i).rel ≤ t := by
              by_contra hlt; push Not at hlt; linarith [hno_mid i hlt]
            apply (mem_updateServed Q tNext SNext _ i).mpr; left
            apply (mem_updateServed Q t S' _ i).mpr
            by_cases hiS' : i ∈ S'
            · exact Or.inl hiS'
            · right
              refine ⟨hrel_t, hhit2 (Q.req i).pos ?_ ?_⟩
              · rw [min_eq_right hx2_le1]; linarith
              · rw [max_eq_left hx2_le1]
                exact hO_le_x1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel_t, hiS'⟩)
          have hneg_bound : tNext - xNext ≤ max (closedOpt Q + M) (t_e + 2 * |leftExt Q|) := by
            rw [hxN]; exact (hp_neg_opt hpneg).trans (le_max_left _ _)
          refine ⟨t_e, ht0.trans hte_ge_t, hte_le_tN, hte_opt, by rw [hxN]; exact hpneg, hmon_p.2,
            fun i hpi => (hall_pos_rel i hpi).trans hte_ge_t, hall_pos_served,
            fun hlt => by linarith [hmon_p.1], hneg_bound, fun i hi hlt => ?_⟩
          rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
          · exfalso
            apply hnhit
            apply hhit3
            · rw [min_eq_left hx2_le_p]; exact hO_ge_x2 i hiO
            · rw [max_eq_right hx2_le_p]; linarith
          · have herr := abs_sub_pred_le_maxPredErr Q P i
            have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
            have hpi_ge := (farFirstNextPred_neg_spec P U hpneg).2.2 i hiU
            exact (show tNext - 2 * (Q.req i).pos + xNext ≤ closedOpt Q + M by
              rw [hxN]; linarith [(abs_le.mp herr).1, neg_le_abs (Q.req i).pos]).trans
                (le_max_left _ _)
  · -- === STATE 2: `InPhase2 t_e` ===
    rcases hP2 with ⟨t_e, hte0, hte_le_t, hte_opt, hx_neg, hp_le0, hall_pos_rel,
      hall_pos_serv, hpx_eq, htx_bound, hO_bound⟩
    change p ≤ 0 at hp_le0
    change p < x → t + x = t_e at hpx_eq
    have hps : posSide = false := by
      unfold posSide; simp [ne_of_lt hx_neg, not_lt.mpr (le_of_lt hx_neg)]
    have hx1_le : x₁ ≤ x := by simp only [x₁, hps]; exact extSet_false_le (Or.inr rfl)
    have hO_ge_x1 : ∀ i ∈ O, x₁ ≤ (Q.req i).pos := fun i hi => by
      simp only [x₁, hps]
      exact extSet_false_le (Or.inl (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    have hW2 : t - 2 * x₁ + x ≤ max (closedOpt Q + M) (t_e + 2 * |leftExt Q|) := by
      rcases exists_eq_extSet_false Opos x with h | ⟨y, hyO, hyeq⟩
      · have : x₁ = x := by simp only [x₁, hps]; exact h
        rw [this]; linarith
      · have hx1y : x₁ = y := by simp only [x₁, hps]; exact hyeq
        rcases Finset.mem_image.mp hyO with ⟨i, hiO, rfl⟩
        rw [hx1y]
        by_cases hlt : (Q.req i).pos < x
        · exact hO_bound i hiO hlt
        · linarith
    have hmon_p := farFirstNextPred_mono_neg P hU_sub hp_le0
    have hS'_sub : S' ⊆ SNext' := fun i hi =>
      (mem_updateServed Q tNext SNext _ i).mpr
        (Or.inl ((mem_updateServed Q t S' _ i).mpr (Or.inl hi)))
    rcases eq_or_lt_of_le hp_le0 with hp0 | hpneg
    · -- Subcase 2A: `p = 0` (`pSide = true`)
      have hpS : pSide = true := by unfold pSide; simp [hp0, hps]
      have hpNext0 : pNext = 0 := le_antisymm hmon_p.2 (by linarith [hmon_p.1])
      have hx2_ge0 : 0 ≤ x₂ := by simp only [x₂, hpS, hp0]; exact le_extSet_true (Or.inr rfl)
      have hx2_leM : x₂ ≤ M := by
        simp only [x₂, hpS, hp0]
        refine extSet_true_le hM0 fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨i, hiO, rfl⟩
        have hiO' := (Finset.mem_filter.mp hiO).2.2
        by_cases hipos : 0 < (Q.req i).pos
        · have hrel_gt : t_e < (Q.req i).rel := by
            by_contra hle; push Not at hle
            exact hiO' (hall_pos_serv i hle hipos)
          have hpi_le0 : P.pred i ≤ 0 := by
            by_contra hgt; push Not at hgt
            linarith [hall_pos_rel i hgt]
          have herr := abs_sub_pred_le_maxPredErr Q P i
          linarith [(abs_le.mp herr).2]
        · linarith
      have hO_le_x2 : ∀ i ∈ O, (Q.req i).pos ≤ x₂ := fun i hi => by
        simp only [x₂, hpS]
        exact le_extSet_true (Or.inl (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      rcases hcases with ⟨h1, hxN, _⟩ | ⟨h1, h2, hxN, _, hhit2⟩ |
          ⟨h2, h3, hxN, _, hhit2, _⟩ | ⟨_, hxN, _, hhit2, _⟩
      · right; left
        have hxN' : xNext = x - (tNext - t) := by
          rw [hxN]
          by_cases hle : x ≤ x₁
          · have : x₁ = x := le_antisymm hx1_le hle
            rw [this, sub_self, abs_zero, add_zero] at h1; linarith
          · simp [hle]
        have hxN_ge1 : x₁ ≤ xNext := by
          rw [abs_of_nonpos (sub_nonpos.mpr hx1_le)] at h1; linarith
        refine ⟨t_e, hte0, hte_le_t.trans (le_of_lt ht_lt), hte_opt, by linarith,
          le_of_eq hpNext0, hall_pos_rel, fun i h1 h2 => hS'_sub (hall_pos_serv i h1 h2),
          fun hlt => by linarith, by linarith, fun i hi hlt => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, _⟩ | ⟨hirel, hiU⟩
        · linarith [hO_ge_x1 i hiO]
        · have hpi0 := farFirstNextPred_zero_spec P U hp0 i hiU
          have herr := abs_sub_pred_le_maxPredErr Q P i
          have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
          exact (show tNext - 2 * (Q.req i).pos + xNext ≤ closedOpt Q + M by
            linarith [(abs_le.mp herr).1, neg_le_abs (Q.req i).pos]).trans (le_max_left _ _)
      · have hxN' : xNext = x₁ + (tNext - (t + (x - x₁))) := by
          rw [hxN, abs_of_nonpos (sub_nonpos.mpr hx1_le)]
          simp [hx1_le.trans ((le_of_lt hx_neg).trans hx2_ge0)]
        have hxN_ge1 : x₁ ≤ xNext := by
          rw [abs_of_nonpos (sub_nonpos.mpr hx1_le)] at h1; linarith
        have hxN_le2 : xNext ≤ x₂ := by
          rw [abs_of_nonpos (sub_nonpos.mpr hx1_le),
            abs_of_nonneg (sub_nonneg.mpr (hx1_le.trans ((le_of_lt hx_neg).trans hx2_ge0)))] at h2
          linarith
        by_cases hxN_neg : xNext < 0
        · right; left
          refine ⟨t_e, hte0, hte_le_t.trans (le_of_lt ht_lt), hte_opt, hxN_neg,
            le_of_eq hpNext0, hall_pos_rel, fun i h1 h2 => hS'_sub (hall_pos_serv i h1 h2),
            fun hlt => by linarith, by linarith, fun i hi hlt => ?_⟩
          rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
          · exfalso
            apply hnhit
            apply hhit2
            · rw [min_eq_left hxN_ge1]; exact hO_ge_x1 i hiO
            · rw [max_eq_right hxN_ge1]; exact le_of_lt hlt
          · have hpi0 := farFirstNextPred_zero_spec P U hp0 i hiU
            have herr := abs_sub_pred_le_maxPredErr Q P i
            have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
            exact (show tNext - 2 * (Q.req i).pos + xNext ≤ closedOpt Q + M by
              linarith [(abs_le.mp herr).1, neg_le_abs (Q.req i).pos]).trans (le_max_left _ _)
        · push Not at hxN_neg
          right; right
          refine ⟨hpNext0, abs_le.mpr ⟨by linarith, hxN_le2.trans hx2_leM⟩, fun i hi => ?_⟩
          rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨_, hiU⟩
          · have hgt : xNext < (Q.req i).pos := by
              by_contra hle; push Not at hle
              apply hnhit
              apply hhit2
              · rw [min_eq_left hxN_ge1]; exact hO_ge_x1 i hiO
              · rw [max_eq_right hxN_ge1]; exact hle
            exact abs_le.mpr ⟨by linarith, (hO_le_x2 i hiO).trans hx2_leM⟩
          · have hpi0 := farFirstNextPred_zero_spec P U hp0 i hiU
            have herr := abs_sub_pred_le_maxPredErr Q P i
            simpa [hpi0] using herr
      · right; right
        have hxN_bounds : 0 ≤ xNext ∧ xNext ≤ x₂ := by
          rw [hxN, hp0]
          by_cases h20 : x₂ ≤ 0
          · have h2eq : x₂ = 0 := le_antisymm h20 hx2_ge0
            have habs0 : |p - x₂| = 0 := by rw [hp0, h2eq, sub_self, abs_zero]
            linarith
          · simp only [h20, ↓reduceIte]
            rw [hp0, abs_of_neg (sub_neg.mpr (lt_of_not_ge h20))] at h3
            exact ⟨by linarith, by linarith⟩
        refine ⟨hpNext0, abs_le.mpr ⟨by linarith, hxN_bounds.2.trans hx2_leM⟩, fun i hi => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨_, hiU⟩
        · exfalso
          apply hnhit
          apply hhit2
          · rw [min_eq_left (hx1_le.trans ((le_of_lt hx_neg).trans hx2_ge0))]; exact hO_ge_x1 i hiO
          · rw [max_eq_right (hx1_le.trans ((le_of_lt hx_neg).trans hx2_ge0))]; exact hO_le_x2 i hiO
        · have hpi0 := farFirstNextPred_zero_spec P U hp0 i hiU
          have herr := abs_sub_pred_le_maxPredErr Q P i
          simpa [hpi0] using herr
      · right; right
        refine ⟨hpNext0, by rw [hxN, hp0, abs_zero]; exact hM0, fun i hi => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨_, hiU⟩
        · exfalso
          apply hnhit
          apply hhit2
          · rw [min_eq_left (hx1_le.trans ((le_of_lt hx_neg).trans hx2_ge0))]; exact hO_ge_x1 i hiO
          · rw [max_eq_right (hx1_le.trans ((le_of_lt hx_neg).trans hx2_ge0))]; exact hO_le_x2 i hiO
        · have hpi0 := farFirstNextPred_zero_spec P U hp0 i hiU
          have herr := abs_sub_pred_le_maxPredErr Q P i
          simpa [hpi0] using herr
    · -- Subcase 2B: `p < 0` (`pSide = false`), stays in Phase 2
      have hpS : pSide = false := by
        unfold pSide; simp [ne_of_lt hpneg, not_lt.mpr (le_of_lt hpneg)]
      have hx2_le_p : x₂ ≤ p := by simp only [x₂, hpS]; exact extSet_false_le (Or.inr rfl)
      have hx2_cases : x₂ = min x₁ p ∨ x₁ ≤ x₂ := by
        by_cases h1p : x₁ ≤ p
        · right
          simp only [x₂, hpS]
          exact le_extSet_false h1p (fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨i, hiO, rfl⟩; exact hO_ge_x1 i hiO)
        · left
          push Not at h1p
          rw [min_eq_right (le_of_lt h1p)]
          apply le_antisymm hx2_le_p
          simp only [x₂, hpS]
          exact le_extSet_false le_rfl (fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨i, hiO, rfl⟩
            exact (le_of_lt h1p).trans (hO_ge_x1 i hiO))
      right; left
      rcases hcases with ⟨h1, hxN, _⟩ | ⟨h1, h2, hxN, _, hhit2⟩ |
          ⟨h2, h3, hxN, _, hhit2, hhit3⟩ | ⟨_, hxN, _, hhit2, hhit3⟩
      · have hxN' : xNext = x - (tNext - t) := by
          rw [hxN]
          by_cases hle : x ≤ x₁
          · have : x₁ = x := le_antisymm hx1_le hle
            rw [this, sub_self, abs_zero, add_zero] at h1; linarith
          · simp [hle]
        have hxN_ge1 : x₁ ≤ xNext := by
          rw [abs_of_nonpos (sub_nonpos.mpr hx1_le)] at h1; linarith
        refine ⟨t_e, hte0, hte_le_t.trans (le_of_lt ht_lt), hte_opt, by linarith, hmon_p.2,
          hall_pos_rel, fun i h1 h2 => hS'_sub (hall_pos_serv i h1 h2),
          fun hlt => by linarith [hpx_eq (by linarith [hmon_p.1])], by linarith, fun i hi hlt => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, _⟩ | ⟨hirel, hiU⟩
        · linarith [hO_ge_x1 i hiO]
        · by_cases hlep : xNext ≤ p
          · have herr := abs_sub_pred_le_maxPredErr Q P i
            have hpi := (farFirstNextPred_neg_spec P U hpneg).2.2 i hiU
            have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
            exact (show tNext - 2 * (Q.req i).pos + xNext ≤ closedOpt Q + M by
              linarith [(abs_le.mp herr).1, neg_le_abs (Q.req i).pos]).trans (le_max_left _ _)
          · push Not at hlep
            have hteq : t + x = t_e := hpx_eq (by linarith)
            have hL : leftExt Q ≤ (Q.req i).pos := leftExt_le Q i
            exact (show tNext - 2 * (Q.req i).pos + xNext ≤ t_e + 2 * |leftExt Q| by
              rw [abs_of_nonpos (leftExt_nonpos Q)]; linarith).trans (le_max_right _ _)
      · by_cases h21 : x₂ ≤ x₁
        · have hlt21 : x₂ < x₁ := by
            by_contra hge; push Not at hge
            have h12eq : x₁ = x₂ := le_antisymm hge h21
            have habs0 : |x₂ - x₁| = 0 := by rw [h12eq, sub_self, abs_zero]
            linarith
          have hx2_eq_p : x₂ = p := by
            rcases hx2_cases with h | h
            · have hp_lt : p < x₁ := by
                by_contra hle; push Not at hle
                rw [h, min_eq_left hle] at hlt21; exact lt_irrefl _ hlt21
              rw [h, min_eq_right (le_of_lt hp_lt)]
            · linarith
          have hxN' : xNext = x₁ - (tNext - (t + (x - x₁))) := by
            rw [hxN, abs_of_nonpos (sub_nonpos.mpr hx1_le)]; simp [not_le.mpr hlt21]
          have hteq : t + x = t_e := hpx_eq (by linarith)
          have hxN_ge_p : p ≤ xNext := by
            rw [abs_of_nonpos (sub_nonpos.mpr hx1_le), abs_of_neg (sub_neg.mpr hlt21)] at h2
            linarith
          have hxN_neg : xNext < 0 := by linarith [abs_of_nonpos (sub_nonpos.mpr hx1_le)]
          have htxN_b : tNext - xNext ≤ max (closedOpt Q + M) (t_e + 2 * |leftExt Q|) :=
            (show tNext - xNext ≤ closedOpt Q + M by linarith [hp_neg_opt hpneg]).trans
              (le_max_left _ _)
          refine ⟨t_e, hte0, hte_le_t.trans (le_of_lt ht_lt), hte_opt, hxN_neg, hmon_p.2,
            hall_pos_rel, fun i h1 h2 => hS'_sub (hall_pos_serv i h1 h2),
            fun _ => by linarith, htxN_b, fun i hi _ => ?_⟩
          rcases hONext_cases i hi with ⟨hiO, _⟩ | ⟨_, _⟩
          · exfalso; linarith [hO_ge_x1 i hiO, abs_of_nonpos (sub_nonpos.mpr hx1_le)]
          · have hL : leftExt Q ≤ (Q.req i).pos := leftExt_le Q i
            exact (show tNext - 2 * (Q.req i).pos + xNext ≤ t_e + 2 * |leftExt Q| by
              rw [abs_of_nonpos (leftExt_nonpos Q)]; linarith).trans (le_max_right _ _)
        · push Not at h21
          have hxN' : xNext = x₁ + (tNext - (t + (x - x₁))) := by
            rw [hxN, abs_of_nonpos (sub_nonpos.mpr hx1_le)]; simp [le_of_lt h21]
          have hxN_ge1 : x₁ ≤ xNext := by
            rw [abs_of_nonpos (sub_nonpos.mpr hx1_le)] at h1; linarith
          have hxN_le2 : xNext ≤ x₂ := by
            rw [abs_of_nonpos (sub_nonpos.mpr hx1_le), abs_of_pos (sub_pos.mpr h21)] at h2
            linarith
          have hxN_le_p : xNext ≤ p := hxN_le2.trans hx2_le_p
          refine ⟨t_e, hte0, hte_le_t.trans (le_of_lt ht_lt), hte_opt, hxN_le_p.trans_lt hpneg,
            hmon_p.2, hall_pos_rel, fun i h1 h2 => hS'_sub (hall_pos_serv i h1 h2),
            fun hlt => by linarith [hmon_p.1], by linarith, fun i hi hlt => ?_⟩
          rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
          · exfalso
            apply hnhit
            apply hhit2
            · rw [min_eq_left hxN_ge1]; exact hO_ge_x1 i hiO
            · rw [max_eq_right hxN_ge1]; exact le_of_lt hlt
          · have herr := abs_sub_pred_le_maxPredErr Q P i
            have hpi := (farFirstNextPred_neg_spec P U hpneg).2.2 i hiU
            have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
            exact (show tNext - 2 * (Q.req i).pos + xNext ≤ closedOpt Q + M by
              linarith [(abs_le.mp herr).1, neg_le_abs (Q.req i).pos]).trans (le_max_left _ _)
      · have hx2_lt_p : x₂ < p := by
          by_contra hge; push Not at hge
          have h2eq : x₂ = p := le_antisymm hx2_le_p hge
          have habs0 : |p - x₂| = 0 := by rw [h2eq, sub_self, abs_zero]
          linarith
        have hx1_le2 : x₁ ≤ x₂ := by
          rcases hx2_cases with h | h
          · have : x₁ ≤ p := by
              by_contra hgt; push Not at hgt
              rw [h, min_eq_right (le_of_lt hgt)] at hx2_lt_p; exact lt_irrefl p hx2_lt_p
            rw [h, min_eq_left this]
          · exact h
        have hxN' : xNext = x₂ + (tNext - (t + (x - x₁) + (x₂ - x₁))) := by
          rw [hxN, abs_of_nonpos (sub_nonpos.mpr hx1_le), abs_of_nonneg (sub_nonneg.mpr hx1_le2)]
          simp [le_of_lt hx2_lt_p]
        have hxN_ge2 : x₂ ≤ xNext := by
          rw [abs_of_nonpos (sub_nonpos.mpr hx1_le), abs_of_nonneg (sub_nonneg.mpr hx1_le2)] at h2
          linarith
        have hxN_lt_p : xNext < p := by
          rw [abs_of_nonpos (sub_nonpos.mpr hx1_le), abs_of_nonneg (sub_nonneg.mpr hx1_le2),
            abs_of_pos (sub_pos.mpr hx2_lt_p)] at h3
          linarith
        refine ⟨t_e, hte0, hte_le_t.trans (le_of_lt ht_lt), hte_opt, hxN_lt_p.trans hpneg,
          hmon_p.2, hall_pos_rel, fun i h1 h2 => hS'_sub (hall_pos_serv i h1 h2),
          fun hlt => by linarith [hmon_p.1], by linarith, fun i hi hlt => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
        · exfalso
          apply hnhit
          by_cases hge2 : x₂ ≤ (Q.req i).pos
          · apply hhit3
            · rw [min_eq_left hxN_ge2]; exact hge2
            · rw [max_eq_right hxN_ge2]; exact le_of_lt hlt
          · push Not at hge2
            apply hhit2
            · rw [min_eq_left hx1_le2]; exact hO_ge_x1 i hiO
            · rw [max_eq_right hx1_le2]; exact le_of_lt hge2
        · have herr := abs_sub_pred_le_maxPredErr Q P i
          have hpi := (farFirstNextPred_neg_spec P U hpneg).2.2 i hiU
          have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
          exact (show tNext - 2 * (Q.req i).pos + xNext ≤ closedOpt Q + M by
            linarith [(abs_le.mp herr).1, neg_le_abs (Q.req i).pos]).trans (le_max_left _ _)
      · have htxN_b : tNext - xNext ≤ max (closedOpt Q + M) (t_e + 2 * |leftExt Q|) := by
          rw [hxN]; exact (hp_neg_opt hpneg).trans (le_max_left _ _)
        refine ⟨t_e, hte0, hte_le_t.trans (le_of_lt ht_lt), hte_opt, by rw [hxN]; exact hpneg,
          hmon_p.2, hall_pos_rel, fun i h1 h2 => hS'_sub (hall_pos_serv i h1 h2),
          fun hlt => by linarith [hmon_p.1], htxN_b, fun i hi hlt => ?_⟩
        rcases hONext_cases i hi with ⟨hiO, hnhit⟩ | ⟨hirel, hiU⟩
        · exfalso
          apply hnhit
          by_cases hge2 : x₂ ≤ (Q.req i).pos
          · apply hhit3
            · rw [min_eq_left hx2_le_p]; exact hge2
            · rw [max_eq_right hx2_le_p]; linarith
          · push Not at hge2
            apply hhit2
            · exact (min_le_left x₁ x₂).trans (hO_ge_x1 i hiO)
            · exact (le_of_lt hge2).trans (le_max_right x₁ x₂)
        · have herr := abs_sub_pred_le_maxPredErr Q P i
          have hpi := (farFirstNextPred_neg_spec P U hpneg).2.2 i hiU
          have hopt := rel_add_abs_le_closedOpt Q i; rw [hirel] at hopt
          rw [hxN]
          exact (show tNext - 2 * (Q.req i).pos + p ≤ closedOpt Q + M by
            linarith [(abs_le.mp herr).1, neg_le_abs (Q.req i).pos]).trans (le_max_left _ _)
  · -- === STATE 3: `InPhase3` ===
    rcases hP3 with ⟨hp0, hxM, hOM⟩
    change p = 0 at hp0
    right; right
    have hmon := farFirstNextPred_mono_neg P hU_sub (le_of_eq hp0)
    have hpNext0 : pNext = 0 := le_antisymm hmon.2 (by linarith [hmon.1])
    have hx1M : |x₁| ≤ M := by
      cases hps : posSide with
      | false =>
        rcases exists_eq_extSet_false Opos x with h | ⟨y, hyO, hyeq⟩
        · simp only [x₁, hps]; rwa [h]
        · rcases Finset.mem_image.mp hyO with ⟨i, hiO, rfl⟩
          simp only [x₁, hps]; rw [hyeq]; exact hOM i hiO
      | true =>
        rcases exists_eq_extSet_true Opos x with h | ⟨y, hyO, hyeq⟩
        · simp only [x₁, hps]; rwa [h]
        · rcases Finset.mem_image.mp hyO with ⟨i, hiO, rfl⟩
          simp only [x₁, hps]; rw [hyeq]; exact hOM i hiO
    have hx2M : |x₂| ≤ M := by
      cases hps : pSide with
      | false =>
        rcases exists_eq_extSet_false Opos p with h | ⟨y, hyO, hyeq⟩
        · simp only [x₂, hps]; rw [h, hp0, abs_zero]; exact hM0
        · rcases Finset.mem_image.mp hyO with ⟨i, hiO, rfl⟩
          simp only [x₂, hps]; rw [hyeq]; exact hOM i hiO
      | true =>
        rcases exists_eq_extSet_true Opos p with h | ⟨y, hyO, hyeq⟩
        · simp only [x₂, hps]; rw [h, hp0, abs_zero]; exact hM0
        · rcases Finset.mem_image.mp hyO with ⟨i, hiO, rfl⟩
          simp only [x₂, hps]; rw [hyeq]; exact hOM i hiO
    have hxNM : |xNext| ≤ M := by
      have hseg_in : ∀ (a b : ℝ) (t0 : ℝ), |a| ≤ M → |b| ≤ M →
          t0 ≤ tNext → tNext < t0 + |b - a| →
          |if a ≤ b then a + (tNext - t0) else a - (tNext - t0)| ≤ M := by
        intro a b t0 ha hb hle' hlt'
        rw [abs_le] at ha hb ⊢
        by_cases hab : a ≤ b
        · simp only [hab, ↓reduceIte]
          rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hlt'
          constructor <;> linarith
        · simp only [hab, ↓reduceIte]
          rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hab))] at hlt'
          constructor <;> linarith
      rcases hcases with ⟨h1, hxN, _⟩ | ⟨h1, h2, hxN, _, _⟩ |
          ⟨h2, h3, hxN, _, _, _⟩ | ⟨_, hxN, _, _, _⟩
      · rw [hxN]; exact hseg_in x x₁ t hxM hx1M (le_of_lt ht_lt) h1
      · rw [hxN]; exact hseg_in x₁ x₂ (t + |x₁ - x|) hx1M hx2M h1 h2
      · rw [hxN]; exact hseg_in x₂ p (t + |x₁ - x| + |x₂ - x₁|) hx2M
          (by rw [hp0, abs_zero]; exact hM0) h2 h3
      · rw [hxN, hp0, abs_zero]; exact hM0
    refine ⟨hpNext0, hxNM, fun i hi => ?_⟩
    rcases hONext_cases i hi with ⟨hiO, _⟩ | ⟨_, hiU⟩
    · exact hOM i hiO
    · have hpi0 := farFirstNextPred_zero_spec P U hp0 i hiU
      have herr := abs_sub_pred_le_maxPredErr Q P i
      simpa [hpi0] using herr

private theorem farFirstRight_smooth {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (hside : |predRightExt P| ≥ |predLeftExt P|) (hM_lt : maxPredErr Q P < span Q) :
    closedMakespan Q (runPlanTraj Q (farFirstRightPlanner P)) ≤
      closedOpt Q + span Q + 3 * maxPredErr Q P := by
  classical
  set M := maxPredErr Q P
  have hM0 : 0 ≤ M := maxPredErr_nonneg Q P
  have hloc : |rightExt Q| ≥ |leftExt Q| - 2 * M := (lemma_LOCATIONS Q P).2 hside
  have h2L : 2 * |leftExt Q| ≤ span Q + 2 * M := by unfold span; linarith
  rcases farFirstRight_final_makespan Q P (FarFirstInv Q P)
      (farFirstRight_inv_init Q P) (farFirstRight_inv_step Q P) with
    ⟨xLast, SLast, hInv, _, hvalid⟩
  refine (closedMakespan_le hvalid).trans ?_
  set tL := lastRel Q
  set S' := updateServed Q tL SLast [(tL, xLast)]
  set Opos := unservPosOf Q S'
  set posSide : Bool := if xLast = 0 then true else decide (0 < xLast)
  set x₁ := extSet posSide Opos xLast
  set x₂ := extSet (!posSide) Opos 0
  have hO_mem : ∀ i : Fin (n + 1), i ∉ S' → i ∈ relUnservIdx Q tL S' := fun i hi =>
    (mem_relUnservIdx Q tL S' i).mpr ⟨rel_le_lastRel Q i, hi⟩
  have hO_bounds : ∀ y ∈ Opos, leftExt Q ≤ y ∧ y ≤ rightExt Q := by
    intro y hy
    rcases (mem_unservPosOf Q S' y).mp hy with ⟨i, _, rfl⟩
    exact ⟨leftExt_le Q i, le_rightExt Q i⟩
  rcases hInv with hP1 | hP2 | hP3
  · rcases hP1 with ⟨hx_nn, _, htx_opt, hO_bound⟩
    have hps : posSide = true := by
      unfold posSide
      rcases eq_or_lt_of_le hx_nn with rfl | hpos
      · simp
      · simp [ne_of_gt hpos, hpos]
    have hx1_ge : xLast ≤ x₁ := by simp only [x₁, hps]; exact le_extSet_true (Or.inr rfl)
    have hx2_le0 : x₂ ≤ 0 := by
      simp only [x₂, hps, Bool.not_true]; exact extSet_false_le (Or.inr rfl)
    have hx2_geL : leftExt Q ≤ x₂ := by
      simp only [x₂, hps, Bool.not_true]
      exact le_extSet_false (leftExt_nonpos Q) (fun y hy => (hO_bounds y hy).1)
    have hW1 : tL + 2 * x₁ - xLast ≤ closedOpt Q + M := by
      rcases exists_eq_extSet_true Opos xLast with h | ⟨y, hyO, hyeq⟩
      · have : x₁ = xLast := by simp only [x₁, hps]; exact h
        rw [this]; linarith
      · have hx1y : x₁ = y := by simp only [x₁, hps]; exact hyeq
        rcases (mem_unservPosOf Q S' y).mp hyO with ⟨i, hiO, rfl⟩
        rw [hx1y]
        by_cases hgt : (Q.req i).pos > xLast
        · exact hO_bound i (hO_mem i hiO) hgt
        · linarith
    have hcalc : tL + |x₁ - xLast| + |x₂ - x₁| + |0 - x₂| = tL + 2 * x₁ - xLast - 2 * x₂ := by
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      ring
    rw [hcalc]
    have hL_abs : -x₂ ≤ |leftExt Q| := by
      rw [abs_of_nonpos (leftExt_nonpos Q)]; linarith
    linarith
  · rcases hP2 with ⟨t_e, _, _, hte_opt, hx_neg, _, hall_pos_rel, hall_pos_serv, _, htx_b, hO_b⟩
    have hps : posSide = false := by
      unfold posSide; simp [ne_of_lt hx_neg, not_lt.mpr (le_of_lt hx_neg)]
    have hx1_le : x₁ ≤ xLast := by simp only [x₁, hps]; exact extSet_false_le (Or.inr rfl)
    have hx2_ge0 : 0 ≤ x₂ := by
      simp only [x₂, hps, Bool.not_false]; exact le_extSet_true (Or.inr rfl)
    have hW2 : tL - 2 * x₁ + xLast ≤ max (closedOpt Q + M) (t_e + 2 * |leftExt Q|) := by
      rcases exists_eq_extSet_false Opos xLast with h | ⟨y, hyO, hyeq⟩
      · have : x₁ = xLast := by simp only [x₁, hps]; exact h
        rw [this]; linarith
      · have hx1y : x₁ = y := by simp only [x₁, hps]; exact hyeq
        rcases (mem_unservPosOf Q S' y).mp hyO with ⟨i, hiO, rfl⟩
        rw [hx1y]
        by_cases hlt : (Q.req i).pos < xLast
        · exact hO_b i (hO_mem i hiO) hlt
        · linarith
    have hcalc : tL + |x₁ - xLast| + |x₂ - x₁| + |0 - x₂| = tL - 2 * x₁ + xLast + 2 * x₂ := by
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    rw [hcalc]
    rcases eq_or_lt_of_le hx2_ge0 with hx2_0 | hx2_pos
    · rw [← hx2_0]
      rcases le_max_iff.mp hW2 with h1 | h2
      · linarith [span_nonneg Q]
      · linarith
    · rcases exists_eq_extSet_true Opos 0 with h | ⟨y, hyO, hyeq⟩
      · exfalso; have : x₂ = 0 := by simp only [x₂, hps, Bool.not_false]; exact h
        linarith
      · have hx2y : x₂ = y := by simp only [x₂, hps, Bool.not_false]; exact hyeq
        rcases (mem_unservPosOf Q S' y).mp hyO with ⟨s, hs_ni, rfl⟩
        rw [hx2y] at hx2_pos ⊢
        have hte_lt : t_e < (Q.req s).rel := by
          by_contra hle; push Not at hle
          exact hs_ni (hall_pos_serv s hle hx2_pos)
        have hps_le0 : P.pred s ≤ 0 := by
          by_contra hgt; push Not at hgt
          linarith [hall_pos_rel s hgt]
        have herr_s := abs_sub_pred_le_maxPredErr Q P s
        have hqs_leM : (Q.req s).pos ≤ M := by linarith [(abs_le.mp herr_s).2]
        have hopt_s := rel_add_abs_le_closedOpt Q s
        rw [abs_of_pos hx2_pos] at hopt_s
        have hte_sharp : t_e + (Q.req s).pos ≤ closedOpt Q := by linarith
        rcases le_max_iff.mp hW2 with h1 | h2
        · linarith [span_nonneg Q]
        · linarith
  · rcases hP3 with ⟨_, hxM, hOM⟩
    have hx1M : |x₁| ≤ M := by
      cases hps : posSide with
      | false =>
        rcases exists_eq_extSet_false Opos xLast with h | ⟨y, hyO, hyeq⟩
        · simp only [x₁, hps]; rwa [h]
        · rcases (mem_unservPosOf Q S' y).mp hyO with ⟨i, hiO, rfl⟩
          simp only [x₁, hps]; rw [hyeq]; exact hOM i (hO_mem i hiO)
      | true =>
        rcases exists_eq_extSet_true Opos xLast with h | ⟨y, hyO, hyeq⟩
        · simp only [x₁, hps]; rwa [h]
        · rcases (mem_unservPosOf Q S' y).mp hyO with ⟨i, hiO, rfl⟩
          simp only [x₁, hps]; rw [hyeq]; exact hOM i (hO_mem i hiO)
    have hx2M : |x₂| ≤ M := by
      cases hps : !posSide with
      | false =>
        rcases exists_eq_extSet_false Opos 0 with h | ⟨y, hyO, hyeq⟩
        · simp only [x₂, hps]; rw [h, abs_zero]; exact hM0
        · rcases (mem_unservPosOf Q S' y).mp hyO with ⟨i, hiO, rfl⟩
          simp only [x₂, hps]; rw [hyeq]; exact hOM i (hO_mem i hiO)
      | true =>
        rcases exists_eq_extSet_true Opos 0 with h | ⟨y, hyO, hyeq⟩
        · simp only [x₂, hps]; rw [h, abs_zero]; exact hM0
        · rcases (mem_unservPosOf Q S' y).mp hyO with ⟨i, hiO, rfl⟩
          simp only [x₂, hps]; rw [hyeq]; exact hOM i (hO_mem i hiO)
    have htL_opt : tL ≤ closedOpt Q := lastRel_le_closedOpt Q
    by_cases hx_nn : 0 ≤ xLast
    · have hps : posSide = true := by
        unfold posSide
        rcases eq_or_lt_of_le hx_nn with rfl | hpos
        · simp
        · simp [ne_of_gt hpos, hpos]
      have hx1_ge : xLast ≤ x₁ := by simp only [x₁, hps]; exact le_extSet_true (Or.inr rfl)
      have hx2_le0 : x₂ ≤ 0 := by
        simp only [x₂, hps, Bool.not_true]; exact extSet_false_le (Or.inr rfl)
      have hcalc : tL + |x₁ - xLast| + |x₂ - x₁| + |0 - x₂| = tL - xLast + 2 * x₁ - 2 * x₂ := by
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        ring
      rw [hcalc]
      rw [abs_le] at hx1M hx2M
      linarith
    · push Not at hx_nn
      have hps : posSide = false := by
        unfold posSide; simp [ne_of_lt hx_nn, not_lt.mpr (le_of_lt hx_nn)]
      have hx1_le : x₁ ≤ xLast := by simp only [x₁, hps]; exact extSet_false_le (Or.inr rfl)
      have hx2_ge0 : 0 ≤ x₂ := by
        simp only [x₂, hps, Bool.not_false]; exact le_extSet_true (Or.inr rfl)
      have hcalc : tL + |x₁ - xLast| + |x₂ - x₁| + |0 - x₂| = tL + xLast - 2 * x₁ + 2 * x₂ := by
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        ring
      rw [hcalc]
      rw [abs_le] at hx1M hx2M
      linarith

/-- **Theorem 1 (`the:FarFirstBound`, `main.tex:151-154, 394`)**:
For every non-degenerate instance (`0 < span Q`) and `LOCATIONS` predictions `P`, `FARFIRST`
achieves competitive ratio `min { 3(1 + η) / 2, 3 }`. -/
public theorem theorem_FarFirstBound {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (hspan : 0 < span Q) :
    closedMakespan Q (FARFIRST.traj Q P) ≤
      min (3 * (1 + eta Q P) / 2) 3 * closedOpt Q := by
  have hrob := theorem_FarFirstBound_robust Q P
  by_cases heta : 1 ≤ eta Q P
  · have hmin : min (3 * (1 + eta Q P) / 2) 3 = 3 := min_eq_right (by linarith)
    rw [hmin]
    exact hrob
  · push Not at heta
    have hM_lt : maxPredErr Q P < span Q := by
      rw [maxPredErr_eq_eta_mul_span P hspan]
      nlinarith
    have hdelay : closedMakespan Q (FARFIRST.traj Q P) ≤
        closedOpt Q + span Q + 3 * maxPredErr Q P := by
      rw [FARFIRST_traj_eq]
      split_ifs with hside
      · exact farFirstRight_smooth Q P hside hM_lt
      · have hside' : |predRightExt (reflectPred P)| ≥ |predLeftExt (reflectPred P)| := by
          rw [predRightExt_reflect, predLeftExt_reflect, abs_neg, abs_neg]
          linarith
        have hM_lt' : maxPredErr (reflectInst Q) (reflectPred P) < span (reflectInst Q) := by
          rwa [maxPredErr_reflect, span_reflect]
        have h := farFirstRight_smooth (reflectInst Q) (reflectPred P) hside' hM_lt'
        have hrr :
            (runPlanTraj (reflectInst Q) (farFirstRightPlanner (reflectPred P))).reflect.reflect =
            runPlanTraj (reflectInst Q) (farFirstRightPlanner (reflectPred P)) := by
          ext t; simp [Trajectory.reflect_pos]
        rw [← closedMakespan_reflect Q, hrr, ← closedOpt_reflect Q, ← span_reflect Q,
          ← maxPredErr_reflect Q P]
        exact h
    have hopt_ge : 2 * span Q ≤ closedOpt Q := two_mul_span_le_closedOpt Q
    have hmin : min (3 * (1 + eta Q P) / 2) 3 = 3 * (1 + eta Q P) / 2 :=
      min_eq_left (by linarith)
    rw [hmin]
    have hM_eq : maxPredErr Q P = eta Q P * span Q := maxPredErr_eq_eta_mul_span P hspan
    have heta_nn : 0 ≤ eta Q P := div_nonneg (maxPredErr_nonneg Q P) (le_of_lt hspan)
    calc closedMakespan Q (FARFIRST.traj Q P)
        ≤ closedOpt Q + span Q + 3 * maxPredErr Q P := hdelay
      _ = closedOpt Q + (1 + 3 * eta Q P) * span Q := by rw [hM_eq]; ring
      _ ≤ closedOpt Q + (1 + 3 * eta Q P) * (closedOpt Q / 2) := by
          have : 0 ≤ 1 + 3 * eta Q P := by linarith
          nlinarith
      _ = (3 * (1 + eta Q P) / 2) * closedOpt Q := by ring

end

end Papers.arxiv_2206_00655
